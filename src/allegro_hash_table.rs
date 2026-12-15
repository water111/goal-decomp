//! This file implements hash-tables that have the same ordering behavior as ALLEGRO COMMON LISP.

/// Allegro hash for fixnums (29-bit integer).
/// Bits 23-29 do not influence the output at all, this is a bad hash.
fn allegro_fixnum_hash(value: i32) -> u16 {
    assert!(value >= -(1 << 29) && value < (1 << 29));
    let value = value as u32;
    ((value << 4).wrapping_add(value >> 7)) as u16
}

/// Allegro hash for bignums, up to 64 bits. Again, this is a terrible hash.
fn allegro_bignum_hash(bits: u64) -> u16 {
    let lo = bits as u32;
    let hi = (bits >> 32) as u32;
    ((lo << 3) ^ (lo >> 23) ^ (hi << 9)) as u16
}

fn allegro_is_fixnum(value: i64) -> bool {
    value >= -(1 << 29) && value < (1 << 29)
}

/// Allegro ALMOST-PRIMIFY - try to pick a size that's "almost prime" by not
/// having 2, 3, 5, or 7 as factors. This is useful for hash-table sizes with poorly
/// distributed keys, to avoid bucket conflicts. However, the logic here is odd,
/// since "correcting" a factor of 7 can pick a new value that has a factor of 3.
fn allegro_almost_primify(mut x: usize) -> usize {
    assert!(x < 65536, "almost primify not implemented for large sizes.");
    for divisor in [2, 3, 5, 7] {
        if x % divisor == 0 {
            x += divisor - 1;
        }
    }
    x
}

/// Compute the new size and limit of the hash table.
fn allegro_grow(old_size: usize, old_limit: usize) -> (usize, usize) {
    let new_size = allegro_almost_primify(((old_size as f32) * 1.2f32).trunc() as usize);
    let new_limit = (old_limit * new_size).div_ceil(old_size);
    (new_size, new_limit)
}

pub trait AllegroHash {
    fn allegro_hash(&self) -> u16;
}

impl AllegroHash for i64 {
    fn allegro_hash(&self) -> u16 {
        if allegro_is_fixnum(*self) {
            allegro_fixnum_hash(*self as i32)
        } else {
            allegro_bignum_hash(*self as u64)
        }
    }
}

impl AllegroHash for f32 {
    /// Allegro floating point hash. This is not a good hash.
    /// For example 1, and 1.5 hash to the same value.
    fn allegro_hash(&self) -> u16 {
        let bits = self.to_bits();
        let fraction = bits & 0x7fffff;
        let exponent = (bits >> 23) & 0xff;
        let sign = bits >> 31;
        (fraction ^ exponent ^ sign) as u16
    }
}

impl AllegroHash for String {
    fn allegro_hash(&self) -> u16 {
        self.as_str().allegro_hash()
    }
}

impl AllegroHash for &str {
    /// Allegro case-insensitive string hash.
    fn allegro_hash(&self) -> u16 {
        assert!(self.is_ascii());

        let bytes = self.as_bytes();
        if bytes.is_empty() {
            return 0;
        }

        // hash initializes to byte-length of the allegro string, which stored each ascii character in
        // the low 8-bits of a 16-bit character
        let mut hash = (bytes.len() as u32) * 2;
        let mut i = bytes.len();

        // The final loop processes 4 bytes at a time, from back to front.
        // This loop handles leftovers, doing at least 1 character.
        for r in (0..2 - (bytes.len() & 1)).rev() {
            i -= 1;
            hash += (bytes[i] as u32 | 0x2020) << (16 * r);
        }

        // Mix in words (2 characters, widened to 16-bits)
        while i > 0 {
            i -= 2;
            let word = (bytes[i] as u32) | ((bytes[i + 1] as u32) << 16);
            hash = (word | 0x20202020)
                .wrapping_add(hash << 4)
                .wrapping_add(hash >> 7);
        }
        hash.wrapping_add(hash >> 16) as u16
    }
}

enum Entry<K, V> {
    Empty,
    Filled { key: K, value: V, hash: u16 },
}

/// Allegro hash table for String, float, and i64 keys.
pub struct AllegroHashTable<K, V> {
    entries: Vec<Entry<K, V>>,
    limit: usize,
    filled_count: usize,
}

impl<K: AllegroHash + PartialEq + Clone, V> AllegroHashTable<K, V> {
    /// Create a new hash table with the default size and limit.
    pub fn new() -> Self {
        let mut entries = Vec::new();
        entries.resize_with(103, || Entry::Empty);
        Self {
            entries,
            limit: 66,
            filled_count: 0,
        }
    }

    /// Get the index of the entry for the key. The entry
    /// might be filled or empty.
    fn entry_index(&self, key: &K, hash: u16) -> usize {
        let pos = hash as usize % self.entries.len();
        for range in [(pos..self.entries.len()), (0..pos)] {
            for i in range {
                match &self.entries[i] {
                    Entry::Empty => {
                        return i;
                    }
                    Entry::Filled {
                        key: bkey,
                        hash: bhash,
                        ..
                    } => {
                        if hash == *bhash && key == bkey {
                            return i;
                        }
                    }
                }
            }
        }
        panic!();
    }

    /// Grow the hash table to the next size and re-hash.
    fn grow(&mut self) {
        let (new_len, new_limit) = allegro_grow(self.entries.len(), self.limit);

        let old_entries = std::mem::replace(&mut self.entries, Vec::new());
        self.entries.resize_with(new_len, || Entry::Empty);

        for bucket in old_entries {
            match bucket {
                Entry::Empty => (),
                Entry::Filled { key, value, hash } => {
                    let idx = self.entry_index(&key, hash);
                    self.entries[idx] = Entry::Filled { key, value, hash };
                }
            }
        }

        self.limit = new_limit;
    }

    /// Get an iterator through the (key, value) pairs, in the order
    /// that Allegro Common Lisp would have iterated through.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (&K, &V)> {
        self.entries.iter().filter_map(|entry| match entry {
            Entry::Empty => None,
            Entry::Filled { key, value, .. } => Some((key, value)),
        })
    }

    pub fn into_entries(self) -> impl DoubleEndedIterator<Item = (K, V)> {
        self.entries.into_iter().filter_map(|entry| match entry {
            Entry::Empty => None,
            Entry::Filled { key, value, .. } => Some((key, value)),
        })
    }

    /// Get a mutable reference to key's Value if it exists, otherwise None.
    /// NOTE: looking up a key can trigger rehashing, same as allegro.
    pub fn lookup(&mut self, key: &K) -> Option<&mut V> {
        if self.limit == self.filled_count {
            self.grow();
        }

        let hash = key.allegro_hash();
        let idx = self.entry_index(key, hash);
        match &mut self.entries[idx] {
            Entry::Empty => None,
            Entry::Filled { value, .. } => Some(value),
        }
    }

    /// Insert (key, new_value), returning the old value if there was one.
    /// NOTE: updating an existing value can trigger rehashing, same as allegro.
    pub fn insert(&mut self, key: &K, new_value: V) -> Option<V> {
        if self.limit == self.filled_count {
            self.grow();
        }

        let hash = key.allegro_hash();
        let idx = self.entry_index(key, hash);
        match &mut self.entries[idx] {
            Entry::Empty => {
                self.entries[idx] = Entry::Filled {
                    key: key.clone(),
                    value: new_value,
                    hash,
                };
                self.filled_count += 1;
                return None;
            }
            Entry::Filled { value, .. } => {
                let old = std::mem::replace(value, new_value);
                return Some(old);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sshash() {
        for (value, expected) in [
            ("", 0),
            ("@", 0x2062),
            ("`", 0x2062),
            ("aB", 0x40c7),
            ("Ba", 0x40c7),
            ("abc", 0x4795),
            ("pair", 0x3384),
            ("PAIR", 0x3384),
            ("quick-brown fox", 0xa42f),
        ] {
            assert_eq!(value.to_owned().allegro_hash(), expected);
        }
    }

    #[test]
    fn integer_pool_hash() {
        for (value, expected) in [
            (1, 16),
            (-1, 65519),
            (128, 2049),
            (8_388_609, 16),
            (536_870_911, 65519),
            (536_870_912, 64),
            (-536_870_912, 0),
            (-536_870_913, 71),
            (4_294_967_296, 512),
        ] {
            assert_eq!(value.allegro_hash(), expected);
        }
    }

    #[test]
    fn float_hash() {
        for (value, expected) in [
            (0.0, 0),
            (0.5, 126),
            (1.0, 127),
            (1.5, 127),
            (-1.0, 126),
            (1.0 + f32::EPSILON, 126),
            (1.00390625, 32895),
        ] {
            assert_eq!(value.allegro_hash(), expected);
        }
    }

    #[test]
    fn grow() {
        for (size, limit, expected) in [
            // "almost primify" doesn't work well here and 129 is divisible by 3.
            (103, 66, (129, 83)),
            (129, 83, (159, 103)),
            (159, 103, (191, 124)),
            (191, 124, (229, 149)),
            (589, 388, (713, 470)),
            (63, 42, (83, 56)),
        ] {
            assert_eq!(allegro_grow(size, limit), expected, "grow({size}, {limit})");
        }
    }
}
