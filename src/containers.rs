use std::marker::PhantomData;

pub struct ArrayVec<T, const N: usize> {
    data: [T; N],
    len: usize,
}

pub trait Idx: Copy + Eq {
    fn index(self) -> usize;
    fn new(index: usize) -> Self;
}

#[derive(Clone)]
pub struct BitSet<Index> {
    pub data: Vec<u64>,
    len: usize,
    marker: PhantomData<Index>,
}

pub struct UnionFind<Index> {
    entry: Vec<isize>,
    marker: PhantomData<Index>,
}

impl<T: Default, const N: usize> ArrayVec<T, N> {
    pub fn new() -> Self {
        Self {
            data: std::array::from_fn(|_| T::default()),
            len: 0,
        }
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.data[..self.len].iter()
    }

    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.data[..self.len].iter_mut()
    }

    pub fn push(&mut self, obj: T) {
        assert!(self.len < N);
        self.data[self.len] = obj;
        self.len += 1;
    }
}

impl<Index: Idx> BitSet<Index> {
    pub fn new(len: usize) -> Self {
        Self {
            data: vec![0; len.div_ceil(64)],
            len,
            marker: PhantomData,
        }
    }

    pub fn get(&self, i: Index) -> bool {
        let i = i.index();
        assert!(i < self.len);
        (self.data[i / 64] & (1 << (i & 63))) != 0
    }

    pub fn set(&mut self, i: Index) {
        let i = i.index();
        assert!(i < self.len);
        self.data[i / 64] |= 1 << (i & 63)
    }

    pub fn set_bits(&mut self, other: &BitSet<Index>) {
        assert!(self.len() == other.len());
        for i in 0..self.data.len() {
            self.data[i] |= other.data[i];
        }
    }

    pub fn copy_from(&mut self, other: &BitSet<Index>) {
        assert!(self.len() == other.len());
        for i in 0..self.data.len() {
            self.data[i] = other.data[i];
        }
    }

    pub fn clear(&mut self, i: Index) {
        let i = i.index();
        assert!(i < self.len);
        self.data[i / 64] &= !(1 << (i & 63))
    }

    pub fn clear_all(&mut self) {
        self.data.fill(0);
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn iter_ones(&self) -> impl Iterator<Item = Index> + '_ {
        self.data.iter().enumerate().flat_map(|(word_idx, &word)| {
            let mut remaining = word;
            std::iter::from_fn(move || {
                if remaining == 0 {
                    return None;
                }

                let bit = remaining.trailing_zeros() as usize;
                remaining &= remaining - 1;
                Some(Index::new(word_idx * 64 + bit))
            })
        })
    }

    pub fn iter_ones_rev(&self) -> impl Iterator<Item = usize> + '_ {
        self.data
            .iter()
            .enumerate()
            .rev()
            .flat_map(|(word_idx, &word)| {
                let mut remaining = word;
                std::iter::from_fn(move || {
                    if remaining == 0 {
                        return None;
                    }

                    let bit = 63 - remaining.leading_zeros() as usize;
                    remaining &= !(1u64 << bit);
                    Some(word_idx * 64 + bit)
                })
            })
    }
}

impl<Index: Idx> UnionFind<Index> {
    pub fn new() -> Self {
        Self {
            entry: Vec::new(),
            marker: PhantomData,
        }
    }

    pub fn new_piece(&mut self) -> Index {
        let id = self.entry.len();
        self.entry.push(-1);
        Index::new(id as usize)
    }

    pub fn find(&mut self, pc: Index) -> Index {
        let mut x = pc.index();
        let mut prev = x;
        loop {
            let parent = self.entry[x];
            if parent < 0 {
                return Index::new(x as usize);
            }

            // path comrpession
            self.entry[prev] = parent;
            prev = x;

            x = parent as usize;
        }
    }

    pub fn union(&mut self, a: Index, b: Index) {
        let mut x = self.find(a).index();
        let mut y = self.find(b).index();
        if x == y {
            return;
        }

        if self.entry[x] > self.entry[y] {
            std::mem::swap(&mut x, &mut y);
        }
        self.entry[x] += self.entry[y];
        self.entry[y] = x as isize;
    }

    pub fn len(&self) -> usize {
        self.entry.len()
    }
}
