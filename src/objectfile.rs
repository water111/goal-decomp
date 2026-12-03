//! Object file library
//! GOAL object files are divided into segments which can be loaded by the runtime into separate
//! allocations: top-level, main, and debug. The top-level segment contains code needed to execute
//! the "top level" of a file: statements that appear outside of any function definition. This
//! segment only runs once and can be discarded to save memory.
//! Each segment has link data which is consumed by the linker at runtime to fix up pointer
//! relocations. It can insert links to data (possibly in other segments of the same object) or to
//! symbols and types. The linker can patch up MIPS instruction sequences emitted by the compiler
//! to load the correct offset or constant. The link data is discarded after linking to save memory.

//! This library exposes data in the user-friendly ObjectFile, Segment types,
//! handling reading and writing from file, and dumping to a text file similar to objdump for
//! manual inspection.
//! For matching output, the symbol and type links must be provided in the right order. The
//! other data can be provided in any order and is sorted correctly by the writer.

use std::io::{self, Write};

/// Modify 4-byte word at src_offset to be a pointer to dst_offset within the same segment.
#[derive(Clone)]
pub struct PointerLink {
    pub src_offset: u32,
    pub dst_offset: u32,
}

/// Modify a lui/ori instruction pair to get the address of dst_offset in dst_seg. The lo_hi_offset
/// is the distance between lui and ori in words, typically 1.
#[derive(Clone)]
pub struct SplitPointerLink {
    pub src_offset: u32,
    pub dst_offset: u32,
    pub dst_seg: u8,
    pub lo_hi_word_offset: u8,
}

/// Modify addresses to point to a type with the given number of methods.
/// Since the linker may encounter this before the GOAL runtime has constructed the type, you must
/// tell it how many methods the type has, so it can allocate memory for the type and its vtable if
/// none exists yet.
pub struct TypeLinks {
    pub name: String,
    pub offsets: Vec<u32>,
    pub num_methods: u8,
}

/// Modify word to point to symbol. This can either modify an entire 4-byte word to be a symbol
/// pointer, or can modify the lower 16-bits of an instruction to insert the offset between the
/// symbol and the s7 register. The first is used for static data containing symbols, the second is
/// used for code that uses a symbol directly (known at compile time).
pub struct SymbolLink {
    pub offset: u32,
    pub offset_from_st: bool,
}

/// All links to the symbol with the given name.
pub struct SymbolLinks {
    pub name: String,
    pub links: Vec<SymbolLink>,
}

/// The data and link information of a segment.
pub struct Segment {
    pub pointers: Vec<PointerLink>,
    pub split_pointers: Vec<SplitPointerLink>,
    pub symbols: Vec<SymbolLinks>,
    pub types: Vec<TypeLinks>,
    pub data: Vec<u8>,
}

/// An object file's segments, including link and data sections.
pub struct ObjectFile {
    pub name: String,
    pub segments: Vec<Segment>,
}

pub const MAIN_SEGMENT: usize = 0;
pub const DEBUG_SEGMENT: usize = 1;
pub const TOP_LEVEL_SEGMENT: usize = 2;

/// Get the nickname for a segment by index.
pub fn segment_nickname(seg_id: usize) -> Option<&'static str> {
    match seg_id {
        TOP_LEVEL_SEGMENT => Some("top-level"),
        MAIN_SEGMENT => Some("main"),
        DEBUG_SEGMENT => Some("debug"),
        _ => None,
    }
}

/// Get the index of a segment from its nickname.
pub fn segment_idx_from_nickname(nickname: &str) -> Option<usize> {
    match nickname {
        "top-level" => Some(TOP_LEVEL_SEGMENT),
        "main" => Some(MAIN_SEGMENT),
        "debug" => Some(DEBUG_SEGMENT),
        _ => None,
    }
}

/// Get a slice of length N from the front of input and modify input to be the remaining.
fn take<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], String> {
    if input.len() < N {
        return Err(format!(
            "Unexpected end of data. Tried to read {} bytes but only {} are available.",
            N,
            input.len()
        ));
    }

    let (head, tail) = input.split_at(N);
    *input = tail;
    Ok(head.try_into().unwrap())
}

/// Get a u32 from the front of input and modify input to be the remaining.
fn read_u32(input: &mut &[u8]) -> Result<u32, String> {
    Ok(u32::from_le_bytes(take(input)?))
}

/// Get the position of the first null character in a fixed-length char[] buffer.
/// Verifies that the remaining characters are also null.
fn first_null(input: &[u8]) -> Result<usize, String> {
    let mut result: Option<usize> = None;
    for (i, &byte) in input.iter().enumerate() {
        if byte == 0 {
            if result.is_none() {
                result = Some(i);
            }
        } else {
            if result.is_some() {
                return Err("got characters after null.".to_string());
            }
        }
    }
    result.ok_or("missing null terminator.".to_string())
}

/// File format: Location of data and link table for a segment within an object.
#[derive(Debug)]
struct SegmentInfo {
    link_offset: u32,
    data_offset: u32,
    data_size: u32,
    flag: u32, // always 0
}

impl SegmentInfo {
    /// Parse file bytes into struct.
    fn parse(input: &mut &[u8]) -> Result<Self, String> {
        let result = Self {
            link_offset: read_u32(input)?,
            data_offset: read_u32(input)?,
            data_size: read_u32(input)?,
            flag: read_u32(input)?,
        };
        if result.flag != 0 {
            return Err(format!("invalid flag {:x} in SegmentInfo", result.flag));
        }
        Ok(result)
    }

    /// Write out the segment info
    fn write(&self, out: &mut impl Write) -> io::Result<()> {
        for data in [
            self.link_offset,
            self.data_offset,
            self.data_size,
            self.flag,
        ] {
            out.write_all(&data.to_le_bytes())?
        }
        Ok(())
    }
}

/// Read a byte from the link stream, returning error if it's past the end.
fn get_link(link: &[u8], offset: usize, ctxt: &str) -> Result<u8, String> {
    Ok(*link
        .get(offset)
        .ok_or_else(|| format!("unexpected end of link data: {ctxt}"))?)
}

/// Write an integer into the stream. The format is an array of bytes that sums to
/// the correct value and ends with a non-0xff byte. This is not a great encoding
/// to save space and ends up putting a lot of 0xff's in the table...
fn write_integer(mut x: u32, out: &mut impl Write) -> io::Result<()> {
    loop {
        // intentionally >=, next iteration will write a 0 if last byte is 0xff.
        if x >= 0xff {
            out.write_all(&[0xffu8])?;
            x -= 0xff;
        } else {
            return out.write_all(&[x as u8]);
        }
    }
}

/// Write the pointer link section to out.
fn write_pointer_links(
    data: &mut [u8],
    ptrs: &Vec<PointerLink>,
    splits: &Vec<SplitPointerLink>,
    out: &mut impl Write,
) -> io::Result<()> {
    // first, merge together the two links and sort by address.
    // the original game interleaves these.
    enum Link {
        Ptr(PointerLink),
        Split(SplitPointerLink),
    }

    let src_offset = |link: &Link| -> isize {
        match link {
            Link::Ptr(x) => x.src_offset as isize,
            Link::Split(x) => x.src_offset as isize,
        }
    };

    let mut links: Vec<Link> = ptrs
        .iter()
        .map(|x| Link::Ptr(x.clone()))
        .chain(splits.iter().map(|x| Link::Split(x.clone())))
        .collect();

    links.sort_by_key(src_offset);

    // initial linker state - offset of -4 so seeking to the first word
    // requires a non-zero count. Then, all counts are non-zero.
    let mut data_offset: isize = -4;
    let mut fixing_run: Option<usize> = None;

    // add each link, patching data and filling out the link stream.
    for link in &links {
        let link_src_offset = src_offset(link) as usize;

        // increment or end the current run.
        if let Some(count) = &mut fixing_run {
            if data_offset as usize != link_src_offset {
                write_integer(*count as u32, out)?;
                fixing_run = None;
            } else {
                *count += 1;
            }
        }

        // seek if we aren't in a run, starting a run.
        if fixing_run.is_none() {
            let offset = src_offset(link);
            let seek = offset - data_offset;
            assert!((seek & 3) == 0);
            assert!(seek > 0);
            write_integer((seek / 4) as u32, out)?;
            data_offset += seek;
            fixing_run = Some(1);
        }

        // write data
        match link {
            Link::Ptr(x) => {
                let bytes = x.dst_offset.to_le_bytes();
                for i in 0..4 {
                    data[link_src_offset + i] = bytes[i];
                }
                assert!(bytes[3] == 0);
            }
            Link::Split(x) => {
                // hi = [dst_offset[2], dst_seg | (lo_hi << 4), instr, instr]
                // lo = [dst_offset[0], dst_offset[1], instr, instr]
                let bytes = x.dst_offset.to_le_bytes();
                assert!(x.lo_hi_word_offset < 16 && x.lo_hi_word_offset > 0);
                assert!(x.dst_seg < 16);
                data[link_src_offset + 1] = x.dst_seg | (x.lo_hi_word_offset << 4);
                let lo_offset = link_src_offset + x.lo_hi_word_offset as usize * 4;
                data[lo_offset] = bytes[0];
                data[lo_offset + 1] = bytes[1];
                data[link_src_offset] = bytes[2];
                assert!(bytes[3] == 0);
            }
        }
        data_offset += 4;
    }

    if let Some(count) = &mut fixing_run {
        // if the count is > 255, it may trigger a bug in the original linker where it skips
        // the termination check if the count ends with a 0 byte.
        assert!(*count < 255);
        write_integer(*count as u32, out)?;
    }

    return out.write_all(&[0u8]);
}

/// Read the first half of the link data, pointer links, validate them, and return them. The link
/// data is in a stream that allows the runtime linker to easily split up the work over multiple
/// calls to the linker, but is inconvenient for analysis.
fn read_pointer_links(
    data: &[u8],
    link: &[u8],
    segment_lengths: &[usize],
) -> Result<(Vec<PointerLink>, Vec<SplitPointerLink>, usize), String> {
    // if the pointer section starts with a terminator, is the terminator for the whole section,
    // not a terminator for the fix/seek machine.
    if get_link(link, 0, "first pointer link byte")? == 0 {
        return Ok((vec![], vec![], 1));
    }

    // To avoid conflict with an offset of 0 and the null terminator
    // in the link stream, start the data pointer with an offset of
    // -4 so the link stream uses 1 to adjust the first word.
    let mut data_offset: isize = -4;
    let mut fixing = false;
    let mut link_offset = 0;
    let mut pointers: Vec<PointerLink> = vec![];
    let mut split_pointers: Vec<SplitPointerLink> = vec![];

    loop {
        // over pointers
        // over repeated links
        let link_byte: u8 = get_link(link, link_offset, "pointer links")?;
        link_offset += 1;
        if !fixing {
            // seek to next group
            data_offset += 4 * link_byte as isize;
        } else {
            for _ in 0..link_byte {
                // read the code we're replacing.
                let code = data
                    .get(data_offset as usize..data_offset as usize + 4)
                    .ok_or("pointer link source out")?;

                if code[3] == 0 {
                    // link entire word as 32-bit pointer.
                    let dst_offset = u32::from_le_bytes(code.try_into().unwrap());
                    if dst_offset as usize > data.len() {
                        return Err(format!(
                            "Pointer link to {} exceeds segment size {}",
                            dst_offset,
                            data.len()
                        ));
                    }
                    pointers.push(PointerLink {
                        src_offset: data_offset as u32,
                        dst_offset: dst_offset,
                    });
                } else {
                    // link the upper and lower 16-bits of the address in separate words,
                    // suitable for lui/ori pair.
                    let dst_seg = code[1] & 0xf;
                    if dst_seg as usize >= segment_lengths.len() {
                        return Err(format!(
                            "Split pointer link to segment {} exceeds segment count of {}",
                            dst_seg,
                            segment_lengths.len()
                        ));
                    }
                    let lo_hi_offset = code[1] >> 4;
                    if lo_hi_offset == 0 {
                        return Err("Split pointer lo-hi offset is 0".to_string());
                    }
                    assert_eq!(lo_hi_offset, 1);

                    let lo_code_offset = data_offset as usize + 4 * lo_hi_offset as usize;
                    let lo_code = u32::from_le_bytes(
                        data.get(lo_code_offset..lo_code_offset + 4)
                            .ok_or("pointer link source out")?
                            .try_into()
                            .unwrap(),
                    );
                    let offset = ((lo_code & 0xffff) as usize) + ((code[0] as usize) << 16);
                    if offset >= segment_lengths[dst_seg as usize] {
                        return Err(format!(
                            "Pointer link to {} exceeds segment {} size {}",
                            offset, dst_seg, segment_lengths[dst_seg as usize]
                        ));
                    }

                    split_pointers.push(SplitPointerLink {
                        src_offset: data_offset as u32,
                        dst_offset: offset as u32,
                        dst_seg: dst_seg,
                        lo_hi_word_offset: lo_hi_offset,
                    });
                }
                data_offset += 4;
            }
        }

        // By default, toggle modes after each byte.
        // If the number of things to process in the mode exceeds
        // 0xff, then keep emitting bytes with the count.
        // If the number of things to process is 0xff, emit 0xff then 0x0

        if link_byte == 0xff {
            if get_link(link, link_offset, "pointer continue")? == 0 {
                // exactly 0xff, change modes
                link_offset += 1;
                fixing = !fixing;
            } // otherwise, stay in mode.

            // yes, this continues past the terminator check below. You have to put in
            // another zero to be consumed as the next count if you really want to end here.
            continue;
        }

        // change modes
        fixing = !fixing;

        // check for terminator.
        if get_link(link, link_offset, "pointer terminator")? == 0 {
            return Ok((pointers, split_pointers, link_offset + 1));
        }
    }
}

/// Read a name (null-terminated UTF8 string) from the link table. Return number of bytes to
/// advance, and the string.
fn get_link_name(link: &[u8]) -> Result<(usize, String), String> {
    let end = link
        .iter()
        .position(|x| *x == 0)
        .ok_or("link name missing null")?;
    let s = std::str::from_utf8(&link[..end])
        .map_err(|x| format!("invalid utf8 in link name: {}", x))?;
    Ok((end + 1, s.to_owned()))
}

/// Write a null-terminated UTF-8 string to the link table.
fn write_link_name(name: &str, out: &mut impl Write) -> io::Result<()> {
    let bytes = name.as_bytes();
    assert!(bytes.iter().all(|x| *x != 0));
    out.write_all(name.as_bytes())?;
    out.write_all(&[0u8])
}

/// Read the offsets of the data to patch to refer to the given symbol.
fn get_symbol_link_offsets(link: &[u8]) -> Result<(usize, Vec<u32>), String> {
    let mut data_offset = 0;
    let mut link_offset = 0;
    let mut result: Vec<u32> = vec![];

    loop {
        loop {
            let count = get_link(link, link_offset, "symbol integers")?;
            link_offset += 1;
            data_offset += count as u32 * 4;
            if count != 0xff {
                break;
            }
        }

        result.push(data_offset);

        let next_count = get_link(link, link_offset, "symbol integers terminator")?;
        if next_count == 0 {
            return Ok((link_offset + 1, result));
        }
    }
}

/// Write the offset data for symbol links
fn write_symbol_link_offsets(
    out: &mut impl Write,
    data: impl IntoIterator<Item = u32>,
) -> io::Result<()> {
    let mut prev = 0;

    // collect and sort in incrementing order to store positive increment between link
    // locations.
    let mut sorted: Vec<u32> = data.into_iter().collect();
    assert!(!sorted.is_empty());
    sorted.sort();
    assert!(sorted.array_windows().all(|[a, b]| a != b));

    for x in sorted {
        assert!((x & 3) == 0);
        write_integer((x - prev) / 4, out)?;
        prev = x;
    }
    out.write_all(&[0u8])
}

/// Write link table data for types and symbols.
/// Although the linker supports these being interleaved, all types come before all symbols.
fn write_symbol_type_links(
    type_links: &Vec<TypeLinks>,
    symbol_links: &Vec<SymbolLinks>,
    data: &mut [u8],
    out: &mut impl Write,
) -> io::Result<()> {
    for link in type_links {
        // uppper bit is set to indicate type linking, lower 7 bits is method count.
        assert!(link.num_methods < 0x80);
        out.write_all(&[link.num_methods | 0x80])?;
        write_link_name(&link.name, out)?;
        write_symbol_link_offsets(out, link.offsets.iter().copied())?;

        // data is set to 0xffff'ffff to indicate the full word is replaced.
        for offset in &link.offsets {
            for i in 0..4 {
                data[*offset as usize + i] = 0xff;
            }
        }
    }

    for links in symbol_links {
        assert!(!links.name.is_empty());
        let first_byte = links.name.as_bytes()[0];
        // identified as a symbol by the first byte not having upper bit set,
        // which is true of ASCII characters.
        assert!(first_byte > 0 && first_byte < 0x80);

        write_link_name(&links.name, out)?;
        write_symbol_link_offsets(out, links.links.iter().map(|x| x.offset))?;

        for link in &links.links {
            if link.offset_from_st {
                // set lower-16 of the word to 0 to indicate an offset patch
                // of an instruction immediate.
                data[link.offset as usize] = 0;
                data[link.offset as usize + 1] = 0;
            } else {
                // otherwise, all 0xff's for patching the entire word.
                for i in 0..4 {
                    data[link.offset as usize + i] = 0xff
                }
            }
        }
    }

    out.write_all(&[0u8])
}

// Read symbol and type links
fn read_symbols_links(
    data: &[u8],
    link: &[u8],
) -> Result<(usize, Vec<SymbolLinks>, Vec<TypeLinks>), String> {
    let mut link_offset = 0;
    let mut symbols: Vec<SymbolLinks> = vec![];
    let mut types: Vec<TypeLinks> = vec![];

    loop {
        let link_byte = get_link(link, link_offset, "symbols next")?;
        if link_byte == 0 {
            break;
        }

        // if the upper bit is set, then it is the method count in the lower 7 bits.
        // otherwise, it's the first character of the name.
        let is_type = (link_byte & 0x80) != 0;
        let method_count = link_byte & 0x7f; // only meaningful for type.
        if is_type {
            link_offset += 1;
        }

        let (seek, name) = get_link_name(link.get(link_offset..).ok_or("name of symbol")?)?;
        link_offset += seek;
        let (seek, offsets) =
            get_symbol_link_offsets(link.get(link_offset..).ok_or("symbol link locs")?)?;
        link_offset += seek;

        if is_type {
            for &offset in &offsets {
                let word = data
                    .get(offset as usize..)
                    .and_then(|rest| rest.first_chunk::<4>());
                match word {
                    Some([0xff, 0xff, 0xff, 0xff]) => {}
                    Some(_) => return Err("invalid type placeholder".to_owned()),
                    None => return Err("type link out of bounds".to_owned()),
                }
            }
            types.push(TypeLinks {
                name: name,
                offsets: offsets,
                num_methods: method_count,
            });
        } else {
            let links = offsets
                .iter()
                .map(|&x| -> Result<SymbolLink, &'static str> {
                    let bytes = data
                        .get(x as usize..)
                        .and_then(|rest| rest.first_chunk::<4>())
                        .ok_or("invalid offset in symbol link")?;
                    let code = u32::from_le_bytes(*bytes);

                    let offset = code != 0xffffffff;
                    if offset {
                        if (code & 0xffff) != 0 {
                            return Err("invalid");
                        }
                    }

                    Ok(SymbolLink {
                        offset: x,
                        offset_from_st: offset,
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            symbols.push(SymbolLinks {
                name: name,
                links: links,
            });
        }
    }
    Ok((link_offset + 1, symbols, types))
}

fn read_segment(
    data: &[u8],
    link: &[u8],
    segment_lengths: &[usize],
    is_last: bool,
) -> Result<Segment, String> {
    let mut linkp = link;

    let (ptrs, split_ptrs, offset) = read_pointer_links(data, linkp, segment_lengths)?;
    linkp = &linkp[offset..];

    let (offset, syms, types) = read_symbols_links(data, linkp)?;
    linkp = &linkp[offset..];

    if !is_last && !linkp.is_empty() {
        return Err(format!(
            "unexpected got padding in between link streams ({} bytes)",
            linkp.len()
        ));
    }

    // NOTE: >16 is correct -- if the link table size is a multiple of 16 they insert
    // 16 bytes of padding.
    if linkp.len() > 16 {
        return Err(format!("got {} bytes after link stream ended", linkp.len()));
    }

    if !linkp.iter().all(|&x| x == 0) {
        return Err(format!(
            "got nonzero bytes after link stream ended: {:?}",
            linkp
        ))?;
    }

    // zero out sections of data that are filled out by the linker.
    let mut zeroed_data = data.to_owned();
    for pointer in &split_ptrs {
        assert!((pointer.src_offset & 3) == 0);
        for i in 0..2 {
            zeroed_data[pointer.src_offset as usize + i] = 0;
            zeroed_data[pointer.src_offset as usize + i + pointer.lo_hi_word_offset as usize * 4] =
                0;
        }
    }

    for pointer in &ptrs {
        assert!((pointer.src_offset & 3) == 0);
        for i in 0..4 {
            zeroed_data[pointer.src_offset as usize + i] = 0;
        }
    }

    for links in &syms {
        for link in &links.links {
            let len = if link.offset_from_st { 2 } else { 4 };
            assert!((link.offset & 3) == 0);
            for i in 0..len {
                zeroed_data[link.offset as usize + i] = 0;
            }
        }
    }

    for links in &types {
        for link in &links.offsets {
            assert!((*link & 3) == 0);
            for i in 0..4 {
                zeroed_data[*link as usize + i] = 0;
            }
        }
    }

    Ok(Segment {
        pointers: ptrs,
        split_pointers: split_ptrs,
        symbols: syms,
        types: types,
        data: zeroed_data,
    })
}

struct SegmentData {
    data: Vec<u8>,
    link: Vec<u8>,
}

impl Segment {
    fn write(&self) -> SegmentData {
        let mut data = self.data.clone();
        let mut link: Vec<u8> = Vec::new();

        write_pointer_links(&mut data, &self.pointers, &self.split_pointers, &mut link).unwrap();
        write_symbol_type_links(&self.types, &self.symbols, &mut data, &mut link).unwrap();

        SegmentData { data, link }
    }

    fn new() -> Self {
        Self {
            pointers: Vec::new(),
            split_pointers: Vec::new(),
            symbols: Vec::new(),
            types: Vec::new(),
            data: Vec::new(),
        }
    }
}

impl ObjectFile {
    const VERSION: u32 = 3;
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_owned(),
            segments: vec![Segment::new(), Segment::new(), Segment::new()],
        }
    }

    pub fn write(&self) -> Vec<u8> {
        let data: Vec<SegmentData> = self.segments.iter().map(|x| x.write()).collect();

        const HEADER_SIZE: usize = 128;
        let all_link_size: usize = data.iter().map(|seg| seg.link.len()).sum();
        // NOTE: if the link size is a multiple of 16 already, 16 padding bytes
        // are inserted.
        let padded_link_size = (all_link_size + 1).next_multiple_of(16);

        let mut ret = Vec::new();

        // header: type tag
        ret.extend_from_slice(&0u32.to_le_bytes());
        // header: link length
        ret.extend_from_slice(&((HEADER_SIZE + padded_link_size) as u32).to_le_bytes());
        // header: version
        ret.extend_from_slice(&Self::VERSION.to_le_bytes());
        // header: num segments
        ret.extend_from_slice(&(data.len() as u32).to_le_bytes());
        // header name:
        assert!(self.name.as_bytes().len() < 64);
        ret.extend_from_slice(self.name.as_bytes());
        // padding after name
        assert!(ret.len() < 80);
        ret.resize(80, 0);

        // segment infos
        let mut link_offset: u32 = HEADER_SIZE as u32;
        let mut data_offset: u32 = 0;
        for seg in &data {
            SegmentInfo {
                link_offset,
                data_offset,
                data_size: seg.data.len() as u32,
                flag: 0,
            }
            .write(&mut ret)
            .unwrap();

            link_offset += seg.link.len() as u32;
            data_offset += seg.data.len().next_multiple_of(16) as u32;
        }

        // link data
        for seg in &data {
            ret.extend_from_slice(seg.link.as_slice());
        }

        // padding for data
        ret.resize(HEADER_SIZE + padded_link_size, 0);
        for seg in &data {
            ret.extend_from_slice(seg.data.as_slice());
            ret.resize(ret.len().next_multiple_of(16), 0);
        }

        ret
    }

    pub fn read(input: &[u8]) -> Result<Self, String> {
        let file_len = input.len();

        // Read the file header.
        let mut p = input;
        let type_tag = read_u32(&mut p)?;
        if type_tag != 0 {
            return Err(format!(
                "invalid type_tag bytes {type_tag:x} in ObjectHeaderV3"
            ));
        }
        let link_length = read_u32(&mut p)?;
        let version = read_u32(&mut p)?;
        if version != Self::VERSION {
            return Err(format!(
                "invalid version {version} in ObjectHeaderV3 (expected 3)"
            ));
        }
        let num_segments = read_u32(&mut p)? as usize;
        if num_segments != 3 {
            return Err(format!(
                "invalid number of segments {num_segments} in ObjectHeaderV3 (expected 3)"
            ));
        }
        let name = take::<64>(&mut p)?;
        let name_end = first_null(&name)?;
        let segs = (0..num_segments)
            .map(|_| SegmentInfo::parse(&mut p))
            .collect::<Result<Vec<_>, _>>()?;

        // check sizes
        let total_data_size: u32 = segs.iter().map(|x| x.data_size.next_multiple_of(16)).sum();
        if total_data_size + link_length != file_len as u32 {
            return Err(format!(
                "Object file invalid size: {total_data_size} + {link_length} != {file_len}"
            ));
        }

        let header_size = input.len() - p.len();

        // get slices containing the link and data for each segment.
        struct SegmentData<'a> {
            link: &'a [u8],
            data: &'a [u8],
        }
        let data: Vec<SegmentData> = segs.iter().enumerate().map(|(i, seg)| -> Result<SegmentData, String> {
            let link_start = seg.link_offset as usize;
            if link_start < header_size {
                return Err(format!("seg[{i}] link starts at {link_start}, in obj header ending at {header_size}"));
            }

            let data_start = (link_length + seg.data_offset) as usize;
            let data_end = data_start + seg.data_size as usize;
            let expected_data_end = segs.get(i + 1).map_or(file_len, |next| (next.data_offset + link_length) as usize);

            if data_end.next_multiple_of(16) != expected_data_end {
                return Err(format!("seg[{i}] data expected to end at {expected_data_end}, got align16({data_end})"));
            }

            let link_end = segs.get(i + 1).map_or(link_length, |next| next.link_offset) as usize;
            if link_end <= link_start {
                return Err(format!("seg[{i}] link data starts at {link_start} and ends at {link_end}"));
            }
            Ok(SegmentData{link: &input[link_start..link_end], data: &input[data_start..data_end]})
        }).collect::<Result<Vec<_>,_>>()?;

        let seg_lengths = data.iter().map(|x| x.data.len()).collect::<Vec<_>>();

        Ok(Self {
            name: std::str::from_utf8(&name[..name_end])
                .map_err(|x| format!("name not UTF-8: {}", x))?
                .to_owned(),
            segments: data
                .iter()
                .enumerate()
                .map(|(i, seg)| -> Result<Segment, String> {
                    read_segment(seg.data, seg.link, &seg_lengths, i + 1 == data.len())
                })
                .collect::<Result<Vec<_>, _>>()?,
        })
    }
}
