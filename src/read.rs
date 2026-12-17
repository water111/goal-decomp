use crate::intern::SymbolTable;
use crate::scheme_object::Object;
use crate::scheme_object::Pair;
use crate::scheme_object::PairId;
use crate::scheme_object::{Heap, Symbol, Value};
use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fmt;
use std::path::{Path, PathBuf};

/// Identifier for a file. These are stable for the lifetime of the compiler.
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct FileId(u16);

/// Counter for a file's revision. Increments each time a file is reloaded.
/// This is only used to detect internal compiler errors where stale metadata
/// references an older revision of the file. The compiler only considers
/// the latest revision.
#[derive(Clone, Copy, PartialEq)]
pub struct RevisionId(u32);

/// Section of bytes in a source file.
type Span = (u32, u32);

/// Reference to bytes in a specific revision of a source file.
#[derive(Clone, Copy, PartialEq)]
pub struct SpanRef {
    file: FileId,
    revision: RevisionId,
    span: Span,
}

/// Reference to a file path. This can either be a file relative to the root path,
/// or can be a "virtual" path (any string) for inputs like REPL, strings, tests, etc.
#[derive(PartialEq, Eq, Ord, PartialOrd, Clone)]
pub enum FilePath {
    Relative(PathBuf),
    Virtual(String),
}

/// Reader's representation of a file
pub struct File {
    contents: String,
    revision: RevisionId,
    path: FilePath,
}

/// Reader manages source files within a root_path folder.
/// It assigns FileIds, stores the contents of source files, and provides helpers to parse.
pub struct Reader {
    files: Vec<File>,
    file_map: BTreeMap<FilePath, FileId>,
    root_path: PathBuf,
}

/// Logically a Set<FileId>, used for visibility checks.
pub struct FileSet {
    data: Vec<u64>,
}

/// Result of reading a file or string.
pub struct ReadResult {
    pub rev: RevisionId,
    pub code: Object,
}

impl fmt::Display for FilePath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FilePath::Virtual(x) => write!(f, "<{x}>"),
            FilePath::Relative(x) => write!(f, "{}", x.display()),
        }
    }
}

/// Convert usize range to u32 range for spans.
fn to_span(range: std::ops::Range<usize>) -> Span {
    (range.start as u32, range.end as u32)
}

/// Is the character whitespace? Whitespace separates tokens and is otherwise ignored.
fn is_whitespace(c: u8) -> bool {
    c == b' ' || c == b'\n' || c == b'\r' || c == b'\t'
}

/// Is the character a 0-9 digit?
fn is_digit(c: u8) -> bool {
    c >= b'0' && c <= b'9'
}

/// Can the character start an integer? (0-9 or -)
fn integer_start(c: u8) -> bool {
    is_digit(c) || c == b'-'
}

/// Can the character start a float? (0-9 or - or .)
fn float_start(c: u8) -> bool {
    integer_start(c) || c == b'.'
}

/// Is this character valid for a hex constant? (0-9, a-f, A-F)
fn hex_char(c: u8) -> bool {
    is_digit(c) || (c >= b'a' && c <= b'f') || (c >= b'A' && c <= b'F')
}

/// Does this character indicate the end of a token?
fn ends_token(c: u8) -> bool {
    is_whitespace(c) || c == b';' || c == b'(' || c == b')'
}

/// Return the position of first character after a line comment.
fn line_comment_end(source: &str, mut pos: usize) -> usize {
    while pos < source.len() {
        if source.as_bytes()[pos] == b'\n' {
            return pos + 1;
        }
        pos += 1;
    }
    pos
}

/// Return the position of the first character after a block comment.
fn block_comment_end(source: &str, mut pos: usize) -> Option<usize> {
    while pos < source.len() {
        if source.as_bytes()[pos] == b'|' && source.as_bytes().get(pos + 1) == Some(&b'#') {
            return Some(pos + 2);
        }
        pos += 1;
    }
    None
}

/// Return the position of the quote at the end of a string constant, given the position after the
/// open quote.
fn string_constant_end(source: &str, mut pos: usize) -> Option<usize> {
    while pos < source.len() {
        if source.as_bytes()[pos] == b'"' {
            return Some(pos);
        }

        let next = source.as_bytes().get(pos + 1);
        if source.as_bytes()[pos] == b'\\' && next == Some(&b'"') {
            pos += 2;
        } else {
            pos += 1;
        }
    }
    None
}

/// Error returned from parsing. The message may reference the span, so showing the error to the
/// user should include the span too.
struct ParseError {
    err: &'static str,
    span: Span,
}

/// Starting at pos, skip ahead to the next non-whitespace and non-comment character.
/// Returns an error if it encounters the end of the file before a block comment is terminated.
fn skip_whitespace_and_comments(source: &str, mut pos: usize) -> Result<usize, ParseError> {
    while pos < source.len() {
        let c = source.as_bytes()[pos];

        // line comments
        if c == b';' {
            pos = line_comment_end(source, pos);
            continue;
        }

        // block comments
        if c == b'#' && source.as_bytes().get(pos + 1) == Some(&b'|') {
            let Some(end) = block_comment_end(source, pos + 2) else {
                return Err(ParseError {
                    err: "unterminated block comment. Expected |# before end of file.",
                    span: to_span(pos..pos + 2),
                });
            };
            pos = end;
            continue;
        }

        if !is_whitespace(c) {
            return Ok(pos);
        }

        pos += 1;
    }
    Ok(pos)
}

/// Classification of token from next_token, which, as part of parsing token boundaries, is able to
/// determine the kind in most cases. The exception is symbol/integer/float where it is most
/// efficient to parse and classify together. Those are all represented as Atom.
enum TokenKind {
    OpenParen,
    CloseParen,
    Dot,
    Quote,
    QuasiQuote,
    Unquote,
    Splice,
    Concat,
    Atom,
    String,
    End,
}

/// Partially-parsed token. For String or Atom, look at the text referenced by span.
/// All types set span correctly for errors/diagnostics.
struct Token {
    kind: TokenKind,
    span: Span,
}

/// Get the next token starting at or after pos. The end of the token can be found in the result's
/// span. Currently token-parsing is not resumable after an error.
fn next_token(source: &str, mut pos: usize) -> Result<Token, ParseError> {
    pos = skip_whitespace_and_comments(source, pos)?;
    if pos == source.len() {
        return Ok(Token {
            kind: TokenKind::End,
            span: to_span(pos..pos),
        });
    }

    let tok = |kind: TokenKind, len: usize| -> Result<Token, ParseError> {
        Ok(Token {
            kind,
            span: to_span(pos..pos + len),
        })
    };

    let c = source.as_bytes()[pos];
    let next = source.as_bytes().get(pos + 1).copied();

    match (c, next) {
        // A delimiter immediately after #\ is itself the character.
        (b'#', Some(b'\\')) if source.as_bytes().get(pos + 2).is_some_and(|&c| ends_token(c)) => {
            tok(TokenKind::Atom, 3)
        }
        (b'(', _) => tok(TokenKind::OpenParen, 1),
        (b')', _) => tok(TokenKind::CloseParen, 1),
        (b'\'', _) => tok(TokenKind::Quote, 1),
        (b'`', _) => tok(TokenKind::QuasiQuote, 1),
        (b',', Some(b'@')) => tok(TokenKind::Splice, 2),
        (b',', Some(b'+')) => tok(TokenKind::Concat, 2),
        (b',', _) => tok(TokenKind::Unquote, 1),
        (b'"', _) => {
            let Some(end) = string_constant_end(source, pos + 1) else {
                return Err(ParseError {
                    err: "unterminated string constant. Expected \" before end of file.",
                    span: to_span(pos..pos + 1),
                });
            };
            Ok(Token {
                kind: TokenKind::String,
                span: to_span(pos..end + 1),
            })
        }
        _ => {
            let mut end = pos + 1;
            while end < source.as_bytes().len() && !ends_token(source.as_bytes()[end]) {
                end += 1;
            }

            if end - pos == 1 && source.as_bytes()[pos] == b'.' {
                Ok(Token {
                    kind: TokenKind::Dot,
                    span: to_span(pos..end),
                })
            } else {
                Ok(Token {
                    kind: TokenKind::Atom,
                    span: to_span(pos..end),
                })
            }
        }
    }
}

/// Signed or unsigned integer. Consider sharing this with scheme_object?
#[derive(Debug, PartialEq, Eq)]
enum Integer {
    Signed(i64),
    Unsigned(u64),
}

/// Convert characters 0-9 to integers 0-9, or None.
fn dec_char_to_integer(c: u8) -> Option<u64> {
    if c >= b'0' && c <= b'9' {
        Some((c - b'0') as u64)
    } else {
        None
    }
}

/// Convert characters 0-9, a-f, A-F to integers 0-15 or None.
fn hex_char_to_integer(c: u8) -> Option<u64> {
    if c >= b'0' && c <= b'9' {
        Some((c - b'0') as u64)
    } else if c >= b'a' && c <= b'f' {
        Some(((c - b'a') + 10) as u64)
    } else if c >= b'A' && c <= b'F' {
        Some(((c - b'A') + 10) as u64)
    } else {
        None
    }
}

/// Convert characters 0, 1 to integers 0, 1
fn binary_char_to_integer(c: u8) -> Option<u64> {
    match c {
        b'0' => Some(0),
        b'1' => Some(1),
        _ => None,
    }
}

/// Try converting hex constant like #xbeef to integer. If it's not a hex contsant, return None.
/// If it's an invalid hex constant (has overflow or invalid character), return an Error. This is
/// designed to catch typos in hex constants rather than just treating them as symbols, which is
/// confusing behavior.
fn atom_to_int_as_hex(bytes: &[u8]) -> Option<Result<u64, &'static str>> {
    if bytes.len() >= 3 && bytes[0] == b'#' && bytes[1] == b'x' {
        let mut ret: u64 = 0;

        for i in 2..bytes.len() {
            let Some(x) = ret.checked_mul(16) else {
                return Some(Err("hex constant overflow"));
            };
            let Some(y) = hex_char_to_integer(bytes[i]) else {
                return Some(Err("invalid character in hex constant. Expected 0-9, a-f, or A-F"));
            };
            ret = x + y;
        }
        return Some(Ok(ret));
    }
    None
}

/// Try converting binary constants like #b101 to integer. If it's not a binary contsant, return None.
/// If it's an invalid binary constant (has overflow or invalid character), return an Error. This is
/// designed to catch typos in binary constants rather than just treating them as symbols, which is
/// confusing behavior.
fn atom_to_int_as_binary(bytes: &[u8]) -> Option<Result<u64, &'static str>> {
    if bytes.len() >= 3 && bytes[0] == b'#' && bytes[1] == b'b' {
        let mut ret: u64 = 0;

        for i in 2..bytes.len() {
            let Some(x) = ret.checked_mul(2) else {
                return Some(Err("binary constant overflow"));
            };
            let Some(y) = binary_char_to_integer(bytes[i]) else {
                return Some(Err("invalid character in binary constant. Expected only 0 or 1."));
            };
            ret = x + y;
        }
        return Some(Ok(ret));
    }
    None
}

/// Try converting a decimal constant like 123 or -123 to integer. Similar to other constants, it
/// returns None if it's obviously not a decimal, but returns an error if it's a decimal that
/// overflows. Unlike hex/binary constants, malformed decimals aren't an error, to permit symbols
/// like 1/ or 1+, rather than erroring out that they are invalid decimals.
fn atom_to_int_as_decimal(bytes: &[u8]) -> Option<Result<i64, &'static str>> {
    let mut ret: u64 = 0;
    let neg = bytes[0] == b'-';
    let start = if neg { 1 } else { 0 };

    // plain - shouldn't be a decimal.
    if start == bytes.len() {
        return None;
    }

    for i in start..bytes.len() {
        let Some(x) = ret.checked_mul(10) else {
            return Some(Err("decimal constant overflow"));
        };
        let Some(y) = dec_char_to_integer(bytes[i]) else {
            return None;
        };
        let Some(z) = x.checked_add(y) else {
            return Some(Err("decimal constant overflow"));
        };
        ret = z;
    }

    if neg {
        if ret > i64::MIN.unsigned_abs() {
            Some(Err("decimal constant overflow"))
        } else {
            Some(Ok((ret as i64).wrapping_neg()))
        }
    } else {
        if let Ok(x) = i64::try_from(ret) {
            Some(Ok(x))
        } else {
            Some(Err("decimal constant overflow"))
        }
    }
}

/// Try converting this atom to an integer. Return None if it's not an integer,
/// or Some(Err) if it is an invalid integer constant (overflow or invalid #b/#x)
fn atom_to_int(bytes: &[u8]) -> Option<Result<Integer, &'static str>> {
    if let Some(x) = atom_to_int_as_hex(bytes) {
        Some(x.map(|y| Integer::Unsigned(y)))
    } else if let Some(x) = atom_to_int_as_binary(bytes) {
        Some(x.map(|y| Integer::Unsigned(y)))
    } else if let Some(x) = atom_to_int_as_decimal(bytes) {
        Some(x.map(|y| Integer::Signed(y)))
    } else {
        None
    }
}

/// Return true if this passes a fast float reject test.
/// This is intended to reject oddly formatted input that Rust's float parser may accept.
fn float_reject(text: &[u8]) -> bool {
    let mut got_decimal = false;
    let mut got_e = false;
    let mut i: usize = 0;

    if text[i] == b'+' || text[i] == b'-' {
        i = i + 1;
    }

    while i < text.len() {
        let c = text[i];
        i += 1;
        if is_digit(c) {
            continue;
        }
        if c == b'e' || c == b'E' {
            if got_e {
                return false;
            }
            got_e = true;
        }
        if c == b'.' {
            if got_decimal {
                return false;
            }
            got_decimal = true;
        }
    }

    got_decimal
}

/// Try converting an atom to a float. This accepts only values with a decimal (to distinguish from
/// integers). Scientific notation is supported.
fn atom_to_float(atom: &str) -> Option<f64> {
    if !float_reject(atom.as_bytes()) {
        None
    } else {
        atom.parse::<f64>().ok()
    }
}

/// Try converting an Token atom to an object. This either succeeds or generates a parse error.
fn atom_to_object(
    source: &str,
    span: &Span,
    file: FileId,
    revision: RevisionId,
    st: &mut SymbolTable,
) -> Result<Object, &'static str> {
    let atom_str = &source[span.0 as usize..span.1 as usize];
    let span_ref = SpanRef {
        span: span.clone(),
        file,
        revision,
    };

    if let Some(name) = atom_str.strip_prefix(r"#\") {
        let c = match name.as_bytes() {
            b"space" => b' ',
            b"tab" => b'\t',
            b"return" => b'\r',
            b"newline" => b'\n',
            [c] => *c,
            _ => return Err("expected a single ASCII character or a named character"),
        };
        return Ok(Object::make_uinteger(u64::from(c), span_ref));
    }

    // integer
    if let Some(i) = atom_to_int(atom_str.as_bytes()) {
        return match i {
            Ok(v) => match v {
                Integer::Signed(x) => Ok(Object::make_sinteger(x, Some(span_ref))),
                Integer::Unsigned(x) => Ok(Object::make_uinteger(x, span_ref)),
            },
            Err(e) => Err(e),
        };
    }

    // float
    if let Some(i) = atom_to_float(atom_str) {
        return Ok(Object::make_float(i, Some(span_ref)));
    }

    // symbol.
    Ok(Object::make_symbol(st.intern(atom_str), span_ref))
}

fn token_to_string(
    source: &str,
    span: Span,
    file: FileId,
    revision: RevisionId,
    heap: &mut Heap,
) -> Object {
    // TODO: string escapes.
    let str_id = heap
        .strings
        .alloc(source[span.0 as usize + 1..span.1 as usize - 1].to_owned());
    let span_ref = SpanRef {
        span,
        file,
        revision,
    };
    Object {
        value: Value::String(str_id),
        span: Some(span_ref),
    }
}

/// Internal state of ListBuilder.
struct InProgressList {
    head_pair: Object,
    tail_pair: PairId,
}

/// Helper to build a linked list in the reader.
struct ListBuilder {
    list: Option<InProgressList>,
    dot: Option<Span>,
    incomplete_final: Option<Object>,
}

impl ListBuilder {
    /// Create an empty list.
    pub fn new() -> Self {
        Self {
            list: None,
            dot: None,
            incomplete_final: None,
        }
    }

    pub fn push_dot(&mut self, span: Span) -> Result<(), ParseError> {
        if self.dot.is_some() {
            return Err(ParseError {
                err: "got more than 1 .",
                span,
            });
        }
        if self.list.is_none() {
            return Err(ParseError {
                err: "got a . as the head of a list.",
                span,
            });
        }
        self.dot = Some(span);
        Ok(())
    }

    /// Add an item to the back of the list.
    pub fn push_back(
        &mut self,
        obj: Object,
        heap: &mut Heap,
        span: Span,
    ) -> Result<(), ParseError> {
        if self.dot.is_some() {
            if self.incomplete_final.is_some() {
                return Err(ParseError {
                    err: "got more than one object after .",
                    span,
                });
            }
            self.incomplete_final = Some(obj);
        } else {
            // TODO: decide how the spans should work -- currently each pair uses its car's span.
            let obj_span = obj.span.clone();
            let next_pair_id = heap.pairs.alloc(Pair {
                car: obj,
                cdr: Object::empty_list(),
            });
            let next_pair = Object::make_pair(next_pair_id, obj_span);

            if let Some(list) = &mut self.list {
                heap.pairs.get_mut(list.tail_pair).cdr = next_pair;
                list.tail_pair = next_pair_id;
            } else {
                self.list = Some(InProgressList {
                    head_pair: next_pair,
                    tail_pair: next_pair_id,
                });
            }
        }
        Ok(())
    }

    /// Get the current list, destructive.
    pub fn list(self, heap: &mut Heap) -> Result<Object, ParseError> {
        match self.dot {
            Some(dot_span) => match self.incomplete_final {
                None => Err(ParseError {
                    err: "missing item after .",
                    span: dot_span,
                }),
                Some(obj) => {
                    let list = self.list.unwrap();
                    heap.pairs.get_mut(list.tail_pair).cdr = obj;
                    Ok(list.head_pair)
                }
            },
            None => Ok(self
                .list
                .map(|x| x.head_pair)
                .unwrap_or_else(Object::empty_list)),
        }
    }
}

enum ReaderFrameKind {
    List { items: ListBuilder, root: bool },
    Quote { name: Object },
}

struct ReaderFrame {
    kind: ReaderFrameKind,
    start_pos: u32,
}

struct ReaderStack {
    frames: Vec<ReaderFrame>,
}

fn reader_macro_list(name: Object, item: Object, heap: &mut Heap) -> Object {
    let span = item.span.clone();
    let rest = heap.alloc_pair_obj(item, Object::make_empty_list(item.span), span.clone());
    heap.alloc_pair_obj(name, rest, span)
}

impl ReaderStack {
    fn new() -> Self {
        ReaderStack {
            frames: vec![ReaderFrame {
                kind: ReaderFrameKind::List {
                    items: ListBuilder::new(),
                    root: true,
                },
                start_pos: 0,
            }],
        }
    }

    fn push_object(
        &mut self,
        mut item: Object,
        heap: &mut Heap,
        mut span: Span,
    ) -> Result<(), ParseError> {
        loop {
            let top = self.frames.last_mut().unwrap();
            match &mut top.kind {
                ReaderFrameKind::List { items, .. } => return items.push_back(item, heap, span),
                ReaderFrameKind::Quote { .. } => {
                    let Some(ReaderFrame {
                        kind: ReaderFrameKind::Quote { name },
                        start_pos,
                    }) = self.frames.pop()
                    else {
                        unreachable!();
                    };
                    item = reader_macro_list(name, item, heap);
                    span.0 = start_pos;
                }
            }
        }
    }

    fn push_quote(&mut self, name: Object, start_pos: u32) {
        self.frames.push(ReaderFrame {
            kind: ReaderFrameKind::Quote { name },
            start_pos,
        })
    }

    fn push_list(&mut self, start_pos: u32) {
        self.frames.push(ReaderFrame {
            kind: ReaderFrameKind::List {
                items: ListBuilder::new(),
                root: false,
            },
            start_pos,
        })
    }

    fn push_dot(&mut self, span: Span) -> Result<(), ParseError> {
        match &mut self.frames.last_mut().unwrap().kind {
            ReaderFrameKind::Quote { .. } => Err(ParseError {
                err: "got . after reader macro",
                span,
            }),
            ReaderFrameKind::List { items, root } => {
                if *root {
                    return Err(ParseError {
                        err: "got . in the top level.",
                        span,
                    });
                }
                items.push_dot(span)
            }
        }
    }

    fn pop_list(
        &mut self,
        heap: &mut Heap,
        span: Span,
        file: FileId,
        revision: RevisionId,
    ) -> Result<(), ParseError> {
        let frame = self.frames.pop().unwrap();
        match frame.kind {
            ReaderFrameKind::Quote { .. } => Err(ParseError {
                err: "got ) after reader macro",
                span,
            }),
            ReaderFrameKind::List { items, root, .. } => {
                if root {
                    return Err(ParseError {
                        err: "unexpected )",
                        span,
                    });
                }
                let list_span = (frame.start_pos, span.1);
                let tail = items.list.as_ref().map(|list| list.tail_pair);
                let dotted = items.dot.is_some();

                let mut item = items.list(heap)?;
                match tail {
                    None => {
                        item.span = Some(SpanRef {
                            file,
                            revision,
                            span: list_span,
                        });
                    }
                    Some(tail) if !dotted => {
                        heap.pairs.get_mut(tail).cdr.span = Some(SpanRef {
                            file,
                            revision,
                            span,
                        });
                    }
                    Some(_) => {}
                }

                self.push_object(item, heap, list_span)
                //self.push_object(items.list(heap)?, heap, (frame.start_pos, span.1))
            }
        }
    }

    fn pop_top_level(&mut self, heap: &mut Heap, pos: u32) -> Result<Object, ParseError> {
        let frame = self.frames.pop().unwrap();
        match frame.kind {
            ReaderFrameKind::Quote { .. } => Err(ParseError {
                err: "unexpected end of file after reader macro",
                span: (frame.start_pos, pos),
            }),
            ReaderFrameKind::List { items, root } => {
                if !root {
                    Err(ParseError {
                        err: "missing close paren",
                        span: (frame.start_pos, pos),
                    })
                } else {
                    items.list(heap)
                }
            }
        }
    }
}

fn format_span(span: &Span, source: &str, path: &FilePath) -> String {
    use std::fmt::Write as _;

    let bytes = source.as_bytes();
    let start = span.0 as usize;
    let end = span.1 as usize;
    assert!(start <= end && end <= bytes.len());

    let count_newlines = |s: &[u8]| s.iter().filter(|&&b| b == b'\n').count();

    let before = &bytes[..start];
    // find the count of lines before the span start.
    let first_line = 1 + count_newlines(before);

    // go back and find the start of the line containing start
    let mut line_start = before
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    // and the column of the span's start
    let column = start - line_start + 1;

    // similar for the end
    let last_byte = if start < end { end - 1 } else { start };
    let last_line = first_line + count_newlines(&bytes[start..last_byte]);

    // the left border will display line numbers
    let border = last_line.to_string().len();

    // -> file.gc:line:col
    let mut out = format!(" --> {}:{first_line}:{column}\n", path);
    writeln!(out, "{:border$} |", "").unwrap();

    // print lines
    for (i, raw_line) in source[line_start..].split('\n').enumerate() {
        let n = first_line + i;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);

        if i < 2 || last_line - n < 2 {
            // first or last two lines printed
            let from = start.saturating_sub(line_start).min(line.len());
            let to = end.saturating_sub(line_start).min(line.len());
            let carets = "^".repeat((to - from).max(1));

            writeln!(out, "{n:>border$} | {line}").unwrap();
            writeln!(out, "{:border$} | {:from$}{carets}", "", "").unwrap();
        } else if i == 2 {
            // print ... in between start and end lines
            writeln!(out, "{:border$} | ...", "").unwrap();
        }

        if n == last_line {
            break;
        }
        line_start += raw_line.len() + 1;
    }

    out
}

impl Reader {
    pub fn new(root_path: PathBuf) -> Self {
        Reader {
            root_path,
            files: Vec::new(),
            file_map: BTreeMap::new(),
        }
    }
    /// Get the FileId for a relative-path
    pub fn intern_file(&mut self, path: &FilePath) -> FileId {
        match self.file_map.entry(path.clone()) {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => {
                let id = FileId(u16::try_from(self.files.len()).unwrap());
                e.insert(id);
                self.files.push(File {
                    contents: String::new(),
                    revision: RevisionId(0),
                    path: path.clone(),
                });
                id
            }
        }
    }

    pub fn num_files(&self) -> usize {
        self.files.len()
    }

    /// Get a &File from its FileId.
    pub fn file(&self, id: FileId) -> &File {
        &self.files[id.0 as usize]
    }

    /// Get a &mut File from its FileId.
    pub fn file_mut(&mut self, id: FileId) -> &mut File {
        &mut self.files[id.0 as usize]
    }

    /// Update the file to contain the new text.
    /// If parsing fails, the file isn't modified and the revision stays the same.
    pub fn update_file_contents(
        &mut self,
        id: FileId,
        new_contents: String,
        heap: &mut Heap,
        st: &mut SymbolTable,
    ) -> Result<ReadResult, String> {
        let file = self.file_mut(id);
        let rev = RevisionId(file.revision.0 + 1);

        match Self::parse(new_contents.as_str(), heap, st, id, rev) {
            Err(e) => {
                return Err(format!(
                    "{}\n{}",
                    e.err,
                    format_span(&e.span, &new_contents, &file.path)
                ));
            }
            Ok(result) => {
                file.revision = rev;
                file.contents = new_contents;

                Ok(ReadResult { rev, code: result })
            }
        }
    }

    pub fn format_err_span(&self, span: &Option<SpanRef>) -> String {
        if let Some(s) = span {
            let file = self.file(s.file);
            assert!(file.revision == s.revision);
            format_span(&s.span, file.contents.as_str(), &file.path)
        } else {
            "unknown location".to_owned()
        }
    }

    /// Read file from disk, return (contents, changed)
    pub fn read_from_disk(&mut self, id: FileId) -> Result<(String, bool), String> {
        let file = self.file(id);
        if let FilePath::Relative(p) = &file.path {
            let full_path = self.root_path.join(p);
            let file_contents = std::fs::read_to_string(&full_path)
                .map_err(|x| format!("failed to read {}: {x}", full_path.display()))?;
            let changed = file_contents != file.contents;
            Ok((file_contents, changed))
        } else {
            Err("Not a real file.".to_owned())
        }
    }

    /// Re-read a file from disk and parse it, incrementing revision.
    /// This currently updates the revision even if the file hasn't changed.
    /// If parsing fails, returns the error and doesn't modify the file.
    pub fn update_file_from_disk(
        &mut self,
        id: FileId,
        heap: &mut Heap,
        st: &mut SymbolTable,
    ) -> Result<ReadResult, String> {
        let contents = self.read_from_disk(id)?;
        self.update_file_contents(id, contents.0, heap, st)
    }

    fn parse(
        source: &str,
        heap: &mut Heap,
        st: &mut SymbolTable,
        file_id: FileId,
        revision: RevisionId,
    ) -> Result<Object, ParseError> {
        let mut pos: usize = 0;
        let mut stack = ReaderStack::new();

        let intern = |tok: &Token, name: &str, st: &mut SymbolTable| -> Object {
            Object {
                value: Value::Symbol(Symbol::Interned(st.intern(name))),
                span: Some(SpanRef {
                    file: file_id,
                    revision,
                    span: tok.span.clone(),
                }),
            }
        };

        loop {
            let tok = next_token(source, pos)?;
            match tok.kind {
                TokenKind::OpenParen => stack.push_list(tok.span.0),
                TokenKind::CloseParen => {
                    stack.pop_list(heap, tok.span.clone(), file_id, revision)?
                }
                TokenKind::Dot => stack.push_dot(tok.span.clone())?,
                TokenKind::Quote => stack.push_quote(intern(&tok, "quote", st), tok.span.0),
                TokenKind::QuasiQuote => {
                    stack.push_quote(intern(&tok, "quasiquote", st), tok.span.0)
                }
                TokenKind::Unquote => stack.push_quote(intern(&tok, "unquote", st), tok.span.0),
                TokenKind::Splice => stack.push_quote(intern(&tok, "splice", st), tok.span.0),
                TokenKind::Concat => stack.push_quote(intern(&tok, "concat", st), tok.span.0),
                TokenKind::End => return stack.pop_top_level(heap, tok.span.1),
                TokenKind::Atom => stack.push_object(
                    atom_to_object(source, &tok.span, file_id, revision, st).map_err(|err| {
                        ParseError {
                            err,
                            span: tok.span.clone(),
                        }
                    })?,
                    heap,
                    tok.span.clone(),
                )?,
                TokenKind::String => stack.push_object(
                    token_to_string(source, tok.span.clone(), file_id, revision, heap),
                    heap,
                    tok.span.clone(),
                )?,
            }

            pos = tok.span.1 as usize;
        }
    }

    /// Find all files with the given extensionu.
    pub fn find_files(
        &self,
        extension: &str,
    ) -> Result<BTreeMap<String, Vec<PathBuf>>, String> {
        fn visit(
            root: &Path,
            dir: &Path,
            extension: &str,
            result: &mut BTreeMap<String, Vec<PathBuf>>,
        ) -> Result<(), String> {
            let entries = std::fs::read_dir(dir)
                .map_err(|e| format!("failed to read {}: {e}", dir.display()))?;

            for entry in entries {
                let entry =
                    entry.map_err(|e| format!("failed to read entry in {}: {e}", dir.display()))?;

                let path = entry.path();
                let ty = entry
                    .file_type()
                    .map_err(|e| format!("failed to stat {}: {e}", path.display()))?;

                if ty.is_dir() {
                    visit(root, &path, extension, result)?;
                } else if ty.is_file() && path.extension().is_some_and(|x| x == extension) {
                    let stem = path
                        .file_stem()
                        .and_then(|x| x.to_str())
                        .ok_or_else(|| format!("invalid filename: {}", path.display()))?;

                    let relative = path.strip_prefix(root).unwrap().to_owned();

                    result.entry(stem.to_owned()).or_default().push(relative);
                }
            }

            Ok(())
        }

        let mut result = BTreeMap::new();
        visit(&self.root_path, &self.root_path, extension, &mut result)?;
        for paths in result.values_mut() {
            paths.sort();
        }

        Ok(result)
    }
}

impl crate::containers::Idx for FileId {
    fn index(self) -> usize {
        self.0 as usize
    }
    fn new(index: usize) -> Self {
        FileId(index as u16)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_float_parse() {
        assert_eq!(atom_to_float("1.234"), Some(1.234));
        assert_eq!(atom_to_float("-1.234"), Some(-1.234));
        assert_eq!(atom_to_float("-.234"), Some(-0.234));
        assert_eq!(atom_to_float(".234"), Some(0.234));
        assert_eq!(atom_to_float("1.23e4"), Some(1.23e4));
        assert_eq!(atom_to_float("-1.23E4"), Some(-1.23E4));
        assert_eq!(atom_to_float("1.23.4"), None);
        assert_eq!(atom_to_float("1234"), None);
        assert_eq!(atom_to_float("1.234ee"), None);
    }

    #[test]
    fn test_integer_parse() {
        let si = |x| -> Option<Result<Integer, &'static str>> { Some(Ok(Integer::Signed(x))) };

        let ui = |x| -> Option<Result<Integer, &'static str>> { Some(Ok(Integer::Unsigned(x))) };

        assert_eq!(atom_to_int("0".as_bytes()), si(0));
        assert_eq!(atom_to_int("1".as_bytes()), si(1));
        assert_eq!(atom_to_int("-3".as_bytes()), si(-3));
        assert_eq!(atom_to_int("9223372036854775807".as_bytes()), si(9223372036854775807));
        assert!(atom_to_int("9223372036854775808".as_bytes()).is_some_and(|x| x.is_err()));
        assert_eq!(atom_to_int("-9223372036854775807".as_bytes()), si(-9223372036854775807));
        assert_eq!(atom_to_int("-9223372036854775808".as_bytes()), si(-9223372036854775808));
        assert!(atom_to_int("-9223372036854775809".as_bytes()).is_some_and(|x| x.is_err()));
        assert_eq!(atom_to_int("1a".as_bytes()), None);

        // hex
        assert_eq!(atom_to_int("#xc".as_bytes()), ui(12));
        assert_eq!(atom_to_int("#x0001C".as_bytes()), ui(28));
        assert_eq!(atom_to_int("#x0".as_bytes()), ui(0));
        assert_eq!(atom_to_int("#xffffffffffffffff".as_bytes()), ui(u64::MAX));
        assert_eq!(atom_to_int("#xfffffffffffffffE".as_bytes()), ui(u64::MAX - 1));
        assert_eq!(atom_to_int("#x".as_bytes()), None);
        assert!(atom_to_int("#xg".as_bytes()).is_some_and(|x| x.is_err()));
        assert!(atom_to_int("#x10000000000000000".as_bytes()).is_some_and(|x| x.is_err()));
        assert!(atom_to_int("#x-1".as_bytes()).is_some_and(|x| x.is_err()));
        assert!(atom_to_int("#x1.".as_bytes()).is_some_and(|x| x.is_err()));

        // binary
        assert_eq!(atom_to_int("#b0".as_bytes()), ui(0));
        assert_eq!(atom_to_int("#b1".as_bytes()), ui(1));
        assert_eq!(atom_to_int("#b1001".as_bytes()), ui(9));
        assert_eq!(
            atom_to_int(
                "#b1111111111111111111111111111111111111111111111111111111111111111".as_bytes()
            ),
            ui(u64::MAX)
        );
        assert_eq!(
            atom_to_int(
                "#b1111111111111111111111111111111111111111111111111111111111111110".as_bytes()
            ),
            ui(u64::MAX - 1)
        );
        assert!(
            atom_to_int(
                "#b10000000000000000000000000000000000000000000000000000000000000000".as_bytes()
            )
            .is_some_and(|x| x.is_err())
        );
        assert!(atom_to_int("#b-1".as_bytes()).is_some_and(|x| x.is_err()));

        assert_eq!(atom_to_int("#j123".as_bytes()), None);
    }
}
