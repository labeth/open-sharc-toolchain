// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Source locations and diagnostics.

use std::fmt;

/// Index of a file name in the per-translation-unit file table
/// ([`crate::ast::TranslationUnit::files`], or the table returned with tokens).
pub type FileId = u32;

/// A source location: file, 1-based line and 1-based column (in characters).
///
/// Locations are *presumed* locations: `#line` directives are honoured, and
/// tokens produced by macro expansion carry the location of the outermost
/// macro invocation (see [`crate::Token::spelling`] for where the token text
/// was written).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Loc {
    /// File index into the file table.
    pub file: FileId,
    /// 1-based line number.
    pub line: u32,
    /// 1-based column number.
    pub col: u32,
}

/// Severity of a diagnostic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    /// A note attached to a previous diagnostic.
    Note,
    /// A warning: translation continues and succeeds.
    Warning,
    /// An error: translation fails.
    Error,
}

/// One diagnostic message with a resolved location.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diag {
    /// Severity.
    pub level: Level,
    /// File name (already resolved from the file table).
    pub file: String,
    /// 1-based line.
    pub line: u32,
    /// 1-based column.
    pub col: u32,
    /// Message text.
    pub msg: String,
}

impl Diag {
    // TRLC-LINKS: REQ-TC-051
    /// True for [`Level::Error`].
    pub fn is_error(&self) -> bool {
        self.level == Level::Error
    }
}

impl fmt::Display for Diag {
    // TRLC-LINKS: REQ-TC-051
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let l = match self.level {
            Level::Note => "note",
            Level::Warning => "warning",
            Level::Error => "error",
        };
        write!(
            f,
            "{}:{}:{}: {}: {}",
            self.file, self.line, self.col, l, self.msg
        )
    }
}

/// The table of file names referenced by [`Loc::file`].
#[derive(Clone, Debug, Default)]
pub struct FileTable {
    names: Vec<String>,
}

impl FileTable {
    // TRLC-LINKS: REQ-TC-051
    /// Interns a file name and returns its id.
    pub fn intern(&mut self, name: &str) -> FileId {
        if let Some(i) = self.names.iter().position(|n| n == name) {
            return i as FileId;
        }
        self.names.push(name.to_string());
        (self.names.len() - 1) as FileId
    }
    // TRLC-LINKS: REQ-TC-051
    /// Name of a file id (empty string if unknown).
    pub fn name(&self, id: FileId) -> &str {
        self.names
            .get(id as usize)
            .map(|s| s.as_str())
            .unwrap_or("")
    }
    // TRLC-LINKS: REQ-TC-051
    /// All names, indexed by [`FileId`].
    pub fn names(&self) -> &[String] {
        &self.names
    }
}

/// A diagnostics sink that resolves locations through a [`FileTable`].
#[derive(Clone, Debug, Default)]
pub struct Diags {
    /// Collected diagnostics in emission order.
    pub list: Vec<Diag>,
    errors: usize,
}

impl Diags {
    // TRLC-LINKS: REQ-TC-051
    /// Records a diagnostic of severity `level` at `loc`.
    pub fn emit(&mut self, files: &FileTable, (level, loc): (Level, Loc), msg: impl Into<String>) {
        if level == Level::Error {
            self.errors += 1;
        }
        // Bound runaway error cascades on garbage input.
        if self.list.len() > 2000 {
            return;
        }
        self.list.push(Diag {
            level,
            file: files.name(loc.file).to_string(),
            line: loc.line,
            col: loc.col,
            msg: msg.into(),
        });
    }
    // TRLC-LINKS: REQ-TC-051
    /// Number of errors so far.
    pub fn error_count(&self) -> usize {
        self.errors
    }
    // TRLC-LINKS: REQ-TC-051
    /// True if at least one error was emitted.
    pub fn has_errors(&self) -> bool {
        self.errors > 0
    }
}
