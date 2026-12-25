// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Where the text a source names comes from: anywhere on disk, only from some folders, or only
//! from memory. Whoever compiles a stranger's source decides here what that source can read, in
//! one place for all its ways to name a file (`#include`, the assembler's `#include` and
//! `.include` from an `asm`, links in its own folder).

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// Files held in memory, by path.
pub type Files = Arc<BTreeMap<PathBuf, String>>;

/// The files that may be read.
#[derive(Clone, Debug, Default)]
pub enum Reads {
    /// Those on disk.
    #[default]
    Disk,
    /// Regular files on disk in these folders and below them (real paths, [`Reads::allow`]).
    /// A name with `..`, an absolute one or a link counts by the file it leads to.
    Within(Vec<PathBuf>),
    /// These, none on disk.
    Held(Files),
}

impl Reads {
    // TRLC-LINKS: REQ-TC-1640
    /// Limits reading to the folder `dir` and those allowed before.
    pub fn allow(&mut self, dir: &Path) -> io::Result<()> {
        let real = dir.canonicalize()?;
        match self {
            Reads::Within(dirs) => dirs.push(real),
            other => *other = Reads::Within(vec![real]),
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-1640
    /// The file on disk to open for `path`; `None` when there is none or it may not be read,
    /// which look the same to the caller (and to the source's author).
    pub fn on_disk(&self, path: &Path) -> Option<PathBuf> {
        match self {
            Reads::Disk => (path.exists() && !path.is_dir()).then(|| path.to_path_buf()),
            Reads::Within(dirs) => {
                let real = path.canonicalize().ok()?;
                let inside = dirs.iter().any(|d| real.starts_with(d));
                (inside && real.is_file()).then_some(real)
            }
            Reads::Held(_) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-1570, REQ-TC-1640
    /// The text of `path`; `None` as in [`Reads::on_disk`].
    pub fn text(&self, path: &Path) -> Option<io::Result<String>> {
        match self {
            Reads::Held(files) => files.get(path).cloned().map(Ok),
            _ => self.on_disk(path).map(std::fs::read_to_string),
        }
    }
}
