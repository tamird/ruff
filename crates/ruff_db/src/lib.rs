#![warn(
    clippy::disallowed_methods,
    reason = "Prefer System trait methods over std methods"
)]

use crate::files::{File, Files};
use crate::system::System;
use crate::vendored::VendoredFileSystem;
use ruff_python_ast::{PySourceType, PythonVersion};
pub use ruff_python_parser::StringLiteralDecoder;
use rustc_hash::FxHasher;
use std::hash::BuildHasherDefault;
use std::num::NonZeroUsize;
use std::sync::OnceLock;
use ty_static::EnvVars;

pub mod cancellation;
pub mod diagnostic;
pub mod display;
pub mod file_revision;
pub mod files;
pub mod panic;
pub mod parsed;
pub mod source;
pub mod system;
#[cfg(feature = "testing")]
pub mod testing;
pub mod vendored;

/// A file paired with the configuration used to parse its contents.
///
/// This is the key for [`parsed::parsed_module`]. Including the Python version, source type, and
/// literal interpretation allows the same file to have different parse results within a single
/// Salsa revision without sharing an incompatible AST or syntax diagnostics.
#[salsa::interned(
    debug,
    constructor = new_with_module_parser,
    heap_size = ruff_memory_usage::heap_size
)]
pub struct PythonFile<'db> {
    #[returns(copy)]
    pub file: File,
    #[returns(copy)]
    pub python_version: PythonVersion,
    /// The parser grammar, independent of source decoding and [`File::is_stub`].
    #[returns(copy)]
    pub source_type: PySourceType,
    /// The embedding application's stable name for a string literal interpretation. When
    /// present, [`Db::string_literal_decoder`] must resolve it for the database's lifetime.
    #[returns(copy)]
    pub literal_namespace: Option<&'static str>,
    /// An optional parser for modules, independent of expression and string-literal parsing.
    #[returns(copy)]
    pub module_namespace: Option<&'static str>,
}

impl<'db> PythonFile<'db> {
    pub fn new_with_parse_options(
        db: &'db dyn Db,
        file: File,
        version: PythonVersion,
        source_type: PySourceType,
        literal_namespace: Option<&'static str>,
    ) -> Self {
        Self::new_with_module_parser(db, file, version, source_type, literal_namespace, None)
    }

    /// Selects the default parser grammar using [`File::source_type`].
    pub fn new(db: &'db dyn Db, file: File, python_version: PythonVersion) -> Self {
        Self::new_with_source_type(db, file, python_version, file.source_type(db))
    }

    pub fn new_with_source_type(
        db: &'db dyn Db,
        file: File,
        python_version: PythonVersion,
        source_type: PySourceType,
    ) -> Self {
        Self::new_with_parse_options(db, file, python_version, source_type, None)
    }
}

// The Salsa heap is tracked separately.
impl get_size2::GetSize for PythonFile<'_> {}

#[cfg(not(target_arch = "wasm32"))]
pub use std::time::{Instant, SystemTime, SystemTimeError};

#[cfg(target_arch = "wasm32")]
pub use web_time::{Instant, SystemTime, SystemTimeError};

pub type FxDashMap<K, V> = dashmap::DashMap<K, V, BuildHasherDefault<FxHasher>>;
static VERSION: OnceLock<String> = OnceLock::new();

/// Returns the version of the executing program if set.
pub fn program_version() -> Option<&'static str> {
    VERSION.get().map(|version| version.as_str())
}

/// Sets the version of the executing program.
///
/// ## Errors
/// If the version has already been initialized (can only be set once).
pub fn set_program_version(version: String) -> Result<(), String> {
    VERSION.set(version)
}

/// Disables eviction bookkeeping for all queries defined by this crate.
///
/// This is useful for short-lived database users that don't need to evict query results across
/// revisions.
pub fn disable_eviction(db: &mut dyn Db) {
    parsed::disable_eviction(db);
}

/// Parses a regular module. Node, token, and error ranges must address the original source.
pub type ModuleParser = fn(
    &str,
    ruff_python_parser::ParseOptions,
) -> ruff_python_parser::Parsed<ruff_python_ast::ModModule>;

/// Parses a detached annotation. Expression and error ranges must address the original source.
pub type AnnotationParser = fn(
    &str,
    ruff_text_size::TextRange,
    ruff_python_parser::ParseOptions,
) -> Result<
    ruff_python_parser::Parsed<ruff_python_ast::ModExpression>,
    ruff_python_parser::ParseError,
>;

/// Most basic database that gives access to files, the host system, source code, and parsed AST.
#[salsa::db]
pub trait Db: salsa::Database {
    fn vendored(&self) -> &VendoredFileSystem;
    fn system(&self) -> &dyn System;
    fn files(&self) -> &Files;

    /// Resolves an embedding application's stable literal interpretation name.
    ///
    /// A namespace must resolve to the same deterministic decoder for the lifetime of the
    /// database. Changing interpretation requires a new namespace.
    fn string_literal_decoder(&self, _namespace: &'static str) -> Option<StringLiteralDecoder> {
        None
    }

    /// A registered name must resolve to the same parser for the lifetime of the database.
    fn module_parser(&self, _namespace: &'static str) -> Option<ModuleParser> {
        None
    }

    /// Selects how to parse detached type expressions for this module parser namespace.
    /// Returning `None` uses the ordinary Python expression parser.
    fn annotation_parser(&self, _namespace: &'static str) -> Option<AnnotationParser> {
        None
    }
}

static MAX_PARALLELISM: OnceLock<NonZeroUsize> = OnceLock::new();

/// Sets the maximum number of tasks to process in parallel.
///
/// Returns the supplied limit if [`max_parallelism`] has already been read or set.
pub fn set_max_parallelism(limit: NonZeroUsize) -> Result<(), NonZeroUsize> {
    MAX_PARALLELISM.set(limit)
}

/// Returns the maximum number of tasks to process in parallel.
///
/// Unless [`set_max_parallelism`] was called at startup, the first call uses a positive
/// `RAYON_NUM_THREADS` value or [`std::thread::available_parallelism`].
/// Falls back to `1` if `available_parallelism` is unavailable.
///
/// A limit of `2` restricts how many threads can index a directory or check the files
/// of a project in parallel. The process can still spawn threads for other tasks,
/// such as waiting for a Ctrl+C signal or watching files for changes.
#[expect(
    clippy::disallowed_methods,
    reason = "We don't have access to System here, but this is also only used by the CLI and the server which always run on a real system."
)]
pub fn max_parallelism() -> NonZeroUsize {
    *MAX_PARALLELISM.get_or_init(|| {
        std::env::var(EnvVars::RAYON_NUM_THREADS)
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or_else(|| std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN))
    })
}

// Use a reasonably large stack size to avoid running into stack overflows too easily. The
// size was chosen in such a way as to still be able to handle large expressions involving
// binary operators (x + x + … + x) both during the AST walk in semantic index building as
// well as during type checking. Using this stack size, we can handle handle expressions
// that are several times larger than the corresponding limits in existing type checkers.
pub const STACK_SIZE: usize = 16 * 1024 * 1024;

/// Trait for types that can provide Rust documentation.
///
/// Use `derive(RustDoc)` to automatically implement this trait for types that have a static string documentation.
pub trait RustDoc {
    fn rust_doc() -> &'static str;
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Mutex};

    use crate::Db;
    use crate::files::Files;
    use crate::system::TestSystem;
    use crate::system::{DbWithTestSystem, System};
    use crate::vendored::VendoredFileSystem;

    type Events = Arc<Mutex<Vec<salsa::Event>>>;

    /// Database that can be used for testing.
    ///
    /// Uses an in memory filesystem and it stubs out the vendored files by default.
    #[salsa::db]
    #[derive(Default, Clone)]
    pub(crate) struct TestDb {
        storage: salsa::Storage<Self>,
        files: Files,
        system: TestSystem,
        vendored: VendoredFileSystem,
        events: Events,
    }

    impl TestDb {
        pub(crate) fn new() -> Self {
            let events = Events::default();
            Self {
                storage: salsa::Storage::new(Some(Box::new({
                    let events = events.clone();
                    move |event| {
                        tracing::trace!("event: {:?}", event);
                        let mut events = events.lock().unwrap();
                        events.push(event);
                    }
                }))),
                system: TestSystem::default(),
                vendored: VendoredFileSystem::default(),
                events,
                files: Files::default(),
            }
        }

        /// Empties the internal store of salsa events that have been emitted,
        /// and returns them as a `Vec` (equivalent to [`std::mem::take`]).
        pub(crate) fn take_salsa_events(&mut self) -> Vec<salsa::Event> {
            let mut events = self.events.lock().unwrap();

            std::mem::take(&mut *events)
        }

        /// Clears the emitted salsa events.
        pub(crate) fn clear_salsa_events(&mut self) {
            self.take_salsa_events();
        }

        pub(crate) fn with_vendored(&mut self, vendored_file_system: VendoredFileSystem) {
            self.vendored = vendored_file_system;
        }
    }

    #[salsa::db]
    impl Db for TestDb {
        fn vendored(&self) -> &VendoredFileSystem {
            &self.vendored
        }

        fn system(&self) -> &dyn System {
            &self.system
        }

        fn files(&self) -> &Files {
            &self.files
        }

        fn string_literal_decoder(
            &self,
            namespace: &'static str,
        ) -> Option<ruff_python_parser::StringLiteralDecoder> {
            (namespace == "test:uppercase")
                .then_some(|source| Some(source.to_ascii_uppercase().into_boxed_str()))
        }

        fn module_parser(&self, namespace: &'static str) -> Option<super::ModuleParser> {
            (namespace == "test:skip-marker").then_some(|source, options| {
                assert!(source.starts_with('#'));
                let mut source = source.to_owned();
                // Keep AST offsets relative to the original source after removing the marker.
                source.replace_range(..1, " ");
                ruff_python_parser::parse_unchecked(&source, options)
                    .try_into_module()
                    .expect("the test parser must parse a module")
            })
        }

        fn annotation_parser(&self, namespace: &'static str) -> Option<super::AnnotationParser> {
            (namespace == "test:skip-marker").then_some(|source, range, options| {
                let contents = ruff_text_size::TextRange::new(
                    range.start() + ruff_text_size::TextSize::new(1),
                    range.end(),
                );
                ruff_python_parser::parse_expression_range_with_options(source, contents, options)
            })
        }
    }

    impl DbWithTestSystem for TestDb {
        fn test_system(&self) -> &TestSystem {
            &self.system
        }

        fn test_system_mut(&mut self) -> &mut TestSystem {
            &mut self.system
        }
    }

    #[salsa::db]
    impl salsa::Database for TestDb {}
}
