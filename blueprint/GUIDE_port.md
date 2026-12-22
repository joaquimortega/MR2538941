# Guide for the port of MR2006561 (vendored files)
Goal: the library `MarcoMassanedaOrtega/` of this project = a trimmed copy of files of the finished project `/data/lean/papers-lean/MR2006561` (READ ONLY; never write there,
never `cd` into it), working with Lean v4.37.0-rc2 and with the common library AnalysisToolkit (`.lake/packages/AnalysisToolkit`, read its `INDEX.md` first) instead of
`OrtegaCerdaMultipliers` (namespace `OC`).
Rules
* Every file is a module: `module`, `public import …`, module docstring, `@[expose] public noncomputable section` (theorems with private helpers are fine). Keep copyright header.
* `MarcoMassanedaOrtega/Defs.lean` here is fixed. Differences with the source: `massRadius`, `IsSubharmonicWeight`, `IsWeakDbarSol`, `dbar` are those of `AnalysisToolkit` (`open AnalysisToolkit`);
  the fields of `IsSubharmonicWeight` are called `continuousOn, measure_lt_top, measure_compl, integral_mul_laplacian`. `OC.lap` is `AnalysisToolkit.ddbar` (check the factor ¼). There is no `Bridge.lean`.
* Replace each `OC.*` lemma by the lemma of the toolkit with the same content (names changed: search INDEX.md by content), or of Mathlib / Tau Ceti (`.lake/packages/TauCeti`, prefer modules already
  compiled: check that `.lake/packages/TauCeti/.lake/build/lib/lean/<module>.olean` exists; do not import others). If none exists, copy the needed `OC` lemma as a private lemma (or a small file
  `MarcoMassanedaOrtega/Foundations/*.lean`) with a provenance line. Do not copy whole `OC` files; `Partition`, `Quadrature`, `ModelKernels`, `Corona`, `Hyperbolic*` are not needed.
* Copy only what the listed theorems need (transitively). Drop everything about `fockNorm`, `MemFock`, densities, separated sequences, sampling, interpolation. Keep the names, statements and namespace `MMO` of what stays.
* No `sorry`, axioms, `native_decide`, `set_option`, linter suppression; no warnings with the linters of `lakefile.toml`. Lines ≤ 100.
* Build with `scripts/lbuild MarcoMassanedaOrtega.X` (memory cap and lock; it may wait); never plain `lake build`, never `lake update/clean/cache`, never write in `.lake/packages`. Scratch files in `scratch/`.
* Work only in your worktree and branch, commit after every file that builds, do not push. Commit messages end with `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`.
* Add a section in `MarcoMassanedaOrtega/VENDORED_<yourtask>.md`: for each file, source file, what was dropped, what was changed (a table of `OC` name → replacement).
Final report: list of files, all theorems available with their statements (names only if unchanged), problems.
