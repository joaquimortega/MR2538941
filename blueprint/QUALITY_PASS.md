# Quality pass (Tau Ceti filters)

Final pass (22 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: five agents on disjoint groups of modules, and a last pass over the whole project. The vendored files `MarcoMassanedaOrtega/` were not part of it.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `WeightedFock/` and `MarcoMassanedaOrtega/`.
* The 19 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The two libraries build without warnings with the Mathlib standard linter set.
* `#lint in WeightedFock` (14 linters): 0 errors in 357 declarations, plus 130 automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py WeightedFock`: 0 numerals or variables of doubtful type.
* `scripts/check_statements.py scaffold-reviewed .`: no statement of the reviewed scaffold has changed.
* `lake comparator` accepts the 19 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the squared `L²` norm as an integral and the restriction of a measure to a ball (Tau Ceti), the squared mean (Jensen, Mathlib), the chain rule and the support of `∂̄`, the
  continuity of the mass radius (AnalysisToolkit), two estimates of `(1+|z|)^{-N}` (vendored files). `exact?` was tried on about 35 statements; about nine attempts ended with a timeout (integrals of powers, the comparison of
  `e^{-a^ε}` and `e^{-a^η}`), and not every helper was tried, so other duplicates cannot be excluded. The compactness of the integral operators with kernel in `L²` would follow from
  `HilbertSchmidt/Columns.lean` of Tau Ceti, which is not compiled in the shared store: our short proof stays.
- **Q2, project duplicates.** One lemma each for: the lack of compactness in Theorem 1.3 and in Proposition 1.4 (`not_isCompactOperator_of_testSolution`), the operator with a given kernel
  (`exists_clm_of_eLpNorm_kernelOp_le`), the Bergman projection as orthogonal projection (`IsBergmanKernel.bergmanProj_eq_representative`), the continuity of a doubling weight (`MMO.IsDoublingWeight.continuous`), and
  some measurability arguments. Not merged: a few short identities for `|f|²e^{-2φ}`, private in several files.
- **Q3, hypotheses and imports.** Unused hypotheses of private lemmas and one instance argument were dropped; imports were narrowed. Whether each hypothesis of the public lemmas can be weakened was not tested systematically.
- **Q4, proofs.** Long proofs were split into lemmas that state a step of the blueprint. The longest ones have between 70 and 90 lines.
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.
