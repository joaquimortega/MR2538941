# Formalization of Marzo–Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock space* (2009)

A Lean 4 / Mathlib formalization of

> J. Marzo, J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock space*, J. Geom. Anal. **19** (2009), 890–910. MR2538941.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

Let `φ` be a subharmonic function on `ℂ` whose Laplacian `μ = Δφ` is a doubling measure, and let `ρ(z)` be the radius with `μ(D(z, ρ(z))) = 1`. The paper studies the Bergman kernel `K` of the space
`F²_φ` of the entire functions in `L²(e^{-2φ})`, and the canonical solution operator `N` of the equation `∂̄u = f`, that is, the solution of minimal norm in `L²(e^{-2φ})`. All constants depend only on the doubling
constant of `μ`. `d_φ` is the distance of the metric `ρ(z)⁻² dz ⊗ dz̄`.

| Paper | Lean (namespace `WeightedFock`) |
|---|---|
| **Theorem 1.1**: `\|K(z,ζ)\| ≤ C (ρ(z)ρ(ζ))⁻¹ e^{φ(z)+φ(ζ)} exp(-(\|z-ζ\|/ρ(z))^ε)`, and the form (3) with `d_φ(z,ζ)^ε` | `theorem1_1`, `theorem1_1_phiDist` |
| **Theorem 1.2**: kernels `G`, `C` of a solution operator and of the canonical one, bounded by `\|z-ζ\|⁻¹` for `\|z-ζ\| ≤ ρ(z)` and by `ρ(z)⁻¹ exp(-d_φ(z,ζ)^ε)` for `\|z-ζ\| ≥ ρ(z)` | `theorem1_2` |
| **Theorem 1.3**: `N` is compact in `L²(e^{-2φ})` if and only if `ρ(z) → 0` when `z → ∞` | `theorem1_3` |
| The remark after it: compactness on holomorphic data is enough; `N` is bounded iff `ρ` is bounded, and then `inf_z μ(D(z,1)) > 0` | `tendsto_massRadius_of_isCompactOperator`, `bounded_canonicalOperator_iff`, `exists_le_measure_ball_of_bounded` |
| **Proposition 1.4**: `‖ue^{-φ}‖_p ≤ C‖fe^{-φ}ρ‖_p` for `1 ≤ p ≤ ∞`; `N` is bounded from `L²(e^{-2φ}ρ²)` to `L²(e^{-2φ})`, and never compact | `proposition1_4`, `proposition1_4_bounded`, `proposition1_4_not_compact` |
| Existence and uniqueness of the Bergman kernel | `existsUnique_isBergmanKernel` |
| **Lemmas 2.6 (corrected) and 2.7** | `lemma2_6_near`, `lemma2_6_far`, `lemma2_7` |
| **Propositions 2.10 and 2.11**: size of `K` on the diagonal and near it | `proposition2_10`, `proposition2_11`, `proposition2_11_lower` |
| **Lemma 2.8** (a), (c), **Proposition 2.9** (regularization of the weight) | `lemma2_8a`, `lemma2_8c`, `proposition2_9` |
| **Lemmas 3.1–3.3 and 3.6**: the auxiliary function `ψ` | `contDiff_avgPow`, `norm_dz_avgPow_sq_le`, `lemma3_2`, `lemma3_3`, `rpow_le_avgPow`, `avgPow_le` |
| **Theorem 3.5** (Berndtsson), corrected, for bounded `ψ` and for the unbounded `ψ` of the paper | `berndtsson_of_bounded`, `berndtsson` |
| **Example** `φ = \|z\|²`: `N` is bounded and not compact | `canonicalOperator_norm_sq` |

The definitions used in these statements are in [`WeightedFock/Defs.lean`](WeightedFock/Defs.lean) and [`MarcoMassanedaOrtega/Defs.lean`](MarcoMassanedaOrtega/Defs.lean). `φ` is assumed continuous, and `Δφ = μ` is
understood in the sense of distributions; a subharmonic function with doubling Laplacian is continuous, so this is no restriction.

**No hypotheses from the literature.** The results of N. Marco, X. Massaneda and J. Ortega-Cerdà, *Interpolating and sampling sequences for entire functions* (Geom. Funct. Anal. 13 (2003)), [MMO03], that the paper uses
were formalized before (MR2006561); the files needed are copied in `MarcoMassanedaOrtega/`, adapted to this version of Lean (`VENDORED_A.md`, `VENDORED_B.md` there). Hörmander's theorem is in `AnalysisToolkit`.

**Not formalized**: the estimates of M. Christ that the introduction quotes for comparison, and the remarks on several variables.

## What the formalization found

Theorems 1.1, 1.2, 1.3 and Proposition 1.4 are correct. [`NOTEBOOK.md`](NOTEBOOK.md) has 19 entries on errors and gaps; the main ones:

- **Theorem 3.5** (1, 2): false as printed (by a counterexample done by hand, not formalized); the condition must control `4|∂ψ|²` and the constant of the estimate (13), and the function `ψ` of the paper is unbounded, so an approximation is needed. The proof of Theorem 1.1 is repaired with a smaller `ε`.
- **Lemma 2.6** (4): the upper exponent `2-δ` is false; `1/δ` is right.
- **Lemma 2.8 (b)** (5): the gradient estimate is false if `φ` is not smooth; an estimate of the oscillation is enough.
- **Theorem 1.2** (13): for which data the integral converges and gives the canonical solution.

A corrected version of the paper is [`fixed/bergman_fock_fixed.pdf`](fixed/bergman_fock_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 19 theorems are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`WeightedFockChallenge.lean`](WeightedFockChallenge.lean)
(see [`comparator/README.md`](comparator/README.md)). The library (7840 lines, 20 files, and 7753 lines of vendored files) builds without warnings with the Mathlib standard linter set;
see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library `AnalysisToolkit` `v0.2.0` (private repository
`joaquimortega/AnalysisToolkit`, which fixes the versions of the other two).

```sh
lake exe cache get
lake build WeightedFock
```

## Repository

| Path | Content |
|---|---|
| `WeightedFock/` | the formalization, one file per module (table in `blueprint/README.md`) |
| `MarcoMassanedaOrtega/` | files copied from the formalization of [MMO03] |
| `WeightedFockChallenge.lean`, `WeightedFockSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, changes and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
