# Referee 1: foundations (M00-M05)
Files: `WeightedFock/{Defs,Metric,Integrability,BergmanSpace,Regularization,Diagonal}.lean`, `blueprint/M01..M05`, against `literature/2009JGA.pdf`.

| Module | Verdict |
|---|---|
| M00 Defs | accept |
| M01 Metric | accept, minor 1 |
| M02 Integrability | accept, minors 2-4 |
| M03 BergmanSpace | accept, minor 5 |
| M04 Regularization | accept, minor 6 |
| M05 Diagonal | accept, minors 7-8 |

**Blockers: none. Majors: none.** No counterexample found.

## How it was checked
* By hand: every statement and every written proof of the six modules.
* In Lean (`scratch/rv1_a.lean`, `scratch/rv1_b.lean`, no errors). Full proofs, axioms only `propext, Classical.choice, Quot.sound`:
  `phiDist_triangle`, `phiDist_comm`, `phiDist_self` without the doubling hypothesis, `IsBergmanKernel.conj_symm`, `IsBergmanKernel.self_eq_integral`.
  Proved from other statements of the scaffold that are still `sorry`: `hasKernelBound_of_le` and `HasKernelBound.mono` (from `phiDist_nonneg`),
  `phiDist_global` (from `lemma2_6_near`, `lemma2_6_far`).
* The other statements were checked by hand only. No numerics were run.
* `MarcoMassanedaOrtega/` has no `sorry`, `axiom` or `native_decide` (grep). `#print axioms` is clean for `theorem14_regular`, `appendix_peak`,
  `oscillation_small`, `lemma19c`, `lemma4b`, `lemma5b_sigma`.

## Definitions (M00)
* `IsDoublingWeight` assumes `φ` continuous and `μ ≠ 0`. Acceptable: continuity is automatic for a subharmonic `φ` with doubling Laplacian (the docstring of `MMO.Defs` cites [Chr91, Lemma 2.8]; not checked by me),
  and for `μ = 0` the radius `ρ` of the paper does not exist.
* `IsBergmanKernel`: faithful; `K z ζ = conj (K_z ζ)`. Both factors are in L², so the integral is a true one. `K` is unique as a function, since `K_z` is entire.
  Not vacuous for continuous `φ`; if `F²_φ = {0}` then `K = 0`.
* `IsPiecewiseC1`: C¹ up to the end points of each piece, the usual notion. `curveLength` uses `deriv`, which differs from the one-sided derivative only on a finite set. For a
  doubling `μ`, `ρ` is continuous and positive, so the integrand is integrable and the Bochner integral has no junk value. For other `μ` it can have one, but every estimate assumes `IsDoublingMeasure`.
* `phiDist`: infimum of a nonempty set (segments) bounded below by 0.
* `IsCanonicalSolution`: faithful. In the pinned Mathlib `eLpNorm` is `∞` for functions that are not a.e. strongly measurable, and weak solutions are locally integrable, so competitors outside L² do no harm.
* `HasKernelBound`: the diagonal is excluded in `near` and does not occur in `far` (`ρ > 0`). `-d ^ ε` is `-(d ^ ε)`. `C < 0` is contradictory for doubling `μ`; `C = 0` gives `G = 0` off the diagonal.
* `IsAdmissible`: `M` may depend on `f` and may be negative. Both inclusions of the docstring are true, `p = 1, ∞` included.
* `fockMeasure`, `rhoFockMeasure`, `MemFock` (`p = ∞`: essential supremum = supremum by continuity): correct.

* Lemma 2.6, second part: the paper has `ζ ∉ D^r(z)`, that is `|z-ζ| ≥ rρ(z)`, and `lemma2_6_far` has the strict inequality. The boundary case follows from `lemma2_6_near`.

## Parameters tested (by hand)
`r ≤ 0` in `lemma2_6_near` and `lemma2_8c`; `m < 0`, `s < 0`; `k = 0` with `z = ζ` (`0^0 = 1`); `z = ζ` in the kernel bounds; `p = 1, ∞` in Schur's test (`p.toReal⁻¹ = 0` for `∞`);
`R ≤ 0`, `C ≤ 0` in `integrable_kernelOp`; `Cd < 1` (vacuous, `one_le_const`). All are fine. The constants depend only on what the quantifiers say. In `proposition2_11_lower`, `η` is chosen after `c, C'`, which depend only on `Cd`.

## Findings (all minor)
1. `phiDist_triangle`, `phiDist_comm`, `phiDist_self` (Metric): the hypothesis `h : IsDoublingMeasure μ Cd` is not needed; all three are proved without it, for every `μ`
   (`triangle'` in `scratch/rv1_b.lean`; `comm'`, `self'` in `scratch/rv1_a.lean`; no `sorryAx`). Triangle: if the length integrand of the concatenated curve is not integrable, its Bochner
   integral is `0`, which is at most the sum of the two lengths. With a direct proof `h` is an unused variable, which GUIDE_impl forbids, so this should be settled before the freeze. Fix:
   ```lean
   theorem phiDist_triangle (μ : Measure ℂ) (z w ζ : ℂ) : phiDist μ z ζ ≤ phiDist μ z w + phiDist μ w ζ
   theorem phiDist_comm (μ : Measure ℂ) (z ζ : ℂ) : phiDist μ z ζ = phiDist μ ζ z
   theorem phiDist_self (μ : Measure ℂ) (z : ℂ) : phiDist μ z z = 0
   ```
   and adapt M01 (`comm`: reversed curve, `intervalIntegral.integral_comp_sub_left`; `self`: constant curve).
2. M02, `lintegral_ball_inv_dist_le`: "on `D' \ D` it is `≥ 1/r`" fails at `ζ = z` when `z ∉ D`, where Lean's integrand is `0`. Fix the text: "for a.e. `ζ ∈ D' \ D` (`ζ ≠ z`)". The statement is true.
   Treat `r = 0` separately. The hypothesis `hr : 0 ≤ r` can be dropped (`r < 0`: both sides are `0`; `ball_inv_neg` in `scratch/rv1_b.lean`).
   The toolkit has no module `Integration`: polar coordinates are in `AnalysisToolkit.Complex.Polar` (`setLIntegral_ball_comp_norm_sub`). `TauCeti.setLIntegral_closedBall_enorm_sub_rpow` with `s = -1` gives the centred integral.
3. M02, `integrable_kernelOp`: "If `C < 0` then `G = 0` off the diagonal" is not the reason; `C < 0` is impossible (take `0 < |z-ζ| ≤ ρ(z)`). Keep only the second argument: replace `C` by `max C 1`.
4. M02, `lintegral_kernel_le`: say that `lemma2_7` is applied with the variables exchanged for the integral in `ζ` (`phiDist_comm`, `dist_comm`), and that `1/min ≤ 1/a + 1/b` is split with
   `lintegral_add_left` (`G` measurable, `ρ` continuous). `Integrability.lean` will need `import TauCeti.MeasureTheory.Integral.SchurTest`; the lemma is `TauCeti.eLpNorm_lintegral_mul_le`.
5. M03: to pass from `eLpNorm … 2` to `∫ ‖·‖²` in this Mathlib one must supply a.e. strong measurability (`eLpNorm_eq_lintegral_rpow_eNorm_toReal` asks for it). Say so once in the dictionary; the same holds in
   M05 for `lemma19c` on the restricted measure (`f e^{-φ}` is continuous on the open disc). In `isCanonicalSolution_iff` (⇒), `P` needs a `K`: take it from `existsUnique_isBergmanKernel`.
6. M04: exact names: `IsSubharmonicWeight.integral_mul_laplacian`, `integral_mul_laplacian_eq_integral_laplacian_mul` (Green), `integral_densityMeasure` (`w ≥ 0` from `smoothedDens_nonneg`),
   `ae_eq_of_integral_contDiff_smul_eq`, then equality of continuous functions that agree a.e. `A = max(C, K C²) = K C²`, since `K, C ≥ 1`.
7. `Diagonal.lean`: Lemma 2.8(b) of the paper is omitted without a word in the Lean file. Fix: add to the module docstring "Lemma 2.8(b), the gradient estimate, is false when `φ` is not smooth
   (`φ = |z|^b`, `0 < b < 1`, `f = 1`); `MMO.oscillation_small` replaces it."
8. M05, NOTEBOOK on `c₀`: the wording is unclear. In the PDF the first bound is `C c₀² + ∫_{D(z)^c} (ρ(z)/|z-ζ|)^{2M} dm/ρ(z)²`: the factor `C c₀²` is missing in front of the integral (the next line has it). Also `M > 1` is needed.

## NOTEBOOK candidates against the PDF
* Section 1 (new, harmless): the paper sets `K(z,ζ) = K_z(ζ)` and also `f(z) = ⟨f,K_z⟩ = ∫ f(ζ)K(z,ζ)e^{-2φ}`. These agree only if `K(z,ζ) = conj K_z(ζ)`, the convention of `IsBergmanKernel`.
* Lemma 2.6, exponent `2-δ`: confirmed false. For `μ = c|z|^{10} dm`, `ρ(ζ) ≃ |ζ|^{-5}` at infinity, so `d_φ(0,ζ) ≃ |ζ|^6`, while `|ζ|/ρ(0) ≃ |ζ|`.
* Lemma 2.7: `f(t) = t^{k/ε} - (k/ε) t^{k/ε-1}` is negative for `t < k/ε`, so an upper bound for `μ(D^{t^{1/ε}}(ζ))` cannot be inserted there. Harmless: use `|f|`.
* Lemma 2.8(b): confirmed false for non-smooth `φ`. `Δ|z|^b = b²|z|^{b-2}` is doubling and `|∇e^{-φ}| ≃ |z|^{b-1}` is unbounded at `0`, while the right side is bounded there.
* Proposition 2.10: see finding 8.
