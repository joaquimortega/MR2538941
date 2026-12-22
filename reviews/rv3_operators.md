# rv3: referee report on M10-M15 (solution kernels, compactness, Proposition 1.4, examples)
Checked against `literature/2009JGA.pdf`, Sections 1 and 4. "Checked in Lean" means elaborated with `scripts/lbuild --file` on top of the
scaffold (scratch files `rv3_check*.lean`, `rv3_mod*.lean`); those derivations use the `sorry` statements of the scaffold unless said otherwise.

| Module | Statements | Written proof |
|---|---|---|
| M10 SolutionKernel | accept | accept |
| M11 CanonicalKernel | accept; one strengthening (F1) | accept; minor gaps F5, F6 |
| M12 TestFunctions | accept | accept; minor F7, F8 |
| M13 Compactness | accept | revise: F2 (library lemma not available); minor F4, F9-F11, F13 |
| M14 Weighted | accept | accept; F3 (wrong erratum), F4 |
| M15 Examples | accept | accept; minor F11 |

No blocker. I found no false statement.

## Majors
**F1. `theorem1_2` (CanonicalKernel), major (faithfulness).** The theorem says that `kernelOp φ G f` solves `∂̄u = f`, but not that the integral which
defines it converges. `kernelOp` is a Bochner integral, equal to `0` where the integrand is not integrable, so a reader of the final statement alone cannot see that
`u(z) = ∫ e^{φ(z)-φ(ζ)} G(z,ζ) f(ζ) dm(ζ)` is a genuine integral. *Fix:* after `∀ f, IsAdmissible φ f →` insert
```lean
(∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ) ∧
(∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * Cφ z ζ * f ζ) ∧
```
Checked in Lean: the new statement follows from the present `theorem1_2` and `(integrable_kernelOp hφ hε _ hf).2.1`.

**F2. M13, compactness of the Hilbert-Schmidt part, major (implementation).** `TauCeti.isCompactOperator_of_schattenGauge_lt_top` is in
`Analysis/OperatorIdeal/Family/Schatten/Scale.lean`; the source exists but there is no `.olean` in the shared read-only store, so it cannot be imported. The same holds
for `ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top` (`.../HilbertSchmidt/Columns.lean`) and for `ApproximationNumber/Compact.lean`.
*Fix:* do not use the Hilbert-Schmidt norm. Expand the kernel in the product basis; the partial sums are finite sums of rank one operators. The following is complete, checked in Lean
(also inside a `module` file) with the single import `WeightedFock.Weighted`, axioms `propext, Classical.choice, Quot.sound` only. Add it to `Compactness.lean`:
```lean
theorem isCompactOperator_integralOperatorL2 {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp ℂ 2 (μ.prod ν)) : IsCompactOperator (TauCeti.integralOperatorL2 μ ν K) := by
  obtain ⟨_, a, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  have h := ((HilbertBasis.prod a b).hasSum_repr K).mapL (TauCeti.integralOperatorL2 μ ν)
  refine isCompactOperator_of_tendsto h (.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem (compactOperator (RingHom.id ℂ) (Lp ℂ 2 ν) (Lp ℂ 2 μ)) fun p _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [HilbertBasis.prod_apply, ← star_star (b p.2), TauCeti.integralOperatorL2_prodMul_star]
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (innerSL ℂ (star (b p.2)))).clm_comp (ContinuousLinearMap.toSpanSingleton ℂ (a p.1))
```
(`open MeasureTheory MeasureTheory.Lp`.) `SigmaFinite (fockMeasure φ)` and `SigmaFinite (rhoFockMeasure φ μ)` are found by `infer_instance` after `unfold`.

**F3. M14, NOTEBOOK candidate, major (it accuses the paper wrongly).** "Disjoint discs `D(z_j)`, as in the paper, are not enough: the distance must be large compared with `ρ`" is false as a
criticism. The paper claims only `|⟨u_j,u_k⟩| → 0` *for fixed `k`* as `j → ∞`, and this is true for pairwise disjoint `D(z_j)`: `ρ` is bounded below on compact sets, so `z_j → ∞`; then
`ρ(z_j) ≤ C|z_j|^β`, `β < 1`, gives `|z_j - z_k|/max(ρ(z_j),ρ(z_k)) → ∞` for fixed `k`. That suffices: a limit `u` of a subsequence is orthogonal to every `u_k`, so `u = 0`, against `‖u_j‖ ≃ 1`.
*Fix:* delete the sentence; say instead "we take `z_n = n` and a subsequence, to have a bound uniform in both indices".

## Minors
**F4. Missing interface lemma.** M11, M13 and M14 all change `f` and `u` on null sets in `IsCanonicalSolution`; no declaration does it. *Fix:* add to `BergmanSpace` (proved in Lean as `canon_congr` in `scratch/rv3_check.lean`; `IsWeakDbarSol.congr_ae` shortens it):
`theorem IsCanonicalSolution.congr_ae {φ : ℂ → ℝ} {f g u v : ℂ → ℂ} (h : IsCanonicalSolution φ f u) (hf : f =ᵐ[volume] g) (hu : u =ᵐ[volume] v) : IsCanonicalSolution φ g v`.

**F5. M11 (a).** Say "w.l.o.g. `M ≥ 0`", and treat `|ζ| ≤ 1` apart, since `remark1_five` needs `1 < ‖z‖`: there the whole integral is `≤ Aρ(ζ) ≤ C` by `lintegral_kernel_le` (second part, `min ≤ ρ(ζ)`).

**F6. `IsAdmissible`, scope.** The docstring of `theorem1_2` should say that "whenever there is a solution in `L²(e^{-2φ})`" is for admissible `f`. There are `f` with a solution in `L²(e^{-2φ})` that are not admissible: for `φ = |z|²`,
`v = exp(i exp(|z|⁴))`, `f = ∂̄v`. The restriction is legitimate (the integral does not converge absolutely for such `f`), and `f ∈ L²(e^{-2φ})` and the `f` of Proposition 1.4 with finite right side are admissible.

**F7. M12, `isCanonicalSolution_testSolution`.** `(z-w)K_b ∈ F²_φ` is not literally "the same estimate": the kernel is centred at `b`. Use `|z-w|² ≤ 2|z-b|² + 2|b-w|²` and `lemma2_7` for `σ` with `k = 2` and `k = 0`.

**F8. M12, NOTEBOOK candidate that is missing.** The PDF prints `⟨u_j,k_w⟩ = ⟨(z-z_j)k_{z_j}(z), k_w(z)⟩ = 0`, without a bar on `z-z_j` (checked on the image of the page). The middle term is a multiple of `(w-z_j)k_{z_j}(w)`, in general not `0`.
It should be `⟨u_j,k_w⟩ = ⟨k_{z_j}, (z-z_j)k_w⟩ = 0`.

**F9. M13, `theorem1_3` (⇐) can be shorter.** `isCompactOperator_of_kernelOp` holds for any kernel with `HasKernelBound`, so apply it to `canonicalKernel φ K G`: `hasKernelBound_canonicalKernel`, `exists_clm_kernelOp`,
`isCompactOperator_of_kernelOp`, `isCanonicalSolution_kernelOp`, F4. The Bergman projection as an operator of `L²(ν)` and `N = M - PM` are not needed. Checked in Lean, given `ρ ≤ B` and `fe^{-φ}ρ ∈ L²`.

**F10. M13, details to write.** `{d(z,ζ) > δ}` is measurable by `continuous_phiDist`; `Mf = Hf + G₁f + G₂f` a.e. needs the integrability of each piece, from `integrable_kernelOp` because each kernel is dominated by `|G|`; in `G₁`, `|G| ≤ C|z-ζ|⁻¹` is the
near estimate, so take `C₁δ₀ ≤ 1`. In this Mathlib `eLpNorm` is `∞` on functions that are not a.e. strongly measurable and `MemLp` is defined by `inhmgELpNorm`: use `memLp_iff_eLpNorm_of_ne_zero`. This does not change the meaning
of any statement here, since weak solutions and their data are locally integrable.

**F11. `exists_le_measure_ball_of_bounded`** is declared in `Compactness` but proved in `M15_Examples.md`: move the proof to M13.

**F12. Remark after Theorem 1.3 (optional).** The paper remarks that compactness on forms with holomorphic coefficients is enough. The proof of (⇒) uses only `k_w`, so this costs nothing: state (⇒) for a compact `T` with `IsCanonicalSolution φ f (T f)` assumed only
for `f` with an entire representative, and derive `theorem1_3`.

**F13. Import for Schur's test.** `TauCeti.eLpNorm_lintegral_mul_le` exists and is compiled, but Tau Ceti imports its file privately, so it is not visible in the `module` files of `WeightedFock` (tested: unknown identifier). *Fix:* add
`import TauCeti.MeasureTheory.Integral.SchurTest` to `Integrability.lean` and to `Compactness.lean`, and name the lemma in M13. With this import it is found.

## What was verified by hand
- **Estimate of `G`** (M10): the sign `-1` from `cauchyTransform_mul_dbar`, measurability of `c(ζ)`, the exchange `ρ(c)/ρ(z)`, the passage from `d(z,c)` to `d(z,ζ)`; Fubini by the first part of `integrable_kernelOp`.
- **(a)-(d) of M11.** (a) `∫‖G(ξ,ζ)‖dm(ξ) ≤ Aρ(ζ)` because `min ≤ ρ(ζ)`. (b) Fubini with absolute values: `∬|K(z,ξ)|e^{-φ(ξ)}|G(ξ,ζ)||f(ζ)|e^{-φ(ζ)} ≤ C_z∫|f|e^{-φ}(1+|ζ|)^{-M}`, locally uniformly in `z`. (c) uses `isCanonicalSolution_kernelOp` only for
  `f_R`, bounded with compact support: not circular; the right side tends to `0` because the canonical kernel decays faster than any power. (d) `v₁-h₁ = (v+h)-(Pv+h)`. The claim is true.
- **Diagonal and junk values.** `HasKernelBound` leaves `ζ = z` free: a null set in each variable. `ρ > 0` excludes `z = ζ` from the far estimate.
- **Quantifiers.** `C, ε` of Theorem 1.2 and `C` of Proposition 1.4 depend only on `Cd`, and `C` of Proposition 1.4 does not depend on `p`.
- **`∀ f : Lp, IsCanonicalSolution φ f (T f)`.** `fockMeasure φ`, `rhoFockMeasure φ μ` and `volume` have the same null sets, and `IsCanonicalSolution` depends only on classes, so the choice of representatives is harmless. Boundedness is in `→L[ℂ]`, and existence of
  the canonical solution for every `f ∈ L²(e^{-2φ})` is part of the statement: this is what Theorem 1.3 says.
- **Compactness.** Rows and columns of `G₁` are `≤ C'δB`, of `G₂` are `≤ As_R`; `H` is square integrable. In (⇒), `η = C⁻²/2` gives `‖u_i-u_j‖² ≥ C⁻²c²`; in Proposition 1.4, `≥ C⁻²`.
- **Proposition 1.4 for all `p ∈ [1,∞]`.** One Schur bound for both variables, with `ρ(ζ)` in the denominator, covers `p = 1` and `p = ∞`. The case of infinite right side is trivial as `C > 0`. For `p ≠ 2` the canonical solution need not exist, so it is
  rightly a hypothesis.
- **NOTEBOOK candidates confirmed on the PDF:** the factor `-1/π`; the sign of `2Re⟨u_j,u_k⟩`; the weight `ρ` instead of `ρ²` in the proof of Proposition 1.4.
- **Library names.** Tested in Lean: `cauchyTransform_mul_dbar`, `IsWeakDbarSol.congr_ae`, `IsWeakDbarSol.exists_differentiableOn_ae_eq` (Weyl), `StronglyMeasurable.integral_prod_right`, `lemma19a`, `remark1_five`, `corollary3`,
  `measure_ball_two_pow_le` (namespace `MMO.IsDoublingMeasure`), `isDoublingWeight_rpow` (its case `β = 2` is literally the measure of M15), `isCompactOperator_of_tendsto`, `representative_orthogonalProjectionOnto`. Exceptions: F2, F13.
