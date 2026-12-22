# M02 Integrability (Lemma 2.7 and the integrals of the kernels)
Write `d = phiDist μ z ζ`, `q = qdist μ z ζ`, `q' = qdist μ ζ z`.

**exp_neg_phiDist_le.** Let `A, δ` be as in `phiDist_global`. We may assume `m ≥ 0` (for `m<0` use `m = 0`: `(1+q)^{-m} ≥ 1`). `(1+q)^m ≤ (A(1+d))^{m/δ}`, and
`(1+x)^{m/δ} e^{-c x^ε}` is bounded on `x ≥ 0` (continuous, tends to `0` at `∞`: with `y = x^ε`, polynomial against `e^{-cy}`). The second inequality is the first with `z, ζ`
exchanged and `phiDist_comm`.

**massRadius_rpow_mul_exp_le.** By `massRadius_comparison`, `ρ(ζ)/ρ(z)` and `ρ(z)/ρ(ζ)` are at most `A(1+q)^a`, `a = max(1-δ, η)`. So `ρ(ζ)^s ≤ ρ(z)^s A^{|s|} (1+q)^{a|s|}`,
and `(1+q)^{a|s|} e^{-(c/2) d^ε} ≤ C` by the previous result with `c/2`.

**lemma2_7.** The paper bounds `d` from below by a power of `|z-ζ|/ρ(ζ)` and sums over the discs `D^t(ζ)`. Here: `|z-ζ|^k = ρ(ζ)^k q'^k ≤ ρ(ζ)^k (1+q')^k` and, with `m₀` the larger
of the numbers `m₀` of `lemma5b` and `lemma5b_sigma`, `e^{-c d^ε} ≤ C(1+q')^{-m₀-k}`. So the integrand is `≤ C ρ(ζ)^k (1+q')^{-m₀}`; `lemma5b` (with `z:=ζ`) and `lemma5b_sigma`
(first conclusion, `z := ζ`), whose proof is the sum over the discs `D^{2^k}(ζ)`. The function `f(t)` of the paper can be negative; NOTEBOOK.

**lemma2_7_tail.** On the complement of `D^R(ζ)` one has `1 + q' ≥ R`, so `e^{-cd^ε} ≤ C (1+q')^{-m₀-k-1} ≤ C R⁻¹ (1+q')^{-m₀-k}`; choose `R ≥ C C'/η`.

**lintegral_ball_inv_dist_le.** `1/|z-ζ|` is radially decreasing around `z`. Let `D = D(a,r)`, `D' = D(z,r)`, of equal measure; on `D \ D'` the integrand is `≤ 1/r`, on `D' \ D` it is `≥ 1/r` for `ζ ≠ z` (at `ζ = z` Lean's integrand is `0`; so a.e.),
and `m(D\D') = m(D'\D) < ∞`; so `∫_D ≤ ∫_{D'} = 2πr` (polar coordinates, `AnalysisToolkit.Complex.Polar`; for `r ≤ 0` the disc is empty).

**hasKernelBound_of_le.** Near: `e^{-d^ε} ≤ 1` (`d ≥ 0`, `Real.rpow_nonneg`). Far: `|z-ζ|⁻¹ ≤ ρ(z)⁻¹` (`z ≠ ζ` because `ρ(z) > 0`).

**HasKernelBound.exists_le.** If `|z-ζ| ≤ ρ(z)`: `d ≤ C₁` (`lemma2_6_near`, `r=1`), so `1 ≤ e^{C₁^ε/2} e^{-d^ε/2}`. If `|z-ζ| ≥ ρ(z)`:
`ρ(z)⁻¹ = q |z-ζ|⁻¹` and `q e^{-d^ε/2} ≤ C` by `exp_neg_phiDist_le` with `c = 1/2`, `m = 1`.

**exists_exp_neg_mul_rpow_le.** `d^{ε'} - c d^ε` is bounded above on `d ≥ 0`: if `c d^{ε-ε'} ≥ 1` it is `≤ 0`; otherwise `d ≤ c^{-1/(ε-ε')}`.

**HasKernelBound.mono.** `e^{-d^ε} ≤ e · e^{-d^{ε'}}`: for `d ≥ 1`, `d^{ε'} ≤ d^ε`; for `d < 1`, `e^{-d^{ε'}} ≥ e⁻¹`. The near estimate: `C ≤ eC ≤ C'`.

**lintegral_kernel_le.** `1/min(a,b) ≤ 1/a + 1/b`. First the denominator `ρ(ζ)`. By `exists_le`, `‖G(z,ζ)‖/ρ(ζ) ≤ C'|z-ζ|⁻¹ρ(ζ)⁻¹ e^{-d^ε/2}` off the diagonal (null for each variable). *In `ζ`.* Over `D(z)`: `ρ(ζ)⁻¹ ≤ Cρ(z)⁻¹` there (`corollary3`, `r=1`), so
the integral is `≤ C ρ(z)⁻¹ · 2πρ(z)`. Outside `D(z)`: `|z-ζ|⁻¹ ≤ ρ(z)⁻¹` and `ρ(ζ)⁻¹ dm(ζ) = ρ(ζ) dσ(ζ)`; `ρ(ζ)e^{-d^ε/2} ≤ Cρ(z)e^{-d^ε/4}`; `lemma2_7` with `k = 0` for `σ`. *In `z`* (`phiDist_comm`; the integral is split with `lintegral_add_compl`, the functions are measurable by `continuous_phiDist`). Over `D(ζ)`:
`ρ(ζ)⁻¹∫_{D(ζ)}|z-ζ|⁻¹dm(z) = 2π`. Outside `D(ζ)`: `|z-ζ|⁻¹ρ(ζ)⁻¹ ≤ ρ(ζ)⁻²` and `dm(z) = ρ(z)²dσ(z)`, `ρ(z)²e^{-d^ε/2} ≤ Cρ(ζ)²e^{-d^ε/4}`; `lemma2_7`.
The denominator `ρ(z)` is reduced to `ρ(ζ)`: `ρ(z)⁻¹e^{-d^ε/2} ≤ Cρ(ζ)⁻¹e^{-d^ε/4}` (`massRadius_rpow_mul_exp_le`, `s = -1`), and the same argument with `1/4` in place of `1/2` (prove it for a general `c > 0`).

**eLpNorm_kernelOp_le.** Let `F = f e^{-φ}ρ ∈ L^p`. `e^{-φ(z)} kernelOp φ G f (z) = ∫ (G(z,ζ)/ρ(ζ)) F(ζ) dm(ζ)`, of norm `≤ ∫ k(z,ζ)‖F(ζ)‖dm(ζ)`, `k = ‖G(z,ζ)‖/ρ(ζ)`. Schur's test
`TauCeti…eLpNorm_lintegral_mul_le` with both bounds `A`: `A^{1-1/p}A^{1/p} = A`. (The paper uses `L¹`, `L^∞` and Marcinkiewicz; NOTEBOOK: Schur's test, the same two integrals.) Measurability of
`kernelOp φ G f`: `AEStronglyMeasurable.integral_prod_right'`, `f = F e^{φ}/ρ`.

**isAdmissible_of_memLp.** `(1+|ζ|)^{-M} ∈ L^{p'}` for `M > 2` (`M=3`; for `p=∞` in `L¹`), Hölder (`MemLp.integrable_mul`). Coercion: the factor is `((e^{-φ}(1+|ζ|)^{-M} : ℝ) : ℂ)`.

**isAdmissible_of_memLp_mul_massRadius.** `ρ(ζ)⁻¹ ≤ C(1+|ζ|)^η`: `remark1_five` for `|ζ| > 1`, continuity and positivity of `ρ` for `|ζ| ≤ 1`. So `(1+|ζ|)^{-3-η}ρ⁻¹ ≤ C(1+|ζ|)^{-3}`; Hölder.

**integrable_kernelOp.** Let `M` be the exponent of `f`, `M ≥ 0` w.l.o.g., `F = |f|e^{-φ}(1+|ζ|)^{-M} ∈ L¹`. Replace `C` by `max C 1`, with
which `HasKernelBound` still holds. For `|z|<R`: `e^{φ(z)} ≤ C_R`, and `∫_{|z|<R}|G(z,ζ)|(1+|ζ|)^M dm(z) ≤ C_R` uniformly in `ζ`: for `|ζ| ≤ 2R+1`, `|G| ≤ C'|z-ζ|⁻¹` and `lintegral_ball_inv_dist_le`;
for `|ζ| > 2R+1`, `|z-ζ| ≥ 1`, `1+|ζ| ≤ C_R(1+q(z,ζ))` (`ρ` is bounded above on `D(0,R)`), so `|G|(1+|ζ|)^M ≤ C'C_R^M (1+q)^M e^{-d^ε/2} ≤ C`. Tonelli gives the first
claim, `Integrable.prod_right_ae` the second (countable union over `R ∈ ℕ`), `Integrable.integral_prod_left` the third.

## Implementation notes
* Boundedness of `(1+x)^s e^{-cx^ε}` (private `exists_one_add_rpow_mul_exp_le`): explicit constant from `(cy)^n/n! ≤ e^{cy}`, `y = x^ε`, instead of continuity and the limit at `∞`.
* SIMPLIFICATION (`lintegral_kernel_le`): one integral `∫ |a-w|⁻¹ρ(a)⁻¹e^{-c d(a,w)^ε} dm(w) ≤ A` (private `exists_lintegral_inv_dist_le`) gives both the rows (`a = z`) and the columns (`a = ζ`),
  because `‖G(z,ζ)‖/min(ρ(z),ρ(ζ))` is bounded by `C·(that integrand)` with either point as `a`. `corollary3` is not used.
* SIMPLIFICATION (`integrable_kernelOp`): no case distinction `|ζ| ≤ 2R+1`: for `|z| < R` and every `ζ`, `1+|ζ| ≤ (1+R+P)(1+q(z,ζ))` with `P = ρ(0)+R ≥ ρ(z)`, so `‖G‖(1+|ζ|)^M ≤ B|z-ζ|⁻¹` off the diagonal.
* `eLpNorm_kernelOp_le`: the measurability of `kernelOp φ G f e^{-φ}` is that of `∫ (G(z,ζ)/ρ(ζ)) F(ζ) dm(ζ)`; `f` itself is not needed.
* `integrable_kernelOp` is divided into private lemmas: a nonnegative exponent for admissible data (`exists_nonneg_exponent`), measurability of `f`
  (`aestronglyMeasurable_of_weighted`), enlarging the constant of `HasKernelBound` (`HasKernelBound.mono_const`), the bound `‖G(z,ζ)‖(1+|ζ|)^M ≤ B|ζ-z|⁻¹` for `|z| < R`
  (`exists_norm_mul_one_add_rpow_le`) and integrability on `D(a,R) × ℂ` of a function so bounded (`integrable_prod_of_norm_le_inv_dist`).
