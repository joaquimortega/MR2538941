# M01 Metric (Lemma 2.6)
**phiDist_nonneg.** Every length is `≥ 0` (`intervalIntegral.integral_nonneg`, `massRadius_nonneg`); `Real.sInf_nonneg`.

**sub_le_curveLength.** Let `S` be the finite set of `hγ`; sort `S ∩ (0,1)` with `0, 1`: `0 = t₀ < … < t_n = 1` (or induct on the number of points of `S` in `(a,b)`:
claim for all `a<b` in `[0,1]`: `F(γ b) - F(γ a) ≤ ∫_a^b ‖γ'‖/ρ(γ)`, and the integrand is integrable on `[a,b]`; if a point `s ∈ S∩(a,b)` exists split at `s`).
On a piece `[a,b]`, `γ` is `C¹` on `[a,b]`. The function `v(t) = ‖derivWithin γ (Icc a b) t‖/ρ(γ t)` is continuous on `[a,b]` (`ρ` is continuous and positive) and equals the
integrand on `(a,b)`; so the integrand is interval integrable. Put `B(t) = ∫_a^t v`. We show `F(γ t) - F(γ a) ≤ B(t)` with
`image_le_of_liminf_slope_right_le_deriv_boundary` (Mathlib, `Analysis/Calculus/MeanValue`): `F` is continuous because `F b - F a ≤ segLength a b`, the same with `a,b`
exchanged, and `segLength a b ≤ ‖b-a‖ · sup 1/ρ → 0` as `b → a`. The derivative of `B` from the right at `t` is `v(t)`. For `s ↓ t`,
`(F(γ s) - F(γ t))/(s-t) ≤ segLength (γ t) (γ s)/(s-t) = (‖γ s - γ t‖/(s-t)) · ∫₀¹ 1/ρ(γ t + x(γ s - γ t)) dx → ‖γ'(t)‖ · 1/ρ(γ t) = v(t)`,
by continuity of `1/ρ` (uniformly on a small disc around `γ t`). Hence the slopes are eventually `< r` for each `r > v(t)`.

**phiDist_triangle.** Given curves `γ₁` from `z` to `w` and `γ₂` from `w` to `ζ`, take `γ(t) = γ₁(2t)` for `t ≤ 1/2`, `γ₂(2t-1)` for `t > 1/2`. It is piecewise `C¹` with the
finite set `S₁/2 ∪ {1/2} ∪ (S₂+1)/2`: an interval `[a,b]` whose interior avoids `1/2` lies in one half. Its length is the sum: split the integral at `1/2` and substitute
(`intervalIntegral.integral_comp_mul_add`), `deriv γ t = 2 γ₁'(2t)` for `t < 1/2`. Both integrands are integrable by the previous proof. Take infima (the sets are
nonempty: segments; bounded below by 0).

**phiDist_eq_rhoDist.** `≥`: apply `sub_le_curveLength` to `F = rhoDist μ z`: `F b - F a ≤ rhoDist a b ≤ segLength a b` (`rhoDist_triangle`, `rhoDist_le_segLength`), `F z = 0`.
`≤`: `phiDist a b ≤ segLength a b` (the segment `γ t = a + t(b-a)`, whose length is `segLength`), and induction over the list of vertices with `phiDist_triangle` gives
`phiDist z ζ ≤ polyLength (z :: (l ++ [ζ]))` for every `l`; `le_ciInf`.

**phiDist_comm, phiDist_self** hold for every `μ`: reversal `t ↦ γ(1-t)`, and the constant curve (`sInf` of a set with least element `0`). **phiDist_triangle** also for every `μ`: if one of the integrands is not integrable its `curveLength` is the junk value `0`; proofs without `h` are in `scratch/rv1_a.lean`, `scratch/rv1_b.lean`.
**lemma2_6_near, lemma2_6_far**: from `lemma4a`, `lemma4b`; `qdist μ z ζ = dist z ζ / massRadius μ z` by definition.

**phiDist_global.** Take `δ` of `lemma2_6_far`, the constant `C₁` of `lemma2_6_near` with `r=1` and `C₂` of `lemma2_6_far` with `r = 1`. If `q ≤ 1`: `(1+q)^δ ≤ 2 ≤ 2(1+d)`,
`1+d ≤ 1+C₁ ≤ (1+C₁)(1+q)^{1/δ}`. If `q > 1`: `(1+q)^δ ≤ (2q)^δ ≤ 2 q^δ ≤ 2 C₂ d`, `1 + d ≤ 1 + C₂ q^{1/δ} ≤ (1+C₂)(1+q)^{1/δ}`.

**continuous_phiDist.** `|d(z,ζ) - d(z₀,ζ₀)| ≤ d(z,z₀) + d(ζ,ζ₀)` and `d(z₀,z) ≤ C |z-z₀|/ρ(z₀)` for `|z-z₀| ≤ ρ(z₀)` (`lemma2_6_near`).

NOTEBOOK. The printed upper exponent `2-δ` is false (for `μ = |z|^{10} dm`, up to a constant, `d_φ(0,ζ) ≃ |ζ|^6` and `|ζ|/ρ(0) ≃ |ζ|`).

## Implementation notes

* **sub_le_curveLength.** Instead of sorting the breakpoints, induction on the finite set `S`
  (`Finset.induction_on`, generalizing `a < b`); the claim carries interval integrability. On a piece,
  the continuous function `‖derivWithin γ (Icc a b) t‖/ρ(γ t)` is extended to `ℝ` by `IccExtend`, so
  that `B` is differentiable everywhere. Continuity of `F` and the limit of the slopes both come from
  the joint continuity of `(p,q) ↦ ∫₀¹ ρ(p + x(q-p))⁻¹ dx` (parametric integral), with no uniform
  estimate on discs.
* **phiDist_comm, phiDist_self, phiDist_triangle** hold for every measure; `comm` and `triangle` are adapted from the reviewers'
  files; `phiDist_self` uses the degenerate segment.
* **phiDist_triangle.** The integrability of the two integrands is not used: if the integrand of the concatenated curve is not integrable, its length is `0` and there is nothing to
  prove; otherwise the integral is split at `1/2`. Only the inequality `≤` of the lengths is stated (`curveLength_concatCurve_le`).
* SIMPLIFICATION (not used): `continuous_phiDist` could use `d_φ ≤ segLength` and the joint
  continuity of `segLength` instead of `lemma2_6_near`.
