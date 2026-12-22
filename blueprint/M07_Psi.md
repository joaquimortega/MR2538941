# M07 Psi (Lemmas 3.1, 3.2, 3.3)
Let `ρ₀ = ρ(ζ)`, `x = (w-ζ)/ρ₀`.
**psi_eq_setAverage.** Change of variables `u = ρ₀u'` in the mean. **contDiff_psi.** Composition with an affine map (if `ρ₀ = 0`, division by `0` gives the constant map).

**lemma3_2.** Chain rule (`dz_comp_of_differentiableAt`, `ddbar_comp_of_analyticAt`): `∂ψ(w) = ρ₀⁻¹(∂avg)(x)`, `∂∂̄ψ(w) = ρ₀⁻²(∂∂̄avg)(x)`. So with M06 `|∂ψ|² ≤ (ε²/4)ρ₀⁻²avgPow(2ε-2)(x)`, `0 ≤ ∂∂̄ψ = (ε²/4)ρ₀⁻²avgPow(ε-2)(x)`. We bound `E_s = ε²ρ₀⁻²avgPow(s-2)(x)`, `s ∈ {ε,2ε}`, `s ≤ 2`.
*Case 1:* `D(w)∩D²(ζ) ≠ ∅`. Then `|w-ζ| < ρ(w)+2ρ₀`, so `ρ(w) ≤ Bρ₀` (if `ρ(w) ≥ 2ρ₀` then `|w-ζ| ≤ 2ρ(w)` and `corollary3` with `r=2`; otherwise trivial). `E_s ≤ ε²ρ₀⁻²·2/s ≤ 2ερ₀⁻² ≤ 2εB²ρ(w)⁻²`.
*Case 2:* `D(w)∩D²(ζ) = ∅`. Then `|w-ζ| ≥ ρ(w)+2ρ₀`, so `t = |x| ≥ 2`, and `E_s ≤ 4ε²ρ₀⁻²t^{s-2}`. `lemma2` (`|w-ζ| ≥ ρ(w)`): `ρ(w) ≤ Aρ₀t^{1-δ}`. So `E_sρ(w)² ≤ 4A²ε²t^{s-2δ} ≤ 4A²ε²` when `s ≤ 2δ`.
Take `ε₀ < min(1, δ)` with `2ε₀B² ≤ κ`, `4A²ε₀² ≤ κ`. (Paper: typo `D(0,ρ(ζ))` for `D(ζ,ρ(ζ))` in Case 2.)

**lemma3_3.** `lemma3_2` with `κ = (max A 1)⁻¹/8` (`1 ≤ A` is known only after a regularization is given; then `max A 1 = A`): `Δψ = 4∂∂̄ψ ≤ (A⁻¹/2)ρ⁻² ≤ ½ΔΦ`. `ϱ = Φ-ψ` is `C²`, `½ΔΦ ≤ Δϱ ≤ ΔΦ`. `ν = densityMeasure(Δϱ)`; `isSubharmonicWeight_of_contDiffOn`; `½μ' ≤ ν ≤ μ'` with `μ' = densityMeasure(ΔΦ)`, so
`ν(D(z,2r)) ≤ μ'(D(z,2r)) ≤ Cd'μ'(D(z,r)) ≤ 2Cd'ν(D(z,r))`; `ν ≠ 0`. (`Measure.restrict_univ` after `isSubharmonicWeight_of_contDiffOn`.) `massRadius_antitone_measure` (the ball of mass `≥ 1` comes from `IsDoublingMeasure.one_le_measure_ball_iff`, `massRadius_pos` for `ν` and for `½μ'`): `ρ_{μ'} ≤ ρ_ν ≤ ρ_{μ'/2}` and `ρ_{μ'/2} ≤ Bρ_{μ'}` (`massRadius_smul_comparison Cd' (1/2)`); combine with the fields `massRadius_le`, `le_massRadius`.

## Implementation notes

* `lemma3_2`: the two cases (`D(w)` meets `D²(ζ)` or not) are replaced by `|w-ζ| < ρ(w)+2ρ₀` or not;
  only this inequality is used in either case. The constant `ε₀` is also taken `≤ 1/2`, which gives
  `ε₀ < 1` and `s ≤ 2`.
* NOTEBOOK: in Case 2 of the proof of Lemma 3.2 the paper writes `D(0,ρ(ζ))` where `D(ζ,ρ(ζ))` is
  meant (typo).
* The proof of `lemma3_2` is cut into `massRadius_le_of_dist_lt` (the comparison of radii near `ζ`),
  `sq_mul_avgPow_sub_two_le` (the estimate for both `s = ε` and `s = 2ε`) and the chain rules
  `norm_dz_psi_sq`, `ddbar_psi`; that of `lemma3_3` into `laplacian_sub_mem` and
  `exists_isDoublingWeight_of_laplacian_mem` (a `C²` function with `½ΔΦ ≤ Δϱ ≤ ΔΦ` is a doubling
  weight with `ρ_Φ ≤ ρ_ϱ ≤ Bρ_Φ`). All are private, in `WeightedFock/Psi.lean`.
