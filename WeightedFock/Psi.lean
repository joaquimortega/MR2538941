/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.AveragedPower
public import WeightedFock.Regularization

/-!
# The function `ψ` (Lemmas 3.1, 3.2 and 3.3)

`Δ` in the paper is here `∂∂̄ = ddbar`, one quarter of the standard Laplacian.

## Implementation notes

* `lemma3_2`: the two cases of the paper (`D(w)` meets `D²(ζ)` or not) are replaced by
  `|w - ζ| < ρ(w) + 2 ρ(ζ)` or not; only this inequality is used in either case.
* `lemma3_3`: the constant `κ` of `lemma3_2` is chosen with `max A 1`, since `1 ≤ A` is known only
  once a regularization is given.
* NOTEBOOK: in Case 2 of the proof of Lemma 3.2 the paper writes `D(0, ρ(ζ))` where
  `D(ζ, ρ(ζ))` is meant (typo).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Pointwise

@[expose] public noncomputable section

namespace WeightedFock

/-- The function `ψ = (π ρ(ζ)²)⁻¹ χ_{D(0, ρ(ζ))} * (|· - ζ| / ρ(ζ))^ε`. -/
def psi (μ : Measure ℂ) (ε : ℝ) (ζ w : ℂ) : ℝ :=
  avgPow ε ((w - ζ) / (massRadius μ ζ : ℂ))

/-- `ψ` is the average of the paper. -/
theorem psi_eq_setAverage {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) (ε : ℝ)
    (ζ w : ℂ) :
    psi μ ε ζ w = ⨍ u in ball (0 : ℂ) (massRadius μ ζ),
      (‖w - u - ζ‖ / massRadius μ ζ) ^ ε := by
  have hρ : 0 < massRadius μ ζ := h.massRadius_pos ζ
  set ρ := massRadius μ ζ with hρdef
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  set g : ℂ → ℝ := fun v ↦ (‖w - v - ζ‖ / ρ) ^ ε with hg
  have e : ∀ u : ℂ, ‖(w - ζ) / (ρ : ℂ) - u‖ ^ ε = g (ρ • u) := by
    intro u
    have : (w - ζ) / (ρ : ℂ) - u = (w - ρ • u - ζ) / (ρ : ℂ) := by
      rw [real_smul]; field_simp; ring
    rw [hg, this, norm_div, Complex.norm_of_nonneg hρ.le]
  have hball : ρ • ball (0 : ℂ) 1 = ball (0 : ℂ) ρ := by
    rw [_root_.smul_unitBall hρ.ne', Real.norm_of_nonneg hρ.le]
  have hvol : volume.real (ball (0 : ℂ) ρ) = ρ ^ 2 * volume.real (ball (0 : ℂ) 1) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume (0 : ℂ) hρ,
      Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [psi, ← hρdef, avgPow, setAverage_eq, setAverage_eq]
  simp_rw [e]
  rw [Measure.setIntegral_comp_smul_of_pos volume g _ hρ, hball, hvol,
    Complex.finrank_real_complex]
  simp only [smul_eq_mul, mul_inv]
  ring

/-- `ψ` is of class `C²`. -/
theorem contDiff_psi (μ : Measure ℂ) {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    ContDiff ℝ 2 (psi μ ε ζ) := by
  have h : ContDiff ℝ 2 (fun w : ℂ ↦ (w - ζ) / (massRadius μ ζ : ℂ)) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact (contDiff_avgPow hε).comp h

/-- **Lemmas 3.1 and 3.2**: for every `κ > 0`, if `ε` is small, depending only on `κ` and on the
doubling constant, then `|∂ψ|² ≤ κ ρ⁻²` and `0 ≤ ∂∂̄ψ ≤ κ ρ⁻²`. -/
theorem lemma3_2 (Cd : ℝ≥0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ ζ w : ℂ,
        ‖dz (cplx (psi μ ε ζ)) w‖ ^ 2 ≤ κ / massRadius μ w ^ 2 ∧
          0 ≤ ddbar (psi μ ε ζ) w ∧ ddbar (psi μ ε ζ) w ≤ κ / massRadius μ w ^ 2 := by
  obtain ⟨A₃, γ, -, -, hc3⟩ := corollary3 Cd
  obtain ⟨A₂, δ, hA₂, hδ, hδ1, hl2⟩ := lemma2 Cd
  set B : ℝ := max 2 (A₃ * 2 ^ γ)
  have hB0 : 0 < B := lt_of_lt_of_le two_pos (le_max_left _ _)
  set ε₀ : ℝ := min (min (1 / 2) δ) (min (κ / (2 * B ^ 2)) (κ / (4 * A₂ ^ 2)))
  have hε₀pos : 0 < ε₀ :=
    lt_min (lt_min (by norm_num) hδ) (lt_min (by positivity) (by positivity))
  have hε₀half : ε₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨ε₀, hε₀pos, by linarith, fun ε hε hεle μ hμ ζ w ↦ ?_⟩
  have : ε ≤ 1 / 2 := hεle.trans hε₀half
  have hεδ : ε ≤ δ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεB : ε ≤ κ / (2 * B ^ 2) := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεA : ε ≤ κ / (4 * A₂ ^ 2) := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ0 : 0 < massRadius μ ζ := hμ.massRadius_pos ζ
  have hρw : 0 < massRadius μ w := hμ.massRadius_pos w
  set x : ℂ := (w - ζ) / (massRadius μ ζ : ℂ) with hx
  have hxn : ‖x‖ = dist w ζ / massRadius μ ζ := by
    rw [hx, norm_div, Complex.norm_of_nonneg hρ0.le, dist_eq_norm]
  -- the common estimate for `s = ε` and `s = 2ε`
  have key : ∀ s : ℝ, ε ≤ s → s ≤ 2 * ε →
      ε ^ 2 * avgPow (s - 2) x / massRadius μ ζ ^ 2 ≤ κ / massRadius μ w ^ 2 := by
    intro s hεs hs2ε
    have hs : 0 < s := hε.trans_le hεs
    have hs2 : s ≤ 2 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases lt_or_ge (dist w ζ) (massRadius μ w + 2 * massRadius μ ζ) with hd | hd
    · have hρB : massRadius μ w ≤ B * massRadius μ ζ := by
        rcases le_or_gt (2 * massRadius μ ζ) (massRadius μ w) with h2 | h2
        · have := (hc3 μ hμ w ζ 2 one_le_two (by linarith)).2
          rw [div_le_iff₀ hρ0] at this
          exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0.le)
        · exact h2.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ0.le)
      have hav : avgPow (s - 2) x ≤ 2 / ε :=
        (avgPow_sub_two_le hs hs2 x).trans (by gcongr)
      have h3 : ε * (2 * B ^ 2) ≤ κ := (le_div_iff₀ (by positivity)).1 hεB
      calc ε ^ 2 * avgPow (s - 2) x * massRadius μ w ^ 2
          ≤ ε ^ 2 * (2 / ε) * (B * massRadius μ ζ) ^ 2 := by gcongr
        _ = ε * (2 * B ^ 2) * massRadius μ ζ ^ 2 := by field_simp
        _ ≤ κ * massRadius μ ζ ^ 2 := by gcongr
    · have ht : 2 ≤ ‖x‖ := by
        rw [hxn, le_div_iff₀ hρ0]; linarith
      have ht0 : 0 < ‖x‖ := by linarith
      have hρt : massRadius μ w ≤ A₂ * ‖x‖ ^ (1 - δ) * massRadius μ ζ := by
        have := hl2 μ hμ w ζ (by linarith)
        rwa [← hxn, div_le_iff₀ hρ0] at this
      have hav : avgPow (s - 2) x ≤ 4 * ‖x‖ ^ (s - 2) := by
        refine (avgPow_sub_two_le_of_two_le hs2 ht).trans ?_
        gcongr
        calc (2 : ℝ) ^ (2 - s) ≤ 2 ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 4 := by norm_num
      have hpow : ‖x‖ ^ (s - 2) * (‖x‖ ^ (1 - δ)) ^ 2 ≤ 1 := by
        rw [← Real.rpow_mul_natCast ht0.le, ← Real.rpow_add ht0]
        refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ?_
        push_cast
        linarith
      have h3 : 4 * A₂ ^ 2 * ε ^ 2 ≤ κ := by
        have h4 : ε * (4 * A₂ ^ 2) ≤ κ := (le_div_iff₀ (by positivity)).1 hεA
        have h5 : ε ^ 2 ≤ ε := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 4 * A₂ ^ 2)]
      calc ε ^ 2 * avgPow (s - 2) x * massRadius μ w ^ 2
          ≤ ε ^ 2 * (4 * ‖x‖ ^ (s - 2)) * (A₂ * ‖x‖ ^ (1 - δ) * massRadius μ ζ) ^ 2 := by
            gcongr
        _ = 4 * A₂ ^ 2 * ε ^ 2 * (‖x‖ ^ (s - 2) * (‖x‖ ^ (1 - δ)) ^ 2) *
              massRadius μ ζ ^ 2 := by ring
        _ ≤ κ * 1 * massRadius μ ζ ^ 2 := by gcongr
        _ = κ * massRadius μ ζ ^ 2 := by rw [mul_one]
  -- the chain rule
  set h : ℂ → ℂ := fun v ↦ (v - ζ) / (massRadius μ ζ : ℂ) with hh
  have hhd : HasDerivAt h (massRadius μ ζ : ℂ)⁻¹ w := by
    simpa [hh, one_div] using ((hasDerivAt_id w).sub_const ζ).div_const (massRadius μ ζ : ℂ)
  have hC : ContDiffAt ℝ 2 (avgPow ε) (h w) := (contDiff_avgPow hε).contDiffAt
  have hha : AnalyticAt ℂ h w := (analyticAt_id.sub analyticAt_const).div_const
  have hdz : ‖dz (cplx (psi μ ε ζ)) w‖ ^ 2 =
      ‖dz (cplx (avgPow ε)) x‖ ^ 2 / massRadius μ ζ ^ 2 := by
    have hf : DifferentiableAt ℝ (cplx (avgPow ε)) (h w) :=
      ofRealCLM.differentiableAt.comp (h w) (hC.differentiableAt (by norm_num))
    have e : cplx (psi μ ε ζ) = fun v ↦ cplx (avgPow ε) (h v) := rfl
    rw [e, dz_comp_of_differentiableAt hf hhd.differentiableAt, hhd.deriv, norm_mul, norm_inv,
      Complex.norm_of_nonneg hρ0.le, mul_pow, inv_pow, ← div_eq_mul_inv]
  have hdd : ddbar (psi μ ε ζ) w =
      ε ^ 2 / 4 * avgPow (ε - 2) x / massRadius μ ζ ^ 2 := by
    have e : psi μ ε ζ = fun v ↦ avgPow ε (h v) := rfl
    rw [e, ddbar_comp_of_analyticAt hC hha, hhd.deriv, norm_inv,
      Complex.norm_of_nonneg hρ0.le, inv_pow, ← div_eq_mul_inv, ddbar_avgPow hε]
  have hκ4 : κ / massRadius μ w ^ 2 / 4 ≤ κ / massRadius μ w ^ 2 :=
    div_le_self (by positivity) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have k := key (2 * ε) (by linarith) le_rfl
    calc ‖dz (cplx (psi μ ε ζ)) w‖ ^ 2
        ≤ ε ^ 2 / 4 * avgPow (2 * ε - 2) x / massRadius μ ζ ^ 2 := by
          rw [hdz]; gcongr; exact norm_dz_avgPow_sq_le hε x
      _ = ε ^ 2 * avgPow (2 * ε - 2) x / massRadius μ ζ ^ 2 / 4 := by ring
      _ ≤ κ / massRadius μ w ^ 2 / 4 := by gcongr
      _ ≤ κ / massRadius μ w ^ 2 := hκ4
  · rw [hdd]
    have := avgPow_nonneg (ε - 2) x
    positivity
  · have k := key ε le_rfl (by linarith)
    calc ddbar (psi μ ε ζ) w = ε ^ 2 * avgPow (ε - 2) x / massRadius μ ζ ^ 2 / 4 := by
          rw [hdd]; ring
      _ ≤ κ / massRadius μ w ^ 2 / 4 := by gcongr
      _ ≤ κ / massRadius μ w ^ 2 := hκ4

/-- **Lemma 3.3**: for small `ε` the function `ϱ = Φ - ψ` is a doubling weight, with
constants that depend only on the constants of `Φ`, and `ρ_ϱ ≃ ρ`. -/
theorem lemma3_3 (Cd Cd' : ℝ≥0) (A : ℝ) :
    ∃ (ε₀ : ℝ) (Cd'' : ℝ≥0) (A' : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ 1 ≤ A' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
        ∀ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A → ∀ ζ : ℂ, ∃ ν : Measure ℂ,
          IsDoublingWeight (fun w ↦ Φ w - psi μ ε ζ w) ν ∧ IsDoublingWith ν Cd'' ∧
            ∀ w, massRadius ν w ≤ A' * massRadius μ w ∧ massRadius μ w ≤ A' * massRadius ν w := by
  set A₁ : ℝ := max A 1
  have hA₁1 : 1 ≤ A₁ := le_max_right _ _
  have hA₁0 : 0 < A₁ := one_pos.trans_le hA₁1
  obtain ⟨ε₀, hε₀, hε₀1, h32⟩ := lemma3_2 Cd (κ := A₁⁻¹ / 8) (by positivity)
  obtain ⟨B, hB, hsm⟩ := massRadius_smul_comparison Cd' (1 / 2) (by norm_num)
  refine ⟨ε₀, 2 * Cd', B * A₁, hε₀, hε₀1, one_le_mul_of_one_le_of_one_le hB hA₁1,
    fun ε hε hεle φ μ hφ hd Φ hΦ ζ ↦ ?_⟩
  have hAA : A₁ = A := max_eq_left hΦ.one_le
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  set μ' : Measure ℂ := densityMeasure (Laplacian.laplacian Φ) with hμ'def
  have hμ' : IsDoublingMeasure μ' Cd' := hΦ.isDoublingWeight.isDoublingMeasure hΦ.isDoublingWith
  set ϱ : ℂ → ℝ := fun w ↦ Φ w - psi μ ε ζ w with hϱ
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hψ2 : ContDiff ℝ 2 (psi μ ε ζ) := contDiff_psi μ hε ζ
  have hϱ2 : ContDiff ℝ 2 ϱ := hΦ2.sub hψ2
  -- `½ ΔΦ ≤ Δϱ ≤ ΔΦ`
  have hΔ : ∀ z, 1 / 2 * Laplacian.laplacian Φ z ≤ Laplacian.laplacian ϱ z ∧
      Laplacian.laplacian ϱ z ≤ Laplacian.laplacian Φ z ∧ 0 ≤ Laplacian.laplacian Φ z := by
    intro z
    have hρ : 0 < massRadius μ z := hμ.massRadius_pos z
    obtain ⟨-, h0, h1⟩ := h32 ε hε hεle μ hμ ζ z
    have hsub : Laplacian.laplacian ϱ z =
        Laplacian.laplacian Φ z - 4 * ddbar (psi μ ε ζ) z := by
      rw [laplacian_eq_four_mul_ddbar ϱ, laplacian_eq_four_mul_ddbar Φ, hϱ,
        ddbar_sub hΦ2.contDiffAt hψ2.contDiffAt]
      ring
    have hlow := hΦ.le_laplacian z
    rw [← hAA] at hlow
    have h2 : 4 * (A₁⁻¹ / 8 / massRadius μ z ^ 2) = 1 / 2 * (A₁⁻¹ / massRadius μ z ^ 2) := by
      ring
    have : 0 ≤ A₁⁻¹ / massRadius μ z ^ 2 := by positivity
    rw [hsub]
    exact ⟨by linarith, by linarith, by linarith⟩
  set ν : Measure ℂ := densityMeasure (Laplacian.laplacian ϱ)
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / 2) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  have hνμ' : ν ≤ μ' :=
    withDensity_mono (Eventually.of_forall fun z ↦ ENNReal.ofReal_le_ofReal (hΔ z).2.1)
  have hμ'ν : c • μ' ≤ ν := by
    rw [hμ'def, densityMeasure, ← withDensity_smul' _ _ (ENNReal.ofReal_ne_top)]
    refine withDensity_mono (Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (hΔ z).1
  have hhalf : IsDoublingMeasure (c • μ') Cd' := hμ'.smul hc0 ENNReal.ofReal_ne_top
  have h2c : (2 : ℝ≥0∞) * c = 1 := by
    rw [hc, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hdν : IsDoublingWith ν (2 * Cd') := by
    intro z r hr
    calc ν (ball z (2 * r)) ≤ μ' (ball z (2 * r)) := hνμ' _
      _ ≤ Cd' * μ' (ball z r) := hμ'.doublingWith z r hr
      _ = Cd' * (2 * (c • μ') (ball z r)) := by
          rw [smul_apply, smul_eq_mul, ← mul_assoc 2 c, h2c, one_mul]
      _ ≤ Cd' * (2 * ν (ball z r)) := by gcongr
      _ = ((2 * Cd' : ℝ≥0) : ℝ≥0∞) * ν (ball z r) := by
          rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
          ring
  have hwν : IsDoublingWeight ϱ ν := by
    refine ⟨?_, ⟨_, hdν⟩, fun h0 ↦ hhalf.ne_zero (Measure.nonpos_iff_eq_zero'.1 (h0 ▸ hμ'ν))⟩
    have := isSubharmonicWeight_of_contDiffOn isOpen_univ hϱ2.contDiffOn
      fun z _ ↦ le_trans (mul_nonneg (by norm_num) (hΔ z).2.2) (hΔ z).1
    rwa [Measure.restrict_univ] at this
  have hν : IsDoublingMeasure ν (2 * Cd') := hwν.isDoublingMeasure hdν
  refine ⟨ν, hwν, hdν, fun w ↦ ?_⟩
  have hone : ∀ (m : Measure ℂ) (C : ℝ≥0), IsDoublingMeasure m C →
      ∃ r : ℝ, 0 < r ∧ 1 ≤ m (ball w r) := fun m C hm ↦
    ⟨massRadius m w, hm.massRadius_pos w, (hm.one_le_measure_ball_iff w).2 le_rfl⟩
  have h1 : massRadius μ' w ≤ massRadius ν w :=
    massRadius_antitone_measure hνμ' (hone _ _ hν)
  have h2 : massRadius ν w ≤ massRadius (c • μ') w :=
    massRadius_antitone_measure hμ'ν (hone _ _ hhalf)
  have h3 : massRadius (c • μ') w ≤ B * massRadius μ' w := (hsm μ' hμ' w).2
  have h4 : massRadius μ' w ≤ A₁ * massRadius μ w := hAA ▸ hΦ.massRadius_le w
  have h5 : massRadius μ w ≤ A₁ * massRadius μ' w := hAA ▸ hΦ.le_massRadius w
  constructor
  · calc massRadius ν w ≤ B * massRadius μ' w := h2.trans h3
      _ ≤ B * (A₁ * massRadius μ w) := by gcongr
      _ = B * A₁ * massRadius μ w := (mul_assoc _ _ _).symm
  · calc massRadius μ w ≤ A₁ * massRadius ν w := h5.trans (by gcongr)
      _ ≤ B * A₁ * massRadius ν w :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA₁0.le hB)
            (hν.massRadius_pos w).le

end WeightedFock
