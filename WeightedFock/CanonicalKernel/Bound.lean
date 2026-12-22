/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.SolutionKernel

/-!
# The kernel of the canonical solution and its estimate
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The kernel `C(z, ζ) = G(z, ζ) - e^{-φ(z)} ∫ K(z, ξ) G(ξ, ζ) e^{-φ(ξ)} dm(ξ)`. -/
def canonicalKernel (φ : ℂ → ℝ) (K G : ℂ → ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  G z ζ - (Real.exp (-φ z) : ℂ) * ∫ ξ, K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)

/-- The column integral of a kernel `|ξ - ζ|⁻¹ exp(-c d_φ(ξ, ζ)^ε)` is bounded. -/
theorem exists_lintegral_column_le (Cd : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ ξ, ENNReal.ofReal ((dist ξ ζ)⁻¹ * Real.exp (-(c * phiDist μ ξ ζ ^ ε)) /
        min (massRadius μ ξ) (massRadius μ ζ)) ≤ ENNReal.ofReal A := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_exp_neg_mul_rpow_le hε2 (half_lt_self hε) hc
  obtain ⟨A, hA, h₂⟩ := lintegral_kernel_le Cd one_pos hε2
  refine ⟨C₁ * A, by positivity, fun μ hμ ζ ↦ ?_⟩
  let G₀ : ℂ → ℂ → ℂ := fun z w ↦
    (((dist z w)⁻¹ * Real.exp (-phiDist μ z w ^ (ε / 2)) : ℝ) : ℂ)
  have hm : Measurable (Function.uncurry G₀) := by
    have hd := (continuous_phiDist hμ).measurable
    refine Complex.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact (continuous_fst.dist continuous_snd).measurable.inv
    · exact Real.measurable_exp.comp (hd.pow_const _).neg
  have hn : ∀ z w, ‖G₀ z w‖ = (dist z w)⁻¹ * Real.exp (-phiDist μ z w ^ (ε / 2)) := by
    intro z w
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hG : HasKernelBound μ 1 (ε / 2) G₀ :=
    hasKernelBound_of_le hμ zero_le_one hm fun z w _ ↦ by rw [hn, one_mul]
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal C₁ *
        ENNReal.ofReal (‖G₀ ξ ζ‖ / min (massRadius μ ξ) (massRadius μ ζ)) := by
        refine lintegral_mono fun ξ ↦ ?_
        rw [← ENNReal.ofReal_mul hC₁.le, hn, ← mul_div_assoc]
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_
          (le_min (hμ.massRadius_pos ξ).le (hμ.massRadius_pos ζ).le))
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h₁ _ (phiDist_nonneg μ ξ ζ))
          (inv_nonneg.2 dist_nonneg)
    _ = ENNReal.ofReal C₁ *
        ∫⁻ ξ, ENNReal.ofReal (‖G₀ ξ ζ‖ / min (massRadius μ ξ) (massRadius μ ζ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₁ * A) := by
        rw [ENNReal.ofReal_mul hC₁.le]
        exact mul_le_mul_right ((h₂ μ hμ G₀ hG).2 ζ) _

/-- The splitting of the exponentials in the composition of two kernels: if `D ≤ a + b` then one
of `a`, `b` is at least `D / 2`. -/
theorem exp_mul_exp_le_of_le_add {ε a b D : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 ≤ D) (h : D ≤ a + b) :
    Real.exp (-a ^ ε) * Real.exp (-(1 / 2 * b ^ ε)) ≤
      Real.exp (-(1 / 4 * (D / 2) ^ ε)) * Real.exp (-(1 / 4 * b ^ ε)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hae : 0 ≤ a ^ ε := Real.rpow_nonneg ha ε
  have hbe : 0 ≤ b ^ ε := Real.rpow_nonneg hb ε
  have hD2 : 0 ≤ D / 2 := by positivity
  rcases le_total (D / 2) a with h1 | h1
  · have := Real.rpow_le_rpow hD2 h1 hε.le
    linarith
  · have := Real.rpow_le_rpow hD2 (show D / 2 ≤ b by linarith) hε.le
    linarith

end WeightedFock
