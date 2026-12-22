/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.BergmanSpace
public import MarcoMassanedaOrtega.Local
public import MarcoMassanedaOrtega.Appendix

/-!
# Estimates of the Bergman kernel near the diagonal (Lemma 2.8, Propositions 2.10 and 2.11)

Lemma 2.8(b), an estimate of the gradient of `|f| e^{-φ}`, is false when `φ` is not smooth
(`φ = |z|^b`, `0 < b < 1`, `f = 1`).  It is replaced by `MMO.oscillation_small`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- **Lemma 2.8(a)** for `p = 2` and the Lebesgue measure, for a function which is holomorphic only
on `D^r(z)`. -/
theorem lemma2_8a (Cd : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
          ENNReal.ofReal (C / massRadius μ z ^ 2) *
            ∫⁻ w in rhoBall μ z r, ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) := by
  sorry

/-- **Lemma 2.8(c)** for `p = 2` and the Lebesgue measure. -/
theorem lemma2_8c (Cd : ℝ≥0) {r s : ℝ} (hs : 0 < s) (hrs : r < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z s) →
        ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) ≤
          ENNReal.ofReal (C / massRadius μ z ^ 2) * ∫⁻ w in rhoBall μ z s \ rhoBall μ z r,
            ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) := by
  sorry

/-- **Proposition 2.10**: `K(z, z) ≃ e^{2φ(z)} / ρ(z)²`. -/
theorem proposition2_10 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z,
        C⁻¹ * (Real.exp (2 * φ z) / massRadius μ z ^ 2) ≤ ‖K z z‖ ∧
          ‖K z z‖ ≤ C * (Real.exp (2 * φ z) / massRadius μ z ^ 2) := by
  sorry

/-- **Proposition 2.11**, the coarse estimate (8). -/
theorem proposition2_11 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ)) := by
  sorry

/-- **Proposition 2.11**, the lower estimate (9) near the diagonal. -/
theorem proposition2_11_lower (Cd : ℝ≥0) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith
      μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ, dist z ζ < r * massRadius μ z →
        c * (Real.exp (φ z + φ ζ) / (massRadius μ z * massRadius μ ζ)) ≤ ‖K z ζ‖ := by
  sorry

end WeightedFock
