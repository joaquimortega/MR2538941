/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Compactness

/-!
# Proposition 1.4: the estimate with the weight `ρ`
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- **Proposition 1.4**, first part: `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ} ρ‖_p`, `1 ≤ p ≤ ∞`, for the
solution
`u` of minimal norm in `L²(e^{-2φ})`. -/
theorem proposition1_4 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f u : ℂ → ℂ, IsCanonicalSolution φ f u →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
          ENNReal.ofReal C *
            eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume := by
  sorry

/-- **Proposition 1.4**, second part: the canonical solution operator is bounded from
`L²(e^{-2φ} ρ²)` to `L²(e^{-2φ})`, with norm at most a constant that depends only on the doubling
constant. -/
theorem proposition1_4_bounded (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∃ T : Lp ℂ 2 (rhoFockMeasure φ μ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        ‖T‖ ≤ C ∧ ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsCanonicalSolution φ f (T f) := by
  sorry

/-- **Proposition 1.4**, third part: this operator is never compact. -/
theorem proposition1_4_not_compact (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ)
    (T : Lp ℂ 2 (rhoFockMeasure φ μ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsCanonicalSolution φ f (T f)) : ¬ IsCompactOperator T
      := by
  sorry

end WeightedFock
