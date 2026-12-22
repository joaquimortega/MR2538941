/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Defs
public import MarcoMassanedaOrtega.Metric

/-!
# The distance `d_φ` (Lemma 2.6)

The infimum over piecewise `C¹` curves is equal to the infimum over polygonal paths, `MMO.rhoDist`,
for which the two-sided estimates are known.  The upper exponent `2 - δ` printed in Lemma 2.6 is
false; the correct one is `1/δ`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `d_φ ≥ 0`. -/
theorem phiDist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ phiDist μ z ζ := by
  sorry

/-- A function which is `1`-Lipschitz for the lengths of segments is `1`-Lipschitz for the lengths
of
piecewise `C¹` curves. -/
theorem sub_le_curveLength {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) {F : ℂ → ℝ}
    (hF : ∀ a b, F b - F a ≤ segLength μ a b) {γ : ℝ → ℂ} (hγ : IsPiecewiseC1 γ) :
    F (γ 1) - F (γ 0) ≤ curveLength μ γ := by
  sorry

/-- The triangle inequality for `d_φ`, by concatenation of curves. -/
theorem phiDist_triangle {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) (z w ζ : ℂ) :
    phiDist μ z ζ ≤ phiDist μ z w + phiDist μ w ζ := by
  sorry

/-- The infimum over piecewise `C¹` curves is the infimum over polygonal paths. -/
theorem phiDist_eq_rhoDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) (z ζ : ℂ) :
    phiDist μ z ζ = rhoDist μ z ζ := by
  sorry

/-- `d_φ` is symmetric. -/
theorem phiDist_comm {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) (z ζ : ℂ) :
    phiDist μ z ζ = phiDist μ ζ z := by
  sorry

/-- `d_φ(z, z) = 0`. -/
theorem phiDist_self {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) (z : ℂ) :
    phiDist μ z z = 0 := by
  sorry

/-- **Lemma 2.6**, first part: `d_φ(z, ζ) ≃ |z - ζ| / ρ(z)` for `ζ ∈ D^r(z)`. -/
theorem lemma2_6_near (Cd : ℝ≥0) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      dist z ζ ≤ r * massRadius μ z →
        C⁻¹ * (dist z ζ / massRadius μ z) ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z) := by
  sorry

/-- **Lemma 2.6**, second part, with the correct upper exponent `1/δ`. -/
theorem lemma2_6_far (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, r * massRadius μ z < dist z ζ →
        C⁻¹ * (dist z ζ / massRadius μ z) ^ δ ≤ phiDist μ z ζ ∧
          phiDist μ z ζ ≤ C * (dist z ζ / massRadius μ z) ^ (1 / δ) := by
  sorry

/-- The two estimates of Lemma 2.6 in one global form. -/
theorem phiDist_global (Cd : ℝ≥0) :
    ∃ A δ : ℝ, 1 ≤ A ∧ 0 < δ ∧ δ < 1 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      (1 + qdist μ z ζ) ^ δ ≤ A * (1 + phiDist μ z ζ) ∧
        1 + phiDist μ z ζ ≤ A * (1 + qdist μ z ζ) ^ (1 / δ) := by
  sorry

/-- `d_φ` is jointly continuous. -/
theorem continuous_phiDist {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) :
    Continuous fun p : ℂ × ℂ ↦ phiDist μ p.1 p.2 := by
  sorry

end WeightedFock
