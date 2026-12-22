/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Defs
public import MarcoMassanedaOrtega.Regularization

/-!
# The regularized weight (Proposition 2.9)
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `Φ` is a regularization of the doubling weight `(φ, μ)` with constants `Cd'` and `A`: it is
smooth, `|φ - Φ| ≤ A`, `ΔΦ` is doubling with constant `Cd'`, and `ΔΦ ≃ ρ_Φ⁻² ≃ ρ_φ⁻²`. -/
structure IsRegularization (φ : ℂ → ℝ) (μ : Measure ℂ) (Φ : ℂ → ℝ) (Cd' : ℝ≥0) (A : ℝ) :
    Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) Φ
  one_le : 1 ≤ A
  abs_sub_le : ∀ z, |φ z - Φ z| ≤ A
  le_laplacian : ∀ z, A⁻¹ / massRadius μ z ^ 2 ≤ Laplacian.laplacian Φ z
  laplacian_le : ∀ z, Laplacian.laplacian Φ z ≤ A / massRadius μ z ^ 2
  isDoublingWeight : IsDoublingWeight Φ (densityMeasure (Laplacian.laplacian Φ))
  isDoublingWith : IsDoublingWith (densityMeasure (Laplacian.laplacian Φ)) Cd'
  massRadius_le : ∀ z, massRadius (densityMeasure (Laplacian.laplacian Φ)) z ≤ A * massRadius μ z
  le_massRadius : ∀ z, massRadius μ z ≤ A * massRadius (densityMeasure (Laplacian.laplacian Φ)) z

/-- **Proposition 2.9** ([MMO03, Theorem 14]), with constants that depend only on the doubling
constant. -/
theorem proposition2_9 (Cd : ℝ≥0) :
    ∃ (Cd' : ℝ≥0) (A : ℝ), 1 ≤ A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ
      Cd →
      ∃ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A := by
  sorry

end WeightedFock
