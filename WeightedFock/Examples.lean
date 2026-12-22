/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Weighted
public import MarcoMassanedaOrtega.Examples

/-!
# The weight `|z|²`

For the classical Fock space `ρ` is constant: the canonical solution operator is bounded and it is
not
compact, as was known ([Has06]).
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- For `φ(z) = |z|²`, `Δφ = 4 dm` and `ρ` is constant. -/
theorem massRadius_norm_sq :
    ∃ r : ℝ, 0 < r ∧ ∀ z, massRadius (densityMeasure fun z ↦ 2 ^ 2 * ‖z‖ ^ ((2 : ℝ) - 2)) z = r :=
      by
  sorry

/-- For `φ(z) = |z|²` the canonical solution operator is bounded on `L²(e^{-2φ})`, and it is not
compact. -/
theorem canonicalOperator_norm_sq :
    (∃ T : Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ (2 : ℝ)) →L[ℂ]
        Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ (2 : ℝ)),
      ∀ f : Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ (2 : ℝ)),
        IsCanonicalSolution (fun z ↦ ‖z‖ ^ (2 : ℝ)) f (T f)) ∧
      ∀ T : Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ (2 : ℝ)) →L[ℂ]
          Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ (2 : ℝ)),
        (∀ f : Lp ℂ 2 (fockMeasure fun z ↦ ‖z‖ ^ (2 : ℝ)),
          IsCanonicalSolution (fun z ↦ ‖z‖ ^ (2 : ℝ)) f (T f)) → ¬ IsCompactOperator T := by
  sorry

end WeightedFock
