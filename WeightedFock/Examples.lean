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
not compact, as was known ([Has06]). The proof applies `bounded_canonicalOperator_iff` and
`theorem1_3` to `massRadius_norm_sq`, the case `φ(z) = |z|²` of the doubling weights `|z|^β`
(J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the weighted Fock
space*, J. Geom. Anal. **19** (2009), 890–910).

## Implementation notes

* SIMPLIFICATION: in `massRadius_norm_sq` the value `ρ = 1 / (2√π)` is not computed: the radius is
  constant because `4 dm` is translation invariant, and positive as for every doubling measure.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- For `φ(z) = |z|²`, `Δφ = 4 dm` and `ρ` is constant. -/
theorem massRadius_norm_sq :
    ∃ r : ℝ, 0 < r ∧
      ∀ z, massRadius (densityMeasure fun z ↦ 2 ^ 2 * ‖z‖ ^ ((2 : ℝ) - 2)) z = r := by
  have hφ := isDoublingWeight_rpow (β := 2) two_pos
  have e : (densityMeasure fun z : ℂ ↦ 2 ^ 2 * ‖z‖ ^ ((2 : ℝ) - 2)) =
      ENNReal.ofReal (2 ^ 2) • volume := by
    simp only [densityMeasure, sub_self, Real.rpow_zero, mul_one, withDensity_const]
  obtain ⟨Cd, hd⟩ := hφ.doubling
  refine ⟨_, (hφ.isDoublingMeasure hd).massRadius_pos 0, fun z ↦ ?_⟩
  rw [e]
  simp only [massRadius, smul_apply, Measure.addHaar_ball_center]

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
  have hφ := isDoublingWeight_rpow (β := 2) two_pos
  obtain ⟨r, hr, hρ⟩ := massRadius_norm_sq
  refine ⟨(bounded_canonicalOperator_iff _ _ hφ).2 ⟨r, fun z ↦ (hρ z).le⟩, fun T hT hc ↦ ?_⟩
  have h := (theorem1_3 _ _ hφ).1 ⟨T, hc, hT⟩
  rw [funext hρ] at h
  exact hr.ne' (tendsto_nhds_unique tendsto_const_nhds h)

end WeightedFock
