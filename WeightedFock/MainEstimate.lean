/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Psi
public import WeightedFock.Berndtsson
public import WeightedFock.Diagonal
public import WeightedFock.Integrability

/-!
# Theorem 1.1: the pointwise estimate of the Bergman kernel
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- A smooth cutoff function: `χ = 1` on `D(ζ, r/2)`, the support is in `D(ζ, r)` and
`|∂̄χ|² ≤ C χ / r²`. -/
theorem exists_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (ζ : ℂ) (r : ℝ), 0 < r → ∃ χ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧ (∀ w ∈ ball ζ (r / 2), χ w = 1) ∧
        tsupport χ ⊆ ball ζ r ∧ ∀ w, ‖dbar (cplx χ) w‖ ^ 2 ≤ C * χ w / r ^ 2 := by
  sorry

/-- The estimate (17): if `D(z) ∩ D(ζ) = ∅` then
`|K(z, ζ)|² ≤ C ρ(z)⁻² ρ(ζ)⁻² e^{2φ(z)+2φ(ζ)-2ψ(z)}`, where `ψ` is centred at `ζ`. -/
theorem norm_sq_le_exp_neg_psi (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ, Disjoint (rhoBall μ z 1) (rhoBall μ ζ 1) →
        ‖K z ζ‖ ^ 2 ≤ C * (1 / (massRadius μ z ^ 2 * massRadius μ ζ ^ 2)) *
          Real.exp (2 * φ z + 2 * φ ζ - 2 * psi μ ε ζ z) := by
  sorry

/-- **Theorem 1.1.**  There are `C, ε > 0`, depending only on the doubling constant of `Δφ`, with
`|K(z, ζ)| ≤ C (ρ(z) ρ(ζ))⁻¹ e^{φ(z)+φ(ζ)} / exp((|z - ζ|/ρ(z))^ε)`. -/
theorem theorem1_1 (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith
      μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (φ z + φ ζ) / Real.exp ((dist z ζ / massRadius μ z) ^ ε)) := by
  sorry

/-- **Theorem 1.1 in terms of `d_φ`**, the estimate (3). -/
theorem theorem1_1_phiDist (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (φ z + φ ζ) / Real.exp (phiDist μ z ζ ^ ε)) := by
  sorry

end WeightedFock
