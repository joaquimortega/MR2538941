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
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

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
  sorry

/-- `ψ` is of class `C²`. -/
theorem contDiff_psi (μ : Measure ℂ) {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    ContDiff ℝ 2 (psi μ ε ζ) := by
  sorry

/-- **Lemmas 3.1 and 3.2**: for every `κ > 0`, if `ε` is small, depending only on `κ` and on the
doubling constant, then `|∂ψ|² ≤ κ ρ⁻²` and `0 ≤ ∂∂̄ψ ≤ κ ρ⁻²`. -/
theorem lemma3_2 (Cd : ℝ≥0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ μ : Measure ℂ,
      IsDoublingMeasure μ Cd → ∀ ζ w : ℂ,
        ‖dz (cplx (psi μ ε ζ)) w‖ ^ 2 ≤ κ / massRadius μ w ^ 2 ∧
          0 ≤ ddbar (psi μ ε ζ) w ∧ ddbar (psi μ ε ζ) w ≤ κ / massRadius μ w ^ 2 := by
  sorry

/-- **Lemma 3.3**: for small `ε` the function `ϱ = Φ - ψ` is a doubling weight, with
constants that depend only on the constants of `Φ`, and `ρ_ϱ ≃ ρ`. -/
theorem lemma3_3 (Cd Cd' : ℝ≥0) (A : ℝ) :
    ∃ (ε₀ : ℝ) (Cd'' : ℝ≥0) (A' : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ 1 ≤ A' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
        ∀ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A → ∀ ζ : ℂ, ∃ ν : Measure ℂ,
          IsDoublingWeight (fun w ↦ Φ w - psi μ ε ζ w) ν ∧ IsDoublingWith ν Cd'' ∧
            ∀ w, massRadius ν w ≤ A' * massRadius μ w ∧ massRadius μ w ≤ A' * massRadius ν w := by
  sorry

end WeightedFock
