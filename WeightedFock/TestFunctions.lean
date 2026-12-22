/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.CanonicalKernel

/-!
# The canonical solutions `u_w = conj(z - w) k_w`

These functions show that `ρ → 0` is necessary in Theorem 1.3 and that the operator of
Proposition 1.4 is never compact.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The function `u_w(z) = conj(z - w) k_w(z)`. -/
def testSolution (K : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ :=
  conj (z - w) * normKernel K w z

/-- `u_w` is the canonical solution of `∂̄u = k_w`. -/
theorem isCanonicalSolution_testSolution {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) :
    IsCanonicalSolution φ (normKernel K w) (testSolution K w) := by
  sorry

/-- `‖u_w‖ ≃ ρ(w)` in `L²(e^{-2φ})`. -/
theorem eLpNorm_testSolution (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w,
        ENNReal.ofReal (C⁻¹ * massRadius μ w) ≤
            eLpNorm (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) 2 volume ∧
          eLpNorm (fun z ↦ testSolution K w z * (Real.exp (-φ z) : ℂ)) 2 volume ≤
            ENNReal.ofReal (C * massRadius μ w) := by
  sorry

/-- `u_a` and `u_b` are almost orthogonal if `a` and `b` are far from each other. -/
theorem norm_inner_testSolution_le (Cd : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ a b, R * massRadius μ a ≤ dist a b →
        R * massRadius μ b ≤ dist a b →
          ‖∫ z, testSolution K a z * conj (testSolution K b z) * (Real.exp (-2 * φ z) : ℂ)‖ ≤
            η * (massRadius μ a * massRadius μ b) := by
  sorry

/-- `ρ(z)/|z| → 0`, so a sequence that tends to `∞` has a subsequence whose points are far from each
other in the scale of `ρ`. -/
theorem exists_subseq_far {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {w : ℕ → ℂ}
    (hw : Tendsto w atTop (cocompact ℂ)) (R : ℝ) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i j, i ≠ j →
      R * massRadius μ (w (n i)) ≤ dist (w (n i)) (w (n j)) := by
  sorry

end WeightedFock
