/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.MainEstimate

/-!
# Theorem 1.2, first part: a solution operator with an explicit kernel
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The normalized reproducing kernel `k_w(z) = K(z, w) / √K(w, w)`. -/
def normKernel (K : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ :=
  K z w / (Real.sqrt ‖K w w‖ : ℂ)

/-- `k_w` is a unit vector of `F²_φ`. -/
theorem memFock_normKernel {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) :
    MemFock φ 2 (normKernel K w) ∧
      eLpNorm (fun z ↦ normKernel K w z * (Real.exp (-φ z) : ℂ)) 2 volume = 1 := by
  sorry

/-- The estimate of `k_w` that follows from Theorem 1.1 and Proposition 2.10. -/
theorem norm_normKernel_le (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w z,
        ‖normKernel K w z‖ ≤
          C * (massRadius μ z)⁻¹ * Real.exp (φ z) * Real.exp (-phiDist μ z w ^ ε) := by
  sorry

/-- The lower estimate of `k_w` near `w`. -/
theorem le_norm_normKernel (Cd : ℝ≥0) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith
      μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w z, dist w z < r * massRadius μ w →
        c * (massRadius μ w)⁻¹ * Real.exp (φ z) ≤ ‖normKernel K w z‖ := by
  sorry

/-- A kernel with the estimates of Theorem 1.2 which solves `∂̄u = f` for all admissible data. -/
theorem exists_solutionKernel (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∃ G : ℂ → ℂ → ℂ, HasKernelBound μ C ε G ∧
        ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f := by
  sorry

end WeightedFock
