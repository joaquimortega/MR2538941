/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.SolutionKernel

/-!
# Theorem 1.2, second part: the kernel of the canonical solution
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The kernel `C(z, ζ) = G(z, ζ) - e^{-φ(z)} ∫ K(z, ξ) G(ξ, ζ) e^{-φ(ξ)} dm(ξ)`. -/
def canonicalKernel (φ : ℂ → ℝ) (K G : ℂ → ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  G z ζ - (Real.exp (-φ z) : ℂ) * ∫ ξ, K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)

/-- The canonical kernel has the estimates of Theorem 1.2. -/
theorem hasKernelBound_canonicalKernel (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ C' ε' : ℝ, 0 < C' ∧ 0 < ε' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ G, HasKernelBound μ C ε G →
        HasKernelBound μ C' ε' (canonicalKernel φ K G) := by
  sorry

/-- `N = M - P M` for data with `f e^{-φ} ρ ∈ L²`: the canonical kernel gives the canonical
solution. -/
theorem isCanonicalSolution_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {f : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume) :
    IsCanonicalSolution φ f (kernelOp φ (canonicalKernel φ K G) f) := by
  sorry

/-- The kernel `C` solves `∂̄u = f` for all admissible data, and it gives the canonical solution
whenever the equation has a solution in `L²(e^{-2φ})`. -/
theorem isCanonicalSolution_kernelOp_of_exists {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {f : ℂ → ℂ}
    (hf : IsAdmissible φ f) :
    IsWeakDbarSol univ (kernelOp φ (canonicalKernel φ K G) f) f ∧
      ((∃ v : ℂ → ℂ, IsWeakDbarSol univ v f ∧
          MemLp (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume) →
        IsCanonicalSolution φ f (kernelOp φ (canonicalKernel φ K G) f)) := by
  sorry

/-- **Theorem 1.2.**  There are `C, ε > 0`, depending only on the doubling constant, and kernels `G`
and `C_φ` with `|G(z, ζ)| ≤ C |z - ζ|⁻¹` for `|z - ζ| ≤ ρ(z)` and
`|G(z, ζ)| ≤ C ρ(z)⁻¹ exp(-d_φ(z, ζ)^ε)` for `|z - ζ| ≥ ρ(z)`, and the same for `C_φ`, such that
`u(z) = ∫ e^{φ(z)-φ(ζ)} G(z, ζ) f(ζ) dm(ζ)` solves `∂̄u = f`, and with `C_φ` instead of `G` it is
the
canonical solution whenever there is a solution in `L²(e^{-2φ})`.  The data are
the admissible `f`: for them the two integrals converge for almost every `z`. -/
theorem theorem1_2 (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith
      μ Cd →
      ∃ G Cφ : ℂ → ℂ → ℂ, HasKernelBound μ C ε G ∧ HasKernelBound μ C ε Cφ ∧
        ∀ f, IsAdmissible φ f →
          (∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ) ∧
          (∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * Cφ z ζ * f ζ) ∧
          IsWeakDbarSol univ (kernelOp φ G f) f ∧ IsWeakDbarSol univ (kernelOp φ Cφ f) f ∧
            ((∃ v : ℂ → ℂ, IsWeakDbarSol univ v f ∧
                MemLp (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume) →
              IsCanonicalSolution φ f (kernelOp φ Cφ f)) := by
  sorry

end WeightedFock
