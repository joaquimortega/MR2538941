/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Defs
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel

/-!
# The space `F²_φ`, its Bergman kernel and projection, and the canonical solution

Only the continuity of `φ` is used here.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

variable {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ}

/-- **The Bergman kernel exists and is unique.** -/
theorem existsUnique_isBergmanKernel (hφ : Continuous φ) : ∃! K, IsBergmanKernel φ K := by
  sorry

/-- `K(ζ, z) = conj K(z, ζ)`. -/
theorem IsBergmanKernel.conj_symm (hK : IsBergmanKernel φ K) (z ζ : ℂ) :
    conj (K z ζ) = K ζ z := by
  sorry

/-- The Bergman kernel is jointly continuous. -/
theorem IsBergmanKernel.continuous (hφ : Continuous φ) (hK : IsBergmanKernel φ K) :
    Continuous (Function.uncurry K) := by
  sorry

/-- `K(z, z) = ‖K_z‖² = ∫ |K(z, ζ)|² e^{-2φ(ζ)} dm(ζ)`; in particular it is real and `≥ 0`. -/
theorem IsBergmanKernel.self_eq_integral (hK : IsBergmanKernel φ K) (z : ℂ) :
    K z z = ((∫ ζ, ‖K z ζ‖ ^ 2 * Real.exp (-2 * φ ζ) : ℝ) : ℂ) := by
  sorry

/-- `|f(z)|² ≤ K(z, z) ‖f‖²` for `f ∈ F²_φ`. -/
theorem IsBergmanKernel.norm_sq_le (hK : IsBergmanKernel φ K) {f : ℂ → ℂ} (hf : MemFock φ 2 f)
    (z : ℂ) : ‖f z‖ ^ 2 ≤ ‖K z z‖ * ∫ ζ, ‖f ζ‖ ^ 2 * Real.exp (-2 * φ ζ) := by
  sorry

/-- The Bergman projection `P g(z) = ∫ K(z, ζ) g(ζ) e^{-2φ(ζ)} dm(ζ)`. -/
def bergmanProj (φ : ℂ → ℝ) (K : ℂ → ℂ → ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, K z ζ * g ζ * (Real.exp (-2 * φ ζ) : ℂ)

/-- `P g ∈ F²_φ` for `g ∈ L²(e^{-2φ})`. -/
theorem IsBergmanKernel.memFock_bergmanProj (hφ : Continuous φ) (hK : IsBergmanKernel φ K)
    {g : ℂ → ℂ} (hg : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume) :
    MemFock φ 2 (bergmanProj φ K g) := by
  sorry

/-- `g - P g` is orthogonal to `F²_φ`. -/
theorem IsBergmanKernel.integral_sub_bergmanProj_mul_conj (hφ : Continuous φ)
    (hK : IsBergmanKernel φ K) {g h : ℂ → ℂ}
    (hg : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume) (hh : MemFock φ 2 h) :
    ∫ z, (g z - bergmanProj φ K g z) * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0 := by
  sorry

/-- `P` is a contraction of `L²(e^{-2φ})`. -/
theorem IsBergmanKernel.eLpNorm_bergmanProj_le (hφ : Continuous φ) (hK : IsBergmanKernel φ K)
    {g : ℂ → ℂ} (hg : MemLp (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume) :
    eLpNorm (fun z ↦ bergmanProj φ K g z * (Real.exp (-φ z) : ℂ)) 2 volume ≤
      eLpNorm (fun z ↦ g z * (Real.exp (-φ z) : ℂ)) 2 volume := by
  sorry

/-- `IsCanonicalSolution` depends only on the classes of `f` and `u` modulo null sets. -/
theorem IsCanonicalSolution.congr_ae {f g u v : ℂ → ℂ} (h : IsCanonicalSolution φ f u)
    (hf : f =ᵐ[volume] g) (hu : u =ᵐ[volume] v) : IsCanonicalSolution φ g v := by
  sorry

/-- The canonical solution is the solution in `L²(e^{-2φ})` which is orthogonal to `F²_φ`. -/
theorem isCanonicalSolution_iff (hφ : Continuous φ) {f u : ℂ → ℂ} :
    IsCanonicalSolution φ f u ↔ IsWeakDbarSol univ u f ∧
      MemLp (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) 2 volume ∧
        ∀ h, MemFock φ 2 h → ∫ z, u z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0 := by
  sorry

/-- The canonical solution is unique almost everywhere. -/
theorem IsCanonicalSolution.ae_eq (hφ : Continuous φ) {f u v : ℂ → ℂ}
    (hu : IsCanonicalSolution φ f u) (hv : IsCanonicalSolution φ f v) : u =ᵐ[volume] v := by
  sorry

/-- `N f = v - P v` for every solution `v ∈ L²(e^{-2φ})` of `∂̄v = f`. -/
theorem isCanonicalSolution_sub_bergmanProj (hφ : Continuous φ) (hK : IsBergmanKernel φ K)
    {f v : ℂ → ℂ} (hv : IsWeakDbarSol univ v f)
    (hv2 : MemLp (fun z ↦ v z * (Real.exp (-φ z) : ℂ)) 2 volume) :
    IsCanonicalSolution φ f fun z ↦ v z - bergmanProj φ K v z := by
  sorry

end WeightedFock
