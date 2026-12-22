/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Compactness

/-!
# Proposition 1.4: the estimate with the weight `ρ`
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-! ### The dictionary between `L²(e^{-2φ} ρ²)` and `u e^{-φ} ρ ∈ L²(dm)` -/

/-- The weight `ψ = φ - log ρ`, for which `e^{-ψ} = e^{-φ} ρ`, is continuous, `e^{-2φ} ρ² dm` is
`e^{-2ψ} dm`, and `e^{-ψ} = e^{-φ} ρ`. -/
private theorem exists_rhoWeight {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) :
    ∃ ψ : ℂ → ℝ, Continuous ψ ∧ rhoFockMeasure φ μ = fockMeasure ψ ∧
      ∀ z, Real.exp (-ψ z) = Real.exp (-φ z) * massRadius μ z := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have h := hφ.isDoublingMeasure hd
  have hρ : ∀ z, 0 < massRadius μ z := h.massRadius_pos
  have hc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  refine ⟨fun z ↦ φ z - Real.log (massRadius μ z),
    hc.sub (h.continuous_massRadius.log fun z ↦ (hρ z).ne'), ?_, fun z ↦ ?_⟩
  · refine congrArg volume.withDensity (funext fun z ↦ congrArg ENNReal.ofReal ?_)
    have e : -2 * (φ z - Real.log (massRadius μ z)) =
        -2 * φ z + (Real.log (massRadius μ z) + Real.log (massRadius μ z)) := by ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_log (hρ z), sq]
  · rw [neg_sub, sub_eq_neg_add, add_comm, Real.exp_add, Real.exp_log (hρ z), mul_comm,
      add_comm]

/-- The `L²(e^{-2φ} ρ² dm)` norm of `g` is the `L²(dm)` norm of `g e^{-φ} ρ`. -/
theorem eLpNorm_rhoFockMeasure {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (g : ℂ → ℂ) :
    eLpNorm g 2 (rhoFockMeasure φ μ) =
      eLpNorm (fun z ↦ g z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume := by
  obtain ⟨ψ, hψ, h, he⟩ := exists_rhoWeight hφ
  simp only [h, eLpNorm_fockMeasure hψ, he]

/-- `g ∈ L²(e^{-2φ} ρ² dm)` iff `g e^{-φ} ρ ∈ L²(dm)`. -/
theorem memLp_rhoFockMeasure_iff {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {g : ℂ → ℂ} :
    MemLp g 2 (rhoFockMeasure φ μ) ↔
      MemLp (fun z ↦ g z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_rhoFockMeasure hφ]

/-- Lebesgue measure is absolutely continuous with respect to `e^{-2φ} ρ² dm`. -/
theorem volume_absolutelyContinuous_rhoFockMeasure {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) : volume ≪ rhoFockMeasure φ μ := by
  obtain ⟨ψ, hψ, h, -⟩ := exists_rhoWeight hφ
  exact h ▸ volume_absolutelyContinuous_fockMeasure hψ

/-! ### Proposition 1.4 -/

/-- **Proposition 1.4**, first part: `‖u e^{-φ}‖_p ≤ C ‖f e^{-φ} ρ‖_p`, `1 ≤ p ≤ ∞`, for the
solution
`u` of minimal norm in `L²(e^{-2φ})`. -/
theorem proposition1_4 (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f u : ℂ → ℂ, IsCanonicalSolution φ f u →
        eLpNorm (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) p volume ≤
          ENNReal.ofReal C *
            eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume := by
  obtain ⟨C, ε, hC, hε, h12⟩ := theorem1_2 Cd
  obtain ⟨A, hA, hLp⟩ := eLpNorm_kernelOp_le Cd hC hε
  refine ⟨A, hA, fun φ μ hφ hd p hp f u hu ↦ ?_⟩
  by_cases htop :
      eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hA).ne']
    exact le_top
  have hf : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 (lt_top_iff_ne_top.2 htop)
  obtain ⟨-, Cφ, -, hCφ, hsol⟩ := h12 φ μ hφ hd
  have hcan : IsCanonicalSolution φ f (kernelOp φ Cφ f) :=
    (hsol f (isAdmissible_of_memLp_mul_massRadius hφ hp hf)).2.2.2.2
      ⟨u, hu.isWeakDbarSol, hu.memLp⟩
  have hae := hu.ae_eq (continuousOn_univ.1 hφ.weight.continuousOn) hcan
  have he : (fun z ↦ u z * (Real.exp (-φ z) : ℂ)) =ᵐ[volume]
      fun z ↦ kernelOp φ Cφ f z * (Real.exp (-φ z) : ℂ) := by
    filter_upwards [hae] with z hz
    rw [hz]
  rw [eLpNorm_congr_ae he]
  exact (hLp φ μ hφ hd Cφ hCφ p hp f hf).2

/-- **Proposition 1.4**, second part: the canonical solution operator is bounded from
`L²(e^{-2φ} ρ²)` to `L²(e^{-2φ})`, with norm at most a constant that depends only on the doubling
constant. -/
theorem proposition1_4_bounded (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∃ T : Lp ℂ 2 (rhoFockMeasure φ μ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        ‖T‖ ≤ C ∧ ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsCanonicalSolution φ f (T f) := by
  obtain ⟨C, ε, hC, hε, h12⟩ := theorem1_2 Cd
  obtain ⟨A, hA, hLp⟩ := eLpNorm_kernelOp_le Cd hC hε
  refine ⟨A, hA, fun φ μ hφ hd ↦ ?_⟩
  obtain ⟨-, Cφ, -, hCφ, hsol⟩ := h12 φ μ hφ hd
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hac := volume_absolutelyContinuous_rhoFockMeasure hφ
  -- the data in `L²(e^{-2φ} ρ²)`
  have hmem : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ),
      MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume :=
    fun f ↦ (memLp_rhoFockMeasure_iff hφ).1 (Lp.memLp f)
  have hadm : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsAdmissible φ f :=
    fun f ↦ isAdmissible_of_memLp_mul_massRadius hφ one_le_two (hmem f)
  have hout : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ),
      MemLp (kernelOp φ Cφ f) 2 (fockMeasure φ) := fun f ↦
    (memLp_fockMeasure_iff hφc).2 (hLp φ μ hφ hd Cφ hCφ 2 one_le_two f (hmem f)).1
  have hint : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ),
      ∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * Cφ z ζ * f ζ :=
    fun f ↦ (integrable_kernelOp hφ hε hCφ (hadm f)).2.1
  have hν := fockMeasure_absolutelyContinuous φ
  let L : Lp ℂ 2 (rhoFockMeasure φ μ) →ₗ[ℂ] Lp ℂ 2 (fockMeasure φ) :=
    { toFun := fun f ↦ (hout f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add (hout f) (hout g)]
        refine MemLp.toLp_congr _ _ (hν.ae_le ?_)
        filter_upwards [hint f, hint g] with z h1 h2
        rw [Pi.add_apply, kernelOp, kernelOp, kernelOp, ← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [hac.ae_le (Lp.coeFn_add f g)] with ζ h
        rw [h, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hout f)]
        refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
        rw [Pi.smul_apply, kernelOp, kernelOp, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [hac.ae_le (Lp.coeFn_smul c f)] with ζ h
        rw [h, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
  have hL : ∀ f, ‖L f‖ ≤ A * ‖f‖ := fun f ↦ by
    have h := (hLp φ μ hφ hd Cφ hCφ 2 one_le_two f (hmem f)).2
    rw [← eLpNorm_fockMeasure hφc, ← eLpNorm_rhoFockMeasure hφ] at h
    change ‖(hout f).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hA.le, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h
  refine ⟨L.mkContinuous A hL, L.mkContinuous_norm_le hA.le hL, fun f ↦ ?_⟩
  have hcan : IsCanonicalSolution φ f (kernelOp φ Cφ f) :=
    (hsol f (hadm f)).2.2.2.2 ⟨kernelOp φ Cφ f, (hsol f (hadm f)).2.2.2.1,
      (memLp_fockMeasure_iff hφc).1 (hout f)⟩
  exact hcan.congr_ae .rfl
    ((volume_absolutelyContinuous_fockMeasure hφc).ae_le (hout f).coeFn_toLp).symm

/-- **Proposition 1.4**, third part: this operator is never compact. -/
theorem proposition1_4_not_compact (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ)
    (T : Lp ℂ 2 (rhoFockMeasure φ μ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (rhoFockMeasure φ μ), IsCanonicalSolution φ f (T f)) : ¬ IsCompactOperator T
      := by
  sorry

end WeightedFock
