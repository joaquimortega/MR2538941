/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.CanonicalKernel.Projection

/-!
# Theorem 1.2, second part: the kernel of the canonical solution
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The canonical kernel has the estimates of Theorem 1.2. -/
theorem hasKernelBound_canonicalKernel (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ C' ε' : ℝ, 0 < C' ∧ 0 < ε' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ G, HasKernelBound μ C ε G →
        HasKernelBound μ C' ε' (canonicalKernel φ K G) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, -, HK⟩ := theorem1_1_phiDist Cd
  set η := min ε ε₁
  have hη : 0 < η := lt_min hε hε₁
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨C₂, hC₂, HG⟩ := HasKernelBound.exists_le Cd (show 0 < Real.exp 1 * C by positivity) hη
  obtain ⟨A, hA, HA⟩ := exists_lintegral_column_le Cd hη (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨C₃, hC₃, HE⟩ := exists_exp_neg_mul_rpow_le hη2 (half_lt_self hη)
    (show 0 < (1 / 2 : ℝ) ^ η / 4 by positivity)
  set M := Real.exp 1 * C₁ * C₂ * A with hMdef
  have : 0 < M := by positivity
  refine ⟨Real.exp 1 * (Real.exp 1 * C) + M * C₃, η / 2, by positivity, hη2,
    fun φ μ hφ hd K hK G hG ↦ ?_⟩
  have h := hφ.isDoublingMeasure hd
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hGη : HasKernelBound μ (Real.exp 1 * C) η G :=
    hG.mono hC.le hη (min_le_left _ _) le_rfl
  have hGε : HasKernelBound μ (Real.exp 1 * (Real.exp 1 * C)) (η / 2) G :=
    hGη.mono (by positivity) hη2 (half_le_self hη.le) le_rfl
  have hJ : ∀ z ζ, ‖(Real.exp (-φ z) : ℂ) * ∫ ξ, K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)‖ ≤
      M * C₃ * (massRadius μ z)⁻¹ * Real.exp (-phiDist μ z ζ ^ (η / 2)) := by
    intro z ζ
    have hρz := h.massRadius_pos z
    set D := phiDist μ z ζ
    have hD : 0 ≤ D := phiDist_nonneg μ z ζ
    set B := Real.exp (φ z) * (Real.exp 1 * C₁ * C₂) * (massRadius μ z)⁻¹ *
      Real.exp (-(1 / 4 * (D / 2) ^ η)) with hBdef
    have hB : 0 ≤ B := by positivity
    set F : ℂ → ℂ := fun ξ ↦ K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)
    set col : ℂ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ((dist ξ ζ)⁻¹ *
      Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ η)) / min (massRadius μ ξ) (massRadius μ ζ))
    -- the bound on a region where the exponentials can be redistributed
    have region : ∀ S : Set ℂ, MeasurableSet S →
        (∀ ξ ∈ S, Real.exp (-phiDist μ ξ z ^ η) * Real.exp (-(1 / 2 * phiDist μ ξ ζ ^ η)) ≤
          Real.exp (-(1 / 4 * (D / 2) ^ η)) * Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ η))) →
        ∫⁻ ξ in S, ENNReal.ofReal ‖F ξ‖ ≤ ENNReal.ofReal B * ∫⁻ ξ in S, col ξ := by
      intro S hS h3
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (volume.ae_ne ζ)] with ξ hξS hξ
      rw [← ENNReal.ofReal_mul hB]
      refine ENNReal.ofReal_le_ofReal ?_
      have hρξ := h.massRadius_pos ξ
      have hρζ := h.massRadius_pos ζ
      have h3 := h3 ξ hξS
      rw [phiDist_comm μ ξ z] at h3
      set a := phiDist μ z ξ with ha
      set b := phiDist μ ξ ζ
      have ha0 : 0 ≤ a := phiDist_nonneg μ z ξ
      have hexp : Real.exp (-a ^ ε₁) ≤ Real.exp 1 * Real.exp (-a ^ η) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have : a ^ η ≤ 1 + a ^ ε₁ := by
          rcases le_total a 1 with h1 | h1
          · exact (Real.rpow_le_one ha0 h1 hη.le).trans
              (le_add_of_nonneg_right (Real.rpow_nonneg ha0 _))
          · exact (Real.rpow_le_rpow_of_exponent_le h1 (min_le_right _ _)).trans
              (le_add_of_nonneg_left zero_le_one)
        linarith
      have h1 : ‖K z ξ‖ ≤ C₁ * (1 / (massRadius μ z * massRadius μ ξ)) *
          (Real.exp (φ z + φ ξ) * (Real.exp 1 * Real.exp (-a ^ η))) := by
        refine (HK φ μ hφ hd K hK z ξ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← ha, div_eq_mul_inv, ← Real.exp_neg]
        exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      have h2 : ‖G ξ ζ‖ ≤ C₂ * (dist ξ ζ)⁻¹ * Real.exp (-(1 / 2 * b ^ η)) :=
        HG μ h G hGη ξ ζ hξ
      have hmin : (massRadius μ ξ)⁻¹ ≤ (min (massRadius μ ξ) (massRadius μ ζ))⁻¹ :=
        inv_anti₀ (lt_min hρξ hρζ) (min_le_left _ _)
      have hc : Real.exp (φ z + φ ξ) * Real.exp (-φ ξ) = Real.exp (φ z) := by
        rw [← Real.exp_add, add_neg_cancel_right]
      simp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖K z ξ‖ * ‖G ξ ζ‖ * Real.exp (-φ ξ)
          ≤ (C₁ * (1 / (massRadius μ z * massRadius μ ξ)) *
              (Real.exp (φ z + φ ξ) * (Real.exp 1 * Real.exp (-a ^ η)))) *
              (C₂ * (dist ξ ζ)⁻¹ * Real.exp (-(1 / 2 * b ^ η))) * Real.exp (-φ ξ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (Real.exp_pos _).le
        _ = (Real.exp (φ z + φ ξ) * Real.exp (-φ ξ)) * (Real.exp 1 * C₁ * C₂) *
              (massRadius μ z)⁻¹ * ((massRadius μ ξ)⁻¹ * (dist ξ ζ)⁻¹) *
              (Real.exp (-a ^ η) * Real.exp (-(1 / 2 * b ^ η))) := by
            rw [one_div, mul_inv]; ring
        _ ≤ Real.exp (φ z) * (Real.exp 1 * C₁ * C₂) * (massRadius μ z)⁻¹ *
              ((min (massRadius μ ξ) (massRadius μ ζ))⁻¹ * (dist ξ ζ)⁻¹) *
              (Real.exp (-(1 / 4 * (D / 2) ^ η)) * Real.exp (-(1 / 4 * b ^ η))) := by
            rw [hc]
            gcongr
        _ = B * ((dist ξ ζ)⁻¹ * Real.exp (-(1 / 4 * b ^ η)) /
              min (massRadius μ ξ) (massRadius μ ζ)) := by rw [hBdef]; ring
    have hm : ∀ w, MeasurableSet {ξ | phiDist μ ξ w ≤ D / 2} := fun w ↦
      (isClosed_le ((continuous_phiDist h).comp (continuous_id.prodMk continuous_const))
        continuous_const).measurableSet
    have htri : ∀ ξ, D ≤ phiDist μ ξ z + phiDist μ ξ ζ := fun ξ ↦ by
      rw [phiDist_comm μ ξ z]
      exact phiDist_triangle μ z ξ ζ
    -- region (i): `d(ξ, ζ) ≤ D / 2`
    have R1 := region {ξ | phiDist μ ξ ζ ≤ D / 2} (hm ζ) fun ξ hξ ↦
      exp_mul_exp_le_of_near_right hη (phiDist_nonneg μ ξ ζ) hD (htri ξ) hξ
    -- region (ii): `d(ξ, z) ≤ D / 2`
    have R2 := region ({ξ | phiDist μ ξ z ≤ D / 2} \ {ξ | phiDist μ ξ ζ ≤ D / 2})
      ((hm z).diff (hm ζ)) fun ξ hξ ↦
      exp_mul_exp_le_of_near_left hη (phiDist_nonneg μ ξ z) hD (htri ξ) hξ.1
    -- region (iii): both distances are larger than `D / 2`
    have R3 := region ({ξ | phiDist μ ξ ζ ≤ D / 2} ∪ {ξ | phiDist μ ξ z ≤ D / 2})ᶜ
      ((hm ζ).union (hm z)).compl fun ξ hξ ↦
      exp_mul_exp_le_of_far hη (phiDist_nonneg μ ξ ζ) hD (not_le.1 (not_or.1 hξ).2)
    have hI : ‖∫ ξ, F ξ‖ ≤ B * A := by
      refine (norm_integral_le_lintegral_norm _).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
      rw [lintegral_eq_add_three_regions _ (hm ζ) (hm z)]
      refine (add_le_add (add_le_add R1 R2) R3).trans ?_
      rw [← mul_add, ← mul_add, ← lintegral_eq_add_three_regions col (hm ζ) (hm z),
        ENNReal.ofReal_mul hB]
      exact mul_le_mul_right (HA μ h ζ) _
    have hhalf : Real.exp (-(1 / 4 * (D / 2) ^ η)) ≤
        C₃ * Real.exp (-D ^ (η / 2)) := by
      refine le_of_eq_of_le ?_ (HE D hD)
      rw [show D / 2 = 1 / 2 * D by ring, Real.mul_rpow (by norm_num) hD]
      ring_nf
    have hc : Real.exp (-φ z) * Real.exp (φ z) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-φ z) * ‖∫ ξ, K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)‖
        ≤ Real.exp (-φ z) * (B * A) := mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
      _ = (Real.exp (-φ z) * Real.exp (φ z)) * M * (massRadius μ z)⁻¹ *
            Real.exp (-(1 / 4 * (D / 2) ^ η)) := by rw [hBdef, hMdef]; ring
      _ ≤ 1 * M * (massRadius μ z)⁻¹ * (C₃ * Real.exp (-D ^ (η / 2))) := by
          rw [hc]
          gcongr
      _ = M * C₃ * (massRadius μ z)⁻¹ * Real.exp (-D ^ (η / 2)) := by ring
  have hKc := hK.continuous hφc
  refine ⟨?_, fun z ζ hne hdist ↦ ?_, fun z ζ hdist ↦ ?_⟩
  · have hGm : Measurable fun p : ℂ × ℂ ↦ G p.1 p.2 := hG.measurable
    have hec : Continuous fun ξ ↦ (Real.exp (-φ ξ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
    have hint : StronglyMeasurable fun p : ℂ × ℂ ↦
        ∫ ξ, K p.1 ξ * G ξ p.2 * (Real.exp (-φ ξ) : ℂ) := by
      refine StronglyMeasurable.integral_prod_right (ν := volume)
        (f := fun (p : ℂ × ℂ) ξ ↦ K p.1 ξ * G ξ p.2 * (Real.exp (-φ ξ) : ℂ)) ?_
      refine Measurable.stronglyMeasurable ((Measurable.mul ?_ ?_).mul ?_)
      · exact (hKc.comp (by fun_prop : Continuous fun q : (ℂ × ℂ) × ℂ ↦
          (q.1.1, q.2))).measurable
      · exact hGm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      · exact (hec.comp continuous_snd).measurable
    exact hGm.sub ((hec.comp continuous_fst).measurable.mul hint.measurable)
  · have hρz := h.massRadius_pos z
    have h1 := (hJ z ζ).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (phiDist_nonneg μ z ζ) _))))
    have h2 : (massRadius μ z)⁻¹ ≤ (dist z ζ)⁻¹ := inv_anti₀ (dist_pos.2 hne) hdist
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hGε.near z ζ hne hdist)
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  · refine (norm_sub_le _ _).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add (hGε.far z ζ hdist) (hJ z ζ)

/-- `N = M - P M` for data with `f e^{-φ} ρ ∈ L²`: the canonical kernel gives the canonical
solution. -/
theorem isCanonicalSolution_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {f : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume) :
    IsCanonicalSolution φ f (kernelOp φ (canonicalKernel φ K G) f) := by
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hadm : IsAdmissible φ f := isAdmissible_of_memLp_mul_massRadius hφ one_le_two hf
  obtain ⟨A, -, HA⟩ := eLpNorm_kernelOp_le Cd hC hε
  have hv := (HA φ μ hφ hd G hG 2 one_le_two f hf).1
  exact (isCanonicalSolution_sub_bergmanProj hφc hK (hsol f hadm) hv).congr_ae .rfl
    (kernelOp_canonicalKernel_ae hφ hK hC hε hG hadm).symm

/-- An entire admissible function is its own Bergman projection.  This is step (c) of the proof:
cut `h` off, apply the kernel of the canonical solution to `h ∂̄χ`, and let the cutoff grow. -/
private theorem ae_eq_bergmanProj {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (hsol : ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (ha : IsAdmissible φ h) : h =ᵐ[volume] bergmanProj φ K h := by
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨C₀, hC₀, Hχ⟩ := exists_cutoff
  have hr : ∀ n : ℕ, (0 : ℝ) < 2 * (n + 1) := fun n ↦ by positivity
  choose χ hχs hχ01 hχ1 hχsupp hχd using fun n : ℕ ↦ Hχ 0 (2 * (n + 1)) (hr n)
  have hhc : Continuous h := hh.continuous
  have hec : Continuous fun ξ ↦ (Real.exp (-φ ξ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφc.neg)
  have hχc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (cplx (χ n)) := fun n ↦ contDiff_cplx (hχs n)
  have hχK : ∀ n, HasCompactSupport (cplx (χ n)) := by
    intro n
    refine hasCompactSupport_cplx (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) (2 * (n + 1))) ?_)
    exact (subset_tsupport _).trans ((hχsupp n).trans ball_subset_closedBall)
  set u : ℕ → ℂ → ℂ := fun n w ↦ cplx (χ n) w * h w with hu
  set f : ℕ → ℂ → ℂ := fun n w ↦ h w * dbar (cplx (χ n)) w with hf
  have hdc : ∀ n, Continuous (dbar (cplx (χ n))) := fun n ↦
    continuous_dbar ((hχc n).of_le (by exact_mod_cast le_top))
  have hfc : ∀ n, Continuous (f n) := fun n ↦ hhc.mul (hdc n)
  have hfK : ∀ n, HasCompactSupport (f n) := fun n ↦
    (hasCompactSupport_dbar (hχK n)).mul_left
  have huc : ∀ n, Continuous (u n) := fun n ↦ (hχc n).continuous.mul hhc
  have huK : ∀ n, HasCompactSupport (u n) := fun n ↦ (hχK n).mul_right
  have hweak : ∀ n, IsWeakDbarSol univ (u n) (f n) := by
    intro n
    have h1 : ContDiff ℝ 1 (u n) := ((hχc n).of_le (by exact_mod_cast le_top)).mul
      ((hh.differentiableOn.contDiffOn (n := 1) isOpen_univ).restrict_scalars ℝ
        |> contDiffOn_univ.1)
    refine (isWeakDbarSol_of_contDiffOn isOpen_univ h1.contDiffOn).congr MeasurableSet.univ
      (eqOn_refl _ _) fun w _ ↦ ?_
    have d1 : DifferentiableAt ℝ (cplx (χ n)) w := (hχc n).differentiable (by simp) w
    have d2 : DifferentiableAt ℝ h w := (hh w).restrictScalars ℝ
    have e : u n = fun w ↦ cplx (χ n) w * h w := rfl
    rw [e, dbar_mul d1 d2, dbar_eq_zero_of_differentiableAt (hh w)]
    ring
  have heq : ∀ n, (fun z ↦ u n z - bergmanProj φ K (u n) z) =ᵐ[volume]
      kernelOp φ (canonicalKernel φ K G) (f n) := by
    intro n
    have hfL : MemLp (fun z ↦ f n z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) 2 volume :=
      ((hfc n).mul (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp hφc.neg).mul
        (continuous_massRadius_any μ)))).memLp_of_hasCompactSupport (hfK n).mul_right
    have huL : MemLp (fun z ↦ u n z * (Real.exp (-φ z) : ℂ)) 2 volume :=
      ((huc n).mul hec).memLp_of_hasCompactSupport (huK n).mul_right
    exact (isCanonicalSolution_sub_bergmanProj hφc hK (hweak n) huL).ae_eq hφc
      (isCanonicalSolution_kernelOp hφ hK hC hε hG hsol hfL)
  have hχev : ∀ w : ℂ, ∀ᶠ n : ℕ in atTop, u n w = h w := by
    intro w
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖w‖] with n hn
    have h1 : χ n w = 1 := by
      refine hχ1 n w (mem_ball_zero_iff.2 ?_)
      linarith
    simp [hu, h1]
  have hdom : ∀ n w, ‖u n w‖ ≤ ‖h w‖ := by
    intro n w
    rw [hu]
    simp only [cplx_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ01 n w).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 n w).2
  obtain ⟨C', ε', hC', hε', HC⟩ := hasKernelBound_canonicalKernel Cd hC hε
  have hCk := HC φ μ hφ hd K hK G hG
  obtain ⟨N, hN, Hint⟩ := ha.exists_integrable hφc
  obtain ⟨C₃, hC₃, H₃⟩ := exp_neg_phiDist_le Cd hε' one_pos N
  filter_upwards [ae_all_iff.2 heq] with z hz
  have hρz := hμ.massRadius_pos z
  have hP : Tendsto (fun n ↦ bergmanProj φ K (u n) z) atTop (𝓝 (bergmanProj φ K h z)) := by
    have hKc : Continuous fun ξ ↦ K z ξ :=
      (hK.continuous hφc).comp (continuous_const.prodMk continuous_id)
    have he2 : Continuous fun ξ ↦ (Real.exp (-2 * φ ξ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hφc))
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖K z ξ * h ξ * (Real.exp (-2 * φ ξ) : ℂ)‖)
      (fun n ↦ ((hKc.mul (huc n)).mul he2).aestronglyMeasurable)
      (integrable_bergmanProj hφ hK ha z).norm (fun n ↦ .of_forall fun ξ ↦ ?_)
      (.of_forall fun ξ ↦ ?_)
    · simp only [norm_mul]
      gcongr
      exact hdom n ξ
    · exact tendsto_const_nhds.congr' ((hχev ξ).mono fun n hn ↦ by simp only [hn])
  have hL : Tendsto (fun n ↦ u n z - bergmanProj φ K (u n) z) atTop
      (𝓝 (h z - bergmanProj φ K h z)) :=
    (tendsto_const_nhds.congr' ((hχev z).mono fun n hn ↦ hn.symm)).sub hP
  have hR : Tendsto (fun n ↦ u n z - bergmanProj φ K (u n) z) atTop (𝓝 0) := by
    set D : ℝ := Real.exp (φ z) * C' * (massRadius μ z)⁻¹ * C₃ *
      ((1 + ‖z‖) * (1 + massRadius μ z)) ^ N * Real.sqrt C₀ with hD
    set I : ℝ := ∫ ζ, ‖h ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-N) with hI
    have : 0 ≤ D := by positivity
    have hlim : Tendsto (fun n : ℕ ↦ D * I * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D * I)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖z‖ + massRadius μ z)]
      with n hn
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have key : ∀ ζ, ‖(Real.exp (φ z - φ ζ) : ℂ) * canonicalKernel φ K G z ζ * f n ζ‖ ≤
        D * (1 / ((n : ℝ) + 1)) * (‖h ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-N)) := by
      intro ζ
      by_cases h0 : dbar (cplx (χ n)) ζ = 0
      · simp only [hf, h0, mul_zero, norm_zero]
        positivity
      have hζ : (n : ℝ) + 1 ≤ ‖ζ‖ := by
        by_contra hlt
        refine h0 ?_
        have hmem : ζ ∈ ball (0 : ℂ) (n + 1) := mem_ball_zero_iff.2 (not_le.1 hlt)
        have hone : cplx (χ n) =ᶠ[𝓝 ζ] fun _ ↦ 1 := by
          filter_upwards [isOpen_ball.mem_nhds hmem] with w hw
          have : χ n w = 1 := hχ1 n w (by rwa [mul_div_cancel_left₀ _ two_ne_zero])
          simp [this]
        simp [dbar, hone.fderiv_eq]
      have hfar : massRadius μ z ≤ dist z ζ := by
        have : ‖ζ‖ ≤ ‖z‖ + dist z ζ := by
          rw [dist_comm, dist_eq_norm]
          exact norm_le_norm_add_norm_sub' ζ z
        linarith
      have h1 : ‖canonicalKernel φ K G z ζ‖ ≤ C' * (massRadius μ z)⁻¹ *
          (C₃ * (((1 + ‖z‖) * (1 + massRadius μ z)) ^ N * (1 + ‖ζ‖) ^ (-N))) := by
        refine (hCk.far z ζ hfar).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have h2 := (H₃ μ hμ z ζ).1
        rw [one_mul] at h2
        exact h2.trans
          (mul_le_mul_of_nonneg_left (one_add_qdist_rpow_neg_le hμ z ζ hN) hC₃.le)
      have h3 : ‖dbar (cplx (χ n)) ζ‖ ≤ Real.sqrt C₀ * (1 / ((n : ℝ) + 1)) := by
        have h4 : ‖dbar (cplx (χ n)) ζ‖ ^ 2 ≤ (Real.sqrt C₀ * (1 / ((n : ℝ) + 1))) ^ 2 := by
          refine (hχd n ζ).trans ?_
          rw [mul_pow (Real.sqrt C₀), Real.sq_sqrt hC₀.le, one_div, inv_pow, ← div_eq_mul_inv]
          refine div_le_div₀ hC₀.le (mul_le_of_le_one_right hC₀.le (hχ01 n ζ).2)
            (by positivity) ?_
          exact pow_le_pow_left₀ hn1.le (by linarith) 2
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h4
      have e : Real.exp (φ z - φ ζ) = Real.exp (φ z) * Real.exp (-φ ζ) := by
        rw [sub_eq_add_neg, Real.exp_add]
      simp only [hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [e]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) (by positivity)
        (by positivity)).trans_eq ?_
      rw [hD]
      ring
    rw [hz n]
    refine (norm_integral_le_of_norm_le ((Hint N le_rfl).const_mul _)
      (.of_forall key)).trans_eq ?_
    rw [integral_const_mul, ← hI]
    ring
  exact sub_eq_zero.1 (tendsto_nhds_unique hL hR)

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
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hv₁ := isAdmissible_kernelOp hφ hC hε hG hf
  have hae := kernelOp_canonicalKernel_ae hφ hK hC hε hG hf
  set v₁ := kernelOp φ G f
  have hsol₁ : IsWeakDbarSol univ v₁ f := hsol f hf
  refine ⟨?_, fun ⟨v, hv, hv2⟩ ↦ ?_⟩
  · have h1 := hsol₁.sub (isWeakDbarSol_bergmanProj hφ hK hv₁)
    rw [sub_zero] at h1
    exact h1.congr_ae (ae_restrict_of_ae hae.symm) .rfl
  · have hvadm : IsAdmissible φ v := isAdmissible_of_memLp one_le_two hv2
    have h0 := hsol₁.sub hv
    rw [sub_self] at h0
    obtain ⟨H, hH, hHae⟩ := h0.exists_differentiableOn_ae_eq isOpen_univ
    rw [Measure.restrict_univ] at hHae
    have hHd : Differentiable ℂ H := differentiableOn_univ.1 hH
    have hHadm : IsAdmissible φ H := (hv₁.sub hφc hvadm).congr_ae hHae
    have hrep := ae_eq_bergmanProj hφ hK hC hε hG hsol hHd hHadm
    have hP : ∀ z, bergmanProj φ K v₁ z = bergmanProj φ K v z + bergmanProj φ K H z := by
      intro z
      rw [bergmanProj, bergmanProj, bergmanProj, ← integral_add
        (integrable_bergmanProj hφ hK hvadm z) (integrable_bergmanProj hφ hK hHadm z)]
      refine integral_congr_ae (hHae.mono fun ξ hξ ↦ ?_)
      have e : v₁ ξ = v ξ + H ξ := by
        rw [← hξ, Pi.sub_apply, add_sub_cancel]
      simp only [e]
      ring
    refine (isCanonicalSolution_sub_bergmanProj hφc hK hv hv2).congr_ae .rfl ?_
    filter_upwards [hae, hHae, hrep] with z h1 h2 h3
    rw [h1, hP, ← h3, ← h2, Pi.sub_apply]
    ring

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
  obtain ⟨C, ε, hC, hε, -, HG⟩ := exists_solutionKernel Cd
  obtain ⟨C', ε', hC', hε', HC⟩ := hasKernelBound_canonicalKernel Cd hC hε
  have hm : 0 < min ε ε' := lt_min hε hε'
  refine ⟨Real.exp 1 * max C C', min ε ε', mul_pos (Real.exp_pos _) (lt_max_of_lt_left hC), hm,
    fun φ μ hφ hd ↦ ?_⟩
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφc
  obtain ⟨G, hG, hsol⟩ := HG φ μ hφ hd
  have hCφ := HC φ μ hφ hd K hK G hG
  have hG' : HasKernelBound μ (Real.exp 1 * max C C') (min ε ε') G :=
    hG.mono hC.le hm (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
  have hCφ' : HasKernelBound μ (Real.exp 1 * max C C') (min ε ε') (canonicalKernel φ K G) :=
    hCφ.mono hC'.le hm (min_le_right _ _)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
  refine ⟨G, canonicalKernel φ K G, hG', hCφ', fun f hf ↦ ?_⟩
  have h := isCanonicalSolution_kernelOp_of_exists hφ hK hC hε hG hsol hf
  exact ⟨(integrable_kernelOp hφ hm hG' hf).2.1, (integrable_kernelOp hφ hm hCφ' hf).2.1,
    hsol f hf, h.1, h.2⟩

end WeightedFock
