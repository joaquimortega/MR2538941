/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Metric
public import MarcoMassanedaOrtega.Integrals
public import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Integrals of `exp(-d_φ^ε)` (Lemma 2.7) and of the solution kernels
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `exp(-c d_φ^ε)` decays faster than any power of `1 + |z - ζ|/ρ(z)`, and also of
`1 + |z - ζ|/ρ(ζ)`. -/
theorem exp_neg_phiDist_le (Cd : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (m : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      Real.exp (-(c * phiDist μ z ζ ^ ε)) ≤ C * (1 + qdist μ z ζ) ^ (-m) ∧
        Real.exp (-(c * phiDist μ z ζ ^ ε)) ≤ C * (1 + qdist μ ζ z) ^ (-m) := by
  sorry

/-- A power of `ρ` can be moved from one point to the other at the cost of half of the exponent of
the exponential. -/
theorem massRadius_rpow_mul_exp_le (Cd : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      massRadius μ ζ ^ s * Real.exp (-(c * phiDist μ z ζ ^ ε)) ≤
        C * massRadius μ z ^ s * Real.exp (-(c / 2 * phiDist μ z ζ ^ ε)) := by
  sorry

/-- **Lemma 2.7**, for `dμ` and for `dσ = ρ⁻² dm`. -/
theorem lemma2_7 (Cd : ℝ≥0) {ε c k : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) ∧
        ∫⁻ z, ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂sigmaMeasure μ ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) := by
  sorry

/-- The tail of the integral of Lemma 2.7 for `σ` is small, uniformly. -/
theorem lemma2_7_tail (Cd : ℝ≥0) {ε c k η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k)
    (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ z in (rhoBall μ ζ R)ᶜ,
          ENNReal.ofReal (dist z ζ ^ k * Real.exp (-(c * phiDist μ z ζ ^ ε))) ∂sigmaMeasure μ ≤
        ENNReal.ofReal (η * massRadius μ ζ ^ k) := by
  sorry

/-- `∫_{D(a, r)} dm(ζ) / |z - ζ| ≤ 2πr` for every `z`; equality for `z = a`. -/
theorem lintegral_ball_inv_dist_le (z a : ℂ) (r : ℝ) :
    ∫⁻ ζ in ball a r, ENNReal.ofReal (dist z ζ)⁻¹ ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  sorry

/-- The estimate of Theorem 1.2 in one line: `|G(z, ζ)| ≤ C |z - ζ|⁻¹ exp(-d_φ(z, ζ)^ε)` off the
diagonal implies `HasKernelBound` with the same constants. -/
theorem hasKernelBound_of_le {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) {C ε : ℝ}
    (hC : 0 ≤ C) {G : ℂ → ℂ → ℂ} (hG : Measurable (Function.uncurry G))
    (hle : ∀ z ζ, z ≠ ζ → ‖G z ζ‖ ≤ C * (dist z ζ)⁻¹ * Real.exp (-phiDist μ z ζ ^ ε)) :
    HasKernelBound μ C ε G := by
  sorry

/-- Conversely, `HasKernelBound` implies the estimate in one line, which is symmetric in `z`, `ζ`,
with half of the exponential. -/
theorem HasKernelBound.exists_le (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ G : ℂ → ℂ → ℂ,
      HasKernelBound μ C ε G → ∀ z ζ, z ≠ ζ →
        ‖G z ζ‖ ≤ C' * (dist z ζ)⁻¹ * Real.exp (-(1 / 2 * phiDist μ z ζ ^ ε)) := by
  sorry

/-- `exp(-c d^ε) ≤ C exp(-d^ε')` for `ε' < ε`. -/
theorem exists_exp_neg_mul_rpow_le {ε ε' c : ℝ} (hε' : 0 < ε') (h : ε' < ε) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 ≤ d → Real.exp (-(c * d ^ ε)) ≤ C * Real.exp (-d ^ ε') := by
  sorry

/-- The estimate of Theorem 1.2 holds also with a smaller exponent. -/
theorem HasKernelBound.mono {μ : Measure ℂ} {C C' ε ε' : ℝ} {G : ℂ → ℂ → ℂ} (hC : 0 ≤ C)
    (h : HasKernelBound μ C ε G) (hε' : 0 < ε') (hε : ε' ≤ ε) (hC' : Real.exp 1 * C ≤ C') :
    HasKernelBound μ C' ε' G := by
  sorry

/-- The integrals in each variable of a solution kernel, divided by `ρ(z)` or by `ρ(ζ)`: the
hypotheses of Schur's test. -/
theorem lintegral_kernel_le (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ G : ℂ → ℂ → ℂ,
      HasKernelBound μ C ε G →
        (∀ z, ∫⁻ ζ, ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) ≤
          ENNReal.ofReal A) ∧
          ∀ ζ, ∫⁻ z, ENNReal.ofReal (‖G z ζ‖ / min (massRadius μ z) (massRadius μ ζ)) ≤
            ENNReal.ofReal A := by
  sorry

/-- **The `L^p` estimate for the solution kernels**, `1 ≤ p ≤ ∞`:
`‖e^{-φ} ∫ e^{φ - φ(ζ)} G f‖_p ≤ A ‖f e^{-φ} ρ‖_p`. -/
theorem eLpNorm_kernelOp_le (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ G : ℂ → ℂ → ℂ, HasKernelBound μ C ε G → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℂ → ℂ,
        MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume →
          MemLp (fun z ↦ kernelOp φ G f z * (Real.exp (-φ z) : ℂ)) p volume ∧
            eLpNorm (fun z ↦ kernelOp φ G f z * (Real.exp (-φ z) : ℂ)) p volume ≤
              ENNReal.ofReal A *
                eLpNorm (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume := by
  sorry

/-- If `f e^{-φ} ∈ L^p` for some `1 ≤ p ≤ ∞` then `f` is admissible. -/
theorem isAdmissible_of_memLp {φ : ℂ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * (Real.exp (-φ z) : ℂ)) p volume) : IsAdmissible φ f := by
  sorry

/-- If `f e^{-φ} ρ ∈ L^p` for some `1 ≤ p ≤ ∞` then `f` is admissible. -/
theorem isAdmissible_of_memLp_mul_massRadius {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℂ → ℂ}
    (hf : MemLp (fun z ↦ f z * ((Real.exp (-φ z) * massRadius μ z : ℝ) : ℂ)) p volume) :
    IsAdmissible φ f := by
  sorry

/-- For admissible data the integral that defines `kernelOp` converges for almost every `z`, and
`kernelOp φ G f` is locally integrable, with absolute convergence of the double integral on
bounded sets. -/
theorem integrable_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {C ε : ℝ}
    (hε : 0 < ε) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G) {f : ℂ → ℂ}
    (hf : IsAdmissible φ f) :
    (∀ R : ℝ, Integrable (fun p : ℂ × ℂ ↦ (Real.exp (φ p.1 - φ p.2) : ℂ) * G p.1 p.2 * f p.2)
        ((volume.restrict (ball 0 R)).prod volume)) ∧
      (∀ᵐ z, Integrable fun ζ ↦ (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ) ∧
        LocallyIntegrable (kernelOp φ G f) volume := by
  sorry

end WeightedFock
