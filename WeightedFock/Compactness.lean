/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.TestFunctions
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.HilbertSchmidt

/-!
# Theorem 1.3: compactness of the canonical solution operator
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- If the canonical solution operator is bounded on `L²(e^{-2φ})` then `ρ` is bounded. -/
theorem massRadius_bounded_of_bounded {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) : ∃ B : ℝ, ∀ z, massRadius μ
      z ≤ B := by
  sorry

/-- If `ρ` is bounded, a kernel with the estimates of Theorem 1.2 defines a bounded operator on
`L²(e^{-2φ})`. -/
theorem exists_clm_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) {B : ℝ}
    (hB : ∀ z, massRadius μ z ≤ B) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G) :
    ∃ M : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
      ∀ f, (M f : ℂ → ℂ) =ᵐ[volume] kernelOp φ G f := by
  sorry

/-- If `ρ → 0` at infinity, the operator is compact: it is the limit of the Hilbert–Schmidt
operators with kernel `χ_{|z| < R} χ_{δ < d_φ(z, ζ)} G(z, ζ)`. -/
theorem isCompactOperator_of_kernelOp {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (hρ : Tendsto (massRadius μ) (cocompact ℂ) (𝓝 0)) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G)
    (M : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hM : ∀ f, (M f : ℂ → ℂ) =ᵐ[volume] kernelOp φ G f) : IsCompactOperator M := by
  sorry

/-- The canonical solution operator is bounded on `L²(e^{-2φ})` if and only if `ρ` is bounded. -/
theorem bounded_canonicalOperator_iff (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    (∃ T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) ↔ ∃ B : ℝ, ∀ z, massRadius μ z
          ≤ B := by
  sorry

/-- If the canonical solution operator is bounded then the condition (1) of Christ holds:
`inf_z μ(D(z, 1)) > 0`. -/
theorem exists_le_measure_ball_of_bounded {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ))
    (hT : ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ENNReal.ofReal c ≤ μ (ball z 1) := by
  sorry

/-- **Theorem 1.3.**  The canonical solution operator is a bounded compact operator from
`L²(e^{-2φ})` to itself if and only if `ρ(z) → 0` when `|z| → ∞`. -/
theorem theorem1_3 (φ : ℂ → ℝ) (μ : Measure ℂ) (hφ : IsDoublingWeight φ μ) :
    (∃ T : Lp ℂ 2 (fockMeasure φ) →L[ℂ] Lp ℂ 2 (fockMeasure φ),
        IsCompactOperator T ∧ ∀ f : Lp ℂ 2 (fockMeasure φ), IsCanonicalSolution φ f (T f)) ↔
      Tendsto (massRadius μ) (cocompact ℂ) (𝓝 0) := by
  sorry

end WeightedFock
