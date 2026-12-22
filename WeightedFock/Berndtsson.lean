/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.BergmanSpace
public import AnalysisToolkit

/-!
# The theorems of Hörmander and Berndtsson (Theorems 3.4 and 3.5)

Theorem 3.5 is false as printed: for weights `e^{-2φ}` one has `∂̄(v₀ e^{2ψ}) =
e^{2ψ}(∂̄v₀ + 2 v₀ ∂̄ψ)`, so the condition is `4 A |∂ψ|² ≤ a² m` with `a < 1`, where `A` is the
constant
in the estimate (13).  Moreover the proof needs `v₀ e^ψ ∈ L²(e^{-2φ})`, which is not known when `ψ`
is
unbounded; this gap is filled by truncation.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- **Berndtsson's theorem** (Theorem 3.5, corrected), for bounded `ψ`.  If the equation `∂̄v = g`
can be solved with `∫ |v|² e^{-2φ-2ψ} ≤ A ∫ |g|² m⁻¹ e^{-2φ-2ψ}` and `4 A |∂ψ|² ≤ a² m` with `a <
1`,
then `∫ |v₀|² e^{-2φ+2ψ} ≤ A (1 - a)⁻² ∫ |∂̄v₀|² m⁻¹ e^{-2φ+2ψ}` for every `v₀ ∈ L²(e^{-2φ})` which
is
orthogonal to `F²_φ`. -/
theorem berndtsson_of_bounded {φ ψ m : ℂ → ℝ} (hφ : Continuous φ) (hψ : ContDiff ℝ 1 ψ)
    {B : ℝ} (hB : ∀ z, |ψ z| ≤ B) (hm : Continuous m) (hm0 : ∀ z, 0 < m z) {A a : ℝ} (hA : 0 < A)
    (ha : 0 ≤ a) (ha1 : a < 1) (hgrad : ∀ z, 4 * A * ‖dz (cplx ψ) z‖ ^ 2 ≤ a ^ 2 * m z)
    (hsol : ∀ g : ℂ → ℂ, AEStronglyMeasurable g volume →
      ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 / m z * Real.exp (-2 * φ z - 2 * ψ z)) < ∞ →
        ∃ v : ℂ → ℂ, IsWeakDbarSol univ v g ∧
          ∫⁻ z, ENNReal.ofReal (‖v z‖ ^ 2 * Real.exp (-2 * φ z - 2 * ψ z)) ≤
            ENNReal.ofReal A *
              ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ 2 / m z * Real.exp (-2 * φ z - 2 * ψ z)))
    {v₀ : ℂ → ℂ} (hv₀ : ContDiff ℝ 1 v₀)
    (hv₀2 : MemLp (fun z ↦ v₀ z * (Real.exp (-φ z) : ℂ)) 2 volume)
    (horth : ∀ h, MemFock φ 2 h → ∫ z, v₀ z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0) :
    ∫⁻ z, ENNReal.ofReal (‖v₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z)) ≤
      ENNReal.ofReal (A / (1 - a) ^ 2) *
        ∫⁻ z, ENNReal.ofReal (‖dbar v₀ z‖ ^ 2 / m z * Real.exp (-2 * φ z + 2 * ψ z)) := by
  sorry

/-- The form of Theorem 3.5 that is used: `ψ ≥ 0` is subharmonic of class `C²`, perhaps unbounded,
`Φ` is a regular weight with `|φ - Φ| ≤ B`, and `16 e^{4B} |∂ψ|² ≤ ∂∂̄Φ`. -/
theorem berndtsson {φ Φ ψ : ℂ → ℝ} (hφ : Continuous φ) (hΦ : ContDiff ℝ 2 Φ)
    (hψ : ContDiff ℝ 2 ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψs : ∀ z, 0 ≤ ddbar ψ z) {B : ℝ}
    (hB : ∀ z, |φ z - Φ z| ≤ B) (hΦ0 : ∀ z, 0 < ddbar Φ z)
    (hgrad : ∀ z, 16 * Real.exp (4 * B) * ‖dz (cplx ψ) z‖ ^ 2 ≤ ddbar Φ z)
    {v₀ : ℂ → ℂ} (hv₀ : ContDiff ℝ 1 v₀)
    (hv₀2 : MemLp (fun z ↦ v₀ z * (Real.exp (-φ z) : ℂ)) 2 volume)
    (horth : ∀ h, MemFock φ 2 h → ∫ z, v₀ z * conj (h z) * (Real.exp (-2 * φ z) : ℂ) = 0) :
    ∫⁻ z, ENNReal.ofReal (‖v₀ z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z)) ≤
      ENNReal.ofReal (4 * Real.exp (4 * B)) *
        ∫⁻ z, ENNReal.ofReal (‖dbar v₀ z‖ ^ 2 / ddbar Φ z * Real.exp (-2 * φ z + 2 * ψ z)) := by
  sorry

end WeightedFock
