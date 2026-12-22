/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.Defs
public import AnalysisToolkit

/-!
# The averages of `|x|^ε` over discs of radius one

`avgPow ε x` is the mean of `|x - u|^ε` over `|u| < 1`.  The function `ψ` of Section 3 of the paper
is
`ψ(w) = avgPow ε ((w - ζ) / ρ(ζ))`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The mean of `|x - u|^s` over the unit disc. -/
def avgPow (s : ℝ) (x : ℂ) : ℝ :=
  ⨍ u in ball (0 : ℂ) 1, ‖x - u‖ ^ s

/-- The mean of `|x - u|^ε` is of class `C²`. -/
theorem contDiff_avgPow {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (avgPow ε) := by
  sorry

/-- `∂∂̄` commutes with the average: `∂∂̄ |x|^ε = (ε²/4) |x|^{ε-2}`. -/
theorem ddbar_avgPow {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    ddbar (avgPow ε) x = ε ^ 2 / 4 * avgPow (ε - 2) x := by
  sorry

/-- The derivative of the average, with Hölder's inequality:
`|∂ avgPow ε|² ≤ mean of |∂|x|^ε|² = (ε²/4) mean of |x|^{2ε-2}`. -/
theorem norm_dz_avgPow_sq_le {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    ‖dz (cplx (avgPow ε)) x‖ ^ 2 ≤ ε ^ 2 / 4 * avgPow (2 * ε - 2) x := by
  sorry

/-- The averages of `|x|^{s-2}`, `0 < s ≤ 2`, are largest at the centre, where the value is
`2/s`. -/
theorem avgPow_sub_two_le {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) (x : ℂ) :
    avgPow (s - 2) x ≤ 2 / s := by
  sorry

/-- The averages of `|x|^{s-2}` away from the centre. -/
theorem avgPow_sub_two_le_of_two_le {s : ℝ} (hs2 : s ≤ 2) {x : ℂ} (hx : 2 ≤ ‖x‖) :
    avgPow (s - 2) x ≤ 2 ^ (2 - s) * ‖x‖ ^ (s - 2) := by
  sorry

/-- `avgPow s ≥ 0`. -/
theorem avgPow_nonneg (s : ℝ) (x : ℂ) : 0 ≤ avgPow s x := by
  sorry

/-- **Lemma 3.6**, lower bound: `|x|^ε` is subharmonic. -/
theorem rpow_le_avgPow {ε : ℝ} (hε : 0 < ε) (x : ℂ) : ‖x‖ ^ ε ≤ avgPow ε x := by
  sorry

/-- **Lemma 3.6**, upper bound. -/
theorem avgPow_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℂ) : avgPow ε x ≤ ‖x‖ ^ ε + 1 := by
  sorry

end WeightedFock
