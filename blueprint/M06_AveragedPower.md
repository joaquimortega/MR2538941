# M06 AveragedPower (the averages of `|x|^ε`; Lemma 3.6)
`m(D(0,1)) = π`, so `avgPow s x = π⁻¹∫_{|u|<1}|x-u|^s dm(u) = π⁻¹∫_{D(x,1)}|y|^s dm(y)` (`y = x-u`). For `s > -2`, `|y|^s` is locally integrable (toolkit, polar coordinates).

**General lemma (average).** Let `h : ℂ → F`, `h' : ℂ → (ℂ →L[ℝ] F)` be locally integrable and let `h_n` be `C¹` with `h_n → h`, `Dh_n → h'` in `L¹` on every disc. Then `H(x) = ∫_{D(0,1)}h(x-u)dm(u)` is `C¹` and
`DH(x) = ∫_{D(0,1)}h'(x-u)dm(u)`. *Proof.* `H_n(x) = ∫_{D(0,1)}h_n(x-u)du` is `C¹` with `DH_n(x) = ∫Dh_n(x-u)du` (differentiation under the integral over a bounded set). For `|x| ≤ R`,
`‖H_n(x)-H(x)‖ ≤ ∫_{D(0,R+1)}‖h_n-h‖ → 0`, uniformly, and the same for the derivatives. `hasFDerivAt_of_tendstoLocallyUniformlyOn`; the limit of the continuous functions `DH_n` is continuous.

**contDiff_avgPow.** Let `h_n(y) = (|y|²+1/n²)^{ε/2}`, `C^∞`. With `t = |y|²+1/n²`: `Dh_n(y)v = ε t^{ε/2-1}⟨y,v⟩`, `D²h_n(y)(v,w) = ε t^{ε/2-1}⟨v,w⟩ + ε(ε-2)t^{ε/2-2}⟨y,v⟩⟨y,w⟩`. For `y ≠ 0` they converge to the same formulas with `t=|y|²`.
Domination on `|y| ≤ R`: `h_n ≤ (R²+1)^{ε/2}`; for `0<ε≤2`, `|Dh_n| ≤ ε t^{ε/2-1/2} ≤ ε(|y|^{ε-1} + C_R)`, `|D²h_n| ≤ C_ε t^{ε/2-1} ≤ C_ε|y|^{ε-2}`; for `ε > 2` everything is bounded. Since `ε-2 > -2` these are
integrable, and dominated convergence gives the `L¹` convergence. The general lemma for `(h_n, Dh_n)` and then for `(Dh_n, D²h_n)` gives `C²`, with derivatives the averages of the pointwise derivatives. (The paper uses `ψ ∈ C²` without saying it; NOTEBOOK.)

**ddbar_avgPow, norm_dz_avgPow_sq_le.** For `y ≠ 0`, `∂|y|^ε = (ε/2)|y|^{ε-2}ȳ`, `Δ|y|^ε = ε²|y|^{ε-2}`: take the traces in the formulas `D, D²`. Then `|∂avg|² ≤ (mean of (ε/2)|y|^{ε-1})² ≤ (ε²/4) mean of |y|^{2ε-2}` by Cauchy-Schwarz.

**avgPow_sub_two_le.** `g(y) = |y|^{s-2}` is radially decreasing: on `D(x,1) \ D(0,1)`, `g ≤ 1`; on `D(0,1) \ D(x,1)`, `g ≥ 1` (except `y = 0`); these sets have equal measure. So `∫_{D(x,1)}g ≤ ∫_{D(0,1)}g = 2π/s`.
**avgPow_sub_two_le_of_two_le.** `|x-u| ≥ |x|-1 ≥ |x|/2` and `s-2 ≤ 0`. **avgPow_nonneg.** Clear.

**rpow_le_avgPow.** `h_n` is smooth and `Δh_n = ε²t^{ε/2-1} + ε(2-ε)n⁻²t^{ε/2-2} ≥ 0` for `ε ≤ 2`; in general `Δh_n = 2εt^{ε/2-1}+ε(ε-2)t^{ε/2-2}|y|² ≥ 0`. `le_setAverage_ball_of_laplacian_nonneg` (Tau Ceti) and `n → ∞`.
**avgPow_le.** `|x-u|^ε ≤ |x|^ε+|u|^ε ≤ |x|^ε+1` (`Real.rpow_add_le_add_rpow`). (The paper uses Green's formula and a lemma of [MMO03]; the subadditivity is enough. NOTEBOOK, simplification.)

## Implementation notes

* The approximations of `|y|^ε` and of its derivatives are one family with a parameter `a ≥ 0`,
  `t = |y|² + a`; `a = 0` is the limit, and `a = 1/(n+1)` (not `1/n²`) gives the approximants.
* One domination, `t^p ≤ |y|^{2p} + (R²+1)^p` for `y ≠ 0`, `|y| ≤ R`, `0 ≤ a ≤ 1`, serves all `ε > 0`
  without cases `ε ≤ 2`, `ε > 2`. The first derivative is bounded by `εR t^{ε/2-1}`, so the only
  singularity used for it is `|y|^{ε-2}`.
* The general lemma on averages is `hasFDerivAt_setIntegral_ball_comp_sub` in
  `WeightedFock/AverageDeriv.lean`.
* `avgPow_sub_two_le`: compares the integrals of `g - 1` over the two discs through their indicators,
  instead of subtracting the measures of the set differences.
* `rpow_le_avgPow`: uses `Δh = 2εt^{ε/2-1} + ε(ε-2)t^{ε/2-2}|y|² ≥ 0`, valid for all `ε > 0`.
* SIMPLIFICATION (not formalized): `rpow_le_avgPow` should follow from the toolkit's sub-mean-value
  inequality on discs for `‖g‖^p`, with `g = id`.
* NOTEBOOK: the paper uses `ψ ∈ C²` without proof.
* NOTEBOOK: the paper proves the upper bound of Lemma 3.6 with Green's formula and a lemma of [MMO03];
  the subadditivity of `t ↦ t^ε` is enough.
* The squared mean is bounded by the mean of the square through Jensen's inequality
  (`ConvexOn.map_average_le`) for `t ↦ t²`. The bound `‖∂u‖ ≤ ½‖Du‖` for real `u` is a separate
  private lemma, `norm_dz_cplx_le`.
* The nested space `ℂ →L[ℝ] ℂ →L[ℝ] ℝ` of the second derivatives gets two local instances
  (`NormedAddCommGroup`, `NormedSpace ℝ`), which instance search does not find by itself.
