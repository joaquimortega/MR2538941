# M10 SolutionKernel (Theorem 1.2 for `G`)
**memFock_normKernel.** `K(z,w) = conj K(w,z) = K_w(z)` (`conj_symm`), so `k_w = K_w/√K(w,w)`, and `‖K_w‖² = K(w,w) > 0` (`self_eq_integral`, `proposition2_10`).
**norm_normKernel_le.** `theorem1_1_phiDist` and `K(w,w)^{1/2} ≥ ce^{φ(w)}/ρ(w)`. **le_norm_normKernel.** `proposition2_11_lower` for `K(w,z)`, `K(w,w)^{1/2} ≤ Ce^{φ(w)}/ρ(w)`, `ρ(z) ≤ Cρ(w)`: `|k_w(z)| ≥ c e^{φ(z)}/ρ(z) ≥ c'e^{φ(z)}/ρ(w)`.

**exists_solutionKernel.** Let `r ≤ 1` be as in `le_norm_normKernel`. *Centres.* Let `(z_j)` be a dense sequence. For each `ζ` there is `j` with `|ζ-z_j| < rρ(z_j)` (`ρ` is continuous and positive: take `z_j → ζ`). Let `j(ζ)` be the first such `j`, `c(ζ) = z_{j(ζ)}`; it is measurable
(countably many values, each on a Borel set). The sets `{c = z_j}` are a measurable partition subordinate to the covering `{D^r(z_j)}`: it replaces the smooth partition of unity, so no bounded overlap of the covering is needed (NOTEBOOK). Define
`G(z,ζ) = π⁻¹(z-ζ)⁻¹ (k_{c(ζ)}(z)/k_{c(ζ)}(ζ)) e^{φ(ζ)-φ(z)}`. Measurable (`K` is continuous).
*Estimate.* With `c = c(ζ)`: `|k_c(ζ)| ≥ c₀ρ(c)⁻¹e^{φ(ζ)}`, `|k_c(z)| ≤ C₀ρ(z)⁻¹e^{φ(z)}e^{-d(z,c)^ε}`, so `|G| ≤ C|z-ζ|⁻¹(ρ(c)/ρ(z))e^{-d(z,c)^ε} ≤ C|z-ζ|⁻¹e^{-d(z,c)^ε/2}` (`massRadius_rpow_mul_exp_le`). `d(c,ζ) ≤ C₁` (`lemma2_6_near`), `d(z,ζ)^ε ≤ d(z,c)^ε+C₁^ε`; so
`|G| ≤ C|z-ζ|⁻¹e^{-d(z,ζ)^ε/2} ≤ C|z-ζ|⁻¹e^{-d(z,ζ)^{ε/2}}`; `hasKernelBound_of_le`.
*Equation.* `u = kernelOp φ G f` is locally integrable (`integrable_kernelOp`), and `f` too. `e^{φ(z)-φ(ζ)}G(z,ζ) = π⁻¹(z-ζ)⁻¹k_c(z)/k_c(ζ)`. For a test function `α`, by Fubini (first part of `integrable_kernelOp`, `∂̄α` bounded with support in a disc)
`∫u∂̄α = ∫f(ζ)k_c(ζ)⁻¹[π⁻¹∫(z-ζ)⁻¹k_c(z)∂̄α(z)dm(z)]dm(ζ)`. The bracket is `-cauchyTransform(k_c∂̄α)(ζ) = -k_c(ζ)α(ζ)` (`cauchyTransform_mul_dbar`). So `∫u∂̄α = -∫fα`. (The paper omits the factor `-1/π`.)

## Implementation notes

* `r ≤ 1` is not needed: `lemma2_6_near` holds for every `r`, and it gives `d(c, ζ) ≤ C₁ r`.
* `ρ(z) ≤ (1 + r) ρ(w)` in `le_norm_normKernel` is the `1`-Lipschitz property of `ρ`
  (`massRadius_le_add_dist`); no doubling is used there.
* The equation is split into the Pompeiu identity for fixed `ζ` (`integral_localKernel_mul_dbar`)
  and Fubini for a general kernel with `HasKernelBound` (`integral_kernelOp_mul_dbar`).
* NOTEBOOK: the paper omits the factor `-1/π` of the fundamental solution of `∂̄`; the kernel here is
  `π⁻¹ (z - ζ)⁻¹ k_c(z) / k_c(ζ) · e^{φ(ζ) - φ(z)}`, with `c = c(ζ)`.
* NOTEBOOK: a measurable partition subordinate to the covering by the discs `D^r(z_j)` replaces the
  smooth partition of unity; no bounded overlap of the covering is needed.
* The construction is in three private steps: `measurable_localKernel`, `norm_localKernel_le` (the
  estimate at one pair `(z, ζ)`) and the equation (`integral_localKernel_mul_dbar`,
  `integral_kernelOp_mul_dbar`).
* The private `locallyIntegrable_of_isAdmissible` is now the public `IsAdmissible.locallyIntegrable`
  (admissible data are locally integrable); M11 uses it.
