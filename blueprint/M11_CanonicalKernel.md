# M11 CanonicalKernel (Theorem 1.2 for the canonical solution)
**hasKernelBound_canonicalKernel.** Measurability: `StronglyMeasurable.integral_prod_right`. Decrease the exponents (`HasKernelBound.mono`, and `e^{-d^ε} ≤ e·e^{-d^{ε'}}` for `K`) so that `G` and `K` have the same `ε ≤ 1`. By `theorem1_1_phiDist` and `exists_le`, for `z ≠ ζ`
`J = e^{-φ(z)}∫|K(z,ξ)G(ξ,ζ)|e^{-φ(ξ)}dm(ξ) ≤ Cρ(z)⁻¹∫ρ(ξ)⁻¹e^{-d(z,ξ)^ε}|ξ-ζ|⁻¹e^{-d(ξ,ζ)^ε/2}dm(ξ)`.
Split `ℂ` as in the paper with `η = 1/2`: (i) `d(ξ,ζ) ≤ ½d(z,ζ)`, where `d(z,ξ) ≥ ½d(z,ζ)`; (ii) `d(ξ,z) ≤ ½d(z,ζ)`, where `d(ξ,ζ) ≥ ½d(z,ζ)`; (iii) both `> ½d(z,ζ)`. In each region
`e^{-d(z,ξ)^ε}e^{-d(ξ,ζ)^ε/2} ≤ e^{-(1/4)(d(z,ζ)/2)^ε}e^{-d(ξ,ζ)^ε/4}` (one of the two distances is `≥ ½d(z,ζ)`; use half of its exponential, or a quarter). So `J ≤ Cρ(z)⁻¹e^{-c d(z,ζ)^ε}·∫ρ(ξ)⁻¹|ξ-ζ|⁻¹e^{-d(ξ,ζ)^ε/4}dm(ξ)`, and the last integral is bounded by a constant: over
`D(ζ)`, `ρ(ξ)⁻¹ ≤ Cρ(ζ)⁻¹` and `∫_{D(ζ)}|ξ-ζ|⁻¹ = 2πρ(ζ)`; outside, `|ξ-ζ|⁻¹ ≤ ρ(ζ)⁻¹`, `ρ(ξ)⁻¹dm = ρ(ξ)dσ`, `ρ(ξ)e^{-d^ε/4} ≤ Cρ(ζ)e^{-d^ε/8}`, `lemma2_7`. (It is the column integral of M02.) Thus `J ≤ Cρ(z)⁻¹e^{-cd(z,ζ)^ε} ≤ Cρ(z)⁻¹e^{-d(z,ζ)^{ε'}}`, `ε' = ε/2`.
Near, `ρ(z)⁻¹ ≤ |z-ζ|⁻¹`. Add the estimate of `G` (`mono`).

**isCanonicalSolution_kernelOp.** `v = kernelOp φ G f`: `ve^{-φ} ∈ L²` (`eLpNorm_kernelOp_le`, `p=2`), `∂̄v = f` (`f` is admissible by `isAdmissible_of_memLp_mul_massRadius`). `isCanonicalSolution_sub_bergmanProj`: `v - Pv` is canonical. Fubini:
`Pv(z) = ∫K(z,ξ)e^{-2φ(ξ)}∫e^{φ(ξ)-φ(ζ)}G(ξ,ζ)f(ζ)dζdξ = ∫e^{-φ(ζ)}f(ζ)∫K(z,ξ)G(ξ,ζ)e^{-φ(ξ)}dξdζ`; absolute convergence for every `z`: `|K_z|e^{-φ} ∈ L²` and `ξ ↦ ∫|G(ξ,ζ)||f(ζ)|e^{-φ(ζ)}dζ ∈ L²` (Schur, as in `eLpNorm_kernelOp_le`, for `‖G‖` and `‖f‖`).
So `v - Pv = kernelOp φ (canonicalKernel φ K G) f` for almost every `z` (where the integral of `v` converges), and `IsCanonicalSolution` does not change on null sets.

**isCanonicalSolution_kernelOp_of_exists.** Let `f` be admissible with exponent `M`, `v₁ = kernelOp φ G f`.
(a) *Weighted integrability* (w.l.o.g. `M ≥ 0`; for `|ζ| ≤ 1` the whole integral is `≤ Aρ(ζ) ≤ C` by `lintegral_kernel_le`). For `N` large `∫(1+|ξ|)^{-N}‖G(ξ,ζ)‖dm(ξ) ≤ C(1+|ζ|)^{-M}`: on `|ξ| ≥ |ζ|/2`, `(1+|ξ|)^{-N} ≤ C(1+|ζ|)^{-N}` and `∫‖G(ξ,ζ)‖dm(ξ) ≤ Aρ(ζ) ≤ C(1+|ζ|)`; on `|ξ| < |ζ|/2`, `|ξ-ζ| ≥ |ζ|/2` and `e^{-d^ε/2} ≤ C(1+q')^{-N'}`, `q' = |ξ-ζ|/ρ(ζ) ≥ c(1+|ζ|)^{1-β}` for
`|ζ| ≥ 1` (`remark1_five`). So `∫|v₁|e^{-φ}(1+|ξ|)^{-N} < ∞`, also with the absolute values inside. And for every `z`, locally uniformly, `|K(z,ξ)|e^{-φ(ξ)} ≤ C_z(1+|ξ|)^{-N}` (`theorem1_1_phiDist`, `exp_neg_phiDist_le`, `ρ⁻¹ ≤ C(1+|ξ|)^η`).
(b) So `h₁(z) = ∫K(z,ξ)v₁(ξ)e^{-2φ(ξ)}dm(ξ)` converges absolutely, `kernelOp φ (canonicalKernel φ K G) f = v₁ - h₁` a.e. (Fubini), and `∂̄h₁ = 0` weakly: `∫h₁∂̄α = ∫v₁e^{-2φ}(∫K(z,ξ)∂̄α(z)dm(z))dm(ξ) = 0`, `z ↦ K(z,ξ)` being entire. First claim.
(c) Let `v ∈ L²(e^{-2φ})` with `∂̄v = f`; `v₁ - v = h` a.e., `h` entire (Weyl), `∫|h|e^{-φ}(1+|ξ|)^{-N} < ∞` (`N` larger). By `lemma19a` with `p = 1` and `ρ⁻² ≤ C(1+|·|)^{2η}`: `|h(ζ)|e^{-φ(ζ)} ≤ C(1+|ζ|)^{N'}`. *Claim:* `h(z) = ∫K(z,ξ)h(ξ)e^{-2φ(ξ)}` for a.e. `z`. For `R ∈ ℕ` let `χ_R` be the cutoff of
`exists_cutoff` at `0` with `r = 2R`; `f_R = h∂̄χ_R` is bounded with compact support, `χ_Rh ∈ L²(e^{-2φ})` solves `∂̄(χ_Rh) = f_R`. By `isCanonicalSolution_kernelOp`, `isCanonicalSolution_sub_bergmanProj` and uniqueness, `χ_Rh - P(χ_Rh) = kernelOp φ (canonicalKernel φ K G) f_R` a.e. The right side at `z` is at most
`e^{φ(z)}∫_{R≤|ζ|≤2R}‖canonicalKernel(z,ζ)‖(C/R)(1+|ζ|)^{N'}dm(ζ) → 0`, by `hasKernelBound_canonicalKernel` and `exp_neg_phiDist_le`. The left side tends to `h(z) - ∫K(z,ξ)h(ξ)e^{-2φ}` by dominated convergence. Claim proved.
(d) `v₁ - h₁ = (v+h) - (Pv+h) = v - Pv` a.e., canonical by M03.

**theorem1_2.** Convergence: `integrable_kernelOp` for both kernels. `exists_solutionKernel`, `hasKernelBound_canonicalKernel` (the kernel `K` from `existsUnique_isBergmanKernel`), common constants by `HasKernelBound.mono`.

## Implementation notes
Files: `CanonicalKernel/Bound.lean` (the definition of `canonicalKernel`, the column integral, the composition estimate and `hasKernelBound_canonicalKernel`), `CanonicalKernel/Growth.lean` (admissible data, decay of `G` and `K`), `CanonicalKernel/Projection.lean` (Bergman projection of admissible data, `C = G - PG`), `CanonicalKernel.lean` (step (c) and the other frozen theorems).
The composition estimate is `norm_exp_mul_integral_composition_le`; its integrand on one region is `norm_composition_integrand_le`. Step (c) (`ae_eq_bergmanProj`) consists of the identity for one cutoff (`sub_bergmanProj_ae_eq_kernelOp_mul_dbar`), the limit of the projections (`tendsto_bergmanProj_of_dominated`) and the limit of the right side (`tendsto_kernelOp_mul_dbar_cutoff`).
The composition estimate is proved as written, through the three regions (i)-(iii) with `η = 1/2` (region (ii) is taken without (i), so that they are disjoint).
SIMPLIFICATION (same argument, shorter):
* The column integral is obtained from `lintegral_kernel_le` for the kernel `|ξ-ζ|⁻¹e^{-d^{ε/2}}`, not by splitting `ℂ` into `D(ζ)` and its complement.
* SIMPLIFICATION, not used: the splitting of the domain is avoidable. Since `d(z,ζ) ≤ d(z,ξ)+d(ξ,ζ)`, one of the two distances is `≥ d(z,ζ)/2`, so the pointwise inequality `e^{-d(z,ξ)^ε}e^{-d(ξ,ζ)^ε/2} ≤ e^{-(1/4)(d(z,ζ)/2)^ε}e^{-d(ξ,ζ)^ε/4}` holds for every `ξ` and the integral can be estimated at once.
* (a) is proved without the regions `|ξ| ≷ |ζ|/2`: `1+|ζ| ≤ (1+|ξ|)(1+ρ(ζ))(1+|ξ-ζ|/ρ(ζ))`, the last factor being absorbed by the exponential.
* One Fubini lemma (`kernelOp_canonicalKernel_ae`, for admissible `f`) serves both theorems; the Schur argument for absolute convergence is not needed.
* (c) does not use `lemma19a` or a pointwise bound of `h`: the right side is bounded by `(C_z/R)∫|h|e^{-φ}(1+|ζ|)^{-N}`, finite because `h` is admissible. The cutoffs have radius `2(n+1)`.
Names that changed: `one_add_norm_rpow_neg_anti` is replaced by `MMO.appendix_one_add_rpow_neg_le`; `one_add_norm_le_mul_qdist` is split into the private `one_add_norm_le_mul_one_add_dist` and `one_add_dist_le_mul_qdist`. Now private: the three lemmas `exp_mul_exp_le_of_*`, `lintegral_eq_add_three_regions` (in `Bound`), `exists_one_add_massRadius_le` (in `Growth`), `exists_integrable_weight_prod`, `norm_kernelOp_mul_exp_le` (in `Projection`).
