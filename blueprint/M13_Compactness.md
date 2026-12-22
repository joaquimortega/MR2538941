# M13 Compactness (Theorem 1.3)
`ν = fockMeasure φ`; `ν` and `m` have the same null sets; `Lp ℂ 2 ν` is `{f : fe^{-φ} ∈ L²(m)}` with the same norm (dictionary of M03).
**massRadius_bounded_of_bounded.** `f_w = [k_w] ∈ L²(ν)`, `‖f_w‖ = 1`. `T f_w` is canonical for `f_w = k_w` a.e. (`IsWeakDbarSol.congr_ae`), so `T f_w = u_w` a.e.; `C⁻¹ρ(w) ≤ ‖u_w‖ ≤ ‖T‖`.

**exists_clm_kernelOp.** `eLpNorm_kernelOp_le` with `p=2`: `‖kernelOp φ G f‖ ≤ A‖fe^{-φ}ρ‖₂ ≤ AB‖f‖`. Linear a.e. by `integrable_kernelOp`. `LinearMap.mkContinuous`.

**isCompactOperator_of_kernelOp.** `ρ` is continuous and tends to `0`, so `ρ ≤ B`. For `0<δ≤δ₀`, `R>0` let `H = χ_{|z|<R}χ_{d(z,ζ)>δ}G`, `G₁ = χ_{d≤δ}G`, `G₂ = χ_{|z|≥R}χ_{d>δ}G`: `G = H+G₁+G₂`.
*`H` is Hilbert-Schmidt.* The operator with kernel `H` on `L²(ν)` is `integralOperatorL2` of `h(z,ζ) = e^{φ(z)+φ(ζ)}H(z,ζ)`: `∫h f dν = ∫e^{φ(z)-φ(ζ)}Hf dm`. `∬|h|²dνdν = ∬|H|²dmdm`. If `d(z,ζ) > δ` then `|z-ζ| ≥ c_δρ(z)` (`lemma2_6_near`), so `|G|² ≤ C_δρ(z)⁻²e^{-d^ε}` and
`∫|H|²dm(ζ) ≤ C_δρ(z)⁻²∫ρ(ζ)²e^{-d^ε}dσ(ζ) ≤ C_δ` for `|z|<R`: finite. `isCompactOperator_integralOperatorL2` (proved). `{d > δ}` is measurable by `continuous_phiDist`; `Mf = Hf+G₁f+G₂f` a.e., each piece integrable because its kernel is dominated by `|G|` (`integrable_kernelOp`). `C₁δ₀ ≤ 1`, so that `G₁` lives in the near region.
*`G₁` is small.* If `d ≤ δ ≤ δ₀` then `|z-ζ| ≤ C₁δρ(z)` and `≤ C₁δρ(ζ)` (`phiDist_comm`; if `|z-ζ| > ρ(z)` then `d ≥ C⁻¹` by `lemma2_6_far` with `r = 1`). So `∫|G₁|dm(ζ) ≤ C·2πC₁δρ(z) ≤ C'δB`, and the same in `z`. Schur: norm `≤ C'δB`.
*`G₂` is small.* Let `s_R = sup_{|z|≥R}ρ(z) → 0`. `∫|G₂(z,ζ)|dm(ζ) ≤ χ_{|z|≥R}ρ(z)∫|G|/ρ(z)dm(ζ) ≤ As_R`; `∫|G₂(z,ζ)|dm(z) ≤ s_R∫|G|/ρ(z)dm(z) ≤ As_R` (`lintegral_kernel_le`). Schur: norm `≤ As_R`.
So `M` is a norm limit of compact operators (`isCompactOperator_of_tendsto`, or closedness). (The paper uses the bounds in `L¹` and `L^∞` and Marcinkiewicz: the same integrals; NOTEBOOK.)

**bounded_canonicalOperator_iff.** (⇒) first theorem. (⇐) `exists_clm_kernelOp` for the canonical kernel; every `f ∈ L²(ν)` has `fe^{-φ}ρ ∈ L²` because `ρ ≤ B`; `isCanonicalSolution_kernelOp`.

**exists_le_measure_ball_of_bounded.** `ρ ≤ B`, w.l.o.g. `B ≥ 1`: `1 = μ(D(z,ρ(z))) ≤ μ(D(z,B)) ≤ C_B μ(D(z,1))` (`measure_ball_two_pow_le`).

**tendsto_massRadius_of_isCompactOperator** is (⇒) below, which uses only the data `k_w`.

**theorem1_3.** (⇐) `ρ → 0`: `M` for the kernel `G` is bounded and compact; `N = M - PM`, `P` the orthogonal projection on `weightedBergmanSpace` as an operator of `L²(ν)`, is compact, and `Nf` is canonical by `isCanonicalSolution_sub_bergmanProj` (`Mf ∈ L²` solves the equation).
(⇒) Let `T` be compact and suppose `ρ ↛ 0`: there are `c>0` and `w_n → ∞` with `ρ(w_n) ≥ c`. With the constant `C` of `eLpNorm_testSolution` let `η = C⁻²/2` and `R` of `norm_inner_testSolution_le`; pass to the subsequence of `exists_subseq_far`. `‖f_{w_n}‖ = 1`, so a subsequence of `T f_{w_n} = u_{w_n}` converges. But for `i ≠ j`
`‖u_i-u_j‖² = ‖u_i‖²+‖u_j‖²-2Re⟨u_i,u_j⟩ ≥ C⁻²(ρ_i²+ρ_j²)-2ηρ_iρ_j ≥ (C⁻²-η)(ρ_i²+ρ_j²) ≥ C⁻²c²`, contradiction. (The sign of the last term is `+` in the paper; NOTEBOOK. Remark after the theorem: only the data `k_w`, holomorphic, are used.)

Implementation: `eLpNorm` is `∞` on functions that are not a.e. strongly measurable; use `memLp_iff_eLpNorm_of_ne_zero`. Schur's test is `TauCeti.eLpNorm_lintegral_mul_le`. Changes on null sets: `IsCanonicalSolution.congr_ae`.

## Implementation notes

* `isCompactOperator_of_kernelOp`: only `T_H` and `M - T_H` are constructed as operators (both by
  `exists_clm_kernelOp`, as a restriction of `G` to a measurable set keeps `HasKernelBound`).
  `M - T_H` has kernel `G - H`, which is bounded by `χ_{d≤δ}|G| + χ_{|z|≥R}|G|`, and Schur's test is
  applied once. So `G₂` is `χ_{|z|≥R}G` without `χ_{d>δ}`, and its rows and columns follow from
  `|G| ≤ s_R |G| / min(ρ(z), ρ(ζ))` for `|z| ≥ R`.
* `H ∈ L²`: since `ρ ≤ B`, one uses `dm ≤ B² dσ` and `lemma2_7` with `k = 0`, and `ρ ≥ m > 0` on
  `|z| < R`; the factor `ρ(z)⁻²∫ρ(ζ)² …` of the text is not needed.
* The projection `P` of `theorem1_3` is `starProjection` on `weightedBergmanSpace`; that it equals
  `bergmanProj` a.e. is proved again in this file (`BergmanSpace` keeps its version private).
* SIMPLIFICATION (not used): (⇐) of `theorem1_3` also follows from `isCompactOperator_of_kernelOp`
  applied to the canonical kernel and `isCanonicalSolution_kernelOp`, without `P`.
* `exists_subseq_far` gives `R ρ_i ≤ |w_i - w_j|` for all `i ≠ j`, hence both inequalities of
  `norm_inner_testSolution_le`.
* (⇒) is in `not_isCompactOperator_of_testSolution`, which also proves the last part of
  Proposition 1.4: if `‖f_i‖ ≤ Bρ(w_i)`, `T f_i = u_{w_i}` and `w_i → ∞`, then `T` is not compact.
  The data are divided by `ρ(w_i)`, so the images are separated by a constant, and no lower bound
  of `ρ(w_i)` enters the separation. In (⇒) one takes `‖f_i‖ = 1` and `ρ(w_i) ≥ c`.
* The operator of a kernel is built once, in `exists_clm_of_eLpNorm_kernelOp_le`, for a source
  `L²(ν)` with `dm ≪ ν`; it is used by `exists_clm_kernelOp` and by `proposition1_4_bounded`.
* NOTEBOOK: in (⇒) the last term of `‖u_i - u_j‖²` is `-2 Re⟨u_i, u_j⟩`; the paper prints `+`.
* NOTEBOOK (difference of method, not a mistake): the paper uses bounds in `L¹` and `L^∞` and
  Marcinkiewicz interpolation where Schur's test is used here, with the same integrals.
