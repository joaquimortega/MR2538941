# M09 MainEstimate (Theorem 1.1)
**exists_cutoff.** Let `η₀` be a smooth bump (`ContDiffBump` at `0`, radii `1/2`, `3/4`), `χ(w) = η₀((w-ζ)/r)²`. `∂̄χ = 2η∂̄η`, `|∂̄χ|² = 4η²|∂̄η|² ≤ 4(sup|∂̄η₀|²)χ/r²`. `tsupport χ ⊆ closedBall ζ (3r/4)`.

**norm_sq_le_exp_neg_psi.** *Constants, in this order*: `Cd ↦ (Cd',A)` of `proposition2_9`; `κ = A⁻¹e^{-4A}/64`; `ε₀` of `lemma3_2` for `κ`; `ε₀', Cd'', A'` of `lemma3_3`; `ε = min(ε₀,ε₀')`.
Let `κ_z(w) = conj K(z,w)`, entire, in `F²_φ`; `χ` the cutoff at `ζ` with `r = ρ(ζ)`; `I = ∫|κ_z|²χe^{-2φ}dm`.
1. `|K(z,ζ)|²e^{-2φ(ζ)} ≤ Cρ(ζ)⁻²∫_{D^{1/2}(ζ)}|κ_z|²e^{-2φ} ≤ Cρ(ζ)⁻²I` (`lemma2_8a`, `r=1/2`).
2. Instead of the supremum over the `f` holomorphic in `D(ζ)` we take the extremal one, `f = κ_z`. `κ_zχe^{-φ} ∈ L²`; `u = κ_zχ - P(κ_zχ)`, and `P(κ_zχ)(z) = ∫K(z,w)conj K(z,w)χe^{-2φ} = I`. `D(z)∩D(ζ)=∅` gives `χ(z)=0`, so `u(z) = -I`.
3. `u` is `C^∞`, `ue^{-φ} ∈ L²`, `u ⊥ F²_φ` (M03), `∂̄u = κ_z∂̄χ`. `ψ = psi μ ε ζ` and `Φ` satisfy the hypotheses of `berndtsson` with `B = A`: `16e^{4A}|∂ψ|² ≤ 16e^{4A}κρ⁻² = A⁻¹ρ⁻²/4 ≤ ¼ΔΦ = ∂∂̄Φ`; `ψ ≥ 0`, `∂∂̄ψ ≥ 0`. So
   `∫|u|²e^{-2φ+2ψ} ≤ C∫|κ_z|²|∂̄χ|²(∂∂̄Φ)⁻¹e^{-2φ+2ψ} ≤ C∫ρ(w)²|κ_z|²χρ(ζ)⁻²e^{-2φ+2ψ}dm(w)`.
   On `supp χ ⊆ D(ζ)`: `ρ(w) ≤ Cρ(ζ)` (`corollary3`), `ψ(w) ≤ |x|^ε+1 ≤ 2` (`avgPow_le`, `|x|<1`). So `∫|u|²e^{-2φ+2ψ} ≤ C I`.
4. `ϱ = Φ-ψ`, `ν` of `lemma3_3`. `u = -P(κ_zχ)` is holomorphic on `D(z)`, which contains `D_ν^{r}(z)`, `r = 1/A'`. `lemma2_8a Cd'' r` for the weight `(ϱ,ν)`: `|u(z)|²e^{-2ϱ(z)} ≤ Cρ_ν(z)⁻²∫|u|²e^{-2ϱ} ≤ C e^{2A}ρ(z)⁻²∫|u|²e^{-2φ+2ψ} ≤ Cρ(z)⁻²I`. So
   `I²e^{-2φ(z)+2ψ(z)} ≤ Cρ(z)⁻²I`, hence `I ≤ Cρ(z)⁻²e^{2φ(z)-2ψ(z)}` (`I = 0` trivial).
5. With 1: the claim.

**theorem1_1.** Let `C₀,ε` be as above. If the discs meet, `|z-ζ| ≤ ρ(z)+ρ(ζ) ≤ Bρ(z)` (if `ρ(ζ) ≥ ρ(z)` then `|z-ζ| ≤ 2ρ(ζ)` and `corollary3`), `exp(q^ε) ≤ exp(B^ε)`, and `proposition2_11`. If they are disjoint: apply `norm_sq_le_exp_neg_psi` with `z` and `ζ` exchanged:
`|K(ζ,z)|² ≤ C(ρρ)⁻²e^{2φ+2φ}e^{-2psi μ ε z ζ}`, `psi μ ε z ζ ≥ (|z-ζ|/ρ(z))^ε` (`rpow_le_avgPow`), `|K(ζ,z)| = |K(z,ζ)|` (`conj_symm`).

**theorem1_1_phiDist.** `phiDist_global`: `1+d ≤ A(1+q)^{1/δ}`, so `(1+q)^ε ≥ (d/A)^{δε}`; and `(1+q)^ε ≤ 1+q^ε` (`ε ≤ 1`; decrease `ε` first if necessary: `e^{-q^ε} ≤ e·e^{-q^{ε'}}`). So `e^{-q^ε} ≤ e·e^{-c d^{δε}} ≤ Ce^{-d^{δε/2}}` (`exists_exp_neg_mul_rpow_le`).

NOTEBOOK (remark, not an erratum). (15) with Lemma 3.6 gives `|z-ζ|/ρ(ζ)`; the form (2), with `ρ(z)`, follows by exchanging `z` and
`ζ`, since `|K(z,ζ)| = |K(ζ,z)|`, with the same `ε`. Section 3 leaves this implicit.

## Implementation notes
* In step 4 replacing `Φ` by `φ` costs a factor `e^{2A}` both at the point `z` and in the integral, so the constant carries `e^{4A}`
  (step 4 above writes `e^{2A}`).
* The steps of `norm_sq_le_exp_neg_psi` are private lemmas: `norm_sq_mul_exp_le_of_meanValue` (1), `exists_orthogonal_solution` (2), `le_of_cutoff_ne_zero`, `norm_sq_mul_div_le_cutoff` and `lintegral_norm_sq_solution_le` (3),
  `norm_sq_le_of_meanValue_sub` and `le_of_sq_mul_exp_neg_le` (4), `le_mul_exp_of_step_bounds` (5).
* The bound for `|∂̄η|` in `exists_cutoff` is `norm_dbar_cplx_comp_rescale_le`.
