# M14 Weighted (Proposition 1.4)
**proposition1_4.** `C = A` of `eLpNorm_kernelOp_le` for the canonical kernel. If the right hand side is `∞` nothing to prove (`C > 0`). Otherwise `fe^{-φ}ρ ∈ L^p` (`f` is a.e. measurable, being locally integrable), `f` is admissible, and there is a solution in `L²(e^{-2φ})`, namely `u`. By `theorem1_2`-type
`isCanonicalSolution_kernelOp_of_exists` and uniqueness, `u = kernelOp φ C_φ f` a.e.; `eLpNorm_kernelOp_le`.

**proposition1_4_bounded.** `T f = [kernelOp φ C_φ f]`, `eLpNorm_kernelOp_le` with `p=2` and `isCanonicalSolution_kernelOp`; the norm of `Lp ℂ 2 (rhoFockMeasure φ μ)` is `‖fe^{-φ}ρ‖₂`.

**proposition1_4_not_compact.** `f_w = k_w/ρ(w)`. `‖f_w‖² = ρ(w)⁻²∫|k_w|²e^{-2φ}ρ² dm ≤ Cρ(w)⁻²∫ρ(z)²e^{-2d^ε}dσ ≤ C'` (`norm_normKernel_le`; `massRadius_rpow_mul_exp_le`, `s=2`; `lemma2_7`, `k=0`). (The paper has the weight `ρ` instead of `ρ²`; NOTEBOOK.) `T f_w = u_w/ρ(w)` a.e. Let `w_n = n` and pass to a subsequence as in M13
with `η = C⁻²/2`: `‖Tf_{w_i}-Tf_{w_j}‖² ≥ 2C⁻²-2η = C⁻²`. So `T f_{w_n}` has no convergent subsequence although `f_{w_n}` is bounded. (The paper takes disjoint discs and lets `j → ∞` for fixed `k`; the subsequence gives a bound uniform in both indices.)

## Implementation notes
* The dictionary between `L²(rhoFockMeasure φ μ)` and `u e^{-φ} ρ ∈ L²(dm)` is that of `fockMeasure` for the continuous weight `ψ = φ - log ρ`.
* `theorem1_2` is used directly instead of `isCanonicalSolution_kernelOp(_of_exists)`.
* `proposition1_4_bounded`: the operator is given by `exists_clm_of_eLpNorm_kernelOp_le`.
* `proposition1_4_not_compact` is `not_isCompactOperator_of_testSolution` applied to the data `k_n`,
  `n ∈ ℕ`, with `T k_n = u_n` (`ae_eq_testSolution`).
* NOTEBOOK: in the norm of `f_w` the weight is `ρ²`; the paper's proof has `ρ`.
