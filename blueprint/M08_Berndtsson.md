# M08 Berndtsson (Theorems 3.4 and 3.5)
Theorem 3.4 is `AnalysisToolkit.exists_isWeakDbarSol_setLIntegral_le` (weight `e^{-ψ}`, `Λ ≤ ∂∂̄ψ`).

**Why the printed Theorem 3.5 is wrong.** For the weights `e^{-2φ}`, `∂̄(v₀e^{2ψ}) = e^{2ψ}(∂̄v₀+2v₀∂̄ψ)`: the smallness condition concerns `4|∂ψ|²`, and the constant in (13), which the paper has only up to `e^{4C}` after replacing `φ̃` by `φ`, enters in it. And the
proof needs `v₀e^{2ψ} ∈ L²(e^{-2φ-2ψ})`, i.e. `v₀e^{ψ} ∈ L²(e^{-2φ})`, not known when `ψ` is unbounded.

**berndtsson_of_bounded.** All weighted norms with the weights `e^{-2φ}`, `e^{-2φ±2ψ}` are equivalent since `|ψ| ≤ B`. If the right hand side is `∞` nothing to prove (`A/(1-a)² > 0`). Let `w = v₀e^{2ψ}`, `C¹`. `∫|w|²e^{-2φ-2ψ} = ∫|v₀|²e^{-2φ+2ψ} =: X² < ∞`.
Let `g = ∂̄w = e^{2ψ}(∂̄v₀+2v₀∂̄ψ)`, continuous. `∫|g|²m⁻¹e^{-2φ-2ψ} = ∫|∂̄v₀+2v₀∂̄ψ|²m⁻¹e^{-2φ+2ψ}`; by Minkowski in `L²(m⁻¹e^{-2φ+2ψ})` its square root is `≤ Y + Z`, `Y² = ∫|∂̄v₀|²m⁻¹e^{-2φ+2ψ}`,
`Z² = ∫4|v₀|²|∂̄ψ|²m⁻¹e^{-2φ+2ψ} ≤ (a²/A)X²`, as `|∂̄ψ| = |∂ψ|` (`ψ` real). So it is finite and `hsol` gives `v`, `∂̄v = g`, `∫|v|²e^{-2φ-2ψ} ≤ A(Y+aX/√A)²`. Now `w - v = h` a.e. with `h` entire (Weyl), in `L²(e^{-2φ-2ψ})`, so in `F²_φ`; and
`∫w h̄ e^{-2φ-2ψ} = ∫v₀h̄e^{-2φ} = 0`. Hence `∫|v|² = ∫|w|²+∫|h|² ≥ X²` in that weight. So `X ≤ √A Y + aX`, `X ≤ √A Y/(1-a)`.

**berndtsson.** For `N ≥ 1` let `ψ_N = N(1-e^{-ψ/N})`: `C²`, `0 ≤ ψ_N ≤ min(N,ψ)`, increasing to `ψ` as `N → ∞` (`N(1-e^{-t/N})` increases in `N` by concavity; only the limit and `≤ ψ` are needed, with Fatou). The formula for `∂∂̄ψ_N` is proved as `ddbar_trunc` in `scratch/rv2.lean`: copy it. `∂ψ_N = e^{-ψ/N}∂ψ`,
`∂∂̄ψ_N = e^{-ψ/N}(∂∂̄ψ - |∂ψ|²/N) ≥ -|∂ψ|²`. Let `m = ∂∂̄Φ > 0`. As `B ≥ 0`, `|∂ψ|² ≤ m/16`. The weight `2Φ+2ψ_N` has `∂∂̄ ≥ 2m - 2|∂ψ|² ≥ m`. Hörmander with `Λ = m`: for every `g` with `∫|g|²m⁻¹e^{-2Φ-2ψ_N} < ∞` there is `v`,
`∂̄v = g`, `∫|v|²e^{-2Φ-2ψ_N} ≤ ∫|g|²m⁻¹e^{-2Φ-2ψ_N}`. As `|φ-Φ| ≤ B`, `e^{-2φ} ≤ e^{2B}e^{-2Φ} ≤ e^{4B}e^{-2φ}`: `hsol` holds with `A = e^{4B}`. With `a = 1/2`: `4A|∂ψ_N|² ≤ 4e^{4B}|∂ψ|² ≤ m/4 = a²m`. So
`∫|v₀|²e^{-2φ+2ψ_N} ≤ 4e^{4B}∫|∂̄v₀|²m⁻¹e^{-2φ+2ψ_N} ≤ 4e^{4B}∫|∂̄v₀|²m⁻¹e^{-2φ+2ψ}`; `N → ∞` with Fatou (`lintegral_liminf_le`).

## Implementation notes
Both theorems are proved as written above, in `WeightedFock/Berndtsson.lean`.
* The norms of `berndtsson_of_bounded` are `eLpNorm`s of the real functions `|v₀|e^{-φ+ψ}`, `|∂̄v₀|e^{-φ+ψ}/√m` and `|g|e^{-φ-ψ}/√m`; Minkowski is `eLpNorm_add_le`.
* Instead of `∫|v|² = ∫|w|²+∫|h|²` only the inequality `∫|w|² ≤ ∫|w-h|²` is proved.
* No result on the Bergman kernel is used: only `MemFock`, `horth` and the identity `norm_mul_ofReal_exp_sq` of `BergmanSpace`.
* Steps of `berndtsson_of_bounded`: `dbar_mul_exp_two_mul` (formula for `∂̄w`), `eLpNorm_dbar_data_le` (Minkowski), `lintegral_le_of_isWeakDbarSol_dbar_data` (`w - v` entire, orthogonality), `sq_le_of_le_add_mul` (absorption).
* Steps of `berndtsson`: `trunc_properties`, the estimate for fixed `N`, Fatou.
* NOTEBOOK: Theorem 3.5 of the paper is false as printed (normalization of the smallness condition), and its proof needs `v₀e^{ψ} ∈ L²(e^{-2φ})` (see "Why the printed Theorem 3.5 is wrong" above).
