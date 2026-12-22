# Notebook: Pointwise estimates for the Bergman kernel of the weighted Fock space (MR2538941)

J. Marzo, J. Ortega-Cerdà, J. Geom. Anal. 19 (2009), 890–910. The PDF is authoritative; the TeX file agrees with it in all formulas and statements. The numbers of section 1 are used in the list of changes of the corrected version (`fixed/`). [MMO03] is the paper of Marco, Massaneda and Ortega-Cerdà, whose formalization (MR2006561) is copied in `MarcoMassanedaOrtega/`.

## 1. Errors and gaps in the paper
1. **Theorem 3.5 (Berndtsson's theorem) is misquoted, and its use has a gap.** With weights `e^{-2φ}` one has `∂̄(v₀e^{2ψ}) = e^{2ψ}(∂̄v₀ + 2v₀∂̄ψ)`, so the smallness condition is about `4|∂ψ|²`, not `|∂ψ|²` (the printed constant fits weights `e^{-φ}`, for which there is no factor 4). As printed the theorem is false for every `C₁ ≥ 1/4`: in the disc take `φ = 0`, `ψ = -(δ/2) log(1-|z|²)`, `Δφ̃` replaced by `m = δ/(1-|z|²)²`, for which `C₁ = δ/4`, and `v₀` a radial bump minus its mean; the right side is finite and the left side is `∞` for `δ ≥ 1` (`reviews/rv2_main_estimate.md`, with a version in `ℂ`). This counterexample was done by hand and is not formalized; none is known if one assumes also that `|φ-φ̃| ≤ C`. Moreover (13) is known only with a constant: replacing `φ̃` by `φ` costs `A = e^{4C}`, `C = sup|φ - φ̃|`, and `A` enters in the condition: `4A|∂ψ|² ≤ a²Δφ̃` with `a < 1`. This is harmless, because Lemma 3.2 gives any constant, but `ε` must be chosen after `A`. (`berndtsson_of_bounded`, `berndtsson`.)
2. **Unbounded `ψ` (gap).** The proof of Theorem 3.5 uses `v₀e^{2ψ} ∈ L²(e^{-2φ-2ψ})`, which is not known for the unbounded `ψ` of the paper. Repair: `ψ_N = N(1 - e^{-ψ/N})`, for which `|∂ψ_N| ≤ |∂ψ|` and `∂∂̄ψ_N ≥ -|∂ψ|²/N`, and `N → ∞`.
3. **`ψ` is of class `C²`: used, not justified.** `ψ` is the average of `|w-ζ|^ε` over a disc, with a characteristic function, and Hörmander's theorem needs `C²`. True (`contDiff_avgPow`): the second derivatives of `|x|^ε` are locally integrable, and the averages of the derivatives of `(|x|²+δ²)^{ε/2}` converge uniformly.
4. **Lemma 2.6, second part (false as printed).** The upper exponent `2-δ` must be `1/δ`: for `φ = |z|^{12}`, `Δφ = 144|z|^{10}`, `d_φ(0,ζ) ≃ |ζ|^6`, while `|ζ|/ρ(0) ≃ |ζ|`. The lower estimates are right. Only the existence of some power is used in the paper.
5. **Lemma 2.8(b) (false as printed).** `|f|e^{-φ}` need not be differentiable, and there is no such bound: `φ = |z|^b`, `0<b<1`, `f = 1`, `z → 0`. It is true for the regularized weight. For (9) it is enough that `|f|e^{-φ}` has small oscillation on `D^r(z)` for small `r`, which is true (`MMO.oscillation_small`).
6. **Normalization of `Δ`.** In Section 3 `Δ` is `∂∂̄`, one quarter of the usual Laplacian (`Δ|w|^ε = ε²|w|^{ε-2}/4`), but Green's formula in Lemma 3.6 is that of the usual one. In the formalization `Δ` is the usual Laplacian and `∂∂̄` is written `ddbar`. Theorem 3.4 as printed is for `∂∂̄`.
7. **Proof of Theorem 1.1.** (a) The supremum over all `f` holomorphic in `D(ζ)` is not needed, and its relation with the norm in `L²(χe^{-2φ})` needs care; the extremal function is `f = K_z`. (b) The proof gives `ρ(ζ)` in the exponential of (17); one exchanges `z` and `ζ`. (c) The case `D(z)∩D(ζ) ≠ ∅` is (8). (d) Only `ψ ≥ φ_ε` is needed from Lemma 3.6, not the upper bound.
8. **Proof of Lemma 2.7.** `f(t)` can be negative; the estimate needs `|f|`. The exponent in `exp(d_φ^ε)` changes when `d_φ` is replaced by the power of `|z-ζ|/ρ(ζ)`.
9. **Proof of Proposition 2.10.** The integral over `D(z)^c` is multiplied by `C c₀²` (this factor is missing in the first line of the display, not in its last term), and `M > 1`.
10. **Lemma 3.2.** Case 2: the second integral is over `D(ζ,ρ(ζ))`, not `D(0,ρ(ζ))`. Case 1: the maximum of `Φ_ε` at `ζ` is not a consequence of `∼`, but of the fact that `|∂φ|²` is a decreasing function of `|u-ζ|`; and `D(w)∩D²(ζ) ≠ ∅` needs Lemma 2.3 for discs of radius `2ρ`.
11. **Lemma 3.3.** "Follows automatically": one needs that `Δϱ` is doubling, with a constant that depends only on that of `Δφ`. It follows from `½Δφ̃ ≤ Δϱ ≤ Δφ̃`.
12. **Lemma 3.6.** `ε²/8` has no meaning for `≲`; the constants depend on `ε`. See section 4.
13. **Theorem 1.2: data.** The class of `f` for which the integrals converge and "canonical" makes sense is not specified. Here: `f` with `∫|f|e^{-φ}(1+|ζ|)^{-M} < ∞` for some `M`, which contains all `f` with `fe^{-φ} ∈ L^p` or `fe^{-φ}ρ ∈ L^p`; the kernel `C` gives the canonical solution whenever there is a solution in `L²(e^{-2φ})`. (When `ρ` is unbounded there are `f ∈ L²(e^{-2φ})` without such a solution.) The kernels are bounded by `|z-ζ|⁻¹` only for `z ≠ ζ`.
14. **Proof of Theorem 1.2 for `G`.** The factor `-1/π` of the Cauchy–Pompeiu formula is missing. The covering must have bounded overlap, which is not said; a measurable partition avoids it. In the last display the factor `e^{-φ(z)}` is missing on the left, and in "for `f ∈ F²_φ`" `f` is a datum, not an element of the Fock space.
15. **Proof of Theorem 1.2 for `C`.** In region (i) the exponential must be `exp(d_φ(z,ξ)^ε + d_φ(ξ,ζ)^ε)`. The coefficient of the first integral for `|z-ζ| ≤ ρ(z)` and the powers of `ρ` in the second (`ρ(ζ)⁻²`) are obtained with Lemma 2.3. "By Proposition" 2.4 is Lemma 2.4.
16. **`dm/ρ²` is not `dμ`.** Lemma 2.7 is for `μ = Δφ`, and it is applied to `dm/ρ²`. By Proposition 2.9 `dm/ρ² ≃ Δφ̃ dm`, whose doubling constant is controlled. Here the two cases are proved together.
17. **Proof of Theorem 1.3.** `‖u_j-u_k‖² = ‖u_j‖²+‖u_k‖²-2Re⟨u_j,u_k⟩` (sign, also in Proposition 1.4). Without the bar on `z-z_j` that is missing in the paper, the second scalar product is not `0`. The product that vanishes is `⟨u_j,k_w⟩ = ⟨conj(z-z_j)k_{z_j}, k_w⟩ = conj⟨(z-z_j)k_w, k_{z_j}⟩`, by the reproducing property for `(z-z_j)k_w`. In `M_δ`, `M_δ^R`, `M^R`, first `δ` is chosen, then `R`.
18. **Proof of Proposition 1.4.** The weight of `‖f_j‖` is `ρ²`, not `ρ`. That `⟨u_j,u_k⟩ → 0` for fixed `k` is right, but it needs a reason: disjoint discs `D(z_j)` force `z_j → ∞`, because `ρ` is bounded below on compact sets, and then `ρ(z) ≤ C|z|^β` with `β<1` separates `D^r(z_j)` from `D^r(z_k)`.
19. **Misprints.** "somes sense"; "inmediately"; "contradiccion"; "holmorphic", "coeffcients"; "Preliminaires"; "sequence `{χ_i}`" with two different indices `i`, `j` (proof of Theorem 1.2); "one these terms summands"; `γ` in `t^γ` for `t^{1/(γε)}` (region (iii)).

## 2. Changes with respect to the paper
The formalized proofs are those of the paper, with the repairs of section 1. In detail:
- **The distance `d_φ`** is defined, as in the paper, with piecewise `C¹` curves. It is equal to the infimum over polygonal paths (`phiDist_eq_rhoDist`), for which Lemma 2.6 is proved in [MMO03].
- **Lemma 2.7** is deduced from the estimate `∫(1+|z-ζ|/ρ(ζ))^{-m}dμ(z) ≤ C`, which is a sum over the discs `D^{2^k}(ζ)`, instead of the formula with `f(t)`.
- **Theorem 1.2.** The two estimates of a kernel are used in the equivalent form `|G(z,ζ)| ≤ C|z-ζ|⁻¹exp(-d_φ^ε)`, `z ≠ ζ`, symmetric in `z`, `ζ`. The covering is a dense sequence of centres, and the partition is by measurable sets. The three regions are taken with `η = 1/2`.
- **`L^p` bounds.** The interpolation theorem of Marcinkiewicz is replaced by Schur's test for positive kernels, with the same two integrals (`L¹` and `L^∞`).
- **Orthogonality of `u_j`.** Instead of the density of the kernels, `P u_j = 0` is computed, which is the same.
- **Remark after Theorem 1.3**: formalized (`tendsto_massRadius_of_isCompactOperator`).
- **Theorem 1.3, sufficiency.** The kernels in `L²` give compact operators because the partial sums of the expansion in a product basis have finite rank (`isCompactOperator_integralOperatorL2`). The two small kernels are estimated together.
- **Proof of Theorem 3.5.** Only `∫|w|² ≤ ∫|w-h|²` is used, not the identity of Pythagoras.
- **Theorem 1.3, necessity.** The contradiction is with an almost orthogonal sequence with norms bounded below, so no Cauchy sequence is needed.

## 3. Quoted results that are proved here
All of them; no result of the literature is a hypothesis. [MMO03, Theorem 14, Lemmas 1–5, 19 and Appendix] come from the formalization of that paper (MR2006561), copied and adapted (`MarcoMassanedaOrtega/VENDORED_*.md`), and with them the quoted lemmas of [Chr91]; the appendix was made uniform in the weight. Hörmander's theorem is in AnalysisToolkit, Schur's test and the integral operators with kernel in `L²` in Tau Ceti. Berndtsson's theorem is proved in `Berndtsson.lean`.

## 4. Simplifications (not used in the formalization, unless it is said)
- **Lemma 3.6 (used).** `|x-u|^ε ≤ |x|^ε + |u|^ε` gives `ψ - φ ≤ 1` at once, without Green's formula.
- **Another `ψ`.** `(1 + |w-ζ|²/ρ(ζ)²)^{ε/2}` is smooth, comparable to `φ_ε` and its derivatives are explicit: Lemmas 3.1 and 3.2 are a computation with Lemma 2.4, and the averages are not needed.
- **Theorem 1.2, one region (not used).** One of the distances `d(z,ξ)`, `d(ξ,ζ)` is at least `d(z,ζ)/2`, so for every `ξ` a part of the exponentials gives the decay in `d(z,ζ)`, and the remaining integral is bounded by a constant; no regions are needed.
- **Theorem 1.3, necessity.** `f_j = k_{z_j}` tends weakly to `0` when `z_j → ∞`, so for a compact `N`, `‖Nf_j‖ ≃ ρ(z_j) → 0` at once.
- **Theorem 1.3, sufficiency.** The compactness argument applies to any kernel with the estimates of Theorem 1.2, so also directly to `C`, and `N = M - PM` is not needed.

## 5. Not formalized
The estimates of Christ quoted in the introduction for comparison (Theorem 1.13 of [Chr91], exponential decay under (1)), and the remarks about several variables and the `∂̄`-Neumann operator.
