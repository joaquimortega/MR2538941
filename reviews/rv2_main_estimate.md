# Review rv2: M06-M09 (AveragedPower, Psi, Berndtsson, MainEstimate)
Read: PDF Section 3 (authoritative), the four Lean files, blueprints M06-M09, and the statements of M02-M05 and MMO that they use.
All proofs were recomputed by hand. Cited names were checked with `#check` in one run (that file was not kept); `scratch/rv2.lean` contains only the helper lemma of finding 4. Nothing in WeightedFock is proved yet, so the verdicts concern statements and written proofs.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| M06 AveragedPower | accept, all true as written | complete |
| M07 Psi | accept, all true as written | complete after minor 1-3 |
| M08 Berndtsson | accept, both true as written | correct; minor 4 (helper lemma), 5 (wording) |
| M09 MainEstimate | accept, all true as written | correct; minor 1, 6 |

No blocker. No major.

## Claimed errata
**E1. Theorem 3.5 is false as printed: CONFIRMED (normalization).** With `w = v₀e^{2ψ}`, `∂̄w = e^{2ψ}(∂̄v₀+2v₀∂̄ψ)`. If (13) holds with constant `A`, then
`X ≤ √A·Y + √A·‖2v₀∂̄ψ m^{-1/2}‖ ≤ √A·Y + aX`, provided `4A|∂ψ|² ≤ a²m`. For `A = 1` the condition is `C₁ < 1/4`, not `C₁ < 1`. The threshold is sharp:

*Disc.* `φ = 0`, `ψ = -(δ/2)log(1-|z|²)`, `m = ∂∂̄(2φ+2ψ) = δ/(1-|z|²)²`. (13) holds with constant 1 (Hörmander) and `|∂ψ|² = (δ²/4)|z|²/(1-|z|²)² ≤ (δ/4)m`, so `C₁ = δ/4`.
Let `b` be a radial bump supported in `|z| < 1/2`, `c` its mean, `v₀ = b - c`. It is radial of mean 0, hence orthogonal to the holomorphic functions, so it is canonical for `g = ∂̄b`.
Right side finite; left side `≥ c²∫_{1/2<|z|<1}(1-|z|²)^{-δ} = ∞` for `δ ≥ 1`. So the conclusion fails for every `C₁ ∈ [1/4,1)`.

*Plane, `ψ` bounded.* The failure needs neither the disc nor an unbounded `ψ`. Take `ψ = -(δ/2)log(1+η-|z|²)` for `|z|² ≤ 1+η/2`, extended to a bounded `C²` function; `φ_k = τ|z|² + k(|z|²-1)₊³`, `τ > 0` small and fixed (`∂∂̄φ_k ≃ 1+|z|⁴`, a doubling weight);
`m = δ(1+η)/(1+η-|z|²)²` for `|z|² ≤ 1+η/2`, extended continuously and bounded, with `m ≥ |∂ψ|²/C₁`. For `k` large `∂∂̄(2φ_k+2ψ) ≥ m`, so (13) holds with constant 1. With `v₀ = b - c_k`, `c_k` the `e^{-2φ_k}`-mean of `b`
(bounded below), the right side is bounded and the left side tends to `∞` as `η → 0`. This contradicts any constant `C(C₁)`, in particular `6/(1-C₁)²`.
The doubling constant of `φ_k` is not uniform in `η`; this is allowed, because the printed constant depends only on `C₁`.

Numerics (disc, regularized by `η`; ratio left/right against the printed `C`):
| `δ` | `C₁` | `η=1e-3` | `η=1e-6` | `η=1e-10` | printed `C` |
|---|---|---|---|---|---|
| 0.81 | 0.2025 | 0.128 | 0.140 | 0.144 | 9.43 |
| 1.5 | 0.375 | 1.39 | 40.7 | 4.1e3 | 15.4 |
| 2 | 0.5 | 26.2 | 2.6e4 | 2.6e8 | 24 |

*Scope.* This refutes the theorem as printed, where `φ̃` enters only through `m = Δφ̃`. It does not refute a version that also assumes `|φ-φ̃| ≤ C` with `φ̃` the regularization of `φ`; for that version the argument above, with constant 1 in (13), gives nothing for `C₁ ≥ 1/4`, but I have no counterexample. (The paper cites [1] and prints no proof.)
*Misquotation.* `1/(1-√C₁)² ≤ 4/(1-C₁)² ≤ 6/(1-C₁)²`, so the printed hypothesis and constant fit the weights `e^{-φ}, e^{-φ±ψ}`. That [1, Lemma 2.2] is stated in that normalization is an inference; I did not have [1].

**E2. The constant of (13): CONFIRMED, a gap in the application.** From `|φ-φ̃| ≤ C` one gets (13) only with `e^{4C}` on the right, and it multiplies the smallness condition: `4e^{4C}C₁ < 1` is needed. Harmless, because Lemma 3.2 gives any `κ > 0`.

**E3. `ψ` unbounded: CONFIRMED as a gap, not as a falsity.** `v₀e^{2ψ} ∈ L²(e^{-2φ-2ψ})` means `v₀e^{ψ} ∈ L²(e^{-2φ})`. It is needed for Pythagoras and to absorb `aX`, and it is not known a priori (`ψ ~ |x|^ε`). (13) for `ψ` does not give (13) for truncations;
in the application Hörmander does. I have no counterexample with `a < 1` and `ψ` unbounded.

**E4. `ψ ∈ C²` is used without proof: CONFIRMED, harmless.** Hörmander is stated for `C²` weights and `|x|^ε` is not `C²`. The average is.
**E5. Case 2 of Lemma 3.2, `D(0,ρ(ζ))` should be `D(ζ,ρ(ζ))` in the integral in `u`: CONFIRMED, a typo** (`u = z+ζ`). The bound printed after it is right.
**Simplifications** (extremal `f = κ_z` for the supremum; subadditivity for Lemma 3.6): correct. I found no error in the arguments of the paper there (Lemma 3.6 relies on [12, Lemma 5], not rechecked); do not list them as errors.
**Remark for the NOTEBOOK, not an erratum.** (15) with Lemma 3.6 gives `|z-ζ|/ρ(ζ)`; the form (2), with `ρ(z)`, follows by exchanging `z` and `ζ`, since `|K(z,ζ)| = |K(ζ,z)|`, with the same `ε`. Section 3 leaves this implicit.
Theorem 1.1 itself is not affected by any of these.

## Attack on the corrected proof (all points hold)
- **Truncation.** `ψ_N = N(1-e^{-ψ/N})`: `∂ψ_N = e^{-ψ/N}∂ψ`, `∂∂̄ψ_N = e^{-ψ/N}(∂∂̄ψ-|∂ψ|²/N) ≥ -|∂ψ|²` for `N ≥ 1`; `0 ≤ ψ_N ≤ min(N,ψ)`. The formula for `∂∂̄ψ_N` is proved in Lean in `scratch/rv2.lean`.
- **Weights.** Toolkit Hörmander has `e^{-Ψ}` and `Λ ≤ ∂∂̄Ψ`; with `Ψ = 2Φ+2ψ_N`, `∂∂̄Ψ ≥ 2m-2|∂ψ|² ≥ 2m-m/8 ≥ m`, using `B ≥ 0` (automatic from `hB`). `A = e^{2B}·e^{2B}`.
- **Constants.** `a = 1/2`: `4e^{4B}|∂ψ_N|² ≤ m/4 = a²m`; `A/(1-a)² = 4e^{4B}`. `X < ∞` holds before absorbing, since `ψ_N` is bounded and `v₀e^{-φ} ∈ L²`. Right side `∞`: the factor is positive. Fatou is enough for the limit.
- **Order.** `Cd ↦ (Cd',A) ↦ κ ↦ ε₀ ↦ (ε₀',Cd'',A') ↦ ε ↦` constants of `lemma2_8a Cd'' (1/A')`: no circularity. `16e^{4A}κρ⁻² = A⁻¹ρ⁻²/4 ≤ ΔΦ/4 = ∂∂̄Φ`: the factor 4 is right here and in `lemma3_3` (`4κ = A⁻¹/2`).
- **`C¹` `v₀`.** `w = v₀e^{2ψ_N}` is `C¹`, so `isWeakDbarSol_of_contDiffOn` applies; Weyl gives `w-v` entire a.e.
- **Junk values.** `0^s = 0` for `s < 0` only on the null set `u = x`; `s = 2`: `avgPow 0 = 1 = 2/s`; `2ε-2 > -2`, so every average is of an integrable function; `ρ = 0` gives a constant `psi`, still `C²`.
- **`C²`.** The scheme `h_n → h`, `Dh_n → h'` in `L¹_loc`, applied twice, is correct with the stated dominations.
- **`0 < ε < 1` and `2ε`.** `avgPow_sub_two_le` needs `s ≤ 2`, i.e. `ε ≤ 1`. Case 2 needs `s = 2ε ≤ 2δ`, i.e. `ε ≤ δ`: `ε₀ < min(1,δ)` covers both. `lemma2` is used with `(z,ζ) := (w,ζ)`, hypothesis `ρ(w) ≤ |w-ζ|`. Correct.
- **Holomorphy of `u` on `D(z)`.** `χ = 0` there because the discs are disjoint; `(1/A')ρ_ν(z) ≤ ρ(z)`; `χ(z) = 0` uses `ρ(z) > 0`. Correct.
- **Exchange.** `norm_sq_le_exp_neg_psi` at `(ζ,z)` gives `psi μ ε z ζ = avgPow ε ((ζ-z)/ρ(z)) ≥ q(z,ζ)^ε`: the right denominator, and the square root gives exactly `e^{-q^ε}`.
- **Numerics** (`ε ∈ {.05,.2,.5,.9}`, `|x| ∈ [0,10]`): no violation of the five inequalities of M06 beyond quadrature error; `ddbar_avgPow` agrees to 6e-4 relative. The gradient and `ddbar` checks skip `|x| = 0`, and the `ddbar` check also `|x| = 1`.

## Findings (all minor)
1. **`lemma3_3`, `norm_sq_le_exp_neg_psi` (proofs).** `κ = A⁻¹/8` and `κ = A⁻¹e^{-4A}/64` are chosen before there is a weight. `A : ℝ` is arbitrary in `lemma3_3`, and `proposition2_9` does not export `1 ≤ A`, so `0 < κ` is not available.
   *Fix:* use `A₁ = max A 1` in both choices of `κ` (`IsRegularization.one_le` gives `A₁ = A` once there is a weight); or state `1 ≤ A` in the conclusion of `proposition2_9` and still use `max A 1` in `lemma3_3`.
2. **`lemma3_3` (proof).** `massRadius_antitone_measure` needs `∃ r > 0, 1 ≤ μ (ball z r)` for the smaller measure (`ν`, and `½μ'`).
   *Fix:* cite `IsDoublingMeasure.one_le_measure_ball_iff` with `r = massRadius` and `massRadius_pos`; first show that `ν` and `½μ'` are `IsDoublingMeasure` (`isDoublingWith_smul`).
3. **`lemma3_3`, `lemma3_2` (proofs).** `isSubharmonicWeight_of_contDiffOn` gives `(volume.restrict univ).withDensity …`: add `Measure.restrict_univ` to reach `densityMeasure`. For the chain rule cite `dz_comp_of_differentiableAt` and `ddbar_comp_of_analyticAt` with `h w = (w-ζ)/ρ₀`.
4. **`berndtsson` (proof).** The toolkit has no chain rule for `ddbar (F ∘ ψ)` with a general real `F`.
   *Fix:* add the private lemma `ddbar (fun w ↦ N * (1 - Real.exp (-(ψ w / N)))) z = Real.exp (-(ψ z / N)) * (ddbar ψ z - ‖dz (cplx ψ) z‖ ^ 2 / N)`, which follows from `ddbar_norm_sq_mul_exp_neg` with `h = 1`.
   A complete proof without `sorry` (standard axioms only), elaborated with `import WeightedFock` and `open MeasureTheory AnalysisToolkit MMO WeightedFock`:
```lean
theorem ddbar_trunc {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) {N : ℝ} (hN : 0 < N) (z : ℂ) :
    ddbar (fun w ↦ N * (1 - Real.exp (-(ψ w / N)))) z =
      Real.exp (-(ψ z / N)) * (ddbar ψ z - ‖dz (cplx ψ) z‖ ^ 2 / N) := by
  have hψN : ContDiff ℝ 2 (fun w ↦ N⁻¹ * ψ w) := contDiff_const.mul hψ
  have h := ddbar_norm_sq_mul_exp_neg (h := fun _ ↦ (1 : ℂ)) (ψ := fun w ↦ N⁻¹ * ψ w) (z := z)
    analyticAt_const hψN.contDiffAt
  have hd : dz (cplx fun w ↦ N⁻¹ * ψ w) z = (N⁻¹ : ℂ) * dz (cplx ψ) z := by
    have : (cplx fun w ↦ N⁻¹ * ψ w) = fun w ↦ (N⁻¹ : ℂ) * cplx ψ w := by ext; simp
    rw [this]
    have hc : DifferentiableAt ℝ (cplx ψ) z :=
      (Complex.ofRealCLM.differentiable.comp (hψ.differentiable (by norm_num))) z
    have := hc.hasFDerivAt.const_mul (N⁻¹ : ℂ)
    simp only [dz, this.fderiv]
    simp; ring
  have e : (fun w ↦ N * (1 - Real.exp (-(ψ w / N)))) =
      fun w ↦ N - N * (‖(1 : ℂ)‖ ^ 2 * Real.exp (-(N⁻¹ * ψ w))) := by
    ext w; simp [div_eq_inv_mul]; ring
  have hE : ContDiff ℝ 2 (fun w ↦ ‖(1 : ℂ)‖ ^ 2 * Real.exp (-(N⁻¹ * ψ w))) :=
    contDiff_const.mul (Real.contDiff_exp.comp hψN.neg)
  rw [e, ddbar_sub contDiff_const.contDiffAt (contDiff_const.mul hE).contDiffAt, ddbar_const,
    ddbar_const_mul, h, hd, ddbar_const_mul]
  simp [div_eq_inv_mul, mul_pow, abs_of_pos hN]
  field_simp
  ring
```
5. **Module docstring of `Berndtsson.lean` and M08 (wording).** "`ψ` has to be bounded, or a limit of bounded functions" claims a necessity that is not shown.
   *Fix:* "the proof needs `v₀e^{ψ} ∈ L²(e^{-2φ})`, which is not known for unbounded `ψ`; we use bounded truncations." Give the disc example of E1 as the reason why the printed condition fails, and separate E1 (false) from E2, E3 (gaps).
6. **`theorem1_1` (statement, optional).** `ε < 1` is available from `norm_sq_le_exp_neg_psi` but not exported, so `theorem1_1_phiDist` has to decrease `ε`. The written step is correct. *Fix (optional):* add `ε < 1`; it is stronger than the paper and costs nothing.
7. **`berndtsson_of_bounded` (statement, optional).** `hψ : ContDiff ℝ 1 ψ` suffices.

## Library
Present with the needed form: `exists_isWeakDbarSol_setLIntegral_le`, `isWeakDbarSol_of_contDiffOn`, `IsWeakDbarSol.exists_differentiableOn_ae_eq`, `dbar_cplx_eq_conj_dz`, `TauCeti.le_setAverage_ball_of_laplacian_nonneg`, `Real.rpow_add_le_add_rpow`,
`hasFDerivAt_of_tendstoLocallyUniformlyOn`, `lintegral_liminf_le`, `ENNReal.lintegral_Lp_add_le` (Minkowski), `TauCeti.setLIntegral_closedBall_enorm_sub_rpow` (integrability of `|y|^s`), `MMO.{lemma2, corollary3, massRadius_smul_comparison, massRadius_antitone_measure}`.
`exists_exp_neg_mul_rpow_le` (M02) and `phiDist_global` (M01) are visible from M09 and have the needed form; they are still `sorry`.
