# M05 Diagonal (Lemma 2.8, Propositions 2.10, 2.11)
**lemma2_8a, lemma2_8c.** `lemma19a_pow`/`lemma19c` with `p = 2`, and `dσ = ρ(w)⁻²dm ≤ Cρ(z)⁻²dm` on `D^r(z)` (`corollary3` with `max r 1`).

**proposition2_10, lower bound.** `appendix_peak Cd 2` gives `P = P_z` with `P(z)=1`, `|P(ζ)| ≤ C e^{φ(ζ)-φ(z)}(1+q(z,ζ))^{-2}`. Then `∫|P|²e^{-2φ}dm ≤ C²e^{-2φ(z)}∫(1+|z-ζ|/ρ(z))^{-4}dm(ζ) = C' e^{-2φ(z)}ρ(z)²` (polar coordinates or
`lintegral_rpow_le` for `ν = m`, `B = πρ(z)²`, `s = 2`; take the exponent of `P` large enough, `2δ ≥ 3`). So `P ∈ F²_φ` and `norm_sq_le` at `z`: `1 ≤ ‖K(z,z)‖ C' e^{-2φ(z)}ρ(z)²`. (The constant of the paper: `c₀` appears squared, and `M > 1`; NOTEBOOK.)

**upper bound.** `lemma2_8a` with `r=1` for `f = K_z` at the point `ζ`: `|K(z,ζ)|²e^{-2φ(ζ)} ≤ Cρ(ζ)⁻²∫|K_z|²e^{-2φ} = Cρ(ζ)⁻²K(z,z)` (*). With `ζ = z`: `K(z,z) ≤ C e^{2φ(z)}/ρ(z)²` (divide by `K(z,z) > 0`, from the lower bound, or treat `0`).

**proposition2_11.** Insert the upper bound in (*) and take square roots.

**proposition2_11_lower.** The paper uses the gradient estimate Lemma 2.8(b), which is false when `φ` is not smooth (`φ=|z|^b`, `0<b<1`, `f=1`: the gradient of `e^{-φ}` is unbounded at `0`; NOTEBOOK). It is replaced by `oscillation_small Cd 1 η`:
for `|ζ-z| ≤ δρ(z)`, `| |K_z(ζ)|e^{-φ(ζ)} - |K_z(z)|e^{-φ(z)} | ≤ η (∫_{D(z)}|K_z|²e^{-2φ}dσ)^{1/2} ≤ η C ρ(z)⁻¹ K(z,z)^{1/2} ≤ ηC' e^{φ(z)}ρ(z)⁻²`, and `|K_z(z)|e^{-φ(z)} ≥ c e^{φ(z)}ρ(z)⁻²`. Take
`η = c/(2C')`, `r = min(δ,1)`: `|K(z,ζ)| ≥ (c/2)e^{φ(z)+φ(ζ)}ρ(z)⁻²`, and `ρ(z) ≤ Cρ(ζ)` (`corollary3`).

## Implementation notes

* The upper estimate (*) is the private lemma `norm_kernel_sq_le`; the two lower bounds are cut out
  as `le_norm_kernel_self` (diagonal, from the peak function) and `le_norm_kernel_mul_exp_neg`
  (`|K(z,ζ)|e^{-φ(ζ)} ≥ c e^{φ(z)}ρ(z)⁻²` for `|ζ-z| ≤ δρ(z)`).
* The integral of `(1+|ζ-z|/ρ)⁻⁴` is computed with `integrable_one_add_norm` and a change of
  variables, not with polar coordinates.
* NOTEBOOK: Lemma 2.8(b) of the paper is false for a non-smooth weight; `oscillation_small` replaces
  it in the lower estimate (9).
