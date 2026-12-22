# M04 Regularization (Proposition 2.9)
`MMO.theorem14_regular Cd` gives `Cd', K, C`, and for `(φ,μ)`: with `Φ = φ + smoothingPot μ`, `w = smoothedDens μ`: `IsRegularWeight Φ w Cd' K`, `IsComparableWeight φ μ Φ (densityMeasure w) C`, `Φ` and `w` smooth.
*`ΔΦ = w`*: both `densityMeasure w` and `(ΔΦ)dm` are the measure of `Φ`: for a test function `χ`, `∫ χ w = ∫ Φ Δχ = ∫ χ ΔΦ` (`integral_mul_laplacian` for the weight and Green's formula for smooth functions in the
toolkit/Tau Ceti), so the continuous functions `w` and `ΔΦ` agree. Then the fields of `IsRegularization` are: `|φ-Φ| ≤ C`; `K⁻¹/ρ_Φ² ≤ w ≤ K/ρ_Φ²` and `C⁻¹ρ ≤ ρ_Φ ≤ Cρ`, so take `A = max(C, K C²)` (`≥ 1`).

## Implementation notes

* `ΔΦ = w` is the private lemma `laplacian_eq_of_densityMeasure`, stated for any `C²` function `Φ`
  and continuous `w ≥ 0` with `IsSubharmonicWeight univ Φ (densityMeasure w)`.
* `A = max 1 (max C (K C²))`.
