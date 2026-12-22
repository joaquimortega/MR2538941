# M15 Examples (`φ = |z|²`)
**massRadius_norm_sq.** `‖z‖^0 = 1` (`Real.rpow_zero`), so the measure is `4 dm`, translation invariant; `μ(D(z,r)) = 4πr²`, `ρ = 1/(2√π)`.
**canonicalOperator_norm_sq.** `isDoublingWeight_rpow` with `β = 2`; `bounded_canonicalOperator_iff`; `theorem1_3` and `ρ` constant `> 0` does not tend to `0` (`cocompact ℂ` is not `⊥`).

## Implementation notes
* SIMPLIFICATION: `ρ = 1/(2√π)` is not computed; the radius is constant because `4 dm` is translation invariant, and positive as for every doubling measure.
