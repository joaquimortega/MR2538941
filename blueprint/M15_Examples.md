# M15 Examples (`φ = |z|²`), and condition (1)
**massRadius_norm_sq.** `‖z‖^0 = 1` (`Real.rpow_zero`), so the measure is `4 dm`, translation invariant; `μ(D(z,r)) = 4πr²`, `ρ = 1/(2√π)`.
**canonicalOperator_norm_sq.** `isDoublingWeight_rpow` with `β = 2`; `bounded_canonicalOperator_iff`; `theorem1_3` and `ρ` constant `> 0` does not tend to `0` (`cocompact ℂ` is not `⊥`).
**exists_le_measure_ball_of_bounded** (in `Compactness`). `ρ ≤ B`, w.l.o.g. `B ≥ 1`. `1 = μ(D(z,ρ(z))) ≤ μ(D(z,B)) ≤ C_B μ(D(z,1))` by doubling (`measure_ball_two_pow_le`).
