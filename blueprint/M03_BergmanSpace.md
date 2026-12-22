# M03 BergmanSpace
Let `ν = fockMeasure φ = weightedAreaMeasure univ (e^{-2φ})` (`U = ⊤`, `Measure.restrict_univ`). By `isBergmanMeasure_weightedAreaMeasure`, `IsBergmanMeasure ⊤ ν`.
Dictionary (first lemmas of the file): `MemLp (g e^{-φ}) 2 volume ↔ MemLp g 2 ν` with equal `eLpNorm` (`‖g‖²` against the density `e^{-2φ}`; a.e.-measurability is the same because the density is
continuous and positive), and `∫ F dν = ∫ F e^{-2φ} dm` (`integral_withDensity_eq_integral_toReal_smul`). So `MemFock φ 2 f` iff `f` is entire and in `L²(ν)`, that is, `f` represents an element of
`H = weightedBergmanSpace ℂ ⊤ ν`, and `WeightedBergmanSpace.of` / `representative` translate.

**existsUnique_isBergmanKernel.** `K(z,ζ) = conj (representative (RKHS.kerFun H z 1) ζ)`. `memFock` is clear; `reproducing` is `kerFun_one_inner` with `L2.inner_def`. *Uniqueness*: if `K, K'` are kernels, then for
fixed `z` the function `h(ζ) = conj K(z,ζ) - conj K'(z,ζ)` is in `F²_φ` and `∫ f conj h e^{-2φ} = 0` for all `f ∈ F²_φ`; `f = h` gives `h = 0` a.e., everywhere by continuity.

**conj_symm.** `K_z(ζ) = ∫K_z(w)K(ζ,w)e^{-2φ(w)}` and `K_ζ(z) = ∫K_ζ(w)K(z,w)e^{-2φ(w)}`, with `K_z(w) = conj K(z,w)`. The two integrals are complex conjugate, so `conj K(z,ζ) = K(ζ,z)`. No continuity of `φ` needed.

**continuous.** By uniqueness `K` is the kernel of `H`; `WeightedBergmanSpace.continuous_kernel` on `⊤ × ⊤` (`RKHS.kernel … z w 1` is `K(z,w)`), composed with `ℂ ≃ₜ ⊤`.

**self_eq_integral.** The reproducing property for `f = K_z` at `z`: `conj K(z,z) = ∫ |K(z,ζ)|² e^{-2φ}`, real.

**norm_sq_le.** Cauchy-Schwarz in the reproducing formula, and `self_eq_integral`.

**memFock_bergmanProj, integral_sub…, eLpNorm_bergmanProj_le.** For `g ∈ L²(ν)`, `bergmanProj φ K g = representative (orthogonalProjectionOnto H [g])` (`representative_orthogonalProjectionOnto`); then
`Submodule.sub_starProjection_mem_orthogonal`-type lemmas and `‖P‖ ≤ 1`.

**isCanonicalSolution_iff.** (⇐) If `v` is another solution, `IsWeakDbarSol univ (v-u) 0`; Weyl's lemma: `v - u = h` a.e. with `h` entire. If `v e^{-φ} ∉ L²`, its `eLpNorm` is `∞` (`v` is a.e. measurable, being locally integrable).
Otherwise `h ∈ F²_φ`, `u ⊥ h`, `‖v‖² = ‖u‖²+‖h‖² ≥ ‖u‖²`. (⇒) Let `h = P u`, `v = u - h`: also a solution (an entire function solves `∂̄h=0` weakly), and `‖u‖² = ‖v‖² + ‖h‖²`. Minimality gives `h = 0`, so
`u = u - Pu` is orthogonal to `F²_φ`.

**ae_eq.** `u - v = h` a.e., `h ∈ F²_φ`, `h ⊥ h`. **isCanonicalSolution_sub_bergmanProj.** From the characterization and the two properties of `P`.

Measurability: `eLpNorm` is `∞` for functions that are not a.e. strongly measurable, so the passage between `eLpNorm … 2` and `∫‖·‖²` needs `AEStronglyMeasurable` (entire functions; locally integrable solutions). The same in M05.

## Implementation notes
The results are proved in `WeightedFock/BergmanSpace.lean`.
* `norm_sq_le` has no continuity hypothesis, so it applies the Cauchy-Schwarz inequality to `f e^{-φ}` and `K_z e^{-φ}` in `L²(dm)`.
* In `isCanonicalSolution_iff` (⇒) the orthogonal projection of `u` onto `F²_φ` is taken directly in the Hilbert space, so no Bergman kernel is needed.
* Helpers: `IsBergmanKernel.bergmanProj_eq_representative` (`P g` is the holomorphic representative of the projection), `MemFock.toLp_mem_weightedBergmanSpace`, `norm_mul_ofReal_exp_sq`.
* SIMPLIFICATION: uniqueness of the kernel also follows from the argument of `conj_symm` applied to two kernels `K`, `K'` (`K' z ζ = conj (K ζ z) = K z ζ`), without integrability or continuity.
  The written proof (`∫ |K_z - K'_z|² e^{-2φ} = 0`) is the one formalized.
