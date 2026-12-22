# Blueprint: pointwise estimates for the Bergman kernel of the weighted Fock space
Paper: J. Marzo, J. Ortega-Cerdà, J. Geom. Anal. 19 (2009), 890-910. The `.lean` files of `WeightedFock/` are the source of the statements;
the documents `Mxx_*.md` contain the proofs. Reference [MMO03] of the paper is the vendored library `MarcoMassanedaOrtega/` (names `MMO.*`).

| Module | Lean file | Paper | Depends on |
|---|---|---|---|
| M00 | `Defs` | Section 1, Definition 2.5 | MMO.Defs |
| M01 | `Metric` | Lemma 2.6 | M00, MMO.Metric |
| M02 | `Integrability` | Lemma 2.7, integrals of the kernels, Schur's test | M01, MMO.Integrals |
| M03 | `BergmanSpace` | kernel, projection, canonical solution | M00, Tau Ceti Bergman.Kernel |
| M04 | `Regularization` | Proposition 2.9 | M00, MMO.Regularization |
| M05 | `Diagonal` | Lemma 2.8, Propositions 2.10, 2.11 | M03, MMO.Local, MMO.Appendix |
| M06 | `AveragedPower` | averages of `|x|^ε`; Lemma 3.6 | toolkit |
| M07 | `Psi` | Lemmas 3.1, 3.2, 3.3 | M04, M06 |
| M08 | `Berndtsson` | Theorems 3.4, 3.5 | M03, toolkit Hörmander |
| M09 | `MainEstimate` | Theorem 1.1, estimate (3) | M02, M05, M07, M08 |
| M10 | `SolutionKernel` | Theorem 1.2 for `G` | M09 |
| M11 | `CanonicalKernel` | Theorem 1.2 for `C` | M10 |
| M12 | `TestFunctions` | the functions `u_j` of Section 4 | M11 |
| M13 | `Compactness` | Theorem 1.3 | M12, Tau Ceti Hilbert-Schmidt |
| M14 | `Weighted` | Proposition 1.4 | M13 |
| M15 | `Examples` | the weight `|z|²` | M13, MMO.Examples |

Conventions. `Δ` is the standard Laplacian, `μ = Δφ`; `ddbar = ∂∂̄ = Δ/4`. `ρ = massRadius μ`, `q(z,ζ) = qdist μ z ζ = |z-ζ|/ρ(z)`, `d = phiDist μ`,
`σ = sigmaMeasure μ = ρ⁻² dm`, `D^r(z) = rhoBall μ z r`. Every constant depends only on the doubling constant `Cd` (and on the listed parameters):
the order of quantifiers `∀ Cd, ∃ C, ∀ φ μ` says so. From `hφ : IsDoublingWeight φ μ` and `hd : IsDoublingWith μ Cd`, `hφ.isDoublingMeasure hd : IsDoublingMeasure μ Cd`.
No result of the literature is a hypothesis.
