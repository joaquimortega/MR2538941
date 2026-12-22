# M12 TestFunctions (the functions `u_w`)
**isCanonicalSolution_testSolution.** `u_w` is `C^∞`, `∂̄u_w = k_w` classically, so weakly (toolkit). `∫|u_w|²e^{-2φ} ≤ C∫|z-w|²ρ(z)⁻²e^{-2d^ε}dm(z) = C∫|z-w|²e^{-2d^ε}dσ ≤ Cρ(w)²` (`norm_normKernel_le`, `lemma2_7`, `k=2`). *Orthogonality:* for every `b`, `(z-w)K_b(z) ∈ F²_φ` (`|z-w|² ≤ 2|z-b|²+2|b-w|²`, `lemma2_7` with `k=2` and `k=0`), so
`∫(z-w)K_b(z)conj(k_w(z))e^{-2φ} = 0`, the value at `w` of `(z-w)K_b`, up to a factor. Conjugating, `∫K(b,z)u_w(z)e^{-2φ(z)}dm(z) = 0`: `P u_w = 0`. By `integral_sub_bergmanProj_mul_conj`, `u_w ⊥ F²_φ`. (The density of the kernels, in the paper, is this argument.) `isCanonicalSolution_iff`.

**eLpNorm_testSolution.** Upper: above. Lower: `lemma2_8c` with `r = 1/2`, `s = 1` for `k_w` at `w`: `∫|u_w|²e^{-2φ} ≥ ¼ρ(w)²∫_{D(w)\D^{1/2}(w)}|k_w|²e^{-2φ} ≥ cρ(w)⁴|k_w(w)|²e^{-2φ(w)} = cρ(w)⁴K(w,w)e^{-2φ(w)} ≥ c'ρ(w)²`.

**norm_inner_testSolution_le.** `lemma2_7_tail` with `k=2`: there is `r` with `∫_{D^r(w)^c}|u_w|²e^{-2φ} ≤ η'²ρ(w)²`. Let `R > 2r`: `D^r(a)∩D^r(b) = ∅`. Over `D^r(a) ⊆ D^r(b)^c`: Cauchy-Schwarz, `≤ ‖u_a‖η'ρ(b) ≤ Cη'ρ(a)ρ(b)`; over `D^r(a)^c`: `≤ η'ρ(a)‖u_b‖`. Take `2Cη' ≤ η`.

**exists_subseq_far.** `ρ(z) ≤ C|z|^β` for `|z|>1`, `β<1`. We may take `R ≥ 0`. Choose `n_j` by recursion with `|w_{n_j}| ≥ T`, where `Rρ(z) ≤ |z|/2` for `|z| ≥ T`, and `|w_{n_j}| ≥ 2|w_{n_i}| + Rρ(w_{n_i})` for `i<j`. Then `|w_{n_i}-w_{n_j}| ≥ |w_{n_j}|-|w_{n_i}| ≥ max(|w_{n_j}|/2, Rρ(w_{n_i}))`.
