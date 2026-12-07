# unnecessary-hypotheses: run `formal-papers-2026-12-07`, judge `claude-sonnet-5-5-high`

| Library | Sampled | Judged | Flagged | Rate | 95% CI | Cost |
|---|---:|---:|---:|---:|---:|---:|
| PaperLib (DeepMind) | 1000 | 100 | 8 | 8.0% | 4.1%–15.0% | $2.25 |
| Formal Papers (DeepMind) | 1000 | 100 | 6 | 6.0% | 2.8%–12.5% | $2.78 |

A flag is the judge's claim, not a verified fact: audit the list below. `none_found` means the judge found nothing it could justify.

## PaperLib (DeepMind) (8 flagged)

### [`MeasureTheory.tsupport_fourier_schwartzMul_modelPhase`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/NonlinearKineticDecoupling/SepC2/BroadNarrow.lean#L522-L675) — `paperlib-0008`

Snippet: `samples/paperlib/paperlib-0008.lean`

- `(hA : 1 ≤ A)` (theorem): The proof only uses A ≥ -1, and that follows from the other hypotheses at the only point where it is needed. The proof introduces ξ ∈ tsupport(𝓕(sepSchMul ψ H)) and extracts ζ ∈ tsupport(𝓕 H) from the thickening. Then hH puts ζ in the vertical neighbourhood of hypersurfaceCube α ((A+1)K⁻¹). Here hypersurfaceCube c r = {x | ∀ i, |x i - c i| ≤ r/2}. Applying this at i = 0 (Fin (k+1) is nonempty) gives 0 ≤ |ζ_0 - α_0| ≤ (A+1)K⁻¹/2. Since K ≥ 1 > 0, this gives A+1 ≥ 0. If A < -1 the cube is empty, so no such ζ exists and the conclusion holds vacuously. Every later use of hA works with A ≥ -1: A+3 ≥ 0 for norm_modelRawNormal_le, whose only requirement is 0 ≤ R; (A+1)K⁻¹ ≤ (A+1) from K⁻¹ ≤ 1; (A+1)/2+2 ≤ A+3; the positivity facts about (M+1)(A+4)(k+1); and hcoef_le (nlinarith) needing (M+1)/2 ≤ (M+1)(k+1). The only change to the proof is to derive hA' : -1 ≤ A from hζ.1 0 right after obtaining ζ. The facts hCg_ge2 and hR_pos (which currently use positivity and so implicitly hA) then come after that step. A few positivity calls on A+3 or A+4 become nlinarith or explicit nonnegativity facts. The statement is unchanged and still true.

### [`ProbabilityTheory.sum_sub_pow_mul_lpeWeight_eq_zero`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/Nonparametric/LocalPolynomial.lean#L358-L372) — `paperlib-0010`

Snippet: `samples/paperlib/paperlib-0010.lean`

- `(hh : h ≠ 0)` (theorem): hh follows from hdet together with hr1 and hrk. Since 1 ≤ r ≤ k, we have k ≥ 1, so Fin (k+1) has an index rFin = ⟨r, _⟩ ≠ 0. Suppose h = 0. Then (t i - x)/0 = 0 for every i, so lpeBasisVec k 0 r = 0^r/r! = 0 for r ≥ 1. By lpeGramMatrix_apply, row rFin of the Gram matrix is Σ wt i * (lpeBasisVec k 0 rFin * _) = 0. A matrix with a zero row has determinant 0 (Matrix.det_eq_zero_of_row_eq_zero), which contradicts IsUnit det. So the proof can begin with `have hh : h ≠ 0 := by rintro rfl; ...` and the rest is unchanged. The statement without hh is therefore true, because its hypotheses are contradictory when h = 0.

### [`ProbabilityTheory.AdaptiveHuber.huberLoss_le_mul_abs`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/Robust/HuberLoss.lean#L171-L178) — `paperlib-0028`

Snippet: `samples/paperlib/paperlib-0028.lean`

- `(hγ : 0 ≤ γ)` (theorem): The statement holds for all real γ. If |u| ≤ γ then γ ≥ |u| ≥ 0 automatically, and the goal |u|^2/2 ≤ γ*|u| follows from (γ-|u|)*|u| ≥ 0 (nlinarith with h and abs_nonneg u, which the proof already uses). If γ < |u| (always the case when γ < 0), the loss is γ|u| - γ^2/2 ≤ γ|u| by sq_nonneg γ, again without using hγ. The helper lemmas huberLoss_of_abs_le and huberLoss_of_lt_abs take no sign hypothesis on γ. The existing proof never uses hγ, so deleting it needs no change.

### [`ContDiff.norm_sub_le_two_pow_of_norm_fderiv_poly_growth`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Calculus/CubicTaylor.lean#L490-L501) — `paperlib-0034`

Snippet: `samples/paperlib/paperlib-0034.lean`

- `(hC : 0 ≤ C)` (theorem): hC follows from hbound. Specialising at z = 0 gives 0 ≤ ‖fderiv ℝ f 0‖ ≤ C * (1 + ‖(0:E)‖ ^ q). The factor 1 + ‖0‖^q is at least 1, so it is positive. A nonnegative product with a positive right factor forces C ≥ 0 (for example via `nonneg_of_mul_nonneg_left`). E has the element 0, so there is no empty-type degenerate case. The proof can therefore derive `have hC : 0 ≤ C := ...` from `hbound 0` and `norm_nonneg`, then call `norm_sub_le_of_norm_fderiv_poly_growth hf hC hbound x y` as before. The statement is unchanged and stays true.

### [`Graph.ncard_edgeVertexSpan_union_add_one_le_of_inter_nonempty`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/RigiditySymmetricFrameworks/SparsityMatroid.lean#L346-L357) — `paperlib-0035`

Snippet: `samples/paperlib/paperlib-0035.lean`

- `(hB : B.Finite)` (theorem): hB is used only to get finiteness of S_B = G.edgeVertexSpan B (for ncard_union_add_ncard_inter). Without it the statement still holds. Let S_A = edgeVertexSpan A, which is finite by hA, and nonempty by hne, so 1 ≤ S_A.ncard. By edgeVertexSpan_union the span of A ∪ B is S_A ∪ S_B. Case S_B finite: the original proof works unchanged (ncard_union_add_ncard_inter, ncard_pos on the finite S_A ∩ S_B, omega). Case S_B infinite: S_B.ncard = 0, and S_A ∪ S_B is infinite as a superset of S_B so its ncard is 0 as well. The goal reduces to 0 + 1 ≤ S_A.ncard + 0, which holds since 1 ≤ S_A.ncard. The proof just needs a by_cases on S_B.Finite. (The case B infinite but S_B finite falls under the first case.)

### [`PaperLib.ProbabilityTheory.posDef_hilbertMalliavinMatrix_iff_linearIndependent`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Malliavin/MalliavinDensity.lean#L580-L590) — `paperlib-0066`

Snippet: `samples/paperlib/paperlib-0066.lean`

- `[Finite κ]` (theorem): The statement elaborates without it. `hilbertMalliavinMatrix` needs only `NormedAddCommGroup H` and `InnerProductSpace ℝ H`, and gives a `Matrix κ κ ℝ` for any `κ`. In this Mathlib, `Matrix.PosDef M` is defined as `M.IsHermitian ∧ ∀ ⦃x : n →₀ R⦄, x ≠ 0 → 0 < x.sum ...`. That definition uses finitely supported vectors, not `Fintype n`. `LinearIndependent` also needs no finiteness. The proof's second rewrite is `Matrix.posDef_gram_iff_linearIndependent`, and that lemma has no `Fintype` or `Finite` hypothesis. Its variables are only `{E n α 𝕜 : Type*}`, `[RCLike 𝕜]`, `[NormedAddCommGroup E]` and `[InnerProductSpace 𝕜 E]`. The first rewrite, `hilbertMalliavinMatrix D F ω = Matrix.gram ℝ ...`, is proved by `ext j k; simp [hilbertMalliavinMatrix_apply, Matrix.gram_apply]`, which is also finiteness-free. The only use of `[Finite κ]` is the line `cases nonempty_fintype κ`, which can be deleted. This holds for empty and infinite `κ` too: both sides follow Mathlib's general iff, and for empty `κ` both sides are true.

### [`IsPrimitiveRoot.sum_coprime_pow_eq_moebius_of_coprime`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/MulChar/GaloisTrace.lean#L352-L358) — `paperlib-0077`

Snippet: `samples/paperlib/paperlib-0077.lean`

- `(hm : 0 < m)` (theorem): The statement is also true for m = 0. Then `Finset.range 0` is empty, so the sum is 0, and `μ 0 = 0` by `ArithmeticFunction.map_zero` (`f 0 = 0` for every arithmetic function), so the cast to R is 0. Both sides are 0, and `hζ` and `hk` impose no obstruction. A proof without `hm` is `rcases Nat.eq_zero_or_pos m with rfl | hm`. The first case is closed by `simp [ArithmeticFunction.map_zero]`. The second case is the existing proof, which uses `sum_coprime_pow_eq_sum_divisors_moebius hm hζ k`. Neither `hm` nor the other hypotheses are needed to state the conclusion; `m` still appears in `hζ`, `hk` and the conclusion.

### [`ProbabilityTheory.MicroscopicLimit.lineSpatialPairing_pos_cadlag_grid`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/SingularSPDE/MicroscopicLimit/PosMartBridge.lean#L1082-L1108) — `paperlib-0098`

Snippet: `samples/paperlib/paperlib-0098.lean`

- `(_hεT : ε ≤ T)` (theorem): The proof never uses this hypothesis. The name is underscore-prefixed, and the proof has no `assumption`, `omega` or `simp [*]` that could pick it up. It does use hT, hε, haN and the membership facts r.2.1 and r.2.2 for r : Icc ε T. The hypothesis is not needed for the statement to elaborate, because ε and T appear in other binders and in the conclusion's `Icc ε T`. The statement is also still true without it. If ε > T, the index type Icc ε T is empty and the function is trivially cadlag. If ε ≤ T, the same proof applies. So the binder can be deleted and the proof stays unchanged.


## Formal Papers (DeepMind) (6 flagged)

### [`Papers.arxiv_2512_14015.riccati_unique_and_posDef`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2512.14015/Papers/arxiv_2512_14015/WavepacketDynamics.lean#L333-L451) — `formal-papers-0021`

Snippet: `samples/formal-papers/formal-papers-0021.lean`

- `(hD : (diffusionDiffMatrix α β γ).PosSemidef)` (theorem): The conclusion does not mention hD. In the current proof it is used only to make `invCovEvolution` solve the Riccati ODE (`hasDerivAt_invCovEvolution`) and to make it positive definite (`posDef_invCovEvolution`). I think the theorem stays true without it, because the hypotheses hG_ode and hG0 already give a global solution G on [0,∞).

Here D_R = Γ₁ − B = −diffusionDiffMatrix.

1. G is symmetric. The matrix gammaTwo+lambShift is block-diagonal with diagonal blocks, so A_RT = A_Rᵀ. D_R is symmetric. Hence Gᵀ solves the same locally Lipschitz ODE as G with the same initial value G 0, so G = Gᵀ.

2. Let T* be the supremum of T such that G(t) is positive definite on [0,T]. T* > 0 because G 0 is positive definite and G is continuous. On [0,T*), S := G⁻¹ satisfies the linear Lyapunov ODE S' = −A_R S − S A_Rᵀ + diffusionDiffMatrix, by the formula in the conclusion. This is the ODE that defines `covEvolution`, with S(0) = (G 0)⁻¹. By uniqueness of the linear ODE (`Matrix.eq_diffLyapunovSol`), S = covEvolution on [0,T*). The proof already uses the same uniqueness step in `huniq`.

3. `covEvolution` is continuous (`continuous_covEvolution`, which needs only hH, not hD). So ‖S‖ ≤ M on [0,T*]. Then λ_min(G(t)) = 1/λ_max(S(t)) ≥ 1/M > 0 on [0,T*). By continuity of G, G(T*) ≥ (1/M)·I is positive definite. Positive definiteness is an open condition, so G stays positive definite slightly past T*. If T* were finite, this would contradict its definition, so T* = ∞.

4. Hence G(t) is positive definite for every t ≥ 0, and G t = (covEvolution t)⁻¹ = invCovEvolution (G 0)⁻¹ t. The symmetry, positive definiteness and the HasDerivAt statement for G⁻¹ then follow by the existing last part of the proof.

The degenerate cases are consistent. If Diff were not positive semidefinite and the Riccati solution blew up in finite time, no G satisfying hG_ode would exist, so the statement holds vacuously. The proof would change by replacing the uses of `hasDerivAt_invCovEvolution` and `posDef_invCovEvolution` with this continuation argument. The Gronwall uniqueness step `huniq` would still work, but it needs `Gtilde` to satisfy the ODE, which is why `huniq` would be re-derived through S = G⁻¹ on the maximal interval where G is positive definite.

### [`Papers.arxiv_2606_13234.oneJumpIter_append_right`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2606.13234/Papers/arxiv_2606_13234/MinorizationTrajectories.lean#L1155-L1178) — `formal-papers-0033`

Snippet: `samples/formal-papers/formal-papers-0033.lean`

- `(_ha₂' : a₂' < 2 * K₂)` (theorem): The proof never uses this hypothesis. It is already named with an underscore, and none of the tactic steps refer to it. The statement is also true without it. In the second block, with r < K₂, the half-steps of ebeIter run at indices 2(K₁+r) and 2(K₁+r)+1. These are compared with a₁ and with 2K₁+a₂'. Since a₁ < 2K₁ (hypothesis ha₁, which stays), neither index equals a₁. Also 2(K₁+r) = 2K₁+a₂' iff 2r = a₂', and 2(K₁+r)+1 = 2K₁+a₂' iff 2r+1 = a₂'. These are exactly the tests in oneJumpIter. If a₂' ≥ 2K₂, neither test ever fires for r < K₂, on either side, so the two sides still agree. The base case calls oneJumpIter_append_left, which needs only 2K₁ ≤ 2K₁+a₂', and that holds for any a₂'. So the proof goes through unchanged after deleting the binder.

### [`Papers.arxiv_2506_15636.cssCodeSpace_state_restoration_of_equiv`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2506.15636/Papers/arxiv_2506_15636/PauliCSS.lean#L756-L767) — `formal-papers-0042`

Snippet: `samples/formal-papers/formal-papers-0042.lean`

- `[Finite m_X]` (theorem): The statement only uses Matrix.checkedBy (ker of mulVecLin, needs only Fintype ι), Submodule.euclideanDual (Fintype ι) and cssCodeSpace (defined by ∀ i / ∀ j over arbitrary index types), none of which needs finiteness of m_X. The result stays true: ι → ZMod 2 is finite, so Set.range H_X is finite; replace H_X by the matrix H_X' indexed by the subtype ↥(Set.range H_X) (rows themselves). Then H_X'.checkedBy = H_X.checkedBy (same set of row constraints) and membership in cssCodeSpace transfers from H_X to H_X' (the conditions only involve the set of rows). Apply the existing cssCodeSpace_state_restoration to the finite-index matrices; the conclusion does not mention H_X. Hence the hypothesis can be dropped (it is used only to call the finite version). Independent of and deletable together with [Finite m_Z].
- `[Finite m_Z]` (theorem): Same argument as for m_X: checkedBy, euclideanDual and cssCodeSpace make sense for arbitrary m_Z; the range of H_Z is a finite set of vectors in the finite type ι → ZMod 2, so one can pass to the subtype-indexed matrix with the same checkedBy and the same cssCodeSpace membership, and then apply the finite-index lemma. The statement remains true and provable without Finite m_Z.

### [`Papers.arxiv_2608_18067.gadgetScaleC_pos`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2608.18067/Papers/arxiv_2608_18067/HardnessGadget.lean#L1088-L1091) — `formal-papers-0054`

Snippet: `samples/formal-papers/formal-papers-0054.lean`

- `(hn : 1 ≤ n)` (theorem): gadgetScaleC n M = 2 * gadgetLambda n M + 2, and gadgetLambda n M = 2*M*gadgetK n/(gadgetRho n)^2 with gadgetK n = n^2 and gadgetRho n = 1/(100*n). For n = 0, gadgetRho 0 = 1/0 = 0, so gadgetLambda 0 M = 0 and gadgetScaleC 0 M = 2 > 0, so the statement is still true. For every n, gadgetLambda n M is a nonnegative quotient (cast M ≥ 0, n^2 ≥ 0, denominator is a square), so 2*Λ + 2 > 0. Proof without hn: `unfold gadgetScaleC gadgetLambda gadgetK gadgetRho; positivity`. Positivity does not need n ≠ 0 here, since the numerator and denominator are both nonnegative and the +2 makes the sum strictly positive. The existing proof uses hn only to rewrite via gadgetScaleC_eq_poly.

### [`Papers.arxiv_2308_13189.sliceOffset_add_self_lt_slots`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2308.13189/Papers/arxiv_2308_13189/Packing.lean#L822-L869) — `formal-papers-0066`

Snippet: `samples/formal-papers/formal-papers-0066.lean`

- `(hCx : Cx = k * Cw)` (theorem): The hypothesis is only used to get Cx/2 = k*m and to call the private lemma sliceOffset_add_shift. Neither is needed for the result. Write m := Cw/2 ≥ 1 and t := pairIndex Cx c'. From hslice, p = t/m, so p*m ≤ t < p*m+m. Case c' ≥ Cx/2: t = Cx-1-c' and falconOffset Cx Cx c' = (Cx+2)*t ≥ (Cx+2)*p*m. So sliceOffset = (Cx+2)*(t-p*m) ≤ (Cx+2)*(m-1), and c' ≤ Cx-1. The sum is < Cx+1+(m-1)*(Cx+2). Case c' < Cx/2: t = c' and falconOffset = Cx + c'(Cx+1) = (Cx+2)c' + (Cx-c') ≥ (Cx+2)*p*m. So sliceOffset + c' = Cx + (Cx+2)(c'-p*m) ≤ Cx+(Cx+2)(m-1) < the bound. Both cases need only c' < Cx, Even Cw and 2 ≤ Cw, and the proof's existing omega steps would be reused. k then appears nowhere else, so it is dropped as well. This can be deleted on its own, but hCx and hCw cannot both be deleted: with Cw = 0, Cx = 4, c' = 1 the claim fails.
- `(hCw : 2 ≤ Cw)` (theorem): This is redundant given hEven and hCx. Even Cw with Cw < 2 forces Cw = 0, so hCx gives Cx = k*0 = 0 and c' : Fin 0 is impossible, making the statement vacuous. The proof can do rcases on m: if m = 0, derive Cx = 0 and use c'.isLt to close the goal. Otherwise 2 ≤ m+m follows by omega, which supplies the hCw argument to sliceOffset_add_shift. It can be dropped on its own, but not together with hCx (see above), and not together with hEven (Cw = 1, Cx = 4, c' = 1 is a counterexample).
- `(hEven : Even Cw)` (theorem): With hCw : 2 ≤ Cw kept, the evenness is not needed. Put m := Cw/2 ≥ 1. falconPackedSlots Cx Cw = Cx+1+(m-1)*(Cx+2) holds by unfolding the definition. sliceOf gives p = pairIndex/m. The same inequality argument as for hCx goes through, since it only uses m ≥ 1, p*m ≤ t < p*m+m and c' < Cx. I checked small odd cases (Cw = 3 and 5) and they hold. It can be deleted on its own, but not together with hCw.

### [`Papers.arxiv_2412_15709.IsOneUniform.inner_eq_div`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2412.15709/Papers/arxiv_2412_15709/Basic.lean#L1013-L1026) — `formal-papers-0077`

Snippet: `samples/formal-papers/formal-papers-0077.lean`

- `(hN : 0 < N)` (theorem): The theorem takes `i : Fin N`, so N is positive automatically: `Fin.pos i : 0 < N` (core, Init/Data/Fin/Basic.lean). The statement therefore stays true without hN, since any instance of it already has N > 0. In the proof, replace `hN.ne'` with `(Fin.pos i).ne'`, i.e. `have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'`. The rest of the proof is unchanged.

