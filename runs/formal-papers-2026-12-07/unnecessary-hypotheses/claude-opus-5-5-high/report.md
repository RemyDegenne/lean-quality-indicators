# unnecessary-hypotheses: run `formal-papers-2026-12-07`, judge `claude-opus-5-5-high`

| Library | Sampled | Judged | Flagged | Rate | 95% CI | Cost |
|---|---:|---:|---:|---:|---:|---:|
| PaperLib (DeepMind) | 1000 | 1000 | 97 | 9.7% | 8.0%–11.7% | $52.60 |
| Formal Papers (DeepMind) | 1000 | 1000 | 128 | 12.8% | 10.9%–15.0% | $61.26 |

A flag is the judge's claim, not a verified fact: audit the list below. `none_found` means the judge found nothing it could justify.

## PaperLib (DeepMind) (97 flagged)

### [`MeasureTheory.tsupport_fourier_schwartzMul_modelPhase`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/NonlinearKineticDecoupling/SepC2/BroadNarrow.lean#L522-L675) — `paperlib-0008`

Snippet: `samples/paperlib/paperlib-0008.lean`

- `(hA : 1 ≤ A)` (theorem): Split on A. Case A < -1: since 1 ≤ K, K⁻¹ > 0, so the radius (A+1)*K⁻¹ is negative. hypersurfaceCube c r = {x | ∀ i, |x i - c i| ≤ r/2} and Fin (k+1) is nonempty, so the cube is empty, the vertical neighbourhood in hH is empty, and tsupport (𝓕 H) = ∅. For ξ in the left-hand support, tsupp_four_sepSchMul_sub with some r > 0 gives ζ ∈ tsupport (𝓕 H), a contradiction. Take r = 1/(2R) if R > 0. If R ≤ 0, Metric.ball 0 (1/(4R)) is empty, so hψ makes tsupport (𝓕 ψ) empty, and r = 1 works. Case A ≥ -1: the existing proof goes through, since every use of A only needs A ≥ -1. (M+1)(A+4)(k+1) ≥ 0 because M ≥ 0 (hη.1) and A+4 ≥ 3, so C_grad ≥ 2 and R > 0, K ≤ R follow. In hζ_coord, gcongr needs A+1 ≥ 0, and (A+1)/2 + 2 ≤ A+3 is equivalent to A ≥ -1. norm_modelRawNormal_le and the positivity step in hlin need 0 ≤ A+3. hcoef_le reduces to (M+1)/2 ≤ (M+1)(k+1), which does not involve A. The cube part of the conclusion is a ring identity.

### [`ProbabilityTheory.sum_sub_pow_mul_lpeWeight_eq_zero`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/Nonparametric/LocalPolynomial.lean#L358-L372) — `paperlib-0010`

Snippet: `samples/paperlib/paperlib-0010.lean`

- `(hh : h ≠ 0)` (theorem): When h = 0, the other hypotheses are contradictory, so the statement holds vacuously. Since (t i - x) / 0 = 0 (div_zero), every term of lpeGramMatrix k s wt t 0 x is wt i • vecMulVec (lpeBasisVec k 0) (lpeBasisVec k 0). From hr1 and hrk we get 1 ≤ k, so the index 1 : Fin (k+1) exists, and lpeBasisVec k 0 1 = 0^1/1! = 0. By lpeGramMatrix_apply, row 1 of the Gram matrix is ∑ i ∈ s, wt i * (0 * …) = 0 in every column. Matrix.det_eq_zero_of_row_eq_zero (Mathlib, LinearAlgebra/Matrix/Determinant/Basic.lean) then gives det = 0, and 0 is not a unit in ℝ, contradicting hdet. This also covers s = ∅, where the matrix is 0, and k = 0 cannot occur because 1 ≤ r ≤ k. Proof without hh: `by_cases hh : h = 0`. In the h = 0 case, derive False from hdet as above. Otherwise run the existing proof unchanged; its field_simp step is the only use of hh.

### [`ProbabilityTheory.AdaptiveHuber.huberLoss_le_mul_abs`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/Robust/HuberLoss.lean#L171-L178) — `paperlib-0028`

Snippet: `samples/paperlib/paperlib-0028.lean`

- `(hγ : 0 ≤ γ)` (theorem): The proof never uses hγ. It splits on whether |u| ≤ γ, using huberLoss_of_abs_le (h : |u| ≤ γ) and huberLoss_of_lt_abs (h : γ < |u|); I checked that neither lemma assumes 0 ≤ γ. Case |u| ≤ γ: the loss is u²/2 = |u|²/2. Since |u| ≥ 0 and γ - |u| ≥ 0, their product is nonnegative, so |u|²/2 ≤ |u|² ≤ γ|u|. This case forces γ ≥ |u| ≥ 0 by itself, and nlinarith [abs_nonneg u] finds the product from the branch hypothesis. Case γ < |u|: the loss is γ|u| - γ²/2 ≤ γ|u| because γ² ≥ 0 (linarith [sq_nonneg γ]), which holds for any real γ. If γ < 0, the first case cannot occur and the second still holds, so the statement is true for all real γ. The proof should go through unchanged without hγ.

### [`ContDiff.norm_sub_le_two_pow_of_norm_fderiv_poly_growth`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Calculus/CubicTaylor.lean#L490-L501) — `paperlib-0034`

Snippet: `samples/paperlib/paperlib-0034.lean`

- `(hC : 0 ≤ C)` (theorem): hC follows from hbound. At z = 0 (which exists in every normed space, including a trivial one), 0 ≤ ‖fderiv ℝ f 0‖ ≤ C * (1 + ‖0‖ ^ q). The factor 1 + ‖0‖ ^ q is strictly positive: it is 2 if q = 0 (since 0^0 = 1) and 1 if q > 0. Hence 0 ≤ C, e.g. via nonneg_of_mul_nonneg_left or nlinarith from (norm_nonneg _).trans (hbound 0). The proof changes only by a first line `have hC : 0 ≤ C := ...` derived this way; the rest, which passes hC to norm_sub_le_of_norm_fderiv_poly_growth and gcongr, stays as is.

### [`Graph.ncard_edgeVertexSpan_union_add_one_le_of_inter_nonempty`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/RigiditySymmetricFrameworks/SparsityMatroid.lean#L346-L357) — `paperlib-0035`

Snippet: `samples/paperlib/paperlib-0035.lean`

- `(hA : A.Finite)` (theorem): Let X = G.edgeVertexSpan A and Y = G.edgeVertexSpan B. `edgeVertexSpan_union` holds with no assumptions, so the goal is ncard (X ∪ Y) + 1 ≤ ncard X + ncard Y. Y is finite by `finite_edgeVertexSpan hB`. Y is nonempty because it contains the point of X ∩ Y given by `hne`. Split on whether X is finite. (1) X finite: the existing proof works unchanged (ncard_union_add_ncard_inter, then ncard_pos on the intersection, then omega). (2) X infinite: X ∪ Y is infinite (Infinite.mono subset_union_left), so both ncard X and ncard (X ∪ Y) are 0 (Set.Infinite.ncard). The goal becomes 1 ≤ ncard Y, which holds by ncard_pos, since Y is finite and nonempty. So the statement stays true and provable without hA. By symmetry hB can be dropped instead, but not both. If X and Y are both infinite (e.g. an infinite star with A = B = all edges), the left side is 1 and the right side is 0.
- `(hB : B.Finite)` (theorem): This is symmetric to hA. With hA kept, X = G.edgeVertexSpan A is finite and nonempty (it contains the point from `hne`). If Y = G.edgeVertexSpan B is finite, the original proof applies. If Y is infinite, then X ∪ Y is infinite, so ncard Y = ncard (X ∪ Y) = 0 (Set.Infinite.ncard). The goal reduces to 1 ≤ ncard X, which holds by ncard_pos. Only one of hA and hB can be deleted: if both are dropped, X and Y can both be infinite, and then 1 ≤ 0 fails.

### [`PaperLib.GaloisRepresentation.ModularNewform.ModularSymbolFreeness.homZModTensorEquivHom_baseChange_dual`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/GaloisRepresentation/ModularNewform/ModularSymbolFreeness.lean#L992-L1001) — `paperlib-0048`

Snippet: `samples/paperlib/paperlib-0048.lean`

- `[Module ℤ M]` (theorem): Every additive commutative group already has a ℤ-module structure, which Mathlib supplies as the instance `AddCommGroup.toIntModule`. If the binder is deleted, instance search fills in that canonical structure wherever the statement needs a ℤ-module structure: `Module.Finite ℤ M`, `Module.Free ℤ M`, `Module.End ℤ M`, `homZModTensorEquivHom M n A` and `dualAddHomZMod n T`. The statement therefore elaborates with unchanged text. It is just the original theorem applied to the canonical instance, so it stays true; ℤ-module structures on an additive group are unique anyway, so no generality is lost. The proof uses no property of the module instance: it inducts on `z`, then uses `ext`/`simp [LinearMap.baseChange_tmul]` and the `map_add` rewrites, all of which go through unchanged with the canonical instance.

### [`InformationTheory.diffEntropy_le_conv_right`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/InformationTheory/Entropy/EntropyPowerInequality.lean#L152-L235) — `paperlib-0059`

Snippet: `samples/paperlib/paperlib-0059.lean`

- `(hμ2 : MemLp id 2 μ)` (theorem): `hμ2` is not mentioned anywhere else in the statement. The proof uses it only to get a finite second moment for μ∗ν, which feeds the Gaussian-KL argument. The statement is still true without it.

Definitions: `diffEntropy μ = relDiffEntropy volume μ`, which is minus the TauCeti `boltzmannEntropy`. That in turn is `potentialEnergy (ρ log ρ)`, defined as ⊤ when ∫(ρ log ρ)^+ = ∞ and as A − B (positive part minus negative part, in EReal) otherwise. So diffEntropy is ⊥ when the positive part of ρ log ρ has infinite integral (or μ is not ≪ Lebesgue), and B − A otherwise, which can be ⊤.

Argument without hμ2:
1. If h(ν) = ⊥ the claim is trivial, as in the existing proof.
2. Otherwise `diffEntropy_ne_top_of_memLp_two hν2` gives h(ν) ≠ ⊤. So ν has a density ρ with ∫|ρ log ρ| < ∞.
3. μ∗ν then has density q(z) = ∫ ρ(z−x) dμ(x). The map r ↦ r log r is convex and bounded below by −1/e. By Jensen, (q log q)^+(z) ≤ ∫ (ρ log ρ)^+(z−x) dμ(x). Integrating in z gives ∫(q log q)^+ ≤ ∫(ρ log ρ)^+ < ∞. So h(μ∗ν) is never ⊥ and equals B − A with A finite.
4. If B = ∞, then h(μ∗ν) = ⊤ and the inequality holds.
5. If B < ∞, then q log q is integrable. Let π be the law of (X, X+Y), with density ρ(z−x) with respect to μ⊗Leb, and compare it with μ⊗(μ∗ν), whose density is q(z). By Fubini, π ≪ μ⊗(μ∗ν): where q(z) = 0, ρ(z−x) = 0 for μ-a.e. x. Since ρ log ρ and q log q are absolutely integrable, Tonelli splits KL(π ‖ μ⊗(μ∗ν)) = ∫∫ ρ(z−x) log(ρ(z−x)/q(z)) dz dμ(x) into ∫ρ log ρ − ∫q log q = h(μ∗ν) − h(ν). KL ≥ 0, so h(ν) ≤ h(μ∗ν).

This is the standard fact that conditioning reduces entropy, h(X+Y) ≥ h(X+Y | X) = h(Y). It needs no moment assumption on μ. The other hypotheses are still needed: `IsProbabilityMeasure μ` (μ = 0 would give μ∗ν = 0, with diffEntropy 0), and hν2, which rules out h(ν) = ⊤. Only hμ2 can be deleted.

### [`Combinatorics.mem_ipDualFamily_multiple_poly_recurrence`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/Ramsey/IPPolynomial.lean#L1321-L1390) — `paperlib-0064`

Snippet: `samples/paperlib/paperlib-0064.lean`

- `(hp_int : ∀ i j, IsIntegralPoly (p i j))` (theorem): `integralPolyEval p n` is defined as `(p.eval n).num`, so it makes sense for any rational polynomial. Let L be a common denominator of all coefficients. Since `hp_zero` makes every constant term 0, each `p i j (L*m)` is an integer for every integer m. So the polynomials `p' i j := (p i j).comp (C L * X)` satisfy `IsIntegralPoly` and still vanish at 0. Fix an IP-ring R and write s_r = ipSeqSum seq (R.seq r). Group the blocks of R into consecutive windows of L blocks. By pigeonhole on the L+1 prefix sums mod L, each window contains a contiguous run of blocks whose total is divisible by L. These runs are disjoint and strictly ordered, so their unions form a new IP-ring R'. Every member of R' is a member of R, and every member of R' has ipSeqSum seq divisible by L. Apply the theorem as stated (with hp_int) to p', to the sequence seq'' r := ipSeqSum seq (R'.seq r) / L, and to IPRing.univ. This gives a nonempty finite β and a point x. Put α := β.biUnion R'.seq, which is in R. Because the blocks are disjoint, ipSeqSum seq'' β = ipSeqSum seq α / L. Hence integralPolyEval (p' i j) (ipSeqSum seq'' β) = (p i j).eval (ipSeqSum seq α), which is an integer and therefore equals integralPolyEval (p i j) (ipSeqSum seq α). So x witnesses the inequality at ipSeqSum seq α, and mem_ipDualFamily_iff concludes. The degenerate cases k = 0, d = 0 and L = 1 are trivial. The other hypotheses are needed: Nonempty (k = 0 with X empty gives the empty set), hε (ε ≤ 0 gives the empty set), and hp_zero (p = 1 with an irrational rotation fails).

### [`PaperLib.ProbabilityTheory.posDef_hilbertMalliavinMatrix_iff_linearIndependent`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Malliavin/MalliavinDensity.lean#L580-L590) — `paperlib-0066`

Snippet: `samples/paperlib/paperlib-0066.lean`

- `[Finite κ]` (theorem): `hilbertMalliavinMatrix D F ω` is `Matrix.of fun j k ↦ ⟪D (fun ω' ↦ F ω' j) ω, D (fun ω' ↦ F ω' k) ω⟫_ℝ`, which equals `Matrix.gram ℝ (fun j ↦ D (fun ω' ↦ F ω' j) ω)` by definition for any κ. `Matrix.PosDef` (Mathlib/LinearAlgebra/Matrix/PosDef.lean:176) is defined with finitely supported vectors `x : n →₀ R` and needs no Fintype. `Matrix.posDef_gram_iff_linearIndependent` (Mathlib/Analysis/InnerProductSpace/GramMatrix.lean:116) needs only `[RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]` and no finiteness on the index type; both directions go through `Finsupp.linearCombination`. So the proof works unchanged once the line `cases nonempty_fintype κ` is removed: the `ext j k; simp [...]` rewrite to `gram` and the Mathlib lemma do not use it. Degenerate cases: for empty κ, PosDef holds vacuously and the empty family is linearly independent; for infinite κ, both sides are defined through finite linear combinations, so the equivalence still holds.

### [`IsPrimitiveRoot.sum_coprime_pow_eq_moebius_of_coprime`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/MulChar/GaloisTrace.lean#L352-L358) — `paperlib-0077`

Snippet: `samples/paperlib/paperlib-0077.lean`

- `(hm : 0 < m)` (theorem): The only case hm excludes is m = 0, and there the statement holds trivially. hζ : IsPrimitiveRoot ζ 0 (ζ has infinite order) and hk : k.Coprime 0 (forcing k = 1) are both satisfiable, so the case is not vacuous. The LHS sums over (Finset.range 0).filter _ = ∅, so it equals 0. The RHS is (μ 0 : R), and μ 0 = 0 because every ArithmeticFunction sends 0 to 0 (ArithmeticFunction.map_zero), so its cast is 0. Proof without hm: `rcases Nat.eq_zero_or_pos m with rfl | hm`. In the m = 0 case, `simp` closes the goal (Finset.range_zero, Finset.filter_empty, Finset.sum_empty, ArithmeticFunction.map_zero, Int.cast_zero). In the positive case, run the existing proof using the hm produced by the case split.

### [`ProbabilityTheory.MicroscopicLimit.lineSpatialPairing_pos_cadlag_grid`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/SingularSPDE/MicroscopicLimit/PosMartBridge.lean#L1082-L1108) — `paperlib-0098`

Snippet: `samples/paperlib/paperlib-0098.lean`

- `(_hεT : ε ≤ T)` (theorem): The proof never uses this hypothesis; its underscore-prefixed name marks it as unused. The rewriting step `heq` is closed by `lineSpatialPairing_piecewiseTimeInterpPos hT Z' ψ hψ hsupp ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ (haN.trans r.2.1) om`, and the continuity step uses only `continuous_finset_sum_pos`, `continuous_hatWeight`, `continuous_subtype_val` and `continuous_const`. No tactic such as `assumption` could pick it up implicitly. The conclusion and the other binders do not mention it: the subtype point `⟨r.1, hε.trans_le r.2.1, r.2.2⟩` takes its proofs from `hε` and from `r ∈ Icc ε T`. If ε > T, the set `Icc ε T` is empty and the same proof still applies. So deleting the binder leaves the statement true, and the existing proof works unchanged.

### [`QuadraticForm.exists_reflectionOrthogonal_list_prod_eq_of_infinite`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/LinearAlgebra/QuadraticForm/DicksonInvariant.lean#L635-L643) — `paperlib-0103`

Snippet: `samples/paperlib/paperlib-0103.lean`

- `[CharP K 2]` (variable): The statement (every g in the orthogonal group of a finite-dimensional quadratic space whose polar form is nondegenerate is a product of reflectionOrthogonal Q v with Q v invertible) holds over any infinite field. Proof without the instance: split on whether (2 : K) = 0. If 2 = 0, `CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h` (Mathlib/Algebra/CharP/Two.lean) gives `CharP K 2` locally. Then the existing proof (Infinite.exists_subset_card_eq K 4 + exists_reflectionOrthogonal_list_prod_eq_of_charTwo) goes through unchanged. If 2 ≠ 0, get `Invertible (2:K)` from `invertibleOfNonzero`. Mathlib's `QuadraticMap.nondegenerate_polar_iff` (Radical.lean, needs only [Invertible (2:R)]) turns hQ into `Q.Nondegenerate`. Tau Ceti's `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq [FiniteDimensional K V] [NeZero (2 : K)] Q hQ g` (CartanDieudonne/Basic.lean) gives a list of `reflectionOrthogonal Q v` with `Invertible (Q v)`, a length bound we drop, and `l.prod = g`. It is stated with the same TauCeti.QuadraticMap.orthogonalGroup/reflectionOrthogonal, so it gives exactly this conclusion. A trivial V is covered by both branches. Infinite K is still needed, but only in the char-2 branch (the classical F_2 exception).

### [`PaperLib.SimpleGraph.exists_proper_three_coloring_circulant_shift`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/SimpleGraph/AlspachCycle/BipartiteEvenCycle.lean#L98-L175) — `paperlib-0109`

Snippet: `samples/paperlib/paperlib-0109.lean`

- `(ha : 2 ≤ a)` (theorem): Without ha only a = 0 and a = 1 are new cases. For a = 1, ZMod 1 is a subsingleton, so hs : s ≠ 0 is false and the statement holds vacuously. For a = 0, ZMod 0 = ℤ by definition and s is a nonzero integer. Take p r = if Even (r / s) then 0 else 1 (integer division). Since s ≠ 0, (r + s) / s = r / s + 1 (Int.add_mul_ediv_right with multiplier 1), so the parities of r / s and (r + s) / s differ and p r ≠ p (r + s). For a ≥ 2 the existing proof works unchanged; its only use of ha is `⟨a, by omega, has0⟩`, which needs 0 < a. So a proof splits on a = 0, a = 1, and a ≥ 2.

### [`ProbabilityTheory.tendsto_pureDeathClearingTime_of_tendsto_div`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Queueing/BirthDeath.lean#L281-L330) — `paperlib-0113`

Snippet: `samples/paperlib/paperlib-0113.lean`

- `(hμ : 0 < μ)` (theorem): `pureDeathHoldingTime μ j = 1 / ((j:ℝ) * μ)` and `pureDeathClearingTime μ N K = ∑ j ∈ Ioc K N, pureDeathHoldingTime μ j`. For every real μ, including μ = 0 (where both sides are 0 because x/0 = 0), we have 1/(j*μ) = (1/(j*1))/μ. By `Finset.sum_div`, `pureDeathClearingTime μ N K = pureDeathClearingTime 1 N K / μ` for all μ. Proof without hμ: apply the theorem as stated with μ = 1 (taking hμ := zero_lt_one). This gives `pureDeathClearingTime 1 (Z n) (τ_seq n) → log(z₀/τ)/1`. Then apply `Tendsto.div_const μ` and rewrite with the identity above to get the limit log(z₀/τ)/μ for any μ. Degenerate case μ = 0: the sequence is constantly 0 and the target log(z₀/τ)/0 = 0, so the statement still holds. The other hypotheses are genuinely needed. If τ = 0, the target is log 0/μ = 0 while the clearing time diverges. If z₀ < τ, the clearing time is eventually 0 but log(z₀/τ)/μ ≠ 0.

### [`PaperLib.NumberTheory.j_shortTwoTorsionModel_zero_valuation`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/ModularityLifting/EllipticInertiaReduction.lean#L710-L757) — `paperlib-0128`

Snippet: `samples/paperlib/paperlib-0128.lean`

- `(hP : P ∈ NumberField.dyadicPrimes K)` (theorem): The first conclusion, j = 1728, follows from hW alone (Δ ≠ 0 gives d ≠ 0, then field_simp and ring). For the other two conclusions, 1728 = 2^6 * 3^3 with both factors nonzero in characteristic 0. By ordVal_mul and ordVal_pow (DyadicUnitEquation.lean, which hold at any height-one prime), ordVal P 1728 = 6 * ordVal P 2 + 3 * ordVal P 3. This equals 3 * (2 * ordVal P 2 + ordVal P 3), so it is divisible by 3 at every prime. It is nonnegative because ordVal_nonneg_of_ringOfIntegers gives 0 ≤ ordVal v (x : K) for any x : 𝓞 K and any v, applied to 2 and 3 after casting with map_ofNat. The current proof uses hP only to show ordVal P 3 = 0, which is not needed for either conclusion. Without hP the statement is still true and the proof changes as described.

### [`Matrix.argmin_inhomogQuad_eq_setOf_mulVec_add_eq_zero`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/QuadricSeparation/PseudoinverseMin.lean#L297-L308) — `paperlib-0131`

Snippet: `samples/paperlib/paperlib-0131.lean`

- `(ha : a ∈ Set.range A.mulVec)` (theorem): `inhomogQuad A a a₀ x = x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + a₀`. The set equality holds for any positive semidefinite `A` without `ha`, and the library already has the lemmas for a proof that does not use `ha`.

(⊆) Suppose `x` satisfies `∀ y, inhomogQuad A a a₀ x ≤ inhomogQuad A a a₀ y`. Then `IsLocalMin (inhomogQuad A a a₀) x` holds via `Filter.Eventually.of_forall`. The lemma `Matrix.posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad` (same file, line 144) needs only `A.IsSymm`, which follows from `isHermitian_iff_isSymm.mp hA.isHermitian`. Its second component gives `A *ᵥ x + a = 0`.

(⊇) Suppose `A *ᵥ x + a = 0`. The lemma `inhomogQuad_eq_add_dotProduct_of_mulVec_add_eq_zero hSymm hx` (line 90, which does not need `ha`) gives `inhomogQuad A a a₀ y = inhomogQuad A a a₀ x + (y - x) ⬝ᵥ A *ᵥ (y - x)`. Then `hA.dotProduct_mulVec_nonneg` and `linarith` finish, exactly as in lines 170–175.

Degenerate case: if `a ∉ range A`, both sides are empty. The right side is empty because `A *ᵥ x = -a` would put `a` in the range. The left side is empty because `ker A` then contains a `v` with `a ⬝ᵥ v ≠ 0`, so the quadratic is unbounded below along `x + t v`. This agrees with the argument above. The current proof uses `ha` only to go through the pseudoinverse formula for the minimum value, which the statement does not mention.

### [`InformationTheory.IsProbabilisticBadRegion.le_exp_mul`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/InformationTheory/DifferentialPrivacy/ProbabilisticDP.lean#L105-L108) — `paperlib-0143`

Snippet: `samples/paperlib/paperlib-0143.lean`

- `(hS : MeasurableSet S)` (theorem): The bound holds for every set S, not only measurable ones. Let A = S \ B and T = toMeasurable P A ∩ toMeasurable Q A. T is measurable (measurableSet_toMeasurable), and A ⊆ T (subset_toMeasurable). Since A is disjoint from B, A ⊆ T \ B ⊆ T. By monotonicity and measure_toMeasurable (μ (toMeasurable μ s) = μ s, which holds for any measure with no finiteness assumption), P A ≤ P (T \ B) ≤ P (toMeasurable P A) = P A, so P (T \ B) = P A in ℝ≥0∞. The same argument gives Q (T \ B) = Q A. Applying h.2 to the measurable set T gives P.real (T \ B) ≤ exp ε * Q.real (T \ B). Because the ℝ≥0∞ measures are equal, their real values are equal too, including when a measure is ∞ and its real value is 0. Rewriting therefore gives P.real (S \ B) ≤ exp ε * Q.real (S \ B). No degenerate case (empty Y, zero or infinite measures, B = univ) causes a problem, since only equalities of measures are used. The proof changes from (h.2 S hS).2 to (h.2 T hT).2 followed by these rewrites.

### [`NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_zmodPrimePowToPrimeHom_iff`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/UnitaryShimura/VerschiebungRankCore/HasseModularWeight.lean#L732-L739) — `paperlib-0146`

Snippet: `samples/paperlib/paperlib-0146.lean`

- `[Fact p.Prime]` (theorem): The map `zmodPrimePowToPrimeHom p hk` is defined for every natural number `p`: it is `ZMod.castHom (dvd_pow_self p _) (ZMod p)`. Surjectivity (`surjective_zmodPrimePowToPrimeHom`) also holds for every `p`. Primality enters the proof only through `isNilpotent_of_zmodPrimePowToPrimeHom_eq_zero`, and there it is used only to build `NeZero (p ^ k)` so that `x.val` can be used.

The kernel is nilpotent for every `p`:
- Case p = 0: `ZMod (0^k) = ZMod 0 = ℤ`, and any ring hom ℤ → ℤ is the identity. So the kernel is {0}, and the iff reads `IsUnit u ↔ IsUnit u`.
- Case p ≥ 1: `NeZero (p^k)` holds because `p^k > 0`, so the existing proof goes through unchanged. Take x in the kernel and write x = (x.val : ZMod (p^k)). Then `(x.val : ZMod p) = 0`, so p ∣ x.val, say x.val = p*q. Hence x^k = (p^k : ZMod (p^k)) * q^k = 0.
- The degenerate case p = 1 needs nothing extra: both rings are trivial and every element is a unit.

So `isUnit_iff_of_surjective_of_isNilpotent_ker` applies without primality, and the statement holds for every p.

### [`ODE.hillPhi_add_const`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/ODE/Hill/Periodic.lean#L1022-L1026) — `paperlib-0156`

Snippet: `samples/paperlib/paperlib-0156.lean`

- `(hq : IntervalIntegrable q volume 0 1)` (theorem): `hillPhi q lam x = hillFundVec q lam ![0,1] x 0`, and `hillFundVec` (Basic.lean:852) is `if hq : IntervalIntegrable q volume 0 1 then (…).forwardSol v₀ x else v₀`. If `q` is not interval integrable on [0,1], then `fun t ↦ q t + c` is not either: if it were, `IntervalIntegrable.add` with `intervalIntegrable_const` (both already used in the proof) applied to the constant `-c` would make `q` integrable. So both sides take the `else` branch and equal `![0,1] 0 = 0`. In the integrable case the existing proof (`hillPhi_add_const_pair`) applies. So the theorem holds without `hq`, proved by a case split on integrability and unfolding `hillFundVec` in the bad case. This works even with `hx` also removed.
- `(hx : x ∈ Icc (0 : ℝ) 1)` (theorem): `forwardSol` is `IccExtend hf.le (forwardSolMap hf x₀)` (Caratheodory.lean:505). So in the integrable case `hillPhi f μ x` equals `hillPhi f μ 0` for `x ≤ 0` (Mathlib `Set.IccExtend_of_le_left`) and `hillPhi f μ 1` for `1 ≤ x` (`Set.IccExtend_of_right_le`), both for `f = q` and for `f = q + c`; the hypotheses differ only through the integrability proof, which holds for both. The case x ∉ [0,1] therefore reduces to the endpoint 0 or 1, where the existing theorem applies. In the non-integrable case both sides are 0 for every x. So the statement holds for all real x. The proof has to unfold the private `hillFundVec` (or use a helper lemma in Basic.lean). `hq` and `hx` can each be removed, and also both together.

### [`SequenceSpace.eLpNorm_finConvENNReal_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/SequenceSpace/DiscreteYoung.lean#L682-L725) — `paperlib-0157`

Snippet: `samples/paperlib/paperlib-0157.lean`

- `(hq : 1 ≤ q)` (theorem): `hq` follows from `hp` and `hpow`, except when q = 0, and the inequality holds trivially there.

**Bound from `hp` and `hpow`.** The proof's own `hinv_le` step shows (p i).toReal⁻¹ ≤ 1 for every i, using only `hp`. This is `inv_le_one_of_one_le₀`, plus the case p i = ∞, where the term is 0. So ∑ i, (p i).toReal⁻¹ ≤ n, and the right side of `hpow` is at most n − (n − 1) = 1. This also holds for n = 0, where the right side is 0 − (0 − 1) = 1. Hence q.toReal⁻¹ ≤ 1.

**Case analysis on q.**
- If q = ∞, then 1 ≤ q holds (`le_top`).
- If 0 < q < ∞, then q.toReal > 0, so q.toReal⁻¹ ≤ 1 gives 1 ≤ q.toReal, hence 1 ≤ q.
- If q = 0, `hq` cannot be recovered, but the conclusion holds anyway. In this Mathlib, `eLpNorm f p μ` is defined as `if AEStronglyMeasurable f μ then (if p = 0 then 0 else …) else ∞` (Defs.lean, line 97). Every function ℤ → ℝ≥0∞ is measurable, because ℤ has the discrete measurable space. Since ℝ≥0∞ is second countable and metrizable, it is also AEStronglyMeasurable (`Measurable.aestronglyMeasurable`). So `eLpNorm_exponent_zero` gives LHS = 0 ≤ RHS.

**Revised proof.** First split on q = 0, closing that case with `eLpNorm_exponent_zero` and the measurability fact. Otherwise, derive `hq` as above and run the existing proof unchanged.

`hp` itself is needed. For example, with n = 1, p 0 = 0, q = ∞ and a 0 nonzero, the hypotheses hold but ‖a‖_∞ ≤ ‖a‖_0 = 0 fails.

### [`PaperLib.Metric.openCoveringNumber_closedBall_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Topology/MetricSpace/BallCovering.lean#L195-L212) — `paperlib-0186`

Snippet: `samples/paperlib/paperlib-0186.lean`

- `(hs : 0 ≤ s)` (theorem): The proof uses `hs` only in the branch `r ≤ 4 * s`, where it is passed to `openCoveringNumber_closedBall_le_of_le c hs hr hrs`. In that branch `0 ≤ s` follows from `hr : 0 < r` and `hrs : r ≤ 4 * s` by `linarith`, so it can be replaced by `(by linarith)`. In the other branch (`¬ r ≤ 4 * s`), `hsr : s < r` is still proved by linarith without `hs`, since s - r = (4s - r)/4 - 3r/4 < 0 using 4s < r and 0 < r. The rest of that branch (`openCoveringNumber_closedBall_le_one_of_lt` plus `1 ≤ ⌊max 1 _ ^ d⌋₊`) does not use `hs`. Degenerate case s < 0: the closed ball is empty, its covering number is 0 and the bound is at least 1; this case falls into the second branch and is handled by it.

### [`MovingBoundaryHeat.ge_of_movingHeat_neumann_supersolution`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/PDE/MovingBoundaryHeat/MaximumPrinciple.lean#L322-L458) — `paperlib-0194`

Snippet: `samples/paperlib/paperlib-0194.lean`

- `(hu_diff : ∀ ⦃x t⦄, (x, t) ∈ movingHeatOpen s T → DifferentiableAt ℝ (fun τ ↦ u x τ) t)` (theorem): The proof uses `hu_diff` only in the interior case of the minimum argument, through the helper `neg_le_zero_of_isMaxOn_add_affine`. The helper needs it so that the minimum along the time direction gives a sign for `deriv (fun τ ↦ u x τ) t₀`. The minimum argument can instead be run with a perturbation that is strictly convex in x: minimize w(x,τ) = u x τ − δ·x − η·x² over the compact slab `movingHeatSlab s t` (t < T), with δ, η > 0 small. Since w ≤ u and δx + ηx² ≤ δ·M + η·M², where M = max (s t_max) 0, we still get m − ε ≤ u x t once we show w(x₀,t₀) ≥ m − (δx₀ + ηx₀²) at the minimizer (x₀,t₀). The cases are:
(i) Bottom or right boundary: `hbdry` gives the bound directly.
(ii) Point with x₀ = 0, 0 < t₀ < T and 0 < s t₀: `hneum` gives a within-derivative of y ↦ w(y,t₀) at 0 equal to ux₀ − δ ≤ −δ < 0. This contradicts `hasDerivWithinAt_zero_nonneg_of_le_on_Icc`, as in the current proof.
(iii) Point in `movingHeatOpen s T`: y ↦ −w(y,t₀) has a local max at x₀ and is continuous there because of `hu_cd`. `TauCeti.deriv_deriv_nonpos_of_isLocalMax` (which needs only ContinuousAt and IsLocalMax) gives deriv (deriv (−w(·,t₀))) x₀ ≤ 0. Using C² at x₀ (`hu_cd`) as in `deriv_deriv_add_affine_eq`, this second derivative is −u_xx + 2η, so u_xx ≥ 2η > 0.
- If `u x₀` is not differentiable in time at t₀, then `deriv (fun τ ↦ u x₀ τ) t₀ = 0` by Mathlib's junk-value convention, and `hsuper` gives u_xx ≤ 0, a contradiction.
- If it is differentiable, the left-sided minimality in τ (the points (x₀,r) with r ≤ t₀ near t₀ lie in the slab by `eventually_mem_movingHeatSlab_nhdsLE`, which uses `hs_cont`) gives ∂ₜu(x₀,t₀) ≤ 0 via `IsLocalMinOn.hasDerivWithinAt_Iic_nonpos` (or by applying the existing `IsLocalMaxOn` lemma to −w). Then `hsuper` gives 2η ≤ u_xx ≤ ∂ₜu ≤ 0, again a contradiction.
The case t = T still follows from `le_at_top_of_lt_curve`, which uses only `hu_cont` and `hs_cont`. Degenerate cases (T < 0 makes the slab empty; t = 0 or x = s t is covered by `hbdry`) are handled as in the current proof. So the statement holds and is provable without `hu_diff`.

### [`Nat.splitBase_pow_mul`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/Enumerative/GlaisherBijection.lean#L78-L88) — `paperlib-0209`

Snippet: `samples/paperlib/paperlib-0209.lean`

- `(hm : 2 ≤ m)` (theorem): The identity holds for every `m`. By definition, `splitBase m x` returns `(0, x)` whenever the guard `2 ≤ m ∧ 0 < x ∧ m ∣ x` fails. When `m < 2` the guard always fails, so the left side is `m ^ 0 * x = x`. Edge cases: `m = 0` gives `0 ^ 0 * x = 1 * x = x`; `m = 1` gives `1 ^ 0 * x = x`; `x = 0` also lands in the `(0, x)` branch. The current proof uses `hm` in only two places, both inside the positive branch of `by_cases h : 2 ≤ m ∧ 0 < x ∧ m ∣ x`. These are `Nat.div_lt_self h.2.1 hm` and `splitBase_of_dvd hm h.2.1 h.2.2`. In that branch `h.1 : 2 ≤ m` holds, so replacing `hm` with `h.1` in both places proves the theorem without the hypothesis. The negative branch never uses `hm`: it rewrites with `splitBase_of_not h`, `pow_zero` and `one_mul`.

### [`MulAction.nonempty_prodMulEquiv_socle_of_isPlinth_of_ne`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/GroupTheory/FiniteSimpleGroup/InnatelyTransitive.lean#L366-L371) — `paperlib-0213`

Snippet: `samples/paperlib/paperlib-0213.lean`

- `[Finite G]` (theorem): The current proof uses `prodMulEquivSocle`, whose section (PrimitiveSocle.lean line 576) requires Finite G, but the statement does not need it. `Subgroup.socle G` is an sSup of minimal normal subgroups (`Subgroup.socle_le_iff`, FiniteSimpleGroup/Basic.lean:185, is just `sSup_le_iff`). Replacement proof: `Nonempty Ω` comes from `[Nontrivial Ω]`. For any minimal normal L ≠ M, `hM.1.le_centralizer_of_ne hL` (Basic.lean:403, no finiteness) gives L ≤ C_G(M). `centralizer_eq_of_isPlinth_of_ne hM hN hMN` (InnatelyTransitive.lean:240, needs only FaithfulSMul and Nonempty Ω) gives C_G(M) = N. So L ≤ N, and `hN.1.eq_bot_or_eq_self hL.normal` with `hL.ne_bot` gives L = N. Hence socle G ≤ M ⊔ N; the reverse inequality is `Subgroup.le_socle_of_isMinimalNormal`. Then `Subgroup.prodMulEquivSupOfNormal` (PrimitiveSocle.lean:301, needs only normality) applied to `hM.1.inf_eq_bot_of_ne hN.1 hMN` (Basic.lean:381), composed with `MulEquiv.subgroupCongr`, gives (M × N) ≃* socle G. No step uses finiteness. This hypothesis can be deleted together with [Nontrivial Ω].
- `[Nontrivial Ω]` (theorem): If Ω is a subsingleton, a faithful action forces G to be trivial: g•x = 1•x for all x, so g = 1. Then M = ⊥, contradicting `hM.1.ne_bot` (or `hM.ne_bot`), so the subsingleton case is vacuous. The only thing actually needed is `Nonempty Ω`, which follows the same way: if Ω is empty, FaithfulSMul makes G subsingleton, again contradicting M ≠ ⊥. With Nonempty Ω and FaithfulSMul, the direct proof goes through: every minimal normal L ≠ M satisfies L ≤ C_G(M) = N (`le_centralizer_of_ne`, `centralizer_eq_of_isPlinth_of_ne`), hence L = N by minimality of N. So socle G = M ⊔ N (`Subgroup.socle_le_iff`, `le_socle_of_isMinimalNormal`), and `Subgroup.prodMulEquivSupOfNormal` with `inf_eq_bot_of_ne`, composed with `MulEquiv.subgroupCongr`, gives the isomorphism. This avoids the quasiprimitivity route that needed Nontrivial Ω. This hypothesis can be deleted together with [Finite G].

### [`ProbabilityTheory.bdgAvgCell_pairwiseDisjoint`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/SingularSPDE/WholeLineSHE/WalshCellApprox.lean#L388-L418) — `paperlib-0218`

Snippet: `samples/paperlib/paperlib-0218.lean`

- `(hT : 0 < T)` (theorem): The definitions involved:
- `bdgAvgCell T n k j = Ioc (bdgTPt T n k) (bdgTPt T n (k+1)) ×ˢ Ioc (bdgXPt n j) (bdgXPt n (j+1))`
- `bdgTPt T n k = k * bdgDt T n`
- `bdgDt T n = T / (n+2)`

Why the statement holds without `hT`: if `T ≤ 0`, then `bdgDt T n ≤ 0`. So `(k+1)·dt ≤ k·dt`, and every time interval `Ioc (k·dt) ((k+1)·dt)` is empty. Every cell is then empty, and pairwise disjointness holds trivially. The statement is therefore true for every real `T`.

How the proof changes: `hT` is used only to build `hdt : 0 < bdgDt T n`. After `intro z hp hq`, this fact follows from membership itself. `hp.1` gives `p.1·dt < z.1 ≤ (p.1+1)·dt`. Unfolding `bdgTPt` and pushing the cast (`Nat.cast_succ` / `push_cast`) turns this into `p.1·dt < p.1·dt + dt`, and `linarith` gives `0 < dt`. Moving the `hdt` derivation after the intros and deriving it this way leaves the rest of the proof unchanged. The degenerate cases `T = 0` and `T < 0` are covered by this argument, and the spatial part does not depend on `T` at all.

### [`PaperLib.Analysis.PDE.PrimitiveEquations.setIntegral_periodicBox_ibp_real`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/PDE/PrimitiveEquations/PeriodicIBP.lean#L1165-L1206) — `paperlib-0226`

Snippet: `samples/paperlib/paperlib-0226.lean`

- `(hL₁ : 0 < L₁)` (theorem): `periodicBox L₁ L₂ h` is the open box {0 < x 0 < L₁, 0 < x 1 < L₂, -h < x 2 < h} (`mem_periodicBox`, Iff.rfl; `periodicBox = slabCyl (periodicRect L₁ L₂) (-h) h`). If L₁ ≤ 0 the box is empty, so both sides are integrals over ∅ and equal 0 (`MeasureTheory.setIntegral_empty`), and 0 = -0. Proof without hL₁: `by_cases hL₁ : 0 < L₁`. In the positive case use the existing proof. Otherwise show `periodicBox L₁ L₂ h = ∅` via `mem_periodicBox` (0 < x 0 < L₁ ≤ 0 is impossible) and close with `simp [setIntegral_empty]`. The case analysis also works with the other positivity hypotheses removed, so hL₁, hL₂ and hh can even be deleted together.
- `(hL₂ : 0 < L₂)` (theorem): Same argument as for hL₁, using the second coordinate: if L₂ ≤ 0 then 0 < x 1 < L₂ is impossible, so `periodicBox L₁ L₂ h = ∅` and both integrals are 0 by `setIntegral_empty`. Otherwise run the existing proof. Split with `by_cases` on 0 < L₂.
- `(hh : 0 < h)` (theorem): Same argument as for hL₁, using the third coordinate: if h ≤ 0 then -h < x 2 < h is impossible, so `periodicBox L₁ L₂ h = ∅` and both set integrals are 0 by `setIntegral_empty`, giving 0 = -0. When 0 < h, the existing proof applies. Split with `by_cases` on 0 < h.

### [`Matrix.isSPermMatrix_blockDiagProd_mul_mul`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/StructuralDecomposition/SudokuPermMatrix.lean#L717-L723) — `paperlib-0228`

Snippet: `samples/paperlib/paperlib-0228.lean`

- `[NeZero (1 : R)]` (variable): The statement does not need this instance to elaborate: `Semiring R` supplies the Zero/One for `IsSPermMatrix` and the multiplication. The only use of the instance is `isSPermMatrix_sPermOfTuple`. `blockDiagProd_mul_eq_sPermOfTuple` is declared before `variable [NeZero (1 : R)]`, so it does not take the instance. Proof without it: split on whether `(1 : R) = 0`. If `(1 : R) ≠ 0`, build `NeZero (1 : R)` as `⟨h⟩` and run the existing proof. If `(1 : R) = 0`, the semiring R is a subsingleton (`subsingleton_of_zero_eq_one`). Then all matrices over R are equal, so the product `blockDiagProd _ * A * blockDiagProd _` equals `A`, and `hA` proves the goal. `IsSPermMatrix` is only a property of the matrix entries, so in the trivial case the conclusion is literally `hA`.

### [`PaperLib.SymbolicDynamics.FullShift.exists_markerDesubstitution_right`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Dynamics/SymbolicDynamics/WangShift/Marker.lean#L629-L669) — `paperlib-0236`

Snippet: `samples/paperlib/paperlib-0236.lean`

- `[DiscreteTopology α]` (variable): Topology enters the statement only through `Y : Subshift (MarkerRightAlphabet α M) (Fin d → ℤ)`, i.e. Y must be closed in the product topology on B^(ℤ^d), where B = {a // a ∉ M} ⊕ ({a // a ∉ M} × {m // m ∈ M}) carries the subtype/product/sum topology induced by α. `[TopologicalSpace α]` is needed for that instance and cannot be removed. Discreteness is used only to show that `Y = markerRightSubshift X i M` is closed, via `isClosed_preimageCarrier` and cylinder sets. IsRuleCompatible, shiftClosure and IsRecognizableOn are set-theoretic. Closedness holds for any topology on α. (1) For `markerRightRule` every shape in a direction j ≠ i equals 1 (`shape_markerRightRule_ne`), so IsRuleCompatible holds for all configurations and Y is just the preimage of X under y ↦ applyConfig y. (2) This map is continuous. The ranges of Sum.inl and Sum.inr are clopen in B, so the axis-i shape (1 or 2) is locally constant. For a fixed cell z, the set of y with the same inl/inr tags as y₀ at the finitely many sites Pi.single i s, for s between 0 and z i, is open. On it the cell q and offset p are constant, and the value at z is (y q).val or the .1.val/.2.val component of the pair, each continuous on its clopen piece. So the map is continuous into the product topology, and Y, the preimage of the closed set X, is closed. Shift-invariance does not change. The rest of the proof (gap2_desubstitution and the recognizability argument) is combinatorial and keeps working. Degenerate cases: if X = ∅ then Y = ∅ is closed; if M = ∅ then hM is false. So the theorem stays true and provable after `omit [DiscreteTopology α] in`; only the closedness step needs the continuity argument above in place of the cylinder-set argument.

### [`Optimization.sInf_min_lovaszExtension_div_eq_sInf_lovaszExtension_div`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/Combinatorial/LovaszFractional.lean#L739-L751) — `paperlib-0267`

Snippet: `samples/paperlib/paperlib-0267.lean`

- `[Nontrivial E]` (theorem): Both sides of the equation take the image of the same set, {x : E → ℝ | ∃ e₁ e₂ : E, x e₁ ≠ x e₂}. `Nontrivial E` is only used when the proof calls the two lemmas `sInf_min_lovaszExtension_div_eq_sInf_div` and `sInf_lovaszExtension_div_eq`, which both require it. Without the instance, the proof can start by splitting on `subsingleton_or_nontrivial E`. In the nontrivial case, keep the current proof unchanged. In the subsingleton case (this includes an empty E), any e₁ and e₂ are equal by `Subsingleton.elim`, so x e₁ = x e₂ for every x. The index set is therefore empty, both images are `∅`, and both sides equal `sInf (∅ : Set ℝ)`; a `simp` after rewriting the set to `∅` closes this. So the statement holds with or without the instance, and nothing else in the statement mentions it.

### [`Optimization.hasFiniteMoment_one_of_mem_wassersteinAmbiguityBall_ge_one`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/WassersteinDRO/TransportDuality.lean#L797-L812) — `paperlib-0271`

Snippet: `samples/paperlib/paperlib-0271.lean`

- `(hw : IsWeightVec w)` (theorem): The proof uses `hw` for two facts, and both follow from `hQ` alone.

(1) `finiteProbMeasure ξHat w` is a probability measure. `hQ.1` makes `Q` a probability measure. `wassersteinEDist_mono_exponent` needs only `[IsProbabilityMeasure Q]` (its first measure). With `hQ.2.2` it gives `wassersteinEDist 1 Q μ₀ ≤ ofReal ρ < ⊤`, where `μ₀ = finiteProbMeasure ξHat w`. By `TauCeti.wassersteinEDist_lt_iff` there is then some `π` with `IsCoupling π Q μ₀`. That structure has fields `fst_eq : π.fst = Q` and `snd_eq : π.snd = μ₀`. So `μ₀ univ = π.snd univ = π univ = π.fst univ = Q univ = 1`, using `Measure.snd_univ` and `Measure.fst_univ`.

(2) `μ₀` has finite moments. The library lemma `MeasureTheory.hasFiniteMoment_finiteProbMeasure` (DiscreteCoupling.lean:243) gives `HasFiniteMoment p (finiteProbMeasure x w)` for any `w`. It needs only `[OpensMeasurableSpace X] [Nonempty X]`. `Nonempty Ξ` holds because `Q univ = 1 ≠ 0`. The `IsWeightVec` version only uses `hw` to get `Nonempty`.

The rest of the proof is unchanged: `wassersteinEDist_comm measurable_edist`, then `hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment`.

Degenerate cases: if κ is empty, then `μ₀ = 0`. No coupling with the probability measure `Q` exists, so the distance is `⊤`, which contradicts `hQ`. Negative weights become `ofReal = 0`; this is covered by (1) and (2).
- `[SecondCountableTopology Ξ]` (theorem): The proof uses this instance only through `measurable_edist`, i.e. to make `edist` measurable on Ξ×Ξ. The statement stays true without it, though the proof has to be rewritten.

As above, there is a coupling `π` of `Q` and `μ₀` with `eLpNorm (edist z.1 z.2) p π < ⊤`, where `p ≥ 1` and `π` is a probability measure. Write `f(z) = edist z.1 z.2`.

Step 1: `∫⁻ f ∂π < ⊤`, even if `f` is not measurable. The lintegral is a supremum over measurable `g ≤ f`. For each such `g`, `∫⁻ g ≤ (∫⁻ g^p)^{1/p} ≤ (∫⁻ f^p)^{1/p}` for finite `p`. For `p = ∞`, `g ≤ f ≤ essSup f` a.e., so `∫⁻ g ≤ essSup f`.

Step 2: fix `x : Ξ`. The triangle inequality gives `edist x z.1 ≤ edist x z.2 + f z`. The function `z ↦ edist x z.2` is measurable: it is continuous, so measurable under `OpensMeasurableSpace`, composed with `snd`. So `lintegral_add_left` applies without measurability of `f`: `∫⁻ edist x z.1 ∂π ≤ ∫⁻ edist x · ∂μ₀ + ∫⁻ f ∂π < ⊤`. The first term is finite because `μ₀` is a finite sum of Dirac masses with finite weights.

Step 3: `lintegral_map` along the measurable `fst` turns the left side into `∫⁻ edist x · ∂Q`. The function `edist x ·` is measurable (continuous plus `OpensMeasurableSpace`), so `MemLp (edist x ·) 1 Q` holds, i.e. `HasFiniteMoment 1 Q`.

`OpensMeasurableSpace` itself cannot be dropped (see the trivial σ-algebra example above), but `SecondCountableTopology` can.

### [`PaperLib.Geometry.Riemannian.isAttenuatedXRayInjective_const_mul_potentialAttenuation_euclideanBallRayBundle`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Riemannian/PotentialBallUniqueness.lean#L115-L124) — `paperlib-0272`

Snippet: `samples/paperlib/paperlib-0272.lean`

- `(hr : 0 < r)` (theorem): `IsAttenuatedXRayInjective I R atten` unfolds to: for every S, if `MemLp S ⊤ R.baseMeasure` and the transform is a.e. zero for `R.inwardMeasure`, then `S =ᵐ[R.baseMeasure] 0`. For `euclideanBallRayBundle r`, `baseMeasure` is by definition `(volume : Measure E).restrict (Metric.ball 0 r)`. Proof without `hr`: split on `0 < r`. If `0 < r`, use the existing proof. If `r ≤ 0`, then `Metric.ball 0 r = ∅` (`Metric.ball_eq_empty`), so `baseMeasure = volume.restrict ∅ = 0` (`Measure.restrict_empty`). By `MeasureTheory.ae_zero` its a.e. filter is `⊥`, so `S =ᵐ[0] 0` holds trivially for every S, whatever ψ and c are. Concretely: `intro S _ _`, rewrite the ball to `∅`, then use `restrict_empty` and `ae_zero`. The other hypotheses (`hdim`, `hψ`) are not needed in this case.

### [`PaperLib.Asymptotics.isGevreySeries_iff_pow_exp_mul_log`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Analytic/Gevrey/PowerSeries.lean#L245-L268) — `paperlib-0277`

Snippet: `samples/paperlib/paperlib-0277.lean`

- `(hα : 0 ≤ α)` (theorem): IsGevreySeries α c is ∃ C>0, ∃ A>0, ∀ k, ‖c k‖ ≤ C*A^k*(k!)^α. For n ≥ 1, exp(α n log n) = (n^n)^α, and n! ≤ n^n ≤ e^n n! (Nat.factorial_le_pow, Real.pow_div_factorial_le_exp). For α ≥ 0 this gives (n!)^α ≤ exp(α n log n) ≤ e^{αn}(n!)^α, as the library already proves. For α ≤ 0, Real.rpow_le_rpow_of_nonpos reverses both inequalities: exp(α n log n) = (n^n)^α ≤ (n!)^α ≤ e^{-αn}(n^n)^α. At n = 0 both sides equal 1 (0! = 1, log 0 = 0). So for every real α, (n!)^α and exp(α n log n) differ by at most a factor e^{|α| n}, which is absorbed by replacing A with A*exp|α|. Hence isGevreySeries_iff_exp_mul_log holds without hα; its proof just needs a sign split on α. The remainder of this theorem's proof (absorbing C₀ into (max 1 C₀)^(n+1) for n ≥ 1, and using hc0 at n = 0) never uses hα. In contrast, hc0 is necessary: c 0 = 2 and c n = 0 otherwise is Gevrey, but the right-hand side fails at n = 0.

### [`ProbabilityTheory.superhedgingPrice_add_const`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Finance/Superhedging/Basic.lean#L342-L356) — `paperlib-0294`

Snippet: `samples/paperlib/paperlib-0294.lean`

- `[DiscreteMeasurableSpace Ω]` (variable): The theorem takes this instance because Ω and mΩ (through ℱ) are arguments. Its only role is to supply `MeasurableSingletonClass` for `Integrable.of_finite`, inside `IsEquivalentMartingaleMeasure.integral_le_of_mem_superhedgingCosts`, which `bddBelow_superhedgingCosts` uses. The rest of the proof (`superhedgingCosts_nonempty` needs only `Finite Ω`; `mem_superhedgingCosts_add_const_iff` and the `csInf` lemmas need nothing) works without it. `BddBelow (superhedgingCosts ℱ N S₀ S H)` can be proved without it as follows. Take Q from hEMM. Q is a probability measure, so Ω is nonempty, and because Ω is finite, H has a minimum h₀. Let c be a cost with strategy ϑ. Each ϑ i j (j < N) is StronglyMeasurable[ℱ j] by `IsPredictableStrategy`. Each discounted price X i k (k ≤ N) is StronglyMeasurable[ℱ k] by the definition of `IsEquivalentMartingaleMeasure`. So each one-step gain ϑ i j * (X i (j+1) - X i j) is strongly measurable for mΩ (through `ℱ.le`). On a finite Ω every real function is bounded, for instance by ∑ ω, |f ω|. Mathlib's `Integrable.of_bound` (Mathlib/MeasureTheory/Integral/IntegrableOn.lean) needs only AEStronglyMeasurable, a bound and `IsFiniteMeasure`, so it makes these gains Q-integrable. `integral_multiAssetGains` (PaperLib/Probability/Finance/Defs/MartingaleGains.lean) then gives ∫ multiAssetGains … N ∂Q = 0; its other hypotheses come directly from the EMM. Integrate the pointwise inequality h₀ ≤ H ω ≤ c + G ω: the constant and c + G are integrable, so `integral_mono` applies and gives h₀ ≤ c. Hence h₀ is a lower bound for the costs, with no measurability needed for H. With this bound in place of `bddBelow_superhedgingCosts`, the original proof goes through unchanged, so the statement holds without DiscreteMeasurableSpace.

### [`PaperLib.hasSum_frobeniusEuler_div_factorial_of_norm_lt_radius`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/Bernoulli/FrobeniusEuler/Generating.lean#L961-L969) — `paperlib-0302`

Snippet: `samples/paperlib/paperlib-0302.lean`

- `(hu : u ≠ 1)` (theorem): `hu` follows from `hz`. By definition (Generating.lean:737), `frobeniusEulerGenRadius u = Real.log (1 + ‖1 - u‖ / 2)`. If u = 1, this is `Real.log 1 = 0`, so `hz` would say `‖z‖ < 0`, which contradicts `norm_nonneg z`. Without `hu`, first derive it in the proof: `have hu : u ≠ 1 := by rintro rfl; simp [frobeniusEulerGenRadius_def] at hz; linarith [norm_nonneg z]`. Then the existing `simpa ... using hasSum_eval_frobeniusEuler_div_factorial_of_norm_lt_radius hu 0 hz` goes through unchanged. Nothing else in the statement mentions `hu`.

### [`ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_ge_le_unit`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/Asymptotic/UStatisticConcentration.lean#L283-L296) — `paperlib-0342`

Snippet: `samples/paperlib/paperlib-0342.lean`

- `(hι : 0 < Fintype.card ι)` (theorem): Without hι, the only new case is Fintype.card ι = 0. Then the right side is 2 * Real.exp(-2*k*η^2 / 0^2) = 2 * Real.exp 0 = 2, because Lean defines division by zero as 0. The left side is the real measure of a set under Measure.pi (fun _ : κ ↦ μ), which is a probability measure, so `measureReal_le_one` (Mathlib, MeasureTheory/Measure/Typeclasses/Probability.lean) bounds it by 1 ≤ 2. If card ι > 0, the original proof applies unchanged: call `measureReal_abs_orderedUStatistic_sub_integral_ge_le` with a=0, b=1. Only this hypothesis is claimed deletable on its own; I did not analyse deleting it together with hικ.
- `(hικ : Fintype.card ι ≤ Fintype.card κ)` (theorem): Keep hι, so m := card ι ≥ 1, and suppose k := card κ < m. Then `Function.Embedding.isEmpty_of_card_lt` (Mathlib/Data/Fintype/Pigeonhole.lean) shows there is no embedding ι ↪ κ, and `orderedUStatistic_of_isEmpty` gives orderedUStatistic h x = 0. The set becomes {x | η ≤ |∫ h|}, which does not depend on x. Since 0 ≤ h ≤ 1 and the measure is a probability measure, 0 ≤ ∫ h ≤ 1. If η > ∫ h, the set is empty and the left side is 0, which is at most the right side. Otherwise η ≤ 1, so η^2 ≤ 1 (using 0 ≤ η). Also 2k/m^2 ≤ 2(m-1)/m^2 ≤ 1/2, since 4(m-1) ≤ m^2 is equivalent to (m-2)^2 ≥ 0. So the exponent is at least -1/2. By Real.add_one_le_exp, exp(-1/2) ≥ 1/2, hence the right side is at least 1. The left side is at most 1 by measureReal_le_one. If k ≥ m, the original proof applies. Only this hypothesis is claimed deletable on its own; I did not analyse deleting it together with hι.

### [`Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Asymptotics/LaplaceMethod.lean#L175-L218) — `paperlib-0358`

Snippet: `samples/paperlib/paperlib-0358.lean`

- `(hϕ : AEMeasurable ϕ (volume.restrict S))` (theorem): hϕ is used only by being passed to the helper `norm_setIntegral_exp_neg_mul_smul_le`. That helper uses it only to get integrability of `fun x ↦ exp (-lam*ϕ x) • g x` so it can apply `integral_mono_ae`. The bound can be proved without it. For σ₀ ≤ lam and x ∈ S, write exp(-lam ϕ x)•g x = exp(-(lam-σ₀)ϕ x)•(exp(-σ₀ϕ x)•g x). Then hbound gives ‖exp(-lam ϕ x)•g x‖ ≤ exp(-(lam-σ₀)(ϕ₀+η)) * ‖exp(-σ₀ϕ x)•g x‖. This holds a.e. on volume.restrict S by `ae_restrict_mem hS`. The right-hand side is integrable by `hint.norm.const_mul _`. Mathlib's `norm_integral_le_of_norm_le (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) : ‖∫ f‖ ≤ ∫ g` needs no measurability or integrability of f: if f is not integrable its integral is 0 and the bound is trivial. So it gives ‖∫ x in S, exp(-lam ϕ x)•g x‖ ≤ ∫ x in S, C*‖exp(-σ₀ϕ x)•g x‖, which `integral_const_mul` rewrites to C*I₀. That is exactly the bound used in `hbig`. The rest of the proof (hexp_o and the final trans_isLittleO) does not use hϕ, so the statement remains true and provable without it.

### [`BSpline.basis_eq_const_mul_right_sub_pow_on_Ioo`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumericalAnalysis/Approximation/BSplineRefinement/Basic.lean#L268-L283) — `paperlib-0362`

Snippet: `samples/paperlib/paperlib-0362.lean`

- `(hq : k q < k (q + 1))` (theorem): The conclusion is `∃ c > 0, ∀ x ∈ Set.Ioo (k q) (k (q + 1)), ...`. If `k q < k (q + 1)` fails, then `k (q + 1) ≤ k q`, so `Set.Ioo (k q) (k (q + 1))` is empty and `c = 1` works vacuously: `⟨1, one_pos, fun x hx => absurd (hx.1.trans hx.2) (not_lt.mpr h)⟩`. If it holds, that is exactly `hq` and the existing proof goes through unchanged. So the proof becomes `by_cases h : k q < k (q + 1)`, with the original argument in the positive branch. There `hq` is only used to derive `hlt`, and `h` supplies that in the same way.

### [`PaperLib.Optimization.liminf_norm_subgrad_eq_zero_of_nonmonotoneBacktrackStep`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/FirstOrder/NonmonotoneLineSearch/Basic.lean#L851-L877) — `paperlib-0370`

Snippet: `samples/paperlib/paperlib-0370.lean`

- `(hL_pos : 0 < L)` (theorem): `HasLipschitzSubdiff L f` unfolds to `HasLipschitzSubdiffOn L univ f`, i.e. `0 ≤ L ∧ ∀ x ∈ univ, ∀ gx ∈ hilbertSubdiff f x, ∀ y ∈ univ, ∀ gy ∈ hilbertSubdiff f y, ‖gx - gy‖ ≤ L * ‖x - y‖` (Basic.lean lines 275-277, 328). So from `hL` we get `hL' : HasLipschitzSubdiff (L+1) f`. Its first part is `0 ≤ L+1`, from `hL.nonneg`. Its second part follows from `(hL.2 …).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))`. Also `0 < L + 1`. L appears nowhere else in the statement (only in `hL` and `hL_pos`). So the proof can call `liminf_norm_subgrad_eq_zero_of_nonmonotone_backtrack` with `L := L + 1`, `hL'` and `by linarith [hL.nonneg]` in place of `hL hL_pos`. `hsmooth` (built from the original `hL` via `hasLipschitzGrad_of_isSubdifferentiable_of_hasLipschitzSubdiff`, which needs no positivity) only provides continuity and is unchanged. The degenerate case L = 0 is therefore covered too. This removal is independent of removing `hν`.
- `(hν : 0 < ν)` (theorem): `hd_norm 0` gives `‖d 0‖ ≤ ν`, so `0 ≤ ν` by `norm_nonneg`. Hence `0 < ν + 1`, and `hd_norm' : ∀ k, μ * ‖g k‖ ≤ ‖d k‖ ∧ ‖d k‖ ≤ ν + 1` follows from `⟨(hd_norm k).1, (hd_norm k).2.trans (by linarith)⟩`. ν appears only in `hν` and `hd_norm`. So the proof can call `liminf_norm_subgrad_eq_zero_of_nonmonotone_backtrack` (whose ν is an implicit argument) with `ν := ν + 1`, passing these two facts instead of `hν hd_norm`. The degenerate case ν = 0 is in any case trivial: then d k = 0, so μ‖g k‖ ≤ 0 with μ > 0 gives g k = 0, and every conclusion holds. This removal is independent of removing `hL_pos`.

### [`PaperLib.AddValuation.hasseDeriv_val_ge_of_polyLevel_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/RingTheory/Valuation/AbstractKeyPolynomial/Level.lean#L382-L389) — `paperlib-0377`

Snippet: `samples/paperlib/paperlib-0377.lean`

- `(hf : f ≠ 0)` (theorem): If f = 0, then f.hasseDeriv b = hasseDeriv b 0 = 0 because Polynomial.hasseDeriv b is a linear map (map_zero). So ν (f.hasseDeriv b) = ν 0 = ⊤ (AddValuation.map_zero), and the conclusion `((valReal ν 0 - b*c : ℝ) : WithTop ℝ) ≤ ⊤` holds by le_top for every b and c. New proof: `by_cases hf : f = 0`. In the case f = 0, substitute and close with `simp [map_zero]` or le_top. In the case f ≠ 0, keep the existing proof; it is the only place that uses hf, via coe_valReal_of_ne_zero and hasseSlope_le_coe_iff. hc puts no constraint on this case, since polyLevel ν 0 = ⊥ (polyLevel_zero). By contrast, hν is genuinely needed. Counterexample without it: ν g = ⊤ if g(0) = 0 and 0 otherwise, f = X, b = 1, c = -1. Then polyLevel ν f = ⊥, so hc holds, but the conclusion reads 1 ≤ 0.

### [`PaperLib.Analysis.PDE.holderOnWith_of_parabolic_oscillation_decay`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/PDE/NonlinearParabolicRegularity/IntrinsicScaling/Cylinder.lean#L497-L518) — `paperlib-0383`

Snippet: `samples/paperlib/paperlib-0383.lean`

- `(hc1 : c < 1)` (theorem): γ = parabolicOscillationHolderExp c η = min 1 (Real.log η / Real.log c), and HolderOnWith C r u S means ∀ z ∈ S, ∀ w ∈ S, edist (u z) (u w) ≤ C * edist z w ^ (r:ℝ). Keep the other hypotheses (0<c, 0<η<1, 0<R₀) and suppose c ≥ 1. If S is empty, use holderOnWith_empty, as the current proof does. Otherwise: (a) c = 1. Real.log 1 = 0 and division by zero gives 0, so γ = min 1 0 = 0. Then γ.toNNReal = 0 and edist^0 = 1 (ENNReal.rpow_zero), so we need |u z - u w| ≤ C. Since R₀^0 = 1, C ≥ 2M, and |u z - u w| ≤ |u z| + |u w| ≤ 2M by hbound (M ≥ 0 because S is nonempty). (b) c > 1. Real.log c > 0 and Real.log η < 0, so γ < 0 and γ.toNNReal = 0; again we need |u z - u w| ≤ C. For z, z₀ ∈ S, c^k * R₀ → ∞, so hosc gives |u z - u z₀| ≤ ω₀ η^k for all large k. Since η^k → 0, u z = u z₀. So u is constant on S, the left side is 0, and C ≥ 0 because of toNNReal. The fixed proof splits on c < 1: keep the existing argument there and use (a)/(b) for c ≥ 1.

### [`PaperLib.Real.polyaLaguerreKernel_nonneg`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Complex/PolyaLaguerre/LaplaceInversion.lean#L763-L769) — `paperlib-0392`

Snippet: `samples/paperlib/paperlib-0392.lean`

- `(hsum : Summable (fun j ↦ (a j)⁻¹))` (theorem): Proof: split on whether 1/a_j is summable. If it is, keep the existing proof. If not (with ha still holding), the kernel is 0, so the inequality holds.

Why the kernel is 0. `polyaLaguerreSqProd a z = ∏' j, (1 - z/a j)^2`, and Mathlib's `tprod` is 1 when the product is not Multipliable (`tprod_eq_one_of_not_multipliable`).

Take z = I*y with y ≠ 0 and f_j = (1 - I*y/a_j)^2.
- |f_j| = 1 + y²/a_j² ≥ 1, so every finite partial product has modulus ≥ 1 and any limit P has |P| ≥ 1.
- Convergence would force ∏|f_j| < ∞, hence a_j → ∞.
- The arguments θ_j = -2·arctan(y/a_j) all have the same sign and tend to 0. Since arctan x ~ x and ∑ 1/a_j = ∞, ∑|θ_j| = ∞.
- So beyond any finite set one can add finitely many indices whose arguments total about π. This flips the direction of the partial product and contradicts unconditional convergence to P ≠ 0.

Hence polyaLaguerreSqProd a (I*y) = 1 for all y ≠ 0. The integrand is then a.e. equal to exp(I*t*y), which has norm 1 and is not integrable on ℝ. By `integral_undef` the integral is 0, so polyaLaguerreKernel a t = (2π)⁻¹ * 0 = 0 ≥ 0. The statement therefore holds without hsum.

### [`PaperLib.RankMetric.norm_sq_deltaSumTop_eq_of_comp_eq_one`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/InformationTheory/Coding/RankMetricCode/GrassmannianGaussSum.lean#L1140-L1158) — `paperlib-0405`

Snippet: `samples/paperlib/paperlib-0405.lean`

- `(hr : r < Module.finrank F L)` (theorem): Let n = finrank F L. In the proof, hr is only passed to `deltaSumTop_recursion`. There it is used only in `hdim_range`, where `omega` turns n - (r-1) (from `finrank_range_subspacePoly`) into n - r + 1. That needs only r ≤ n, given hr₂. Every other step needs only hr₂: `deltaSumTop_flag_step`, `sum_subspace_unit_cancel` with 1 ≤ r-1, and the bijection/Poisson steps. So the same proof covers r = n. Sanity check at q=2, n=r=3: the claim becomes |ζ+ζ²+ζ⁴|² = 2, which is true. Case r = n+1: the hypotheses are contradictory. By `quotTruncNorm_mk_eq_one_iff`, `quotTruncNorm F σ (n+1) (mk u) = 1` iff σ^(n+1) u = u. Since σ^n = 1 (the Galois group has order n), this means σ u = u, i.e. u ∈ F, so mk u = 1. The kernel is trivial, so this endomorphism of a finite group is bijective. Then hχr forces χ = 1, contradicting hχ. Case r ≥ n+2: both sides are 0. deltaSumTop r χ is an empty sum, because no subspace has finrank r > n. deltaSumHyp (r-2) η is also empty: a W ≤ range(σ - id) with finrank W = r-2 ≥ n would be all of L. Then σ - id would be surjective, hence injective, but it sends 1 to 0. So the statement holds and is provable for all r ≥ 2 without hr.

### [`Hypergraph.principalEigenvec_comp_perm`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/Hypergraph/CliqueShadow.lean#L455-L491) — `paperlib-0410`

Snippet: `samples/paperlib/paperlib-0410.lean`

- `(hk : 2 ≤ k)` (theorem): By definition (line 347), `principalEigenvec k H = if hk : 2 ≤ k then Hypermatrix.principalEigenvector hk (H.adjTensor k) else 0`. If ¬ 2 ≤ k (k = 0 or 1), `H.principalEigenvec k` is the zero function, so both sides `H.principalEigenvec k (σ v)` and `H.principalEigenvec k v` equal 0 and the statement holds trivially. Proof without hk: `by_cases hk : 2 ≤ k`; in the positive case run the existing proof verbatim; in the negative case `simp [principalEigenvec_def, hk]` (i.e. `rw [principalEigenvec_def, dif_neg hk]`, then both sides are `0`).

### [`FiniteElement.AnisotropicLagrange.lagrangeInterp1D_eval_localNode`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumericalAnalysis/AnisotropicLagrange/OneDim.lean#L372-L375) — `paperlib-0413`

Snippet: `samples/paperlib/paperlib-0413.lean`

- `(hab : a ≠ b)` (theorem): The statement also holds when a = b. The case a ≠ b is the existing proof. Suppose a = b.

1. `localNode k a a s = a + refNode k s * (a - a) = a`, so the right-hand side is `f a`.
2. Each basis term is `scaledBasis k a a r a = refBasis k r ((a - a)/(a - a)) = refBasis k r 0`. Here 0/0 = 0 under Mathlib's junk-value convention.
3. So the left-hand side is `∑ r, f a * refBasis k r 0 = f a * ∑ r, refBasis k r 0`.
4. That sum is 1 by partition of unity: `sum_refBasis_eq_one k t` (line 378 of the same file), which holds for all k and t with no hypothesis. Its proof uses only `Lagrange.sum_basis` with `injective_refNode`, which also has no hypothesis, so it can be inlined if order of declarations matters.

The degenerate case k = 0 is covered by the same lemma (there is one node, and refBasis 0 0 is the constant 1).

Alternative proof: `by_cases hab : a = b`. In the a = b branch, `subst hab`, unfold `lagrangeInterp1D_def`, `localNode_def` and `scaledBasis_def`, simplify `a - a = 0`, `0 / 0 = 0` and `mul_zero`/`add_zero`, then rewrite with `← Finset.mul_sum` and `sum_refBasis_eq_one`. In the a ≠ b branch, keep the current `simp` call.

### [`ProbabilityTheory.tendsto_ageReplacementCost_atTop`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/Survival/DiscreteAging.lean#L666-L692) — `paperlib-0414`

Snippet: `samples/paperlib/paperlib-0414.lean`

- `(hS0 : 0 < S 0)` (theorem): Definitions: discreteTruncMean S τ = ∑ n ∈ range τ, S n, and ageReplacementCost = ageReplacementCostNum / discreteTruncMean. Without hS0, split on whether S is identically zero. If all S n = 0, every partial sum is 0, so ageReplacementCost S cP cF n = x / 0 = 0 for all n. The target is cF / ∑' S = cF / 0 = 0, so the claim is tendsto_const_nhds. Otherwise some S k ≠ 0, and hnn gives S k > 0. Then `hsum.le_tsum k (fun n _ ↦ hnn n)` gives 0 < S k ≤ ∑' n, S n, which replaces the one step that used hS0 (htsum_pos). The rest of the proof (hnum, hden, `hnum.div hden htsum_pos.ne'`) is unchanged. So hS0 is implied, modulo the junk-value case, by hsum and hnn.

### [`Combinatorics.tsum_sumLeastGapWeight_mul_pow_eq_of_summable`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/Enumerative/ColoredPartition.lean#L900-L919) — `paperlib-0420`

Snippet: `samples/paperlib/paperlib-0420.lean`

- `(hq : ‖q‖ < 1)` (theorem): `hq` follows from `hinf` and `hα`. Suppose ‖q‖ ≥ 1. The terms (α (k+1) : ℝ) * ‖q‖^(k+1) are nonnegative, and `hα` says they are summable, so they tend to 0 (`Summable.tendsto_atTop_zero`). Hence there is an N with term < 1 for all k ≥ N. By `hinf`, the set {m | 0 < m ∧ P m ∧ 0 < α m} is infinite, so it contains some m > N + 1 (`Set.Infinite.exists_gt`). Take k = m - 1 ≥ N, so k + 1 = m. Since α m ≥ 1 and ‖q‖^m ≥ 1, the term at k is at least 1, a contradiction. So ‖q‖ < 1. No degenerate case escapes: `hinf` gives infinitely many m with α m ≥ 1, and ‖q‖ ≥ 1, including ‖q‖ = 1, gives ‖q‖^m ≥ 1. `hq` is mentioned nowhere else in the statement. The current proof uses it only to pass it to `summable_norm_gapKernelTerm` and `tsum_gapKernelTerm_row`. The new proof first derives `hq` by the argument above and leaves the rest of the proof unchanged.

### [`PaperLib.ProbabilityTheory.satisfiesDupireForwardPDE_dupireLocalVolSq`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/StochasticOrder/ConvexOrder/Dupire.lean#L434-L446) — `paperlib-0435`

Snippet: `samples/paperlib/paperlib-0435.lean`

- `(h_strike2 : ∀ p ∈ D, DifferentiableAt ℝ (deriv (C p.1)) p.2)` (theorem): Implied by h_curv. For every p ∈ D, h_curv gives deriv (deriv (C p.1)) p.2 ≠ 0. Mathlib's `differentiableAt_of_deriv_ne_zero` (Mathlib/Analysis/Calculus/Deriv/Basic.lean:244, `deriv f x ≠ 0 → DifferentiableAt 𝕜 f x`) then gives DifferentiableAt ℝ (deriv (C p.1)) p.2. The proof only uses h_strike2 to fill the third part of SatisfiesDupireForwardPDE. Replace it with `fun p hp ↦ differentiableAt_of_deriv_ne_zero (h_curv p hp)` and keep the rest of the proof (rw [dupireLocalVolSq_apply]; field_simp [hne]) unchanged. The other hypotheses are needed: h_time and h_strike are separate parts of the conclusion that no other hypothesis implies, and h_curv is needed for the pointwise equation (C t K = t has time derivative 1 and second strike derivative 0).

### [`PaperLib.Dynamics.contDiffOn_cauchyIntegral_of_hasFDerivAt`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Dynamics/Complex/FatouSullivan/CauchyParameterC1.lean#L673-L700) — `paperlib-0450`

Snippet: `samples/paperlib/paperlib-0450.lean`

- `(hU : IsOpen U)` (theorem): `hU` is used only to discharge the neighbourhood condition of `contDiffOn_succ_iff_hasFDerivWithinAt`. After `rw [insert_eq_of_mem hq]`, that goal is `U ×ˢ W ∈ 𝓝[U ×ˢ W] q`. This is exactly `self_mem_nhdsWithin`, which holds for any set, so `mem_nhdsWithin_of_mem_nhds ((hU.prod hW).mem_nhds hq)` can be replaced by `self_mem_nhdsWithin`. None of the other ingredients need `U` open. `hasFDerivAt_cauchyIntegral` takes only hK_meas, hK_fin, hW, hWK, `w ∈ W` and the pointwise HasFDerivAt. `continuousOn_cauchyIntegralDF` takes only ContinuousOn hLp U and ContinuousOn L U, with no openness assumption on U. ContinuousOn hLp U follows from the pointwise HasFDerivAt. Mathematically, a full Fréchet derivative at every point of a set, continuous on that set, gives C^1 on that set whether or not the set is open. The case U = ∅ is trivial.

### [`Sinc.isConnected_deDomain`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumericalAnalysis/Approximation/Sinc/DoubleExpTransform.lean#L883-L899) — `paperlib-0465`

Snippet: `samples/paperlib/paperlib-0465.lean`

- `(hdπ : d < Real.pi / 2)` (theorem): hdπ is used only to get continuity of deTransform on the strip via continuousOn_deTransform_closedStrip. The statement stays true for every d > 0. deTransform a b ζ = (b-a)/2 * tanh(π/2 * sinh ζ) + (b+a)/2, and Mathlib defines Complex.tanh z = sinh z / cosh z (Mathlib/Analysis/Complex/Trigonometric.lean). So at a pole (cosh(π/2 sinh ζ) = 0, which occurs in the strip when d > π/2, e.g. ζ = iπ/2) tanh takes the junk value 0, and deTransform takes the value (b+a)/2 = deTransform a b 0. The pole set P is the zero set of a nonconstant entire function, so it is closed and countable, and the real axis contains no pole (cosh of a real number is at least 1). For any non-pole z in the strip: pick a small ball around z inside the strip that misses P; in it pick z' whose real part x' is not the real part of any pole (possible since P is countable). Then the path z → z' (segment in the ball) → x' (vertical segment, |Im| decreasing, no poles because x' was chosen so) → 0 (along the real axis) stays in the strip and misses P. deTransform is continuous on it, so the image of the path is connected and contains deTransform 0. deDomain is the union of these images together with {deTransform 0} (the pole values), and a union of connected sets sharing a common point is connected. Degenerate cases: a = b makes the map constant, still connected; for d ≤ π/2 the original proof applies. hd0 is genuinely needed: for d ≤ 0 the strip is empty, so its image is empty and not connected.

### [`SturmLiouville.isCaratheodorySol_expSol`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/SturmLiouville/FundamentalSolutions.lean#L1238-L1273) — `paperlib-0468`

Snippet: `samples/paperlib/paperlib-0468.lean`

- `(hL : 0 < L)` (theorem): `IsCaratheodorySol q L ρ y` (line 50) is defined as `∃ y', ContinuousOn y' (Icc 0 L) ∧ (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in 0..x, y' t) ∧ (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in 0..x, (q t - ρ^2) * y t)`. Without `hL`, split on `0 < L`. If `0 < L`, the existing proof works unchanged. If `¬ 0 < L`, i.e. `L ≤ 0`, then every `x ∈ Icc 0 L` satisfies `0 ≤ x ≤ L ≤ 0`, so `x = 0`; when `L < 0` the set is empty. Take `y' := fun _ ↦ 0`. It is continuous (`continuousOn_const`). Both integral equations become `y 0 = y 0 + ∫ t in 0..0, …` and `y' 0 = y' 0 + ∫ t in 0..0, …`, which follow from `intervalIntegral.integral_same` and `add_zero`. This case needs neither `hq` nor any property of `expSol`. So the statement holds for every `L` with only `hq` assumed, and `hL` can be deleted.

### [`SimpleGraph.IsCombOver.combTooth_connected`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/SimpleGraph/Comb.lean#L294-L296) — `paperlib-0471`

Snippet: `samples/paperlib/paperlib-0471.lean`

- `(_h : G'.IsCombOver G)` (theorem): The proof term is `G'.combTooth_connected G x.1`, and it does not use `_h`. `SimpleGraph.combTooth_connected` (Comb.lean line 283) takes only `(G' : SimpleGraph V) (G : G'.Subgraph) (x : V)` and proves `(G'.combTooth G x).Connected` unconditionally. `_h` is not mentioned elsewhere in the statement: the conclusion depends only on `G'`, `G` and `x`, and `combTooth`/`combToothVerts` are defined without any `IsCombOver` assumption. Deleting `_h` leaves a true statement, and the same proof term still proves it.

### [`ZFClass.IsForcedUltrafilterOn.exists_forcesMem_of_not_forcesMem`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/SetTheory/Forcing/ModelUltrafilter.lean#L784-L803) — `paperlib-0475`

Snippet: `samples/paperlib/paperlib-0475.lean`

- `(hM : M.IsZFModel)` (theorem): The proof uses `hM` in one place: inside `hcompM : X \ a ∈ M.powersetM X`, through `hM.isRudimentaryClosed.sdiff_mem`. Nothing after that uses `hcompM`. The rest of the proof works as follows. Take `hP := hu.1.1`. Get `hnotdense` from `forcesMem_of_dense hP hP.1` (AtomicForcing.lean:196), which only needs the forcing-poset structure. Obtain `p` from `push Not`. Then apply `hu.2 p hp a ha`, which is the ultrafilter clause in the definition of `IsForcedUltrafilterOn` and only needs `ha : a ∈ M.powersetM X`. None of these steps involves `hM`. `hM` does not occur in any other binder or in the conclusion. So deleting the `hcompM` line gives a proof without `hM`. It can be deleted together with `hXM`.
- `(hXM : X ∈ M)` (theorem): Like `hM`, `hXM` is used only to build the unused `hcompM`, as the argument to `sdiff_mem`. The conclusion `∃ q ∈ pSet, ForcesMem ... (checkName one a) uDot` comes from `hu.2 p hp a ha` and `hnot` via `forcesMem_of_dense`. Neither step mentions `X ∈ M`, and `hXM` appears nowhere else in the statement. Deleting the `hcompM` line gives a valid proof without `hXM`. It can be deleted together with `hM`.

### [`TauCeti.poissonPairing_mutDualPos`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Algebra/ClusterScattering/ScatteringLift.lean#L1266-L1274) — `paperlib-0476`

Snippet: `samples/paperlib/paperlib-0476.lean`

- `(hU : IsUnit B.det)` (theorem): `poissonPairing B d m₁ m₂ = weightedDot d (pStarInv B m₁) m₂` and `pStarInv B m = fun i ↦ -∑ j, B⁻¹ i j * m j`. The library lemma `det_squareMatrixMutation (hB : B.IsSkewSymmetrizer d) (k)` (ScatteringLift.lean:1181) proves `(squareMatrixMutation B k).det = B.det` using only hB. Proof without hU: split with `by_cases hU : IsUnit B.det`. If it holds, keep the existing proof. If not, `(squareMatrixMutation B k).det` is not a unit either, by that lemma. Mathlib's `Matrix.nonsing_inv_apply_not_isUnit` (A⁻¹ = 0 when A.det is not a unit) then makes both `B⁻¹` and `(squareMatrixMutation B k)⁻¹` zero. So `pStarInv` is the zero function on both sides, and both `weightedDot` sums are 0. The equation holds in every case, including empty I, using only hB.

### [`SkewPBWExtension.IsSigmaDeltaCompatible.isRightPP_of_isSA1`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Algebra/OreExtension/SkewPBW/Annihilator.lean#L130-L189) — `paperlib-0523`

Snippet: `samples/paperlib/paperlib-0523.lean`

- `(hSA1 : E.IsSA1)` (theorem): hSA1 follows from the other hypotheses. First, `Ring.IsRightPP.isReduced_of_isIdempotentCentral` (same file, line 60; it needs only `[Ring R] [IsRightPP R] [IsIdempotentCentral R]`) gives `IsReduced R`. Next, `IsSigmaDeltaCompatible.isSigmaRigid_of_isReduced` (line 92) turns `hE` and `[IsReduced R]` into `E.IsSigmaRigid`. Finally, `IsSigmaRigid.isSA1` (Compatibility.lean, line 640; its only hypothesis is `E.IsSigmaRigid`) gives `E.IsSA1`. The library already uses this chain: `isRightPP_of_isIdempotentCentral` (lines 254-257) proves the same conclusion without hSA1 via `let _ : IsReduced R := IsRightPP.isReduced_of_isIdempotentCentral; exact hE.isRightPP_of_isSA1 (hE.isSigmaRigid_of_isReduced.isSA1)`. So deleting hSA1 only requires deriving it at the start of the proof as `have hSA1 := (letI : IsReduced R := IsRightPP.isReduced_of_isIdempotentCentral; hE.isSigmaRigid_of_isReduced.isSA1)`; the rest of the proof is unchanged. All three lemmas come before this theorem or are imported, so the change is not circular.

### [`ProbabilityTheory.incompleteBeta_eq_setIntegral_Ioo`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/BlaschkePetkantschin/SpecialFunctions.lean#L264-L270) — `paperlib-0525`

Snippet: `samples/paperlib/paperlib-0525.lean`

- `(ha : 0 < a)` (theorem): Suppose a ≤ 0, with 0 < b and x ∈ [0,1] kept. Both sides are then 0.

Left side, `incompleteBeta x a b = beta a b * TauCeti.regularizedIncompleteBeta a b x`:
- If a = 0: the first branch of `regularizedIncompleteBeta` (`a = 0 ∧ 0 < b ∧ 0 ≤ x`) gives 1 (`regularizedIncompleteBeta_zero_left`). Also `beta 0 b = Γ 0 * Γ b / Γ b = 0` by `Real.Gamma_zero`. So the left side is 0.
- If a < 0: `TauCeti.regularizedIncompleteBeta_eq_zero_of_neg_left` gives 0, so the left side is 0.

Right side, `∫ t in Ioo 0 x, t^(a-1) * (1-t)^(b-1)`:
- If x = 0: the set `Ioo 0 0` is empty, so the integral is 0.
- If 0 < x ≤ 1: the integrand is not integrable on `Ioo 0 x`. On `Ioo 0 (x/2) ⊆ Ioo 0 (1/2)`, the factor `(1-t)^(b-1)` lies between `(1/2)^(b-1)` and 1. It is therefore bounded below by `c = min 1 ((1/2)^(b-1)) > 0`, so `t^(a-1) ≤ f t / c` there. If f were integrable, `Integrable.mono` would make `t^(a-1)` integrable on `Ioo 0 (x/2)`. The integrand is continuous on the open interval, which gives the measurability `Integrable.mono` needs. This contradicts Mathlib's `integrableOn_Ioo_rpow_iff` (integrable iff `-1 < a - 1`), since `a - 1 ≤ -1`. Hence `integral_undef` gives 0.

The current proof goes through `incompleteBeta_eq_intervalIntegral`, which uses `ha`, so the new proof splits cases. For 0 < a it keeps the existing argument; for a ≤ 0 it uses the zero computations above.

### [`SimpleGraph.IsMaximalTriangleFree.xor_adj_of_unique_neighbor_of_isIndepSet`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/ExtremalGraphTheory/TriangleLinkGraph.lean#L336-L349) — `paperlib-0559`

Snippet: `samples/paperlib/paperlib-0559.lean`

- `(hdisj : Disjoint X Y)` (theorem): The proof calls `adj_iff_not_adj_of_unique_neighbor_of_isIndepSet`, which uses `hdisj` only to get `hne : u₁ ≠ y`. Proof without `hdisj`: split on whether `y = u₁`. If `y = u₁`, then `G.Adj u₁ u₁` is false by `G.loopless` and `G.Adj u₂ u₁` holds by `hu₁₂.symm`, so `Xor` holds through its right disjunct `b ∧ ¬a`. If `y ≠ u₁`, repeat the companion lemma's argument. Forward direction: adjacency of `y` to both `u₁` and `u₂` gives a triangle with `hu₁₂`, which `cliqueFree_three_iff_forall_not_adj` and `IsMaximalTriangleFree.cliqueFree` rule out. Backward direction: if `y` is adjacent to neither, `exists_common_neighbor_of_not_adj` gives a common neighbour `w` of `u₁` and `y`. If `w ∈ X`, then `huniq` gives `w = u₂`, contradicting `¬G.Adj u₂ y`. If `w ∈ Y`, `hY` is contradicted. By `hcov`, `w` lies in `X` or `Y`. So the statement stays true and provable without `hdisj`. It can be deleted together with `hu₁`.
- `(hu₁ : u₁ ∈ X)` (theorem): `hu₁` appears nowhere else in the statement. In the companion lemma it is used only with `hdisj` to derive `u₁ ≠ y`. `huniq` quantifies over all `x ∈ X` and does not need `u₁ ∈ X`. As for `hdisj`, split on `y = u₁`. In that case `¬G.Adj u₁ u₁` holds by looplessness and `G.Adj u₂ u₁` holds by `hu₁₂.symm`, so `Xor` holds. Otherwise `u₁ ≠ y` is available directly and the rest of the argument is unchanged: a triangle-freeness contradiction in one direction, and in the other a common neighbour `w` that lies in `X` or `Y` by `hcov`, contradicting `huniq` or `hY` respectively. So the theorem stays true and provable without `hu₁`. It can also be deleted together with `hdisj`.

### [`PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_realRestrict_of_lintegral_eq`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/MeasureTheory/Function/GeneralizedInverse/LebesgueDecomposition.lean#L399-L435) — `paperlib-0585`

Snippet: `samples/paperlib/paperlib-0585.lean`

- `(hg : AEMeasurable g (volume.restrict (U : Set ℝ)))` (theorem): Mathlib's `exists_measurable_le_forall_setLIntegral_eq [SFinite μ] (f : α → ℝ≥0∞) : ∃ g', Measurable g' ∧ g' ≤ f ∧ ∀ s, ∫⁻ a in s, f a ∂μ = ∫⁻ a in s, g' a ∂μ` (Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean) applies to an arbitrary, possibly non-measurable g with μ = volume, which is s-finite. Rewriting every right-hand side of `hrep` with this equality gives the same hypothesis for the measurable g'. Then g'.aemeasurable supplies the measurability, and the existing proof (or the original theorem applied to g') gives the conclusion. The conclusion `LocallyAbsolutelyContinuousOn (realRestrict G) U` does not mention g, so it is unchanged. No degenerate case needs separate handling, since the lemma holds for every g.

### [`ODE.IsContDiffBoundedSnd.mono_of_isOpen_snd`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/ODE/RetardedSmoothDependence.lean#L143-L152) — `paperlib-0590`

Snippet: `samples/paperlib/paperlib-0590.lean`

- `(hΩ₂ : ∀ p ∈ Ω₂, IsOpen {v | (p.1, v) ∈ Ω₂})` (theorem): For p ∈ Ω₁, let S₁ = {v | (p.1, v) ∈ Ω₁} and S₂ = {v | (p.1, v) ∈ Ω₂}. Both slices use the same first coordinate p.1, so hsub gives S₁ ⊆ S₂. By hΩ₁, S₁ is open and contains p.2, so S₂ ∈ 𝓝 p.2. With S₂ a neighbourhood of p.2, IsContDiffBoundedSnd k Ω₂ F directly gives the open-slice characterisation for Ω₁ (isContDiffBoundedSnd_iff_of_isOpen_snd hΩ₁). (1) Continuity: hF.1.mono hsub. (2) Smoothness: hF.2.1 p (hsub hp) gives ContDiffWithinAt on S₂, and Mathlib's contDiffWithinAt_iff_contDiffAt (S₂ ∈ 𝓝 p.2) turns it into ContDiffAt. (3) Derivatives: S₂ ∈ 𝓝 p.2 means S₂ agrees with univ near p.2, so iteratedFDerivWithin_congr_set together with iteratedFDerivWithin_univ give iteratedFDerivWithin ℝ j _ S₂ p.2 = iteratedFDeriv ℝ j _ p.2 for every p ∈ Ω₁. Restricting hF's continuity on Ω₂ to Ω₁ with .mono hsub and transferring it with ContinuousOn.congr gives continuity of p ↦ iteratedFDeriv … on Ω₁. The bound M also restricts to Ω₁ and is rewritten with the same equality. No degenerate case causes trouble, so hΩ₂ is never needed. In contrast, hΩ₁ is needed: with Ω₂ = univ, F(t,v) = ℓ v (ℓ a nonzero continuous linear map) and k = 1, take Ω₁ = {0} × (ℝ·e ∪ {w_n}) with ℓ e ≠ 0 and off-line points w_n → 0. The derivative within the slice is the junk value 0 at the isolated points w_n but nonzero at 0, so it is not continuous on Ω₁.

### [`Complex.hasSum_extendedTrig_laurent_multiplePolylog`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/SpecialFunctions/ExtendedTrig.lean#L1155-L1171) — `paperlib-0604`

Snippet: `samples/paperlib/paperlib-0604.lean`

- `(hs0 : 0 < ‖s - n‖)` (theorem): The proof only passes hs0 on to `hasSum_extendedTrig_laurent` (line 1107), where the matching binder is `_hs0` and is never used. That proof relies only on hx, hx1 and hs1: hs1 puts s - n in the unit ball for `Complex.hasSum_taylorSeries_on_ball`, and the proof calls the private lemma `extendedTrig_sub_pole_eq hx hx1 n hs1`, which has no s ≠ n assumption. That lemma handles s = n itself (`by_cases hw0 : s - n = 0`, then `extendedTrig_intCast`), using x^(-n)/0 = 0. When s = n, every summand here contains the factor 0^(m+1) = 0, so the sum is 0. The right side is also 0, by the value of `extendedTrig n x` that `extendedTrig_intCast` gives, as used in the base lemma's s = n branch. To prove the theorem without hs0, delete the unused `_hs0` from the base lemma (or inline its proof). The rest of the proof (`hasSum_nat_add_iff'` and the `cyclotomicHurwitzZeta_one_eq_…` rewrites) does not use hs0 and stays the same.

### [`ProbabilityTheory.mul_condSetProb_compl_biUnion_le_var_ae`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/BorelCantelli/Subsigma.lean#L782-L794) — `paperlib-0606`

Snippet: `samples/paperlib/paperlib-0606.lean`

- `(hdisj : Disjoint s₁ s₂)` (theorem): The theorem only passes hdisj to `sq_max_sub_mul_condSetProb_compl_biUnion_le_var_ae`. That lemma uses it in one place only (line 749), to show that for ω ∈ E₂ = (⋃ i ∈ s₂, A i)ᶜ, N ω = ∑ i ∈ s₁ ∪ s₂, 1_{A i} ω equals ∑ i ∈ s₁, 1_{A i} ω (via Finset.sum_union hdisj), and hence N ω ≤ K ω. Without disjointness this still holds. For ω ∈ E₂, every term with index in s₂, and so in s₁ ∩ s₂, is 0 (the proof already shows the s₂ part is 0). Finset.sum_union_inter (the additive form of Finset.prod_union_inter, which needs only DecidableEq) gives ∑_{s₁∪s₂} + ∑_{s₁∩s₂} = ∑_{s₁} + ∑_{s₂}. So ∑_{s₁∪s₂} = ∑_{s₁}. Alternatively, rewrite s₁ ∪ s₂ = s₁ ∪ (s₂ \ s₁) (Finset.union_sdiff_self_eq_union), which is a disjoint union, and note that the sdiff part vanishes on E₂. Nothing else in the proof uses disjointness: the conditional-expectation identities hold for any finite index set. So the helper lemma, and with it this theorem (whose proof only adds max_eq_right using hKS), hold without hdisj. hm can also be deleted on its own.
- `(hm : m ≤ m₀)` (theorem): condSetProb m μ A is defined as μ[A.indicator 1 | m]. When ¬ m ≤ m₀, Mathlib's `condExp_of_not_le` gives μ[f | m] = 0. In that case every condSetProb term in the statement is the zero function. The left side becomes (0 - K ω)^2 * 0 = 0 and the right side becomes 0 - 0^2 = 0, so the inequality holds for every ω (ae_of_all). The new proof is therefore `by_cases hm : m ≤ m₀`: use the existing proof when it holds, and the trivial argument above when it fails. The statement mentions m only through condSetProb and `Measurable[m] K`, so nothing else needs hm to elaborate. hdisj can also be deleted on its own.

### [`EuclideanSpace.blockLpNorm_top_ge_add_inner_blockTopSubgrad`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Normed/BlockLp/Basic.lean#L1023-L1062) — `paperlib-0608`

Snippet: `samples/paperlib/paperlib-0608.lean`

- `(hx : x ≠ 0)` (theorem): The proof uses hx only to get `htop_pos : 0 < ‖blockSlice x j₀‖`. Without hx, split on whether `‖blockSlice x j₀‖ = 0`. If it is nonzero, it is positive by `norm_nonneg`, and the existing proof goes through unchanged with that `htop_pos`. If it is zero, then `blockLpNorm x ⊤ = 0` by hj₀. Also `blockTopSubgrad x j₀ = 0`: by `blockTopSubgrad_def`, every coordinate is either `0` or `(1 / 0) * x p`, and `1 / 0 = 0` in Mathlib. So the inner product term is `inner ℝ 0 (y - x) = 0` (`inner_zero_left`). The goal becomes `blockLpNorm y ⊤ ≥ 0 + 0`, which is `blockLpNorm_nonneg y ⊤` (line 460 of the same file). The case `x = 0` is covered: `blockSlice 0 j₀ = 0`, `blockLpNorm 0 ⊤ = 0`, and the gradient is 0. So the theorem holds and is provable without hx.

### [`ProbabilityTheory.cdf_johnsonSBMeasure_of_mem`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Distributions/JohnsonSB.lean#L357-L386) — `paperlib-0617`

Snippet: `samples/paperlib/paperlib-0617.lean`

- `(hlam : 0 < lam)` (theorem): `hlam` follows from `hx : x ∈ Ioo ξ (ξ + lam)`. That hypothesis gives `ξ < x` and `x < ξ + lam`, so `ξ < ξ + lam`, which means `0 < lam`. There is no degenerate case: when `lam ≤ 0` the interval `Ioo ξ (ξ + lam)` is empty, so `hx` cannot hold. To adapt the proof, add `have hlam : 0 < lam := by linarith [hx.1, hx.2]` (or `sub_pos`/`lt_trans` reasoning) at the start; the rest of the proof stays as written. The other hypotheses are needed. `hx` is the only source of `0 < lam`. `hδ` is required because for `δ = 0` the measure is `0` by `johnsonSBMeasure_of_nonpos`, so the left side does not depend on `γ`, while the right side, `cdf (gaussianReal 0 1) γ`, does.

### [`Ring.leftOrthogonal_inf`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/RingTheory/QuasiFrobenius/BilinearDuality.lean#L1028-L1035) — `paperlib-0626`

Snippet: `samples/paperlib/paperlib-0626.lean`

- `(hN : IsFiniteLength Rᵐᵒᵖ N)` (theorem): `hM`, `hf` and the quasi-Frobenius assumption together imply `hN`. Nondegeneracy gives `hf.toLeftDual_injective`, an injective Rᵐᵒᵖ-linear map `N →ₗ[Rᵐᵒᵖ] (M →ₗ[R] R)`. `Module.length_dual_eq hM` (in this file) gives `Module.length Rᵐᵒᵖ (M →ₗ[R] R) = Module.length R M`, which is not ⊤ by `Module.length_ne_top_iff.mpr hM`. So `IsFiniteLength Rᵐᵒᵖ (M →ₗ[R] R)` holds by `Module.length_ne_top_iff.mp` (Mathlib, RingTheory/Length.lean). `IsFiniteLength.of_injective` applied to `hf.toLeftDual_injective` then gives `IsFiniteLength Rᵐᵒᵖ N`. The new proof derives `hN` this way and keeps the existing term `(hf.orthogonalOrderIso hM hN).symm.map_sup ...`. You can delete either `hM` or `hN` (see the other entry), but not both. For infinite-length modules the statement fails, e.g. over a field with M infinite-dimensional and N its dual under the evaluation pairing.
- `(hM : IsFiniteLength R M)` (theorem): This is the same argument with the roles swapped: `hN`, `hf` and the quasi-Frobenius assumption imply `hM`. `hf.toRightDual_injective` gives an injective R-linear map `M →ₗ[R] (N →ₗ[Rᵐᵒᵖ] R)`. `Module.length_opDual_eq hN` (in this file) gives `Module.length R (N →ₗ[Rᵐᵒᵖ] R) = Module.length Rᵐᵒᵖ N ≠ ⊤`, so the dual has finite length by `Module.length_ne_top_iff.mp`. `IsFiniteLength.of_injective` then gives `IsFiniteLength R M`, and the original proof term goes through with this derived `hM`. Only one of `hM` and `hN` can be deleted, not both.

### [`Optimization.isotropicSecondMomentHat_nonneg`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/FirstOrder/IsotropicAdamState/Basic.lean#L230-L236) — `paperlib-0631`

Snippet: `samples/paperlib/paperlib-0631.lean`

- `(hk : st.step ≠ 0)` (theorem): isotropicSecondMomentHat cfg st is by definition st.secondMoment / (1 - cfg.beta2 ^ st.step). The proof only needs the denominator to be nonnegative, not positive. From hβ0 and hβ1.le, Mathlib's `pow_le_one₀ (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : a ^ n ≤ 1` (Mathlib/Algebra/Order/GroupWithZero/Basic.lean), which works for any n, gives cfg.beta2 ^ st.step ≤ 1, so 0 ≤ 1 - cfg.beta2 ^ st.step. Replacement proof: `rw [isotropicSecondMomentHat_def]; exact div_nonneg hv (sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le))`. In the excluded case st.step = 0, the denominator is 0, the value is the junk value 0 from division by zero, and 0 ≤ 0 holds. The other hypotheses are all needed: beta2 = -2 with step 2, beta2 = 2 with step 1, and secondMoment = -1 each give a negative value.

### [`Sobolev.exists_wholeSpace_trudingerMoser_const_of_grad_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Sobolev/PlanarTrudingerMoser.lean#L750-L769) — `paperlib-0644`

Snippet: `samples/paperlib/paperlib-0644.lean`

- `(hM : 0 < M)` (theorem): The proof uses hM only to show that the chosen constant C = K * M^2 is positive, where K = wholeSpaceTMConst (α * R ^ 2) / R ^ 2. The step hsq (‖W1p.value u‖^2 ≤ M^2) is proved from hval and norm_nonneg alone. Without hM, take C := K * M^2 + 1. Positivity: K ≥ 0 by `wholeSpaceTMConst_pos (mul_nonneg hα0 (sq_nonneg R)) hα` and `sq_nonneg R`, so K * M^2 ≥ 0 and C > 0. Bound: for each u, `integral_exp_mul_sq_sub_one_le_of_grad_le hR hα0 hα u hgrad` gives integral ≤ K * ‖value u‖^2. This is ≤ K * M^2 by `mul_le_mul_of_nonneg_left hsq`, and K * M^2 ≤ C. Integrability comes from `integrable_exp_mul_sq_sub_one u hα0`, which does not involve M. Degenerate cases: if M < 0, the premise ‖value u‖ ≤ M never holds, so the inner statement is vacuous. If M = 0, the value is zero a.e., so the integral is 0 ≤ C. In both cases a positive C still exists.

### [`ProbabilityTheory.tendsto_discreteSystemCostRate_cesaro`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Queueing/SamplePathLittle.lean#L801-L892) — `paperlib-0649`

Snippet: `samples/paperlib/paperlib-0649.lean`

- `(hlam_nonneg : 0 ≤ r)` (theorem): This follows from `hlam`. `discreteEventCount A τ` is a natural number (a `Finset.card`, defined in SamplePathLittle.lean line 88). So every term `(discreteEventCount A τ : ℝ) / τ` is nonnegative: `div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)`. `atTop` on ℕ is NeBot, so `ge_of_tendsto' hlam (fun τ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))` gives `0 ≤ r`. The proof uses `hlam_nonneg` only in `mul_nonneg hlam_nonneg hG_nonneg`, and this derived fact can be put there instead. `hG_nonneg` is already derived the same way in the proof.
- `(hW_nonneg : ∀ k, 0 ≤ W k)` (theorem): `W` does not appear in the conclusion, so apply the theorem as stated with `W' k := max (W k) 0`. Then `hW_nonneg` holds for `W'` because `le_max_right` gives it. The support hypothesis `hf_supp` still holds for `W'`: since `W k ≤ W' k`, the window `A k < τ ≤ A k + W' k` contains the window for `W`. So if τ lies outside the `W'` window, it lies outside the `W` window and `f k τ = 0`. The hypothesis `hwin` also still holds. The case `r = 0` is unchanged. Otherwise `W k / A k → 0`. Because `A k → ∞` (`hA`), eventually `A k > 0`. Then `max (W k) 0 / A k = max (W k / A k) 0`, and this tends to `max 0 0 = 0` by continuity of `max`. The remaining hypotheses (`hmono`, `hA`, `hf_nonneg`, `hlam`, `hG`, `hlam_nonneg`) do not mention `W`. So the conclusion follows without `hW_nonneg`.

### [`PaperLib.FinNFA.AtomChain.condense_full`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/ModelTheory/FiniteModelTheory/QueryRefinement.lean#L188-L195) — `paperlib-0660`

Snippet: `samples/paperlib/paperlib-0660.lean`

- `(_h : AtomChain M q₀ x chain y qₙ)` (theorem): The proof term `AtomChain.single (AtomStep.sublanguage M q₀ qₙ)` never mentions `_h`; the leading underscore already marks it as unused. The proof is exactly the same without it. `AtomStep.sublanguage M q q'` (line 78) proves `AtomStep M q (M.sublanguage q q') q'` for any states, by `Or.inl rfl`. The constructor `AtomChain.single` (lines 105–107) turns any `AtomStep M q₀ L q₁` into `AtomChain M q₀ x [(x, L, y)] y q₁` for arbitrary `x y`. So the conclusion holds for every `M`, `q₀`, `qₙ`, `x` and `y`, with no degenerate cases to worry about. `_h` appears nowhere else in the statement. Once it is deleted, the implicit `chain` is no longer used either, but `chain` cannot be deleted on its own because `_h` mentions it.

### [`ProbabilityTheory.monotoneContinuationCoeff_mono`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/StochasticCalculus/MonotoneFBSDEContraction.lean#L282-L387) — `paperlib-0706`

Snippet: `samples/paperlib/paperlib-0706.lean`

- `(_hβ₂ : 0 < β₂)` (theorem): The proof never refers to `_hβ₂`; the underscore is there to silence the unused-variable linter. Both conjuncts are proved the same way. h1 bounds `(1-α)*min 1 β₂*‖·‖² ≤ (1-α)*‖·‖²` using only `min_le_left` and the nonnegativity of `(1-α)*‖·‖²`, which comes from hα1. h2 bounds `α*min 1 β₂*‖·‖² ≤ α*(s⟪…⟫)` using `min_le_right` with `sq_nonneg` (via `mul_le_mul_of_nonneg_right`), then hA_mono or hg_mono, then `mul_le_mul_of_nonneg_left … hα0`. The two are combined with `s*s = 1`, which comes from hs. No step needs β₂ > 0. When β₂ ≤ 0 we have `min 1 β₂ = β₂` and the same argument applies verbatim, so the statement holds and the existing proof works unchanged without this binder.

### [`Dynamics.fenichel_criticalManifold_localPersistence_invariantSubmanifold`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Dynamics/Flow/Fenichel/Persistence.lean#L694-L723) — `paperlib-0713`

Snippet: `samples/paperlib/paperlib-0713.lean`

- `(hr : 1 ≤ r)` (theorem): `hr` is implied by `hM₀_sub`. `IsCkSubmanifold` is defined in PaperLib/Dynamics/Flow/SubmanifoldChart.lean as `IsCkSubmanifold (k : ℕ∞) M N d := 1 ≤ k ∧ N ⊆ M ∧ ∀ x ∈ N, Nonempty (SubmanifoldChart k M N d x)`. So `hM₀_sub : IsCkSubmanifold r Set.univ M₀ d` gives `hM₀_sub.1 : (1 : ℕ∞) ≤ (r : ℕ∞)`, and `have hr : 1 ≤ r := by exact_mod_cast hM₀_sub.1` recovers the deleted hypothesis. No degenerate case needs separate treatment, since the argument is purely definitional. The rest of the proof is unchanged: it passes `hr` to `fenichel_criticalManifold_localPersistence`, uses it for `hF'.of_le`, and uses it for `toSubspaceC1Diffeomorph`.

### [`Digraph.IsVertexDicritical.le_outDegree_add_one`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/Digraph/Dichromatic.lean#L859-L882) — `paperlib-0723`

Snippet: `samples/paperlib/paperlib-0723.lean`

- `(hD : D.IsLoopless)` (theorem): Looplessness follows from hcrit. IsVertexDicritical D k (Dichromatic.lean:842) is `D.echromaticNumber = k ∧ ...` with k : ℕ cast to ℕ∞, so hcrit.1 shows D.echromaticNumber ≠ ⊤. By `echromaticNumber_ne_top_iff` (TournamentColoring.lean:433) this gives ∃ n, D.AcyclicColorable n, and `AcyclicColorable.isLoopless` (TournamentColoring.lean:360) then gives D.IsLoopless. The reason: a loop is a cycle in its colour class, so a digraph with a loop has no acyclic colouring and echromaticNumber = ⊤ (infimum over the empty set). This also covers k = 0 (echromaticNumber = 0 ≠ ⊤) and empty V. The fixed proof recovers hD in its first line, `have hD : D.IsLoopless := let ⟨_, h⟩ := echromaticNumber_ne_top_iff.mp (hcrit.1 ▸ ENat.coe_ne_top _); h.isLoopless`, and keeps the rest of the existing proof unchanged.

### [`Metric.clippedHolderSupEnvelope_eq_of_mem`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Convolution/HolderMollifier.lean#L216-L220) — `paperlib-0729`

Snippet: `samples/paperlib/paperlib-0729.lean`

- `(hα1 : α ≤ 1)` (theorem): The clipped envelope at x is max (-M) (min M (sSup A)), where A = (fun y ↦ u y - κ * dist x y ^ (α:ℝ)) '' S, and the final clipping step uses only hM. So it suffices to show sSup A = u x for x ∈ S, and that does not need α ≤ 1. (1) u x is an upper bound of A: HolderOnWith.dist_le (Mathlib, no condition on the exponent) gives |u y - u x| ≤ κ * dist y x ^ α for y ∈ S, hence u y - κ * dist x y ^ α ≤ u x. (2) u x belongs to A: take y = x; Real.zero_rpow with 0 < α (from hα0) gives 0 ^ α = 0. (3) csSup_le (A is nonempty since x ∈ S) gives sSup A ≤ u x, and le_csSup, with (1) as the proof that A is bounded above, gives u x ≤ sSup A. The current proof uses hα1 only through le_holderSupEnvelope_of_mem, which needs bddAbove_holderSupEnvelope_image; that lemma proves boundedness at an arbitrary point via a triangle inequality for dist ^ α, which needs α ≤ 1. At a point of S, step (1) gives the bound directly. Degenerate cases: S cannot be empty because x ∈ S, and α = 0 is excluded by hα0, which is genuinely needed (with α = 0, u = 0, κ = 1 the envelope is -1 ≠ 0).

### [`Manifold.transversalityDefectAt_le_parametricSliceMap`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Manifold/Transversality/Parametric.lean#L207-L227) — `paperlib-0730`

Snippet: `samples/paperlib/paperlib-0730.lean`

- `[FiniteDimensional ℝ E_Y]` (theorem): `transversalityDefectAt I J f Z x` is defined (Transversality/Basic.lean) as `if f x ∈ Z then finrank ℝ E_Y - finrank (range (mfderiv f x) ⊔ submanifoldTangentSubspace J Z (f x)) else 0`, using truncated ℕ subtraction. In the original proof the instance is only used by `Submodule.finrank_mono`, which needs the ambient module to be finite. Proof without it: case on `Module.Finite ℝ E_Y`. If it holds, run the existing proof unchanged. If not, `Module.finrank_of_not_finite` (Mathlib/LinearAlgebra/Dimension/Free.lean) gives `finrank ℝ E_Y = 0`. Then, when `F u ∈ Z`, the left side rewrites via `transversalityDefectAt_of_mem` to `0 - _ = 0`. When `F u ∉ Z`, it is `0` by `transversalityDefectAt_eq_zero_of_notMem`. Either way the left side is ≤ the right side by `Nat.zero_le`. The instance is not needed for the statement to elaborate.

### [`NumericalAnalysis.SummationByParts.sbp21Diff_mulVec_eq_zero_iff`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumericalAnalysis/SummationByParts/FiniteDifferenceSBP.lean#L753-L784) — `paperlib-0741`

Snippet: `samples/paperlib/paperlib-0741.lean`

- `(hN : 2 ≤ N)` (theorem): Deleting hN only adds N = 0 and N = 1, and the statement holds in both. N = 0: Fin 0 → ℝ is a subsingleton, so `sbp21Diff 0 a b *ᵥ u = 0` holds by funext, and `∃ c, u = fun _ ↦ c` holds with c = 0. N = 1: `uniformStep 1 a b = (b - a) / ((1 - 1 : ℕ) : ℝ) = (b - a) / 0 = 0`. So every `sbp21Weights 1 a b i = 0 * (...) = 0`, its inverse is 0, and `sbp21Diff 1 a b = diagonal 0 * sbp21Stiffness 1 = 0`. The left side therefore holds for every u, and the right side holds with c = u 0 because Fin 1 has a single element. Proof: case split on N ≤ 1. In that case use Subsingleton (Fin N) for the right side, and for the left side rewrite with sbp21Diff_def, uniformStep_def, Nat.cast_zero, div_zero, zero_mul, inv_zero, Matrix.diagonal_zero, zero_mul and Matrix.zero_mulVec. Otherwise run the existing proof with the derived 2 ≤ N. By contrast, hab is necessary: for a = b the weights vanish, sbp21Diff = 0, and a non-constant u with N = 2 is a counterexample.

### [`PisotExpansion.hasTailPeriod_iff_pos_and_minimalTailPeriod_dvd`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/AlgebraicIntegers/PisotExpansion/Basic.lean#L433-L440) — `paperlib-0745`

Snippet: `samples/paperlib/paperlib-0745.lean`

- `(hf : IsEventuallyPeriodic f)` (theorem): `minimalTailPeriod f` is defined as `if h : ∃ P, HasTailPeriod f P then Nat.find h else 0`. The forward direction never uses hf: it uses `h.1` and `minimalTailPeriod_dvd`, which only assumes `HasTailPeriod f P`. Reverse direction: from `0 < P` and `minimalTailPeriod f ∣ P`, we get `minimalTailPeriod f ≠ 0`, since otherwise `0 ∣ P` gives `P = 0`. So the dite is in its true branch, which yields some Q with `HasTailPeriod f Q`, and hence `IsEventuallyPeriodic f` through the private lemma `isEventuallyPeriodic_iff_exists_hasTailPeriod`, or simply ⟨N, Q, ...⟩. The existing proof then goes through unchanged with `hasTailPeriod_minimalTailPeriod`. If f is not eventually periodic, `minimalTailPeriod f = 0`, so the right-hand side is false, and the left-hand side is false too because any tail period would make f eventually periodic. So the iff holds for every f.

### [`Matrix.inducedVecOpNorm_mul_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Matrix/SubordinateNorm.lean#L588-L602) — `paperlib-0758`

Snippet: `samples/paperlib/paperlib-0758.lean`

- `[Finite n]` (theorem): The proof needs [Finite n] only because it calls inducedVecOpNorm_nonneg and apply_le_inducedVecOpNorm_mul for A : Matrix n m 𝕜. Both lemmas take [Finite m] on the output index, and that is used only in bddAbove_inducedVecOpNorm, via isGreatest_inducedVecOpNorm, to make v_out continuous on PiLp. The bound holds for any output type. By Mathlib's Matrix.mulVec_eq_sum and commutativity of 𝕜, A *ᵥ x = ∑ j, x j • (column j) with j over the Fintype m. IsVectorNorm.add_le, zero and smul, by induction over the finite sum, give v₃ (A *ᵥ x) ≤ ∑ j ‖x j‖ v₃(col j) ≤ K‖x‖. IsVectorNorm.exists_mul_norm_le, which needs finite dimension only on the input side m → 𝕜, gives c > 0 with c‖x‖ ≤ v₂ x. So v₃ (A *ᵥ x) ≤ (K/c) v₂ x, and the set {v₃(A x) | v₂ x ≤ 1} is bounded above; it is nonempty because it contains x = 0. With this, inducedVecOpNorm_nonneg and apply_le_inducedVecOpNorm_mul hold for A with any output index, by the same proofs, and the theorem's argument (inducedVecOpNorm_le_of_forall, mulVec_mulVec, which needs only Fintype m, and the two bounds) goes through unchanged. When n is empty it is finite anyway, and the argument never relies on the junk value sSup = 0 because the set is always bounded.

### [`Representation.exists_aut_conj_symm_of_isTwistedSemilinearCocycle`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/RepresentationTheory/Semilinear/GaloisAlgebra.lean#L215-L222) — `paperlib-0764`

Snippet: `samples/paperlib/paperlib-0764.lean`

- `[IsScalarTower k L V]` (variable): The theorem takes this instance because k, L and V are all arguments. The current proof uses it through `exists_aut_conj_inv_of_isTwistedSemilinearCocycle`, which needs it for `twistBySemilinearCocycle`. But the statement does not depend on how k acts on V. The hypothesis `hc` and the conclusion only involve `c g`, `C`, `C.symm` and `ρ₀ g` as functions V → V.

Proof without the instance: let W := `RestrictScalars k L V` (Mathlib, Algebra/Algebra/RestrictScalars.lean). Give W the original L-module (`RestrictScalars.moduleOrig`) and the k-module `RestrictScalars.module`. Mathlib then provides `RestrictScalars.isScalarTower : IsScalarTower k L W`.

Define ρ' : Representation k G W with ρ' g equal to ρ₀ g as an additive map. It is k-linear for the restricted structure: by `IsSemilinear.apply_smul`, ρ₀ g (algebraMap k L a • v) = (g • algebraMap k L a) • ρ₀ g v. Also g • algebraMap k L a = g • (a • 1) = a • (g • 1) = a • 1. This step uses `SMulCommClass G k L` (the `commutes` field of `IsGaloisGroup`) and `smul_one` for `MulSemiringAction`. The map ρ' is a monoid hom because ρ₀ is. `IsSemilinear L ρ'` holds by the same identity.

The maps c g are L-linear equivalences of W, since W has the same L-module structure. The cocycle law for ρ' is literally `hc`. The existing theorem, applied to ρ' (where the tower holds), gives C : W ≃ₗ[L] W. By definitional unfolding this is a V ≃ₗ[L] V satisfying the required identity.

Degenerate cases (V = 0, trivial G) change nothing, since the argument is a transport of structure. The other hypotheses are needed: `IsSemilinear L ρ₀`, `IsGaloisGroup G k L` and `Finite G` (e.g. with ρ₀ trivial, any nontrivial hom G → GL_L(V) is a cocycle but not a coboundary). The remaining instances are required for the statement to elaborate.

### [`Dynamics.differentiableOn_insert_zero_parabolicRenormalizationOf`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Dynamics/PolynomialLike/ParabolicRenormalization.lean#L1076-L1087) — `paperlib-0768`

Snippet: `samples/paperlib/paperlib-0768.lean`

- `(hV_open : IsOpen V)` (theorem): The proof uses `hV_open` only to call `differentiableAt_parabolicRenormalizationOf`. That lemma proves the stronger fact that R is differentiable at u, not just within the set. For this theorem, differentiability within `fatouCylProj '' V` is enough, and that holds without openness.

Why openness is not needed:
1. `IsParabolicRenormalizationOf` includes `IsTranslationEquivariantOn H V`, which requires `w ∈ V → w + 1 ∈ V ∧ w - 1 ∈ V`. So V is invariant under all integer translations.
2. `fatouCylProj w = exp(2πi w)`. By `Complex.exp_eq_exp_iff_exists_int`, `fatouCylProj z = fatouCylProj w` with `w ∈ V` means `z = w + n` for some integer n, so `z ∈ V`. Hence the preimage of `fatouCylProj '' V` under `fatouCylProj` is exactly V.
3. Take u₀ = fatouCylProj w₀ with w₀ ∈ V, and use the same ψ z = w₀ + log(z/u₀)/(2πi) as the existing lemma. ψ is differentiable at u₀ (existing proof, lines 993–1000), and ψ u₀ = w₀.
4. For every z ≠ 0 we have fatouCylProj (ψ z) = z (the computation `hEψ` at lines 1004–1007). Every point of `fatouCylProj '' V` is nonzero, since exp never vanishes. So ψ maps `fatouCylProj '' V` into the preimage of that set, which is V by step 2.
5. From `hR.2.1`, R z = fatouCylProj (H (ψ z)) for every z in `fatouCylProj '' V`.
6. `hH` gives `DifferentiableWithinAt ℂ H V w₀`. Combine it with ψ using `DifferentiableWithinAt.comp` and the maps-to fact from step 4, then compose with the everywhere-differentiable `fatouCylProj`. This makes `fatouCylProj ∘ H ∘ ψ` differentiable within `fatouCylProj '' V` at u₀. `DifferentiableWithinAt.congr` transfers this to R, using step 5 at u₀ and on the whole set.
7. For u ≠ 0, Mathlib's `differentiableWithinAt_insert` (ℂ is T1) turns this into differentiability within `insert 0 (fatouCylProj '' V)`.

The point u = 0 is handled exactly as before: `hasDerivAt_zero_parabolicRenormalizationOf` needs only `hR`, `hV_uhp` and `hlim`, not openness. No degenerate case causes trouble: 0 is never in `fatouCylProj '' V`, and V is nonempty because it contains a half-plane. So the conclusion holds without `hV_open`.

### [`Matrix.isOpen_inter_lowRankSet_of_mem_fixedRankSet`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Matrix/LowRankNormal.lean#L113-L119) — `paperlib-0780`

Snippet: `samples/paperlib/paperlib-0780.lean`

- `[Finite m]` (theorem): The statement does not need `[Finite m]` to elaborate. `Matrix.rank`, `lowRankSet` and `fixedRankSet` need only `[Fintype n]`, and the topology on `Matrix m n ℝ` is the product topology, which exists for any `m`. The current proof uses `[Finite m]` only through `isOpen_setOf_le_rank`, which in turn uses TauCeti's `isClosed_setOfPred_rank_le` (stated with `[Finite m]`).

The statement is still true for infinite `m`, because `{Y | s ≤ Y.rank}` is still open. Here is a proof sketch.

1. Fix `Y` with `s ≤ Y.rank`. The space `V = range Y.mulVecLin ⊆ m → ℝ` is finite-dimensional, of dimension at most `card n`.
2. The kernels of the coordinate evaluations restricted to `V` have zero intersection. In a finite-dimensional space, finitely many of them already have zero intersection, so there is a finite set of rows `S ⊆ m` on which restriction to `S` is injective on `V`.
3. So the finite-row matrix `Y.submatrix (↑) id : Matrix S n ℝ` has rank equal to `Y.rank`, which is at least `s`.
4. The map `Z ↦ Z.submatrix (↑) id` is continuous. By the finite case (`isOpen_setOf_le_rank` / `isClosed_setOfPred_rank_le` with `S` finite), the set of `Z` whose submatrix has rank at least `s` is an open neighbourhood of `Y`.
5. On that neighbourhood, Mathlib's `Matrix.rank_submatrix_le` (stated for arbitrary row types) gives `s ≤ (Z.submatrix (↑) id).rank ≤ Z.rank`.

So `{Y | s ≤ Y.rank}` is open in general. The rest of the proof is unchanged: `X` lies in this set by `hX`, and `{s ≤ rank} ∩ {rank ≤ s} = {rank = s}` is pure order reasoning. The degenerate cases are fine: `s = 0` gives the whole space, and an empty `m` is finite anyway. The theorem therefore stays true and provable without `[Finite m]`, but the openness step needs this new argument instead of the cited lemma.

### [`Metric.Diversity.sSup_pair_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Metric/Diversity/Basic.lean#L823-L828) — `paperlib-0785`

Snippet: `samples/paperlib/paperlib-0785.lean`

- `(hAne : A.Nonempty)` (theorem): If A = ∅, the set {r | ∃ a ∈ A, ∃ b ∈ A, r = δ {a, b}} is empty, so its sSup is 0 by Real.sSup_empty. Also δ ∅ = 0 by Diversity.apply_empty, so the inequality is 0 ≤ 0. Proof without hAne: `refine Real.sSup_le ?_ (δ.apply_nonneg A); rintro r ⟨a, ha, b, hb, rfl⟩; exact δ.mono (Set.pair_subset ha hb) hA`. Real.sSup_le (Mathlib/Algebra/Order/Archimedean/Real/Basic.lean) needs only `∀ x ∈ s, x ≤ a` and `0 ≤ a`, not nonemptiness. hA is still needed: δ is 0 on infinite sets, and pair values can have a positive bounded supremum (e.g. the discrete-metric diameter on an infinite type).

### [`Optimization.exists_isGeomLagrangeMultiplier_of_slater_bddBelow`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/NonlinearProgramming/SlaterDuality.lean#L408-L419) — `paperlib-0789`

Snippet: `samples/paperlib/paperlib-0789.lean`

- `(hC : Convex ℝ C)` (theorem): In Mathlib, `ConvexOn 𝕜 s f` is defined as `Convex 𝕜 s ∧ ∀ ...` (Mathlib/Analysis/Convex/Function.lean, line 54). So `hf : ConvexOn ℝ C f` already gives `hf.1 : Convex ℝ C`. `hC` appears nowhere else in the statement. Without it, the proof becomes `exists_isGeomLagrangeMultiplier_of_slater hf.1 hf hg hslater (isGLB_csInf (hslater.nonempty_ineqFeasibleSet.image f) hbdd)`. Nothing else changes.

### [`PaperLib.SpaceForm.dist_geodesicRay_ge_sub_inner_of_sphere_ball`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Riemannian/GeodesicTree/FermatFirstVariation.lean#L875-L942) — `paperlib-0805`

Snippet: `samples/paperlib/paperlib-0805.lean`

- `(hA : A ≠ o)` (theorem): If A = o then by `Space.unitDir_self` (GeodesicTree/Basic.lean: `unitDir o o = 0`), the LHS is `dist o o - ⟪0, v⟫ * r = 0 - 0 = 0`, and `0 ≤ dist (geodesicRay o v r) o` by `dist_nonneg`. So the new proof splits on `A = o`: that case is closed this way, and the case `A ≠ o` runs the current proof unchanged. `hA` is not mentioned anywhere else in the statement.
- `(hc : 0 < c)` (theorem): If c ≤ 0 then `Real.sqrt c = 0`, so `Real.pi / (2 * Real.sqrt c) = Real.pi / 0 = 0`. Since `hr` gives `0 ≤ r`, `0 ∈ Icc 0 r`, and `hseg 0 ⟨le_rfl, hr.le⟩` gives `dist (geodesicRay o v 0) A < 0`, which contradicts `dist_nonneg`. So the new proof splits on `0 < c`: the case `c ≤ 0` is vacuous, and the case `0 < c` keeps the current proof. `Space n c`, `geodesicRay` and `unitDir` are defined for every real c, so the statement still elaborates without `hc`. This argument uses `hr`, but `hA` and `hc` can each be deleted independently.

### [`ProbabilityTheory.hasLaw_log_rnDeriv_hilbertGaussian_left`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Distributions/CameronMartinShift.lean#L1121-L1139) — `paperlib-0807`

Snippet: `samples/paperlib/paperlib-0807.lean`

- `(hmem : h₂ - h₁ ∈ cameronMartinSubmodule K)` (theorem): Split on whether h₂ - h₁ is in cameronMartinSubmodule K. If it is, the existing proof applies unchanged. If not: (1) `cameronMartinSqrtInv_of_notMem` (CameronMartinShift.lean) gives cameronMartinSqrtInv K (h₂ - h₁) = 0, so cameronMartinNorm K (h₂ - h₁) = ‖0‖ = 0. The target law is then gaussianReal (-(0^2/2)) ⟨0^2, _⟩ = gaussianReal 0 0 = dirac 0 by Mathlib's `gaussianReal_zero_var`. (2) The library theorem `mutuallySingular_hilbertGaussian_of_sub_notMem_range` (GeneralFeldmanHajek.lean) takes the same hpos, htc and instance context. Since cameronMartinSubmodule K is by definition LinearMap.range (CFC.sqrt K).toLinearMap, applying it with m₁ = h₂, m₂ = h₁ gives hilbertGaussian h₂ K ⟂ₘ hilbertGaussian h₁ K. (3) Both are probability measures, so Mathlib's `Measure.rnDeriv_eq_zero` gives (hilbertGaussian h₂ K).rnDeriv (hilbertGaussian h₁ K) =ᵐ[hilbertGaussian h₁ K] 0. Hence the function equals Real.log ((0 : ℝ≥0∞).toReal) = Real.log 0 = 0 almost everywhere. (4) The law of the constant 0 under a probability measure is dirac 0, which matches the target; conclude with HasLaw.congr from the constant function. So the statement remains true and provable without hmem. The other hypotheses are needed: without hpos or htc, hilbertGaussian falls back to dirac masses and the statement fails, e.g. K = id on infinite-dimensional H with h₁ ≠ h₂. The instance variables are needed for hilbertGaussian to elaborate.

### [`PaperLib.UnitCommitment.ofDiffCoord_mem_minUpDownPolytope_iff`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/IntegerProgramming/UnitCommitment/RajanTakriti.lean#L626-L658) — `paperlib-0813`

Snippet: `samples/paperlib/paperlib-0813.lean`

- `(hmDown : 1 ≤ mDown)` (theorem): Only used via box_bounds_of_mem_minUpDownPolytope (forward direction) to get the box bounds -1 ≤ q j ≤ T, where q(inl t) = prefixStartSum v t and q(inr t) = prefixStartSum v t − u t. These need only 0 ≤ u ≤ 1 and 0 ≤ v ≤ 1. For any mUp, mDown: 0 ≤ v is part of membership; u t ≥ windowSum mUp v t ≥ 0 (windowSum_nonneg); and 1 − u t ≥ windowSum mDown w t ≥ 0, so u ≤ 1. With hmUp, commitV_le_commitU_of_mem_minUpDownPolytope (which needs only hmUp) gives v t ≤ u t ≤ 1. Then 0 ≤ prefixStartSum v t ≤ T as in the existing proof, and −1 ≤ prefix − u ≤ T. The hdiff_iff part and the reverse direction never use hmDown. Note: hmUp and hmDown can each be deleted, but not both. With mUp = mDown = 0, T = 2, q(inl 1) = 100, q(inr 0) = 0, q(inr 1) = 100, we get u = 0, v = w = (0,100), and ofDiffCoord q is in the polytope, while q violates the box bound T.
- `(hmUp : 1 ≤ mUp)` (theorem): As for hmDown, the hypothesis is used only to get the box bounds, which need 0 ≤ u ≤ 1 (true for all mUp, mDown: windowSum of nonnegative v ≤ u, and windowSum of nonnegative w ≤ 1 − u) and v ≤ 1. Keeping hmDown: commitW_le_one_sub_commitU_of_mem_minUpDownPolytope (needs only hmDown) gives w t ≤ 1 − u t. IsStartShutConsistent gives v 0 = 0 and, for t > 0, v t = u t − u (t−1) + w t ≤ 1 − u (t−1) ≤ 1, using u (t−1) ≥ 0. So 0 ≤ v ≤ 1, and the box bounds follow as in box_bounds_of_mem_minUpDownPolytope. The rest of the proof does not use hmUp. This cannot be done together with deleting hmDown (counterexample in the other entry).

### [`TwoValuedBV.exists_strictMono_partition_of_memTwoValuedBV`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/BoundedVariation/TwoValued/Structure.lean#L756-L909) — `paperlib-0820`

Snippet: `samples/paperlib/paperlib-0820.lean`

- `(hab : a < b)` (theorem): If b ≤ a then Ioo a b = ∅, so essJumpSet u (Ioo a b) = ∅ (essJumpSet_subset) and N = ncard ∅ = 0. Witnesses N = 0, s = Fin.elim0, ū = u, c = fun _ ↦ α satisfy every conjunct: StrictMono on Fin 0 is trivial; range s = ∅ = jump set; the Fin N clauses are vacuous; ū =ᵐ u holds because volume.restrict ∅ = 0; the continuity clause ranges over Ioo a b = ∅; c k = α; the first-segment clause ranges over Ioo a (if 0 < 0 then … else b) = Ioo a b = ∅. So the proof is `by_cases hab`: the existing proof when a < b, these witnesses otherwise. hab can be deleted independently of hne.
- `(hne : α ≠ β)` (theorem): If α = β then hu.2 gives u = α a.e. on Ioo a b. For x ∈ Ioo a b and V ∈ 𝓝 α, every closed ball around x of radius 0 < r < min (x-a) (b-x) lies in Ioo a b, so {z | u z ∉ V} ∩ closedBall x r is null and the ratio in HasApproxTendstoAt is 0 for all small r > 0. Hence HasApproxTendstoAt u x α holds, essJumpSet u (Ioo a b) = ∅ and N = 0. Witnesses s = Fin.elim0, ū = const α, c = const α then work: ū =ᵐ u by hu.2; a constant is right-continuous; c k = α; the Fin 0 clauses are vacuous; ū x = α = c 0 on Ioo a b. The existing proof uses hne only through the finiteness and continuity lemmas, which are not needed in this case. hne can be deleted independently of hab.

### [`HeisenbergGroupN.heatEq_heisenbergHeatKernel`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/HeisenbergHeat/HeatKernelEquation.lean#L860-L1049) — `paperlib-0841`

Snippet: `samples/paperlib/paperlib-0841.lean`

- `(hn : 1 ≤ n)` (theorem): Only the case n = 0 is new, and there both sides are 0. Right side: `subLaplacian f η` is defined as a sum over `Fin n`, which is empty for n = 0, so it is 0. Left side: η.x and η.y lie in EuclideanSpace ℝ (Fin 0), so ‖η.x‖² + ‖η.y‖² = 0. In the definition of `heisenbergHeatKernel` (GaveauHulanicki.lean:365), for 0 < t the integrand reduces to exp(I·s·τ/(4t)) · (…)^0 = exp(I·s·τ/(4t)), which is continuous with constant norm 1. It is not integrable on ℝ (`integrable_norm_iff` plus `integrable_const_iff`, Lebesgue measure being infinite). By `integral_undef` the integral is 0, so the kernel is 0. For t ≤ 0 the kernel is 0 by definition. So s ↦ heisenbergHeatKernel 0 s η is identically 0 and its derivative is 0. Proof: split on n = 0, handle that case as above, and otherwise use the existing proof. Removing `ht` instead also works (see that entry); either can be removed on its own.
- `(ht : 0 < t)` (theorem): For t ≤ 0 both sides are 0. Right side: `heisenbergHeatKernel n t` is the zero function (the definition is `if 0 < t then … else 0`). `leftFieldX j f η` and `leftFieldY j f η` are `deriv (fun s ↦ f (…)) 0`, which is 0 for f = 0, so `subLaplacian` of it is 0. Left side, t < 0: g(s) = heisenbergHeatKernel n s η is 0 on a neighbourhood of t, so `deriv g t = 0`. Left side, t = 0: g = 0 on Iic 0. If g is not differentiable at 0, `deriv g 0 = 0` by the junk-value convention. If it is differentiable, `DifferentiableAt.derivWithin` with `uniqueDiffWithinAt_Iic 0` gives deriv g 0 = derivWithin g (Iic 0) 0. That equals the derivative of the zero function, since g agrees with 0 on Iic 0 and at 0, so it is 0. Proof: split on 0 < t and use the existing proof in that case. This argument does not use `hn`, so `ht` can be removed on its own (and the two can be removed together).

### [`PaperLib.StefanProblem.causalHeatKernelXT_of_pos`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/PDE/StefanProblem/VolterraForcingRegularity.lean#L81-L85) — `paperlib-0843`

Snippet: `samples/paperlib/paperlib-0843.lean`

- `(hσ : 0 < σ)` (theorem): `causalHeatKernelXT z σ` is defined as `if 0 < σ then (z / (2 * σ)) * (3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2)) * causalHeatKernel z σ else 0`. When `¬ 0 < σ`, the left-hand side is `0`. The right-hand side is a product whose last factor `causalHeatKernel z σ` is also `0`, since `causalHeatKernel x σ := if 0 < σ then … else 0` and the library lemma `causalHeatKernel_of_nonpos (x) (hσ : σ ≤ 0) : causalHeatKernel x σ = 0` (HeatKernelBounds.lean) states exactly this. So the equation holds for every real σ. `hσ` is not mentioned elsewhere in the statement. Proof without it: `unfold causalHeatKernelXT; split_ifs with h; · rfl; · rw [causalHeatKernel_of_nonpos z (not_lt.mp h), mul_zero]`.

### [`ProbabilityTheory.contDiff_gaussianLogSumExp`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/GenericChaining/FerniqueTalagrand.lean#L200-L204) — `paperlib-0853`

Snippet: `samples/paperlib/paperlib-0853.lean`

- `(hA : A.Nonempty)` (theorem): By definition (line 186), `gaussianLogSumExp β A g = β⁻¹ * Real.log (∑ t ∈ A, Real.exp (β * ⟪t, g⟫))`. If `A = ∅`, the sum is `0` for every `g`, and `Real.log 0 = 0`. So the function is constantly `β⁻¹ * 0 = 0`, which is `ContDiff ℝ 1` by `contDiff_const`. Without `hA`, the proof splits on `Finset.eq_empty_or_nonempty A`. In the empty case, rewrite with `funext` and `simp [gaussianLogSumExp]` (using `Finset.sum_empty` and `Real.log_zero`) to get the constant function, then apply `contDiff_const`. In the nonempty case, the existing proof works unchanged. `β` is arbitrary, and the `β = 0` case causes no trouble because `β⁻¹` is just a constant factor.

### [`Convex.noResetZone_eq_Icc_of_nonempty`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Convex/SetupCostThreshold.lean#L816-L839) — `paperlib-0864`

Snippet: `samples/paperlib/paperlib-0864.lean`

- `(hS_min : IsLeast (G '' Icc 0 c) (G S))` (theorem): The conclusion does not mention S. The proof uses S only to call isClosed_noResetZone and ordConnected_noResetZone, which need some minimiser of G on Icc 0 c. Without hS_min, hS still gives 0 ≤ c, so Icc 0 c is nonempty (hne also implies this). Since G is continuous on the compact set Icc 0 c (hG_cont, isCompact_Icc), IsCompact.exists_isMinOn (Mathlib/Topology/Order/Compact.lean) gives S' ∈ Icc 0 c with IsMinOn G (Icc 0 c) S'. That yields IsLeast (G '' Icc 0 c) (G S') as ⟨mem_image_of_mem G hS', forall_mem_image.2 hmin⟩. Using S' in place of S in the two helper calls, the rest of the proof is unchanged. Degenerate case: if c < 0 then hS is false, so nothing is lost. Without hS_min, S is just an unused point of Icc 0 c.
- `(hS : S ∈ Icc 0 c)` (theorem): S does not appear in the conclusion. Without hS, hS_min : IsLeast (G '' Icc 0 c) (G S) still gives, through its first component, a point S' ∈ Icc 0 c with G S' = G S. Rewriting gives IsLeast (G '' Icc 0 c) (G S'), so (S', hS', that IsLeast proof) can replace (S, hS, hS_min) in the calls to isClosed_noResetZone and ordConnected_noResetZone, with the rest of the proof unchanged. Each of hS and hS_min can be deleted on its own. Deleting both also works: hne makes Icc 0 c nonempty, and IsCompact.exists_isMinOn with hG_cont then gives a minimiser.

### [`NumericalAnalysis.OptimalRecovery.infoERadius_le_two_mul_iSup_ker`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumericalAnalysis/OptimalRecovery/InformationRadius.lean#L677-L684) — `paperlib-0871`

Snippet: `samples/paperlib/paperlib-0871.lean`

- `(hWne : W.Nonempty)` (theorem): The statement stays true when W is empty. `infoERadius_empty` (InformationRadius.lean line 402, a simp lemma for arbitrary maps S, I) gives `infoERadius S I ∅ = 0`, and 0 ≤ anything in ℝ≥0∞. Proof without the hypothesis: case on `W.eq_empty_or_nonempty`. In the empty case, `subst; simp [infoERadius_empty]`. In the nonempty case, use the existing proof (rewrite with `infoEDiam_eq_two_mul_iSup_ker` using that nonemptiness, then `intrinsicRecoveryError_eq_infoERadius` and `intrinsicRecoveryError_le_infoEDiam`). Nonemptiness is used only to call that lemma, and W is not otherwise constrained by it in the statement. The other two hypotheses are needed. Without symmetry: W = {1}×[0,1] in ℝ², I = first coordinate, S = second coordinate; the radius is 1/2 but the kernel supremum is 0. Without convexity: W = {(±1,0),(1,1),(-1,-1)} with the same maps gives the same failure.

### [`ProbabilityTheory.IsMultiItoProcess.indist_zero_of_coeff_sq_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/StochasticCalculus/MultiItoExpectation.lean#L1306-L1336) — `paperlib-0897`

Snippet: `samples/paperlib/paperlib-0897.lean`

- `(hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))` (theorem): The proof uses hW_cont only to call the library lemmas `integral_sq_sSup_abs_le_of_zero_ae_eq` and `memLp_sSup_abs_Icc` (running-supremum / Doob bounds). The conclusion holds without it.

**Junk value.** `IsFilteredPreBrownianReal.itoIntegral` (PaperLib/.../ItoIntegral/Basic.lean:241) is defined as `if h : (∀ᵐ ω ∂P, Continuous (W · ω)) ∧ BrownianIntegrable ℱ P H then … else 0`. Let J ⊆ ι be the set of indices whose W j is a.s. continuous. For j ∉ J the j-th Itô integral is identically 0, so `hX` gives X t = X₀ + ∫_{(0,t]} a + Σ_{j∈J} I_j(t) a.s.

**Bound at a fixed time.** For j ∈ J the Itô isometry holds (`eLpNorm_itoIntegral_eq`, which takes that W j's continuity). Together with X₀ = 0 a.e. and Cauchy–Schwarz, (∫_0^t a)^2 ≤ t ∫_0^t a^2; this also holds when the Bochner integral is the junk value 0. Tonelli applies because P is a probability measure. This gives φ(t) := E[X_t^2] ≤ 3(t+|ι|) ∫_0^t (E a_s^2 + Σ_j E b_{j,s}^2) ds ≤ 3C(T+|ι|) ∫_0^t φ(s) ds for t ≤ T, using `hcoeff`. Unlike the supremum bound, this needs no path continuity of W.

**Grönwall.** φ is measurable because X is strongly predictable, hence jointly measurable, so Tonelli applies. φ is bounded on [0,T] by the same inequality and `BrownianIntegrable`. Iterating the integral inequality gives φ ≤ M(Lt)^n/n! → 0, so φ = 0 on [0,T]. Hence X t = 0 a.s. for every t (`integral_eq_zero_iff_of_nonneg`). Since X is a.s. continuous (part of `IsMultiItoProcess`), `indist_iff_forall_ae_eq` gives X ≡ᵐ[P] 0.

**Why it is not automatic.** A pre-Brownian motion need not have continuous paths: modifying W at an independent random time keeps it pre-Brownian. So hW_cont is a real extra assumption, and the statement holds without it.

### [`Quadrature.splineQuasiInterpQuad_eq_evalInterval`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumericalAnalysis/Quadrature/SplineQuasiInterp.lean#L1091-L1101) — `paperlib-0906`

Snippet: `samples/paperlib/paperlib-0906.lean`

- `(hn : 1 ≤ n)` (theorem): The statement also holds for n = 0. `splineQuasiInterpMatrix n p` is defined as `if 1 ≤ n ∧ p ≤ n then … else 0`, so for n = 0 it is the zero matrix. Then `splineQuasiInterpWeights 0 p a b = Matrix.mulVec 0 _ = 0` for every a and b, including (0, 1). The left side, `splineQuasiInterpQuad 0 p a b g = dotProduct (weights) (…)`, is therefore 0. The right side unfolds by `UnitRule.evalInterval_apply` to `(b - a) • ∑ j, splineQuasiInterpWeights 0 p 0 1 j • g (…)`, which is also 0. The original proof uses `hn` only in the rewrite with `splineQuasiInterpWeights_eq_mul_unit hn`. A proof without it can split on n = 0. If n ≠ 0, get 1 ≤ n by omega and run the existing proof. If n = 0, unfold with `splineQuasiInterpQuad_apply`, `evalInterval_apply`, `splineQuasiInterpWeights_apply` and `splineQuasiInterpMatrix_def`: the `if` condition `1 ≤ 0 ∧ _` is false, every weight term becomes 0 * _, and both sides simplify to 0.

### [`MeasureTheory.eLpNorm_critExp_le_gagliardoSeminorm`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Sobolev/CriticalFractionalEmbedding.lean#L747-L882) — `paperlib-0907`

Snippet: `samples/paperlib/paperlib-0907.lean`

- `[Nontrivial E]` (variable): The other hypotheses already imply that E is nontrivial. From `hs : 0 < s` and `hp : 1 ≤ p` we get `0 < s * p`. Then `hsp : s * p < (Module.finrank ℝ E : ℝ)` gives `0 < (finrank ℝ E : ℝ)`, so `0 < finrank ℝ E` by `Nat.cast_pos`. Mathlib's `Module.nontrivial_of_finrank_pos (h : 0 < finrank R M) : Nontrivial M` (Mathlib/LinearAlgebra/Dimension/Finite.lean:358) then gives `Nontrivial E`.

The statement does not need the instance to elaborate. `MemWsp`, `gagliardoSeminorm` and `gagliardoEnergy` (PaperLib/Analysis/Sobolev/GagliardoWsp.lean) are declared under a `variable` block without `Nontrivial`. `fracSobolevCritExp` and `fracSobolevConst` take only real numbers and ℕ. `volume` comes from the inner-product-space, finite-dimensional, measurable-space and Borel-space instances.

The proof uses `Nontrivial E` only through `eLpNorm_critExp_le_of_bdd [Nontrivial E]`. The fix is to begin the proof with `haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by have : (0:ℝ) < finrank ℝ E := (mul_pos hs (zero_lt_one.trans_le hp)).trans hsp; exact_mod_cast this)`. The rest of the proof is unchanged.

### [`PaperLib.VilenkinGroup.fourierIntegral_isLocalConstSupport`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Fourier/VilenkinGroup/Plancherel.lean#L374-L393) — `paperlib-0910`

Snippet: `samples/paperlib/paperlib-0910.lean`

- `(hKL : K ≤ L)` (theorem): `IsLocalConstSupport p L K f` (Plancherel.lean:51) means: `f x = 0` for every `x ∉ openSubgroup p K`, and `f (x+u) = f x` for every `u ∈ openSubgroup p L`. Here `openSubgroup p l = {x | ∀ j ≤ l, x.coord j = 0}` with coordinates in `ZMod p`. If `K ≤ L`, the existing proof applies. If `L < K`, then `f = 0`. Let `e : VilenkinGroup p` have `e.coord = Pi.single K 1`; it vanishes below `K`, so it is a valid element. Since every `j ≤ L` satisfies `j < K`, `e.coord j = 0` there, so `e ∈ openSubgroup p L`. For `x ∉ openSubgroup p K`, `f x = 0` directly. For `x ∈ openSubgroup p K`, `(x+e).coord K = 0 + 1 = 1 ≠ 0`, because `ZMod p` is nontrivial when `1 < p` (from the `Fact`). So `x+e ∉ openSubgroup p K`, and `f x = f (x+e) = 0`. With `f = 0`, `fourierIntegral p 0 = 0` (unfold `fourierIntegral_def`; the integrand is `0 * _`). The goal `IsLocalConstSupport p (-K) (-L) 0` is then exactly the library lemma `isLocalConstSupport_zero`, which holds for all `L` and `K`. So the statement is true and provable without `hKL`: split on `K ≤ L`, use the existing proof in that case and the argument above otherwise.

### [`Convex.eventually_hausdorffDist_le_general_rate_of_isHSequence`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Convex/PolyhedralCutting/Convergence.lean#L511-L579) — `paperlib-0915`

Snippet: `samples/paperlib/paperlib-0915.lean`

- `(hr : 0 < r)` (theorem): `IsHSequence A P r` is defined (Basic.lean line 378) as `0 < r ∧ IsCuttingSequence A P ∧ ...`, so it already implies `0 < r`, and the conclusion only quantifies over `P` with `IsHSequence A P r`. Proof without hr: split on `0 < r`. If it holds, run the existing proof. Otherwise take Λ = 1; for any P and ε, `hP : IsHSequence A P r` gives `hP.1 : 0 < r` (or `IsHSequence.pos hP`), which contradicts the case assumption, so the goal is vacuous. hr can also be deleted together with hAne.
- `(hAne : A.Nonempty)` (theorem): If A = ∅, Mathlib's `Metric.hausdorffDist_empty : hausdorffDist s ∅ = 0` (HausdorffDistance.lean line 700, valid for all s) makes the left side 0. Proof without hAne: split on `A.eq_empty_or_nonempty`. If A is nonempty, use the original proof. If A = ∅, take Λ = 1 and, for any P and ε, N = 0. Then the goal is `0 ≤ (1 + ε) * 1 * (k:ℝ) ^ (1 / (1 - finrank))`, which holds because 1 + ε > 0 and `Real.rpow_nonneg` applies to the base k ≥ 0. hAne can also be deleted together with hr.

### [`ProbabilityTheory.integrable_frobSqGrad_div_symmOUDensity`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/RandomMatrixUniversality/BGG/SymmOUFlow.lean#L422-L447) — `paperlib-0919`

Snippet: `samples/paperlib/paperlib-0919.lean`

- `(hN : 1 ≤ N)` (theorem): If N = 0, the domain (Fin 0 → ℝ) × ({ij : Fin 0 × Fin 0 // ij.1 < ij.2} → ℝ) has exactly one point, because both factors are functions out of an empty type. Any real function on it is constant: funext plus Subsingleton.elim with default. goeCoordMeasure N is a probability measure for every N (instance isProbabilityMeasure_goeCoordMeasure in SymCoord.lean), so integrable_const closes this case. In this case hbd is vacuous because its index type is empty. Proof without hN: split on N = 0 and handle it as above; otherwise 1 ≤ N holds and the existing proof runs unchanged. This deletion is independent of the ht deletion; both can also be dropped together.
- `(ht : 0 < t)` (theorem): Take t ≤ 0 (the case N = 0 is already covered by the argument for hN). Then exp(-t) ≥ 1, so 1 - exp(-t) ≤ 0, so Real.sqrt (1 - exp(-t)) = 0 and its inverse is 0. ouKernel1D v t x z is defined as (Real.sqrt (1 - exp(-t)))⁻¹ * exp(...), so it is 0 everywhere. Hence ouDensity1D v t ν₀ x = ∫ z, 0 ∂ν₀ = 0. For N ≥ 1, ouMatrixDensity is a product over the nonempty Fin N times another product, so it has a zero factor and equals 0. Then symmOUDensity N t μ₀ c = ∫ U, 0 = 0 for every c. The integrand is frobSqGrad _ c / 0 = 0 by div_zero, whatever frobSqGrad is, and integrable_zero finishes. For t > 0 the existing proof applies unchanged. This deletion is independent of the hN deletion; both can also be dropped together.

### [`PaperLib.SpinTeukolsky.bijOn_kerrTortoiseCoord`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/ODE/SpinTeukolsky/RadialSeparation.lean#L432-L447) — `paperlib-0972`

Snippet: `samples/paperlib/paperlib-0972.lean`

- `(hM : 0 < M)` (theorem): `hM` follows from `ha : |a| < M`. Since `0 ≤ |a|` by `abs_nonneg a`, chaining gives `0 < M`, i.e. `(abs_nonneg a).trans_lt ha`. The only degenerate case would be M ≤ 0, and then `ha` cannot hold. To remove `hM`, start the proof with `have hM : 0 < M := (abs_nonneg a).trans_lt ha`. Every helper lemma the proof calls (`strictMonoOn_kerrTortoiseCoord`, `tendsto_kerrTortoiseCoord_nhdsWithin_outerHorizonRadius`, `tendsto_kerrTortoiseCoord_atTop`, `contDiffOn_kerrTortoiseCoord`) takes `hM` and `ha`, so the rest of the proof works unchanged. `hM` is used nowhere else in the statement.

### [`PaperLib.TermRewriting.subtermAt_subst_of_not_isVar`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Computability/TermRewriting/Basic.lean#L401-L418) — `paperlib-0990`

Snippet: `samples/paperlib/paperlib-0990.lean`

- `(_hnv : ¬ IsVar s)` (theorem): The proof never uses `_hnv` (the leading underscore marks it as unused). `induction p generalizing t` does not revert it, because its type mentions only `s`. The proof runs on the definition of `subtermAt` (line 287: `[]` returns `some t`; `var` with a nonempty position returns `none`; `func` steps into child `i` when `i < n`) and the unfolding of `Term.subst` on `func`. Neither depends on what kind of term `s` is. The statement also holds when `s` is a variable: if `subtermAt t p = some (var x)`, the same induction gives `subtermAt (t.subst σ) p = some (σ x) = some ((var x).subst σ)`. So deleting the binder leaves a true theorem, and the existing proof works unchanged.


## Formal Papers (DeepMind) (128 flagged)

### [`Papers.arxiv_2512_14015.riccati_unique_and_posDef`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2512.14015/Papers/arxiv_2512_14015/WavepacketDynamics.lean#L333-L451) — `formal-papers-0021`

Snippet: `samples/formal-papers/formal-papers-0021.lean`

- `(hD : (diffusionDiffMatrix α β γ).PosSemidef)` (theorem): The current proof uses hD only through `hasDerivAt_invCovEvolution` and `posDef_invCovEvolution`. The theorem is still true without it, because `hG_ode` already says that G is differentiable at every t ≥ 0, so G exists for all t ≥ 0. Without hD, a solution of this Riccati equation can blow up in finite time, and global existence rules that out.

Notation: A = gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix (H t))ᵀ, A_R = the same with hamiltonianCMatrix (H t) not transposed, N = gammaOneMatrix γ - diffusionBMatrix α β, and Σ(t) = covEvolution α β γ μ H (G 0)⁻¹ t.

Proof without hD:
(1) `hasDerivAt_covEvolution` (WavepacketDynamics.lean:291) takes only hH, not hD. So Σ is a global C¹ solution of Σ' = -Σ A - A_R Σ - N, with Σ(0) = (G 0)⁻¹.
(2) Let Q = G Σ - 1. From hG_ode and step (1), a direct computation gives Q' = A Q - Q A + G N Q on [0, ∞). Also Q(0) = G0 G0⁻¹ - 1 = 0, using hG0.isUnit. G is continuous on [0, T], so the coefficients are bounded there. The same Gronwall argument the proof already uses (`TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le`) gives Q ≡ 0. So G t * Σ t = 1 for every t ≥ 0, hence Σ t is invertible and G t = (Σ t)⁻¹ = invCovEvolution … t. This is the first conjunct.
(3) Σ t is symmetric. By the PaperLib definition, Σ(t) = Φ(t)(X₀ + ∫₀ᵗ Ψ D Ψᵀ)Φ(t)ᵀ. Here X₀ = G0⁻¹ is symmetric, and D = B - Γ₁ is symmetric by its definition in Defs.lean (block-diagonal diagonals minus off-diagonal diagonal blocks). Every Σ t is invertible by step (2), Σ is continuous, and Σ 0 is positive definite. The eigenvalues of a continuous path of symmetric matrices cannot cross 0 while the matrix stays invertible, so Σ t stays positive definite. Then G t = (Σ t)⁻¹ is positive definite and symmetric.
(4) The derivative of G⁻¹ then follows exactly as in the existing proof, from `hasDerivAt_inv_of_posDef` and the noncommutative-ring calculation, none of which uses hD.

Degenerate cases: n = 0 is trivial. Since every Σ t turns out invertible, the junk value of the matrix inverse never matters.

### [`Papers.arxiv_2606_13234.oneJumpIter_append_right`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2606.13234/Papers/arxiv_2606_13234/MinorizationTrajectories.lean#L1155-L1178) — `formal-papers-0033`

Snippet: `samples/formal-papers/formal-papers-0033.lean`

- `(_ha₂' : a₂' < 2 * K₂)` (theorem): The proof never names `_ha₂'`, and `omega` (which reads the local context) does not need it. Base case: it reduces to `oneJumpIter_append_left` with `ha₁` and `Nat.le_add_right : 2*K₁ ≤ 2*K₁ + a₂'`, which holds for every `a₂'`. Step case: `ebeIter` at step `K₁+r` applies `eHalfStep (2(K₁+r))`, then `bStep`, then `eHalfStep (2(K₁+r)+1)`, each checking its index against `a₁` and then against `2*K₁+a₂'`. Neither index can equal `a₁` because `a₁ < 2K₁ ≤ 2(K₁+r)` (uses only `ha₁`). The index `2(K₁+r)` equals `2K₁+a₂'` iff `2r = a₂'`, which is the `sebesStep10` branch of `oneJumpIter`. The index `2(K₁+r)+1` equals `2K₁+a₂'` iff `2r+1 = a₂'`, which is the `sebesStep01` branch. These two conditions are mutually exclusive, and otherwise both sides take the no-jump step `sebesStep00`. The jump branches use the same `s₂`, `Z.2` and step `h/2` on both sides. Every case `split_ifs`/`omega` must handle follows from `ha₁`, `hr2 : r < K₂` and the branch conditions alone. If `a₂' ≥ 2K₂`, neither side jumps during stage 2 and the identity still holds. So the statement and essentially the same proof survive deleting `_ha₂'`.

### [`Papers.arxiv_2506_15636.cssCodeSpace_state_restoration_of_equiv`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2506.15636/Papers/arxiv_2506_15636/PauliCSS.lean#L756-L767) — `formal-papers-0042`

Snippet: `samples/formal-papers/formal-papers-0042.lean`

- `[Finite m_X]` (theorem): Nothing in the statement needs it to elaborate. `Matrix.checkedBy` (TauCeti Coding/Matrix.lean) is `LinearMap.ker H.mulVecLin` and needs only `[Fintype ι]`; `euclideanDual` and `cssCodeSpace` ("∀ i, pauliStringOp 0 (H_X i) 0 ψ = ψ") involve no finiteness of the row type. The proof uses finiteness only inside `cssCodeSpace_state_restoration`: it calls `nonempty_fintype` so that `euclideanDual_checkedBy` (needing `Fintype m`, because `generatedBy` is the range of vecMul) applies. The statement stays true for any row type. Because `ι` is a Fintype, `ι → ZMod 2` is finite, so `H_X` has finitely many distinct rows. Let `H' : Matrix (Set.range H_X) ι (ZMod 2) := fun r => r.1`, a matrix with one row per distinct row of `H_X`; its row type is finite by `Set.toFinite`. Then `H'.checkedBy = H_X.checkedBy` (both say every row of `H_X` has zero dot product with `v`), so `hdeg` carries over. Likewise `ψ ∈ cssCodeSpace (H'.submatrix id e.symm) _` is equivalent to `hψ` (both say ψ is fixed by the Pauli operator of every row of `H_X`, composed with `e.symm`). The existing proof then applies with `H'`, and the conclusion does not mention `H_X`. In words: `x + x_hat` lies in the row span of `H_X` whatever the row type, so the X-part fixes ψ. This can be deleted independently of, or together with, `[Finite m_Z]`.
- `[Finite m_Z]` (theorem): The argument is the same as for `[Finite m_X]`. `checkedBy`, `euclideanDual` and `cssCodeSpace` do not need finiteness of `m_Z` to elaborate; it is used only through `nonempty_fintype` and `euclideanDual_checkedBy` inside `cssCodeSpace_state_restoration`. Replace `H_Z` by `H' : Matrix (Set.range H_Z) ι (ZMod 2) := fun r => r.1`, a matrix with one row per distinct row of `H_Z`. Its row type is finite (`Set.toFinite`, since `ι → ZMod 2` is finite for Fintype `ι`). It has the same `checkedBy`, so `hdeg.2` transfers, and the same Z-stabilizer conditions in `cssCodeSpace`, so `hψ` transfers. The existing proof then applies, and the conclusion does not mention `H_Z`. This can be deleted independently of, or together with, `[Finite m_X]`.

### [`Papers.arxiv_2608_18067.gadgetScaleC_pos`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2608.18067/Papers/arxiv_2608_18067/HardnessGadget.lean#L1088-L1091) — `formal-papers-0054`

Snippet: `samples/formal-papers/formal-papers-0054.lean`

- `(hn : 1 ≤ n)` (theorem): gadgetScaleC n M = 2 * gadgetLambda n M + 2, with gadgetLambda n M = 2 * (M:ℝ) * gadgetK n / (gadgetRho n)^2 and gadgetK n = (n:ℝ)^2. The numerator is ≥ 0 and the denominator is a square, so it is ≥ 0. Division in ℝ of a non-negative number by a non-negative one (x/0 = 0) is non-negative, so gadgetLambda n M ≥ 0 for every n and M. Hence gadgetScaleC n M ≥ 2 > 0. Degenerate case n = 0: gadgetRho 0 = 1/0 = 0 and gadgetK 0 = 0, so Λ = 0 and C = 2 > 0. hn is only used to rewrite with gadgetScaleC_eq_poly. Without it the proof can be `unfold gadgetScaleC gadgetLambda gadgetK; positivity` (not compiled), since positivity handles non-negative sums and products, Nat casts, even powers and division.

### [`Papers.arxiv_2308_13189.sliceOffset_add_self_lt_slots`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2308.13189/Papers/arxiv_2308_13189/Packing.lean#L822-L869) — `formal-papers-0066`

Snippet: `samples/formal-papers/formal-papers-0066.lean`

- `(hCx : Cx = k * Cw)` (theorem): Let h = Cw/2 ≥ 1 (from hCw) and t = pairIndex Cx c'. hslice says t / h = p, so p*h ≤ t ≤ p*h + h - 1. Unfolding the definitions: sliceOffset = falconOffset Cx Cx c' - (Cx+2)*(p*h) and falconPackedSlots = Cx+1+(h-1)*(Cx+2). Upper case (Cx/2 ≤ c'): t = Cx-1-c' and falconOffset = (Cx+2)*t, so sliceOffset + c' ≤ (Cx+2)*(h-1) + (Cx-1) < bound. Lower case: t = c' and falconOffset = Cx + c'*(Cx+1), so sliceOffset + c' = (Cx+2)*(c'-p*h) + Cx ≤ (Cx+2)*(h-1)+Cx < bound. Truncated subtraction only makes sliceOffset smaller. Nothing here uses Cx = k*Cw; the current proof uses it only through half_mul_even and sliceOffset_add_shift, which a direct unfold-and-omega/nlinarith-style proof avoids. Can be deleted on its own, but not together with hCw (Cw = 0 then fails).
- `(hEven : Even Cw)` (theorem): The argument above only needs h = Cw/2 ≥ 1, which follows from hCw : 2 ≤ Cw for odd Cw too (e.g. Cw = 3 gives h = 1). falconPackedSlots, sliceOf and sliceOffset are all stated in terms of Cw/2, so the same case split on Cx/2 ≤ c' with falconOffset_of_ge/of_lt and pairIndex_of_ge/of_lt, plus p*h ≤ t < p*h + h from t / h = p, gives the bound. Evenness is used only to rewrite Cw as m+m for the helper lemmas. Can be deleted on its own, but not together with hCw (Cw = 1, Cx = k = 4, c' = 1 gives p = 0 and LHS 10 > 5).
- `(hCw : 2 ≤ Cw)` (theorem): Given hEven and hCx, an even Cw < 2 must be 0. Then hCx gives Cx = k*0 = 0, so c' : Fin 0 cannot exist and the statement is vacuous. Otherwise Cw ≥ 2 and the existing proof applies. This deletion works only while both hEven and hCx are kept: each of the other two can be dropped alone, but not together with hCw.

### [`Papers.arxiv_2412_15709.IsOneUniform.inner_eq_div`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2412.15709/Papers/arxiv_2412_15709/Basic.lean#L1013-L1026) — `formal-papers-0077`

Snippet: `samples/formal-papers/formal-papers-0077.lean`

- `(hN : 0 < N)` (theorem): The theorem also takes `i : Fin N`, and that index already forces `0 < N` (`Fin.pos i`, from `i.val < N`). If N = 0, `Fin 0` is empty, so no `i` exists and the statement is vacuously true. The proof uses `hN` only once, to get `hN_ne : (N : ℂ) ≠ 0` via `Nat.cast_ne_zero.mpr hN.ne'`. That line can instead read `Nat.cast_ne_zero.mpr (Fin.pos i).ne'`, and the rest of the proof (the trace identity `trace_dualPair_inner_symm_eq_finrank` giving N * c = finrank, then dividing by N) is unchanged.

### [`Papers.arxiv_2102_04398.supNormPos_add_le`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2102.04398/Papers/arxiv_2102_04398/Defs.lean#L387-L393) — `formal-papers-0104`

Snippet: `samples/formal-papers/formal-papers-0104.lean`

- `(hf : IsBoundedOnPos f)` (theorem): supNormPos f = sSup ((|f ·|) '' Ioi 0) on ℝ. Real.sSup_of_not_bddAbove says an sSup that is not bounded above is 0. Real.sSup_nonneg gives supNormPos h ≥ 0 for every h. Without hf, split cases on IsBoundedOnPos f. If f is bounded, the existing proof applies. If not, the image set is not bounded above (a bound would give IsBoundedOnPos f), so supNormPos f = 0. Also f+g is unbounded, since otherwise f = (f+g) + (-g) would be bounded by IsBoundedOnPos.add and .neg. So supNormPos (f+g) = 0 ≤ 0 + supNormPos g, by Real.sSup_nonneg. hf and hg can each be deleted on its own but not both: f x = x and g x = 1 - x give 1 ≤ 0.
- `(hg : IsBoundedOnPos g)` (theorem): Same argument as for hf with f and g swapped. If g is unbounded on (0,∞), then supNormPos g = 0 (Real.sSup_of_not_bddAbove). f+g is also unbounded because f is bounded. So supNormPos (f+g) = 0 ≤ supNormPos f + 0, by Real.sSup_nonneg. hf and hg cannot both be deleted (counterexample f x = x, g x = 1 - x).

### [`Papers.arxiv_2607_00389.suffix_lt_of_kmer_lt`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.00389/Papers/arxiv_2607_00389/FrontierTokens.lean#L124-L131) — `formal-papers-0128`

Snippet: `samples/formal-papers/formal-papers-0128.lean`

- `(hi : IsValidKmerPos S k i)` (theorem): kmer S k i is defined as (S.drop i).take k. The file's own `kmer_le_of_suffix_le` (FrontierTokens.lean:134, a restatement of CslibFrontier's `List.take_le_take_of_le`) proves S.drop j ≤ S.drop i → kmer S k j ≤ kmer S k i with no validity hypotheses, for every k and all lists. Since List α is linearly ordered, the theorem follows by contraposition: if ¬(S.drop i < S.drop j) then S.drop j ≤ S.drop i, hence kmer S k j ≤ kmer S k i, contradicting hlt. Proof: `lt_of_not_ge fun h => not_lt_of_ge (kmer_le_of_suffix_le h) hlt`. This covers the degenerate cases (k = 0 makes hlt impossible; out-of-range positions give truncated k-mers, and the take lemma still applies). The current proof uses hi only to get equal k-mer lengths for append_lt_append_of_lt_of_length_eq, which the route above does not need. hi and hj can be deleted together.
- `(hj : IsValidKmerPos S k j)` (theorem): Same argument as for hi: by contraposition of `kmer_le_of_suffix_le` (List.take_le_take_of_le), which needs no validity or length assumptions, kmer S k i < kmer S k j implies S.drop i < S.drop j for any S, k, i, j. Proof: `lt_of_not_ge fun h => not_lt_of_ge (kmer_le_of_suffix_le h) hlt`. hj is used only for the equal-length argument in the current proof. Both hi and hj can be deleted together.

### [`Papers.arxiv_2304_02305.lemma_convconc_part1`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2304.02305/Papers/arxiv_2304_02305/ModelInflection.lean#L328-L376) — `formal-papers-0138`

Snippet: `samples/formal-papers/formal-papers-0138.lean`

- `(_hDi : 4 * Dg < Di)` (theorem): The proof never names `_hDi`, and the math does not need it. The definitions are p = modelP = Ci*Di + Cg*Dg, q = modelQ = Cg*Dg, s = Ci/|Cg| and d = Di/Dg. The private lemmas `modelP_eq_of_s_d` (p = |Cg|Dg(sd − 1)) and `modelQ_eq_neg_abs` (q = −|Cg|Dg) need only `hCg` and `hDg`. Forward direction: `modelF_convex_concave_unique_inflection`, which needs only hCg, hDg and the convexity data, gives 0 < p and u₀ = 2/3 + q/(3p). So 0 < u₀ gives 0 < 2p + q = |Cg|Dg(2sd − 3), hence sd > 3/2. Reverse direction: from sd > 3/2 we get p > 0, q < 0 and 2p + q > 0. So u₀ ∈ (0,1), and the affine sign criteria give convexity on [0,u₀] and concavity on [u₀,1]. None of this involves the constraint 4Dg < Di. Could the tactic steps (`linarith`/`nlinarith`) pick up `_hDi` silently from the context? After the rewrites, the goals are stated in the atoms |Cg|*Dg, modelS Ci Cg * modelRatioD Di Dg and modelP/modelQ. Those defs are not unfolded, so a fact about the raw Di and Dg gives no information relevant to the goals. Even if a tactic did use it, the argument above is a complete proof without it. So the theorem stays true and provable with `_hDi` deleted.

### [`Papers.arxiv_2610_15974.measureReal_bahadurMomCVaR_sub_ge_le_rio`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2610.15974/Papers/arxiv_2610_15974/RiskMeasures.lean#L684-L716) — `formal-papers-0139`

Snippet: `samples/formal-papers/formal-papers-0139.lean`

- `(hΔ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - cvarBlockBound X μ N B (rvValueAtRisk μ α (X 0) - ε) (rvValueAtRisk μ α (X 0) + ε) M ((1 - α) * γ))` (theorem): hΔ follows from hq1 and hqK. Let Δ denote the quantity in hΔ. hqK says (q:ℝ) ≤ (2/7)*K*Δ, and hq1 gives 1 < (q:ℝ). If Δ ≤ 0, then because (K:ℝ) ≥ 0 we get (2/7)*K*Δ ≤ 0 (mul_nonpos_of_nonneg_of_nonpos), so (q:ℝ) ≤ 0, which contradicts 1 < q. Hence 0 < Δ, with no degenerate case excluded: this does not need NeZero K and holds for any value of cvarBlockBound. hΔ is only passed on to measureReal_plugInMomCVaR_sub_ge_le_rio, and from there to measureReal_iSup_momRUObj_sub_ge_le_rio. So the proof works unchanged after first rebuilding it with `have hΔ : 0 < Δ := by by_contra h; push_neg at h; have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2/7 * K) h; have : (1:ℝ) < q := by exact_mod_cast hq1; linarith`.

### [`Papers.arxiv_2104_13350.IsUpdatingQueueSol.periodic_extrema_and_amplitude`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2104.13350/Papers/arxiv_2104_13350/TwoQueueDynamics.lean#L294-L346) — `formal-papers-0153`

Snippet: `samples/formal-papers/formal-papers-0153.lean`

- `(hμ : 0 < μ)` (theorem): hμ is used only to call `hq.mem_Icc_min_max_endpoints hμ hΔ k ht_icc i`. That call gives the bound that q · i lies between its values at kΔ and (k+1)Δ on [kΔ,(k+1)Δ]. The bound holds for every μ. On [kΔ,(k+1)Δ), updateTime Δ s = ⌊s/Δ⌋*Δ = kΔ, so q · i is continuous with right derivative c - μ q s i, where c = lam*logitChoice θ (q (kΔ)) i is constant. Case μ ≠ 0: `IsUpdatingQueueSol.eq_on_Icc` needs only μ ≠ 0 and gives q t i = a + (α-a)u and q((k+1)Δ) i = a + (α-a)v, with u = 1-exp(-μ(t-kΔ)), v = 1-exp(-μΔ) and t-kΔ ∈ [0,Δ]. If μ>0 then 0 ≤ u ≤ v; if μ<0 then v ≤ u ≤ 0. Either way q t i lies between the endpoint values, by the same case split on the sign of α-a. Case μ = 0: the right derivative on Ico is the constant c. Mathlib's `eq_of_has_deriv_right_eq` (Mathlib/Analysis/Calculus/MeanValue.lean; needs continuity on Icc and equal right derivatives on Ico), applied with g s = q(kΔ) i + c(s-kΔ), shows q · i is affine on the interval, so it lies between its endpoint values. With this μ-free interval bound, the rest of the proof (hgrid, hbd, hleast, hgreat, csSup/csInf rewrite) is unchanged. hq, hΔ and hper remain necessary. For example, if Δ = 0, hper is vacuous and a solution relaxing from q 0 i toward α ≠ q 0 i breaks the IsGreatest claim.

### [`Papers.arxiv_2609_02614.coarseCondExp_idem`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2609.02614/Papers/arxiv_2609_02614/TransitionGenerator.lean#L277-L283) — `formal-papers-0163`

Snippet: `samples/formal-papers/formal-papers-0163.lean`

- `(hpos : ∀ a, 0 < μ.real (W a))` (theorem): Idempotence 𝒞∘𝒞 = 𝒞 still holds when some wells have zero mass. Under a probability measure, μ.real (W a) = 0 means exactly that W a is μ-null (it cannot mean infinite mass).

Write x_a = μ.real (W a) and I_a(f) = ∫_{W a} f. By `coarseCondExp_apply`, 𝒞 f = ∑_a c_a • 1_{W a}, where c_a = x_a⁻¹ * I_a(f).

Compute the coefficients of 𝒞(𝒞 f). The lemmas `pairL2_wellIndicatorLp_eq`, `pairL2_smul_right`, `pairL2_wellIndicatorLp_self` and `pairL2_wellIndicatorLp_of_disjoint` (all in the same file, none needing hpos) give I_a(𝒞 f) = ∑_b c_b ∫_{W a} 1_{W b} = c_a * x_a, using hdisj for the off-diagonal terms. This is the `hsum` step in `coarseProj_comp_coarseLift`. So the a-th coefficient of 𝒞(𝒞 f) is x_a⁻¹ * (x_a⁻¹ * I_a(f) * x_a).

In ℂ, with Mathlib's convention 0⁻¹ = 0, this equals x_a⁻¹ * I_a(f) = c_a for every x_a:
- if x_a ≠ 0, cancel x_a;
- if x_a = 0, both sides are 0.

Hence 𝒞(𝒞 f) = 𝒞 f for all f, and `ContinuousLinearMap.ext` gives the operator equality. The proof changes as follows. Instead of rewriting with `coarseProj_comp_coarseLift` (whose conclusion 𝒫∘ℐ = id really does need hpos), prove 𝒫∘ℐ∘𝒫 = 𝒫 directly, or prove 𝒞∘𝒞 = 𝒞 pointwise. Reuse the `hsum` computation from that lemma, then finish with a case split on whether x_a = 0, using `inv_zero`/`zero_mul` in the degenerate case and `field_simp` otherwise. Only `hdisj` is needed for this.

### [`Papers.arxiv_2301_03096.integral_worSupSq_le_integral_wrSupSq`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2301.03096/Papers/arxiv_2301_03096/SamplingSuprema.lean#L934-L947) — `formal-papers-0166`

Snippet: `samples/formal-papers/formal-papers-0166.lean`

- `[NeZero n]` (theorem): The only case [NeZero n] excludes is n = 0, and there the statement holds trivially. hm : m ≤ 0 forces m = 0. Then worSupSq hm X σ = sSup ((fun x ↦ ∑ k : Fin 0, x (σ (Fin.castLE hm k)) ^ 2) '' X) = sSup ((fun _ ↦ 0) '' X). That set is ∅ or {0}, so its sSup is 0 (Real.sSup_empty, csSup_singleton). By the same argument wrSupSq X J = 0. So both integrands are the zero function, both integrals are 0 by integral_zero, and 0 ≤ 0 holds; no property of the measures is used. Proof without the instance: rcases on n = 0. In that case subst, get m = 0 from hm, rewrite both integrands to 0 with funext/simp [worSupSq_def, wrSupSq_def], and close with integral_zero. Otherwise build the instance with haveI : NeZero n := ⟨h⟩ and run the existing proof via hoeffding_convex_increasing_worSup_le_wrSup unchanged.

### [`Papers.arxiv_2401_13773.linearLiftingFn_mem_Icc`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2401.13773/Papers/arxiv_2401_13773/Defs.lean#L130-L135) — `formal-papers-0175`

Snippet: `samples/formal-papers/formal-papers-0175.lean`

- `(hz : 0 ≤ z)` (theorem): If z < 0, the library lemma `linearLiftingFn_eq_zero_of_nonpos a b C k (le_of_lt hz')` (Defs.lean line 97, which has no other hypotheses) gives linearLiftingFn a b C k z = 0. Also, 0 ∈ Set.Icc 0 ((C.card:ℝ) - 1): hC : IsMinimalCover a b C contains IsCover a b C, i.e. b < ∑ j ∈ C, a j. That sum is 0 for the empty set, so C is nonempty (PaperLib lemma `IsMinimalCover.nonempty`, KnapsackCover/Basic.lean line 304). Hence C.card ≥ 1 and (C.card:ℝ) - 1 ≥ 0. Proof: split on `le_or_lt 0 z`. If 0 ≤ z, use the existing term. If z < 0, rewrite with linearLiftingFn_eq_zero_of_nonpos and close with ⟨le_rfl, by have := hC.nonempty.card_pos; push_cast; linarith⟩ (via Nat.one_le_cast).

### [`Papers.arxiv_2509_18709.measurable_alg2RepEpochStart`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2509.18709/Papers/arxiv_2509_18709/CensoredAlg.lean#L536-L541) — `formal-papers-0176`

Snippet: `samples/formal-papers/formal-papers-0176.lean`

- `(hxBar : 0 ≤ xBar)` (theorem): The proof splits on `0 ≤ xBar`. If `0 ≤ xBar`, the existing proof `(measurable_alg2RepEpochStart_and_decision hxBar hhb hD t ht).1` applies unchanged. If `xBar < 0`, then `Set.Icc 0 xBar = ∅` (`Set.Icc_eq_empty`). By the definition of `alg2RepState`, the state at step 0 is `(0, ∅)`. At each later step the new active set is either `Set.Icc 0 xBar = ∅` or a filtered subset `X'` of the previous one, so by induction the active set is always empty. Then `X' = ∅` holds at every step, the restart branch is always taken, and the state becomes `(t+1, ∅)`. Hence `alg2RepEpochStart T xBar h b δ D t = t` for every `D` and `t` (base case `alg2RepEpochStart_zero`; step `alg2RepEpochStart_succ` with `alg2RepRestartAt` true because its first disjunct `X' = ∅` holds). The function `ω ↦ alg2RepEpochStart … t` is therefore the constant `t`, and `measurable_const` proves the goal. Edge cases (empty Ω, t = 0) are covered: t = 0 gives the constant 0 by definition.

### [`Papers.arxiv_2605_09471.twoClusterAdaptiveEstimator_mse_le`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2605.09471/Papers/arxiv_2605_09471/TwoClusterRisk.lean#L963-L1085) — `formal-papers-0181`

Snippet: `samples/formal-papers/formal-papers-0181.lean`

- `(hCτ : 0 < Cτ)` (theorem): PaperLib defines `HasCenteredSubgaussianTail X C σ μ := 0 < C ∧ 0 < σ ∧ AEStronglyMeasurable X μ ∧ …` (PaperLib/Probability/Moments/SubgaussianTail.lean:100). `HasCenteredSubgaussianTail.pos_const` extracts `0 < C`. Because `hd : 1 ≤ d`, `a := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1:ℝ)` is a unit vector: `EuclideanSpace.orthonormal_single.1 _` gives `‖a‖ = 1`, and this library uses the same step in ModelSelection.lean:470. So `hCτ := (hsubg₀₁ a ha).pos_const`; insert this as a `have` at the start of the proof and leave the rest unchanged. There is no degenerate case, since `hd` stays in the statement. This can be removed together with `hσ`.
- `(hσ : 0 < σ)` (theorem): By the same definition, `HasCenteredSubgaussianTail X C σ μ` contains `0 < σ` as its second conjunct, extracted by `HasCenteredSubgaussianTail.pos_scale`. With the unit vector `a := EuclideanSpace.single ⟨0, hd⟩ 1` (norm 1 by `EuclideanSpace.orthonormal_single.1 _`, which uses `hd : 1 ≤ d`), `hσ := (hsubg₀₁ a ha).pos_scale`; the rest of the proof is unchanged. This can be removed together with `hCτ`.

### [`Papers.arxiv_2112_01733.GPME.comparison_dirichlet_finite`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2112.01733/Papers/arxiv_2112_01733/ComparisonAndExhaustion.lean#L631-L643) — `formal-papers-0182`

Snippet: `samples/formal-papers/formal-papers-0182.lean`

- `(hψ0 : ψ 0 = 0)` (theorem): Shifting ψ by a constant does not change the hypothesis `hle` or the conclusion. `ψ` appears in `hle` only as `ψ (v₂ x)` on the left and `ψ (v₁ x)` on the right. Replacing ψ by ψ' := fun t ↦ ψ t - ψ 0 subtracts the same constant ψ 0 from both sides. The conclusion `∀ x, v₂ x ≤ v₁ x` does not mention ψ at all. ψ' is StrictMono (a constant was subtracted, so use `sub_lt_sub_right (hψ h) _`) and ψ' 0 = 0 (`sub_self`). Without hψ0, the theorem follows from the current statement applied to ψ': `comparison_dirichlet_finite (ψ := fun t ↦ ψ t - ψ 0) hw hκ hμ hA (fun a b h ↦ sub_lt_sub_right (hψ h) _) (sub_self _) hlam (fun x ↦ by linarith [hle x])`. Equivalently, the existing proof goes through `comparison_finite` with ψ' in place of ψ. Degenerate cases are fine: if A is empty, the conclusion holds vacuously. Nothing else in the statement depends on ψ 0 = 0.

### [`Papers.arxiv_2201_00580.existsUnique_isMinOn_costJEps_admissibleSet`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2201.00580/Papers/arxiv_2201_00580/ExistenceUniqueness.lean#L325-L335) — `formal-papers-0192`

Snippet: `samples/formal-papers/formal-papers-0192.lean`

- `(hT : 0 ≤ T)` (theorem): The statement does not need hT to elaborate: `costJEps T hl Y₀ YTd ε` and `admissibleSet T l ...` do not take it. Proof by cases. If 0 ≤ T, use the existing proof. If T < 0, then `Ioo 0 T = ∅`, so `volume.restrict (Ioo 0 T) = 0`. Its product with `volume.restrict (Ioo 0 l)` is also 0 by `Measure.zero_prod`. `L2TSpace T l = WithLp 2 (Lp ℝ 2 (that product measure) × Lp ℝ 2 (volume.restrict (Ioo 0 T)))` is then a product of L² spaces over the zero measure. Every element of these has norm 0 (`MeasureTheory.Lp.norm_measure_zero`), so `L2TSpace T l` is a singleton {0}. Under the zero measure `ae = ⊥` (`ae_zero`), so both a.e. conditions defining `admissibleSet` hold and `0 ∈ admissibleSet`. `IsMinOn` at 0 holds trivially because every point of the set equals 0, and uniqueness holds because the space is a singleton. So `∃!` holds for T < 0 as well, and hT can be deleted.

### [`Papers.arxiv_2207_02115.wold_type_multi_contractions_unique`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2207.02115/Papers/arxiv_2207_02115/MultiContraction.lean#L754-L771) — `formal-papers-0223`

Snippet: `samples/formal-papers/formal-papers-0223.lean`

- `(hM_red : ∀ A i, (M A).IsReducing (T i).toLinearMap)` (theorem): `hM_red` appears nowhere else in the statement, and it follows from `hsum` and `hM_inv`. In TauCeti, `Submodule.IsReducing U A` is defined as `U ∈ A.invtSubmodule ∧ Uᗮ ∈ A.invtSubmodule`. The first part, invariance of `M A`, is exactly `hM_inv A i`. For the second part: the index type `Finset (Fin n)` is finite, so `hsum.surjective_isometry` says every x : H can be written as a finite sum x = Σ_B x_B with x_B ∈ M B (`OrthogonalFamily.linearIsometry f = ∑' B, f B`, which is a finite sum here). `hsum.OrthogonalFamily` gives M B ⊥ M A for B ≠ A. Now take x ∈ (M A)ᗮ. Then x_A = x − Σ_{B≠A} x_B lies in both M A and (M A)ᗮ, so x_A = 0. Hence T i x = Σ_{B≠A} T i x_B, and each T i x_B lies in M B (by `hM_inv`), which is orthogonal to M A. So T i x ∈ (M A)ᗮ. Degenerate cases (n = 0, H trivial, some M B = ⊥) cause no problem. In the proof, the call to `wold_type_multi_contractions_unique_of_iSup` would receive this derived reducing fact instead of `hM_red`. Deleting this binder does not depend on deleting the completeness instance, and both can be deleted together.
- `[∀ A, CompleteSpace ↥(M A)]` (theorem): This instance is not needed to state the theorem. In Mathlib, `IsHilbertSum` only requires `[CompleteSpace E]` (l2Space.lean, line 258), and that is supplied for H by the `variable` command. The instance is used in the proof (`OrthogonalFamily.range_linearIsometry` needs `[∀ i, CompleteSpace (G i)]`, and `_of_iSup` uses it for star projections), but it can be derived from `hsum` and `[CompleteSpace H]`. As above, because the index type is finite, surjectivity gives H = Σ_B M B as a finite algebraic sum, with the M B mutually orthogonal. So M A = (⨆_{B≠A} M B)ᗮ: if x is orthogonal to every M B with B ≠ A and x = Σ x_C, then for B ≠ A we get 0 = ⟪x, x_B⟫ = ‖x_B‖², so x = x_A ∈ M A. An orthogonal complement is closed, and a closed subspace of the complete space H is complete. That gives `CompleteSpace (M A)` for every A, which can be installed locally before running the existing proof. Degenerate cases (empty or trivial summands) are covered by the same argument. Deleting this instance does not depend on deleting `hM_red`.

### [`Papers.arxiv_2101_05750.Dynamics.ball_subset_maxSiegelDiskOn_of_taylorBoundFrom_lt`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2101.05750/Papers/arxiv_2101_05750/AnalyticSiegel.lean#L643-L649) — `formal-papers-0224`

Snippet: `samples/formal-papers/formal-papers-0224.lean`

- `(hr : 0 < r)` (theorem): The conclusion is `Metric.ball x₀ r ⊆ maxSiegelDiskOn φ U x₀`. If `r ≤ 0`, Mathlib's `Metric.ball_eq_empty : ball x ε = ∅ ↔ ε ≤ 0` (Mathlib/Topology/MetricSpace/Pseudo/Defs.lean) makes the ball empty, so the inclusion holds trivially (`Set.empty_subset`). If `0 < r`, the existing proof applies as is: `ball_subset_maxSiegelDiskOn_of_isSiegelDiskRadiusOn (isSiegelDiskRadiusOn_of_taylorBoundFrom_lt hφ hind h hball hS)`. So a case split on `le_or_lt r 0` proves the statement without `hr`. Positivity is only needed for the intermediate `IsSiegelDiskRadiusOn φ U x₀ r`, whose definition requires `0 < r`; the final ball inclusion does not need it.

### [`Papers.arxiv_2403_14307.ballGraph_pinned_magnetization_minus_of_isTree`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2403.14307/Papers/arxiv_2403_14307/TreeBallIso.lean#L514-L528) — `formal-papers-0229`

Snippet: `samples/formal-papers/formal-papers-0229.lean`

- `(hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0)` (theorem): `hG` already gives this symmetry for every class that has a vertex, and other classes do not affect the conclusion. `VertexSet α N = Σ a, Fin (classCard α N a)` is finite, and `IsKRegularGraph` says ncard {w | w.1 = b ∧ G.Adj v w} = k v.1 b. Call a class occupied if it has a vertex. (1) If a is occupied and k a b ≠ 0, the set of class-b neighbours of an a-vertex v is nonempty. So b is occupied, and a neighbour w of class b has v as a class-a neighbour, so k b a ≥ 1. (2) If a is occupied and b is not, k a b = 0. Hence hsym holds whenever at least one of the two classes is occupied. New proof: let k' x y := if classCard α N x ≠ 0 then k x y else 0. Every v.1 is occupied, so hG holds for k'. By (1) and (2), k' satisfies hsym. Apply the current theorem to k'; the left-hand side does not mention k. For the right-hand side, show by induction on s that bpIter for k and k' agree on every edge (c, x) with c occupied (for such edges k' c x = k c x ≠ 0). The base step is h c + ⊥ in both. In bpStep/bpStepEReal for (c, x), the term for class d has coefficient k c d - [x = d]. It is nonzero only if k c d ≠ 0; then d is occupied and k d c ≠ 0, so the guard k' d c ≠ 0 matches and z(d, c) agrees by induction. Otherwise both terms are 0. rootCavity at the occupied root class i.1 is handled the same way, so rootMagnetization agrees. Degenerate case n = 0: VertexSet is empty, so no `i` exists and the statement is vacuous.

### [`Papers.arxiv_2608_25169.hasFDerivAt_lcccUpdate_of_zero_error`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2608.25169/Papers/arxiv_2608_25169/MalfattiLike.lean#L1408-L1434) — `formal-papers-0231`

Snippet: `samples/formal-papers/formal-papers-0231.lean`

- `(hLC_ne : ∀ e ∈ lcList, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)` (theorem): hLC_ne is only used to call hasGradientAt_sysLCError and continuousAt_sysLCGradVec, and both conclusions still hold when e.2 is empty, because of the junk-value definitions. lineNormalVec L P is a `dite` on `(L : Set _).Nonempty` that returns 0 when L is empty (Modules.lean:128). So for an empty line, linePointDist L P = ‖0‖ = 0 and lineUnitNormal L P = NormedSpace.normalize 0 = 0. Hence sysLCError e Y = circleRadiusProj N e.1 Y - 0 is a continuous linear map of Y, and sysLCGradVec e Y = circleCenterEmbed N e.1 (-0) + circleRadiusEmbed N e.1 1 = circleRadiusEmbed N e.1 1 is constant in Y, so it is continuous (continuousAt_const). The gradient of circleRadiusProj N e.1 (v ↦ v (radiusIdx i)) is single (radiusIdx i) 1 = circleRadiusEmbed N e.1 1, the same Riesz identification used for the radius term (hrad) in the existing proof of hasGradientAt_sysLCError. So HasGradientAt (sysLCError e) (sysLCGradVec e X) X holds by (circleRadiusProj N e.1).hasFDerivAt. The other input those lemmas need, hX_reg.1 (centre ∉ e.2), is vacuous for an empty line. So in the h1 step, split on whether e.2 is nonempty: use the existing lemmas when it is, and the linear/constant argument when it is empty. Nothing else uses hLC_ne: lcccUpdate_fun_eq, toEuclideanLin_lcccMatrixM and hasFDerivAt_zero_err_smul_grad take no nonemptiness assumption. The rest of the proof is unchanged.

### [`Papers.arxiv_2304_14141.not_linearIndependent_rat_cyclotomicLogVal1_of_not_isPrimePow`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2304.14141/Papers/arxiv_2304_14141/ChatterjeeDhillon.lean#L686-L693) — `formal-papers-0233`

Snippet: `samples/formal-papers/formal-papers-0233.lean`

- `(hodd : Odd q)` (theorem): The statement stays true for even q. If q is even, at least 3 and not a prime power, then q ≥ 6. cyclotomicLogIndices1 q = {a : 1 ≤ a ≤ (q-1)/2 = q/2-1, a coprime to q}. Every unit u of ZMod q has 0 < u.val < q and u.val ≠ q/2, because gcd(q/2, q) = q/2 > 1. So pairing u.val with q - u.val is still a 2-to-1 map from the units onto cyclotomicLogIndices1 q. Also log‖1 - unitExp q u‖ = log(2 sin(π u.val/q)) for every q. The sum over all units (hunit_sum_c in sum_cyclotomicLogVal_eq_zero_of_not_isPrimePow, proved via sum_weighted_log_norm_mul_prime_pow with the trivial character) does not use hodd; it is log|Φ_q(1)| = 0 for q not a prime power. Halving gives ∑ cyclotomicLogVal q a = 0, and 1 is an index (one_mem_cyclotomicLogIndices1 needs only 3 ≤ q), so the all-ones coefficients give a nontrivial ℚ-relation. Checks: q=6 has the single value log(2 sin(π/6)) = 0; q=10: 2sin(π/10)·2sin(3π/10) = 1; q=12: 2sin(π/12)·2sin(5π/12) = 1. Proof change: only the folding step uses oddness (sum_units_eq_two_mul_sum_cyclotomicLogIndices1, log_norm_one_sub_unitExp_eq_cyclotomicLogVal, logIndex1BoolEquivUnits), to get min(a, q-a) ≤ (q-1)/2. For even q ≥ 4 this follows from a ≠ q/2, since q/2 is not coprime to q. The other hypotheses are needed: q = 1 (odd, not a prime power, empty index set, so the family is linearly independent) shows hq is needed, and q = 3 shows hnp is needed.

### [`Papers.arxiv_2406_03972.jacobiAnger_truncation_bound`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2406.03972/Papers/arxiv_2406_03972/JacobiAnger.lean#L806-L922) — `formal-papers-0234`

Snippet: `samples/formal-papers/formal-papers-0234.lean`

- `(hR1 : 1 ≤ R)` (theorem): The proof never uses hR1. The rewrite lemmas `jacobiAnger_partial_sum` and `Summable.sum_add_tsum_nat_add R` hold for every R : ℕ. In the per-term bound, k := j + R + 1, so `hk1 : 1 ≤ k` and `0 < k` follow by `omega` from the definition of k alone. `hky` (log(2·simConst/δ) + j + 1 ≤ k − y) is equivalent to R − y ≥ log(2·simConst/δ), which is exactly hR_ge; linarith only needs hR_ge and the cast identity. In the degenerate case R = 0, the finite sum over range 0 is empty, so the approximation is J₀(τ), and the same tail bound covers the full series from k = 1 using hR_ge with R = 0. So the statement stays true and the existing proof compiles unchanged once hR1 is deleted. The other hypotheses are needed. Without hδ0 the statement is false: with δ = 0, τ = 1, R = 2, hR_ge holds (log 0 = 0), the bound is 0, but the error is nonzero. hx is needed because |T_k(x)| ≤ 1 only holds on [-1, 1].

### [`Papers.arxiv_2606_23750.cubicR0_eval_eq_zero`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2606.23750/Papers/arxiv_2606_23750/CubicSmallRoots.lean#L318-L325) — `formal-papers-0237`

Snippet: `samples/formal-papers/formal-papers-0237.lean`

- `(hq : q ≠ 0)` (theorem): `hq` follows from `hlt : |trinomialDiscriminant 3 p q| < 27 * q ^ 2`. If q = 0, the right-hand side is 27 * 0 ^ 2 = 0, and `|…| < 0` contradicts `abs_nonneg`. So the case q = 0 cannot occur and the statement is still true without `hq`. Proof without it: first `have hq : q ≠ 0 := by rintro rfl; simp at hlt` (simp reduces hlt to `|…| < 0`, which is false). Then the existing proof works unchanged (`cubic_uv_small_discriminant hq hlt`, etc.).

### [`Papers.arxiv_0903_4440.gr2LHS_logD`](https://github.com/google-deepmind/formal-papers-2009/blob/984392471057eaae920a53ee1d17efe5a0e58224/arxiv/0903.4440/Papers/arxiv_0903_4440/IntegralFormAndGR3.lean#L162-L170) — `formal-papers-0256`

Snippet: `samples/formal-papers/formal-papers-0256.lean`

- `(hS : IsOpen S)` (theorem): Apply the theorem as written to S' := logDCoords '' W. Every u ∈ W has u 1 > 0, so expDCoords (logDCoords u) = u (expDCoords_logDCoords). Together with logDCoords_expDCoords this gives S' = expDCoords ⁻¹' W, which is open because expDCoords is continuous (contDiff_expDCoords). By hmaps, S' ⊆ S, so hΘD.mono gives ContDiffOn ℝ 2 Θ_D S'. hmaps holds for S' by definition. The conclusion does not mention S, so it follows. (hS, hmaps and hΘD can in fact be deleted together; see below.)
- `(hΘD : ContDiffOn ℝ 2 Θ_D S)` (theorem): pderiv i f x = fderiv ℝ f x (Pi.single i 1), which is 0 when f is not differentiable at x. On {u | 0 < u 1}, logDCoords has the smooth global inverse expDCoords. So F ∘ logDCoords is differentiable at u iff F is differentiable at logDCoords u, because F = (F ∘ logDCoords) ∘ expDCoords. Hence pderiv i (F ∘ logDCoords) u = (if i = 1 then (u 1)⁻¹ else 1) * pderiv i F (logDCoords u) holds for every F; when F is not differentiable, both sides are 0. Since W is open, heq lets us apply this to Θ and then to pderiv j Θ for j ≠ 1. For j = 1, pderiv 1 Θ = (u 1)⁻¹ * (pderiv 1 Θ_D ∘ logDCoords) on W. Multiplying by the smooth nonvanishing (u 1)⁻¹ keeps or removes differentiability, so either the product rule applies (pderiv 0 of (u 1)⁻¹ is 0) or both sides are 0. This gives every identity of logD_partials (h0, h01, hne), and the rest of the proof (rw; ring) is unchanged.
- `(hmaps : ∀ u ∈ W, logDCoords u ∈ S)` (theorem): Without hmaps, hΘD gives no information about Θ_D near logDCoords W. But the argument given for hΘD shows that the identities h0, h01 and hne of logD_partials hold for an arbitrary Θ_D, using only hW, hpos, heq and hp. So the conclusion still holds and the same final rw/ring step proves it.
- `(hpos : ∀ u ∈ W, 0 < u 1)` (theorem): Case p 1 ≠ 0: shrink W to the open set W ∩ {u | u 1 ≠ 0}. logD_partials only uses hpos through .ne', and pderiv_comp_logDCoords only needs u 1 ≠ 0 (Real.log is differentiable at nonzero points with derivative x⁻¹). So the same proof works. Case p 1 = 0: the RHS is 0⁻¹ * _ = 0. Let R be the linear map flipping the sign of coordinate 1. Since Real.log (-x) = Real.log x, logDCoords ∘ R = logDCoords, so on an R-invariant ball B ⊆ W around p we have Θ ∘ R = Θ. fderiv (f ∘ R) v = fderiv f (R v) ∘ R holds unconditionally for a continuous linear equivalence. This gives pderiv 1 Θ (R v) = -pderiv 1 Θ v and pderiv 3 Θ (R v) = pderiv 3 Θ v on B. Applying the same identity at the fixed point p = R p: pderiv 1 (pderiv 3 Θ) p = -pderiv 1 (pderiv 3 Θ) p = 0, and pderiv 0 (pderiv 1 Θ) p = -pderiv 0 (pderiv 1 Θ) p = 0 (R fixes e₀). So gr2LHS Θ p = exp(p 0) * (Θ₀₀·0 - 0·Θ₃₀ + Θ₀·0) = 0 = RHS.

### [`Papers.arxiv_2201_04526.sum_normalisedReductionGSer_reidx`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2201.04526/Papers/arxiv_2201_04526/NormalisedSystemDefs.lean#L742-L834) — `formal-papers-0257`

Snippet: `samples/formal-papers/formal-papers-0257.lean`

- `(hF0 : DifferentiableOn ℂ (F_ser 0) (X ×ˢ Y))` (theorem): hF0 is used only to prove `hF0_diff : DifferentiableAt ℂ (fun z ↦ F_ser 0 (x, z)) 0`, and hNF already implies that. IsNormalForm gives `lam i x ≠ 0` and `fderiv ℂ (fun y ↦ F_ser 0 (x, y)) 0 v i = lam i x * v i` for all v. Since `i : Fin N` is an argument, N ≥ 1. If the map were not differentiable at 0, `fderiv_zero_of_not_differentiableAt` (Mathlib/Analysis/Calculus/FDeriv/Basic.lean:233) would make the fderiv 0. Then v = Pi.single i 1 gives 0 = lam i x, a contradiction. So hF0_diff follows by contradiction from hNF and hx, and the rest of the proof is unchanged. hF0 and hY can be deleted independently or together.
- `(hY : IsOpen Y)` (theorem): hY is used only in `hF0_diff` (`hY.mem_nhds hNF.1`), to turn DifferentiableOn into DifferentiableAt at 0. As shown for hF0, differentiability of `fun z ↦ F_ser 0 (x, z)` at 0 already follows from hNF: a nonzero fderiv forces differentiability (`fderiv_zero_of_not_differentiableAt`), and `fderiv … 0 (Pi.single i 1) i = lam i x ≠ 0`, with i : Fin N ensuring N ≥ 1. Y still occurs in hNF, so the statement still elaborates without hY, and the rest of the proof is unchanged.

### [`Papers.arxiv_2110_11836.mapPermInv_inv`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2110.11836/Papers/arxiv_2110_11836/TreeBasedSorting.lean#L774-L777) — `formal-papers-0258`

Snippet: `samples/formal-papers/formal-papers-0258.lean`

- `(hk : k < n)` (theorem): mapPermInv π k is defined as `if h : k < n then (π⁻¹ ⟨k, h⟩).val else k`. If ¬ k < n, the inner call returns k, and the outer call mapPermInv π⁻¹ k takes the same else branch and also returns k, so the equation holds. When k < n, the existing proof applies. No degenerate case needs care: with n = 0 every k is in the second case. New proof: `by_cases hk : k < n`; the first branch is the current proof; the second branch is `simp [mapPermInv, hk]` (both if-conditions become false and both sides reduce to k).

### [`Papers.arxiv_2405_01124.populationMinimizer_ae_eq_denaturation`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2405.01124/Papers/arxiv_2405_01124/PopulationMinimizer.lean#L295-L359) — `formal-papers-0262`

Snippet: `samples/formal-papers/formal-papers-0262.lean`

- `(hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))` (theorem): hφ_lp follows from the remaining hypotheses (the theorem's statement does not change).

Measurability: `hφ_meas.comp (hτ_meas.comp measurable_snd)` makes p ↦ φ x₀ (τ p.2) measurable, hence AE-strongly measurable.

Finiteness of the L² norm: by `hτ_mem`, for P_τ-a.e. ω₂ the time t = τ ω₂ lies in (0,T] ⊆ [0,T]. By hAssump (part A), ω₁ ↦ y ω₁ t is P_y-integrable and φ x₀ t = ∫ y ω₁ t dP_y. Hence ‖φ x₀ t‖ ≤ ∫ ‖y ω₁ t‖ dP_y (`norm_integral_le_integral_norm`, Mathlib). Since P_y is a probability measure, Cauchy–Schwarz/Jensen gives (∫‖y_t‖)² ≤ ∫‖y_t‖². This holds trivially in ℝ≥0∞ when the right side is infinite. So, for a.e. ω₂, ofReal ‖φ x₀ (τ ω₂)‖² ≤ ∫⁻ ω₁, ofReal ‖y ω₁ (τ ω₂)‖² ∂P_y.

Integrate over P_τ (lintegral_mono_ae). Then apply Tonelli, `MeasureTheory.lintegral_prod_symm` (Mathlib, needs SFinite P_y and AEMeasurable of the integrand on the product). AE-measurability comes from hy_lp.aestronglyMeasurable. The right side becomes ∫⁻ over P_y.prod P_τ of ofReal ‖y p.1 (τ p.2)‖², which is finite by hy_lp. On the left, ∫⁻ over the product of ofReal ‖φ x₀ (τ p.2)‖² is the iterated integral ∫⁻ ω₂, P_y(univ) · ofReal‖φ x₀ (τ ω₂)‖², because P_y is a probability measure. So it is finite, and MemLp _ 2 holds.

The existing proof then goes through unchanged, using this derived fact wherever hφ_lp was used: in `memLp_two_of_isPopulationRiskMinimizer`, `populationTimeAwareLoss_pythagorean` and the differences. Degenerate cases (d = 0, Ω's empty) are covered by the same argument; with probability measures the ae filters are nontrivial.

### [`Papers.arxiv_2507_19023.smoothKernelNd_tendsto_cocompact`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2507.19023/Papers/arxiv_2507_19023/RegionalNdDisproof.lean#L1030-L1038) — `formal-papers-0263`

Snippet: `samples/formal-papers/formal-papers-0263.lean`

- `(hη : 0 < η)` (theorem): The statement holds for every real η. The bump in Mathlib's `ContDiffBumpBase.ofInnerProductSpace` is `toFun R x = smoothTransition ((R - ‖x‖) / (R - 1))`, so it depends only on ‖x‖. In this file `radialBump n η x` is that bump at R = 2, evaluated at `(η/2)⁻¹ • x`; `mollifierNd` divides it by its integral and `smoothKernelNd` convolves the result with `boxKernelNd`. (1) η < 0: since ‖(η/2)⁻¹ • x‖ = (|η|/2)⁻¹‖x‖, `radialBump n η = radialBump n |η|`, hence `mollifierNd n η = mollifierNd n |η|` and `smoothKernelNd n η = smoothKernelNd n |η|`. Apply the existing proof with |η| > 0. (2) η = 0: (0/2)⁻¹ = 0, so `radialBump n 0 x = smoothTransition 2 = 1` for all x. The volume of `EuclideanSpace ℝ (Fin (n+1))` is infinite (dimension ≥ 1), so the constant 1 is not integrable and its integral is the junk value 0 (`integral_undef` / `integral_const`, which gives `μ.real univ • 1 = 0`). Then `mollifierNd n 0 x = 1/0 = 0` and `smoothKernelNd n 0 = ∫ y, boxKernelNd n y * 0 = 0`, which tends to 0 by `tendsto_const_nhds`. (3) η > 0: the current proof. The statement does not need hη to elaborate, because η appears in the conclusion.

### [`Papers.arxiv_2212_00923.hasDerivAt_abarCDFReal`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2212.00923/Papers/arxiv_2212_00923/AbarCDF.lean#L268-L284) — `formal-papers-0270`

Snippet: `samples/formal-papers/formal-papers-0270.lean`

- `(hσ : 0 < σ)` (theorem): Both definitions start with `if 0 < σ ∧ 0 ≤ y then ... else 0`. So if σ ≤ 0, `abarCDFReal a σ` is the zero function `fun _ => 0`, and `abarPDFReal a σ y = 0`. The goal is then `HasDerivAt (fun _ => 0) 0 y`, which is `hasDerivAt_const` (Mathlib, Deriv/Basic.lean), after `funext` plus `simp [abarCDFReal, abarPDFReal, hσ]`. If 0 < σ, the existing proof applies unchanged. So the proof starts with `by_cases hσ : 0 < σ`, and the statement holds for every σ.
- `(hy : 0 < y)` (theorem): With 0 < σ kept, there are three cases. (1) y > 0: the existing proof. (2) y < 0: by `abarCDFReal_of_neg`, `abarCDFReal a σ` is zero on the neighbourhood `Iio 0` of y, and `abarPDFReal a σ y = 0` because the `0 ≤ y` guard fails. So `hasDerivAt_const` and `HasDerivAt.congr_of_eventuallyEq` give the result. (3) y = 0: `abarPDFReal a σ 0 = 0`, since the a = 0 branch has the factor `y^2` and the a ≠ 0 branch has the factor `y`. Within `Ici 0`, the next theorem in the file, `hasDerivWithinAt_abarCDFReal_Ici` (which assumes only `0 ≤ y`), gives derivative `abarPDFReal a σ 0 = 0`. Within `Iic 0`, `abarCDFReal a σ` equals 0 by `abarCDFReal_of_nonpos`, including at 0, so its derivative there is 0 (`hasDerivAt_const` restricted, then `HasDerivWithinAt.congr`). `HasDerivWithinAt.union` and `Iic_union_Ici` then give a derivative within `univ`, which is `HasDerivAt`. If σ ≤ 0 as well, the zero-function argument from the other entry covers every y, so `hy` and `hσ` can also be deleted together.

### [`Papers.arxiv_2407_14947.isStoFlexFeasibleNonneg_iff_exists_mem_Icc_meanDualObj_le`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2407.14947/Papers/arxiv_2407_14947/CuttingPlane.lean#L248-L266) — `formal-papers-0278`

Snippet: `samples/formal-papers/formal-papers-0278.lean`

- `(hK : 0 ≤ K)` (theorem): The proof uses `hK` in only one place. In the forward direction it is passed to `exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolationNonneg`. The reverse direction does not use it. Without `hK`, split on whether `B` is empty.

(1) `B` is nonempty. Take any `b : B`. Then `K ≥ coordLipBound M b ≥ 0`, using `hLK b` and `coordLipBound_nonneg M b` from Defs.lean:723. That lemma has no hypotheses, since `coordLipBound` is a sum of absolute values. So `hK` can be derived and the original proof goes through.

(2) `B` is empty. Every condition `∀ b, γ b ∈ Set.Icc (-K) K` holds vacuously. Call `exists_mem_Icc_meanDualObj_eq_worstCaseExpectedViolationNonneg` with `K := 0`, `hK := le_rfl` and `hLK := fun b => isEmptyElim b`. This gives a `γ` whose `meanDualObj` value equals `worstCaseExpectedViolationNonneg`. That `γ` satisfies the bound condition for the actual `K` vacuously, and `hγEq.trans_le hle` finishes as before.

In both cases the statement holds and is provable without `hK`. The conclusion does not change.

### [`Papers.arxiv_2512_00896.thm_4_3_part3`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2512.00896/Papers/arxiv_2512_00896/CliqueLocal.lean#L328-L354) — `formal-papers-0295`

Snippet: `samples/formal-papers/formal-papers-0295.lean`

- `(htri : ¬ G.CliqueFree 3)` (theorem): `htri` follows from `h`, so it can be derived inside the proof.

Suppose `G.CliqueFree 3`. In Defs.lean, `cliqueHypergraph 3 G` has `edges := G.cliqueFinset 3`, and `mem_cliqueHypergraph_edges_iff` says an edge is exactly a set `e` with `G.IsNClique 3 e`. `CliqueFree 3` rules out every such `e`, so `(cliqueHypergraph 3 G).edges = ∅`.

PaperLib has `TauCeti.UniformHypergraph.spectralRadius_eq_zero_of_edges_empty` (LinearSpectral.lean:286; hypotheses `1 ≤ r` and `H.edges = ∅`). With `r = 3` it gives `cliqueSpectralRadius 3 G = (cliqueHypergraph 3 G).toHypergraph.spectralRadius 3 = 0`.

The left side of `h` is `(1/2) * (maxDegree : ℝ) * spex _ F`. This is nonnegative: `1/2 > 0`, the cast of a natural number is `≥ 0`, and `spex_nonneg` gives the last factor (the current proof already uses it). So `h` would give `0 ≤ LHS < 0`, which is impossible. Hence `¬ G.CliqueFree 3`.

The new proof starts with `have htri : ¬ G.CliqueFree 3 := fun hfree => ...` (the argument above). After that, the existing proof runs unchanged: `cliqueEdgeSubgraph_three_adjSpectralRadius_pos htri`, then the calc, then `thm_4_3_part1 G htri F hF h1`. Degenerate cases: an empty `V` makes `G` clique-free, and the argument above handles that case as well.

### [`Papers.arxiv_2412_11508.C₀_eq_C₁_of_eight_mul_add_two_not_sum_two_sq`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2412.11508/Papers/arxiv_2412_11508/TheoremC.lean#L1012-L1017) — `formal-papers-0309`

Snippet: `samples/formal-papers/formal-papers-0309.lean`

- `(hn : 0 < n)` (theorem): `hn` follows from `hsq`. If n = 0, then 8*n + 2 = 2 = 1^2 + 1^2, so `hsq 1 1` would give `2 ≠ 2`, which is false. So `hsq` alone forces n ≠ 0. The proof without `hn` first rebuilds it as `have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hsq 1 1 rfl)` (with `norm_num` in place of `rfl` if needed) and then continues as before, passing it to `C'_eq_zero_of_eight_mul_add_two_not_sum_two_sq hn hsq`. The conclusion `C₀ n = C₁ n` does not mention `hn`, so deleting it leaves the rest of the statement unchanged.

### [`Papers.arxiv_2610_21692.contDiff_scaledHard`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2610.21692/Papers/arxiv_2610_21692/GlobalHard.lean#L969-L973) — `formal-papers-0328`

Snippet: `samples/formal-papers/formal-papers-0328.lean`

- `(hT : 1 ≤ T)` (theorem): scaledHard a b μ U x = a * globalHard U μ (b⁻¹ • x). globalHard U μ x = hardChain T (stiefelTransposeVec U (radialCompression R x)) + μ/2*‖x‖^2 with R = 1000*√T/μ. hT is used only to get 0 < R for contDiff_radialCompression. That lemma does not need 0 < R. radialCompression R x = (√(1 + ‖x‖^2/R^2))⁻¹ • x, and 1 + ‖x‖^2/R^2 = 1 + (R^2)⁻¹*‖x‖^2 for every R (div_eq_mul_inv; with R = 0 it is junk division and the map is the identity). That quantity is always ≥ 1 > 0, so the proof's sqrt/inv steps (ContDiffAt.sqrt, .inv) go through unchanged. In the degenerate case T = 0, R = 0, so the radial map is the identity, and in any case hardChain 0 is constantly 0 (hardChain_zero_dim). contDiff_hardChain T holds for every T, and the norm-squared term and the composition with b⁻¹ • x are smooth unconditionally. So ContDiff ℝ 2 (scaledHard a b μ U) holds without hT (and without hμ as well; both can be dropped together).
- `(hμ : 0 < μ)` (theorem): hμ is used only through globalHardRadius_pos to supply 0 < R (R = 1000*√T/μ) to contDiff_radialCompression. radialCompression R depends only on R^2: for R < 0 it equals the map for |R|, and for R = 0 (μ = 0, where division by zero gives 0) it is the identity, since ‖x‖^2/0 = 0. The proof of contDiff_radialCompression works for every R: replace field_simp [hR.ne'] with div_eq_mul_inv/mul_comm, and note that 1 + ‖x‖^2/R^2 > 0 always. The quadratic term μ/2*‖x‖^2 is smooth for any μ (contDiff_const.mul (contDiff_norm_sq ℝ)), hardChain T is C² for every T (contDiff_hardChain), and the outer composition with the constant a and the map x ↦ b⁻¹ • x needs no hypothesis. So the theorem stays true and provable without hμ (hT can also be dropped, independently or together).

### [`Papers.arxiv_2602_02087.mul_combExpInitCoord_zero`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2602.02087/Papers/arxiv_2602_02087/CombinatorialSettings.lean#L402-L409) — `formal-papers-0335`

Snippet: `samples/formal-papers/formal-papers-0335.lean`

- `(hn : 1 ≤ n)` (theorem): The only use of hn is `card_combExpDAGPaths hn` (card = 2^n + 1). That cardinality also holds at n = 0. combExpDAGPaths 0 = insert (Pi.single 0 1) (univ.image (combExpLongPath 0)). Since `Fin 0 → Bool` has exactly one element and combExpLongPath 0 σ = 0 (its `if hn : 1 ≤ n` branch fails), the image is {0}. The shortcut path is not in it (combExpShortcutPath_ne_longPath holds for all n). So the card is 2 = 2^0 + 1. A proof: take the proof of card_combExpDAGPaths and, for n = 0, replace combExpLongPath_injective hn by injectivity from Subsingleton.elim on the subsingleton domain `Fin 0 → Bool`. Finset.card_insert_of_notMem with the hn-free hnm and the card_univ/Fintype.card_fun rewrites then give 2^0 + 1. Check at n = 0: sum_combExpDAGPaths_shortcutEdge (no hypothesis) gives sum = 1, so LHS = 1 * (1*2)⁻¹ * 1 = 1/2 = 1/(2^0+1) = RHS. The remaining push_cast/field_simp steps need only (n:ℝ)+1 ≠ 0 and 2^n+1 ≠ 0, which hold for every n. So the theorem holds for all n.

### [`Papers.arxiv_2409_09498.tendsto_renewalQuantile_discretePareto_div_rpow`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2409.09498/Papers/arxiv_2409_09498/SampledCovarianceExamples.lean#L438-L462) — `formal-papers-0337`

Snippet: `samples/formal-papers/formal-papers-0337.lean`

- `(hα1 : α ≤ 1)` (theorem): `renewalQuantile μ n` is `genInvCdf (cdf μ) (1 - n⁻¹)`, the (1 − 1/n)-quantile of μ itself, not something built from the renewal process. The claim is therefore a tail-quantile asymptotic, true for every α > 0. For the discrete Pareto (Zipf with exponent 1+α), μ[x,∞) ~ x^(−α)/(α ζ(1+α)) for any α > 0. Setting the tail equal to 1/h gives b_h ~ (α ζ(1+α))^(−1/α) h^(1/α), which is the stated limit. In the proof, `hα1` is used only to build `HasHeavyTail` through `hasHeavyTail_discreteParetoMeasure`, where it only fills the `α ≤ 1` field of the definition. The accessor for that field, `HasHeavyTail.alpha_le_one`, is never used anywhere in RenewalQuantiles.lean. The lemmas the proof calls are `tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile`, `tendsto_renewalQuantile_atTop` and `exists_one_lt_renewalQuantile`. They and their dependencies (`isEquivalent_measureReal_Ioi`, `measureReal_Ioi_renewalQuantile_le`, `slowlyVarying_pos`, `hasHeavyTail_logSlowVar_pos`) use only: being a probability measure, zero mass on (−∞,0], α > 0, slow variation, and the tail identity. `tendsto_tailFactor_discretePareto` and `discreteParetoRealConst_pos` need only `hα0`. So the proof goes through verbatim with a copy of `HasHeavyTail` that omits the `α ≤ 1` field (or with that field dropped from the definition). This reworked proof has not been compiled.

### [`Papers.arxiv_2411_03828.measureOfCdf_eq_withDensity`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2411.03828/Papers/arxiv_2411_03828/Preliminaries.lean#L583-L802) — `formal-papers-0342`

Snippet: `samples/formal-papers/formal-papers-0342.lean`

- `(hg_nn : ∀ x : ℝ, 0 ≤ g x)` (theorem): Follows from the other hypotheses. Take any x. If 0 < G x < 1, then hg_deriv gives HasDerivAt G (g x) x, and Mathlib's `HasDerivAt.nonneg_of_monotone` (Mathlib/Analysis/Calculus/Deriv/Slope.lean) with hmono gives 0 ≤ g x. Otherwise hg_zero gives g x = 0. The proof can derive hg_nn this way at the start and continue unchanged. This argument does not use hg_cont, so both hypotheses can be removed together.
- `(hg_cont : ContinuousOn g {y : ℝ | 0 < G y ∧ G y < 1})` (theorem): Its only use is to show `IntervalIntegrable g volume a b` in `hIoc_eq`, for a ≤ b with [a,b] ⊆ U. Replace that step with `intervalIntegral.integrableOn_deriv_of_nonneg` (Mathlib FundThmCalculus.lean). It needs ContinuousOn G (Icc a b), which comes from hcont; HasDerivAt G (g x) x on Ioo a b ⊆ U, which comes from hg_deriv; and 0 ≤ g x, from hg_nn or derived from monotonicity as above. It gives IntegrableOn g (Ioc a b), which for a ≤ b is IntervalIntegrable g volume a b. The FTC step (`integral_eq_sub_of_hasDerivAt`) and `ofReal_integral_eq_lintegral_ofReal` then go through as before, and `withDensity_apply` needs no measurability of the density. The rest of the proof does not use hg_cont, so the statement stays true and provable.

### [`Papers.arxiv_2606_25854.steiner_covering_minicenter_steinerPoints_ball`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2606.25854/Papers/arxiv_2606_25854/MinicenterCentroid.lean#L260-L269) — `formal-papers-0350`

Snippet: `samples/formal-papers/formal-papers-0350.lean`

- `(hδ : 0 ≤ δ)` (theorem): The index type `Fin (d + 1)` always contains `0`, even when `d = 0`. So `hv 0 : ‖v 0 - c₀‖ ≤ δ` together with `norm_nonneg` gives `0 ≤ δ`; `hδ` follows from `hv` and the statement stays true without it. The proof only needs `hδ` to call `steiner_covering_minicenter_ball`. Without it, the call becomes `steiner_covering_minicenter_ball v c₀ ((norm_nonneg _).trans (hv 0)) hv hy`, after the same `rw [euclideanSteinerPoints_minicenter, coveringAlpha_minicenter]`.

### [`Papers.arxiv_2412_17257.twoPointMechanism_mem_momentAmbiguitySet`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2412.17257/Papers/arxiv_2412_17257/MomentSetup.lean#L352-L438) — `formal-papers-0354`

Snippet: `samples/formal-papers/formal-papers-0354.lean`

- `(hτ0 : 0 ≤ τ)` (theorem): **Why the statement still holds.** `twoPointMechanism μ ς τ s k` is defined as `dite (τ ∈ Set.Icc 0 1) (...) (fun _ ↦ Measure.dirac (k • μ))`. So when τ < 0, the measure is `Measure.dirac (k • μ)`. This is the same value as in the degenerate case `τ = 0 ∨ ς = 0`, which the proof already handles. That case is closed by `dirac_mem_momentAmbiguitySet _ (smul_mem_nonnegDemandSet hmu (by linarith))`, which only needs `hmu` and `0 ≤ k` (from `hk`).

**How the proof changes.** Split on `0 ≤ τ`:
- If `τ < 0`: `rw [twoPointMechanism_def, dif_neg (fun h => absurd h.1 (not_le.mpr hlt))]`, then apply `dirac_mem_momentAmbiguitySet` as above.
- If `0 ≤ τ`: the existing proof goes through unchanged, using that fact in place of `hτ0`.

**Degenerate cases.** τ > 1 cannot happen, because `tauMax_le_one` and `hτ1` give τ ≤ 1. The `ς = 0` and `Nd = 0` cases are covered by the existing dirac branch.

**Why the other hypotheses stay.**
- `hs` and `hk` give k^(s/2) ≤ k, which keeps the low atom nonnegative. Example without `hs`: μ = ς = 1 and τ = 1/2 give the low atom k − k^(s/2), which is negative for s > 2 and k > 1.
- `hmu` is needed for the dirac case.
- `hτ1` keeps the low atom nonnegative.
- `hςσ` gives the variance bound.
- `hς` makes the atoms nonnegative and is used to show that ς has a positive entry.

### [`Papers.arxiv_2504_00166.MirrorOrbit.sigma₁_periodic`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2504.00166/Papers/arxiv_2504_00166/NegDiscriminant.lean#L756-L760) — `formal-papers-0361`

Snippet: `samples/formal-papers/formal-papers-0361.lean`

- `(hb : 0 < b)` (variable): The conclusion is `M.sigma₁ (n + (b : ℤ)) = M.sigma₁ n`. If `b = 0`, it reads `M.sigma₁ (n + 0) = M.sigma₁ n`, which is trivially true (`simp`). So the statement holds without `hb`. Proof without it: `rcases Nat.eq_zero_or_pos b with rfl | hb; · simp`, and in the remaining case `0 < b` run the existing proof (`Complex.ofReal_injective`, then rewrite with `ofReal_sigma₁_eq_mirrorMobiusInv hΔ` twice and with `unitCircleCoord_periodic hΔ hb hmult n`). Also, when `b = 0` the junk value `a/0 = 0` turns `hmult` into `multiplier = exp 0 = 1`. That contradicts `mirrorComplexMultiplier_ne_one hΔ`, so that case is vacuous anyway. The other hypotheses are needed: if `hΔ` is dropped and `Δ ≥ 0`, then `√(-Δ) = 0` and the multiplier is `ℰ/ℰ = 1`, so `hmult` holds with `a = 0` while the orbit need not be periodic. If `hmult` is dropped, `b = 1` would force a fixed point, which `quadratic_ne_zero` excludes.

### [`Papers.arxiv_2305_19940.contDiff_mrxiSeqCircularPostCov`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2305.19940/Papers/arxiv_2305_19940/SequentialDesign.lean#L471-L485) — `formal-papers-0373`

Snippet: `samples/formal-papers/formal-papers-0373.lean`

- `(hρ : 0 < ρ)` (theorem): The proof uses hρ only (via contDiff_mrxiSingleMatrix_angular) to keep the activation point ((11/10)*ρ)•unitCircleVec(ξ 0) away from the x j. Without it, split cases. If 0 < ρ, the existing proof works. If ρ ≤ 0, the function is constant. mrxiSeqCircularPostCov unfolds (rfl, mrxiSeqCircularPostCov_def / mrxiSeqPostCov_def) to bayesLinearPostCov Γ_prev (mrxiSingleMatrix ω x s σ (angularActivation ρ (ξ 0) (ξ 1))) Γ_noise. Entry (i,j) of the matrix is ω * ⟪σ i, dipoleTensor (s i - x j) (dipoleTensor (x j - a) α)⟫ with a = ((11/10)*ρ)•unitCircleVec (ξ 0). For any j, hx j gives 0 ≤ ‖x j‖ ≤ ρ ≤ 0, so ρ = 0 and x j = 0, hence a = 0 and x j - a = 0. By dipoleTensor_zero (DipoleBiotSavart.lean, `dipoleTensor 0 = 0`), the inner dipoleTensor 0 α = 0. dipoleTensor (s i - x j) is a continuous linear map (→L[ℝ]), so it sends 0 to 0, and the inner product with 0 is 0. So every entry is 0 for every ξ. If Nc = 0, there is no j and the codomain Matrix (Fin 0) (Fin 0) ℝ is a subsingleton, so the map is again constant. In all these cases the map is constantly bayesLinearPostCov Γ_prev 0 Γ_noise, and contDiff_const proves ContDiff ℝ ⊤. The ρ < 0, Nc > 0 case is vacuous since hx cannot hold there.

### [`Papers.arxiv_2503_09471.exists_isNonflatCone_of_isGenerating`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2503.09471/Papers/arxiv_2503_09471/ConePreliminaries.lean#L210-L249) — `formal-papers-0384`

Snippet: `samples/formal-papers/formal-papers-0384.lean`

- `(hsal : K.IsSalient)` (theorem): `hsal` is used only in the `le_antisymm` field of the partial order `po` (x ≤ y ↔ y - x ∈ K). Nothing later needs antisymmetry. PaperLib's `exists_decomp_norm_le_of_isGeneratingCone` (OrderedCone.lean:700) only requires `[Preorder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]`, a closed positive cone, a generating cone and `[CompleteSpace X]`. Mathlib's `IsOrderedAddMonoid` is declared over `[Preorder α]` (Monoid/Defs.lean:26), PaperLib's `IsGeneratingCone` over `[Preorder X]`, and the proof already passes `po.toPreorder` everywhere. So define a `Preorder` with the same `le`: `le_refl` holds because x - x = 0 ∈ K, and `le_trans` holds by `K.add_mem` and `sub_add_sub_cancel`. Everything else (`oam`, `psm`, `hclosed`, `hgen'`, the final assembly) stays as it is. Mathematically, the Andô–Krein–Šmulian bounded decomposition holds for any closed generating cone in a Banach space, salient or not. Degenerate case check: if K = H, take x⁺ = x and x⁻ = 0.

### [`Papers.arxiv_2402_16062.alphaHarmonicOp_comp_mul_unit`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2402.16062/Papers/arxiv_2402_16062/Basic.lean#L468-L505) — `formal-papers-0386`

Snippet: `samples/formal-papers/formal-papers-0386.lean`

- `(hf : ContDiffAt ℝ 2 f (z * c))` (theorem): `planarWirtingerDeriv` and `planarWirtingerDerivBar` are defined through `fderiv ℝ` (PaperLib `planarWirtingerDeriv_eq_fderiv` / `planarWirtingerDerivBar_eq_fderiv`: (2)⁻¹(Df 1 ∓ I·Df I)). By `hc`, c ≠ 0, so L : w ↦ w*c is an ℝ-linear continuous equivalence of ℂ. Mathlib's `ContinuousLinearEquiv.comp_right_fderiv` (FDeriv/Equiv.lean:228) gives fderiv ℝ (f ∘ L) w = (fderiv ℝ f (w*c)).comp L with no differentiability assumption. Every ℝ-linear A : ℂ → ℂ satisfies A v = a·v + b·conj v, where a = (A 1 − I·A I)/2 and b = (A 1 + I·A I)/2. A short computation then gives ∂(f∘L)(w) = c·∂f(wc) and ∂̄(f∘L)(w) = conj c·∂̄f(wc) for every w and every f. If f is not differentiable at wc, both sides are 0, because fderiv is then 0 on both sides. So ∂̄(f∘L) equals w ↦ conj c · (∂̄f ∘ L)(w) as functions. Since conj c ≠ 0, multiplication by conj c is a continuous linear equivalence. `ContinuousLinearEquiv.comp_fderiv` (Equiv.lean:137), followed by `comp_right_fderiv` again, gives ∂(∂̄(f∘L))(z) = conj c · c · ∂(∂̄f)(zc) = ∂∂̄f(zc), unconditionally. Together with ‖zc‖ = ‖z‖, conj z · conj c = conj(zc) and the f-value term f(zc), the final algebra (`linear_combination` with c·conj c = 1) goes through as in the existing proof. The identity therefore holds for arbitrary f and does not need `hf`. `hc` cannot be removed: with c = 0, the left side's derivative terms vanish but the right side keeps ∂∂̄f(0).

### [`Papers.arxiv_2505_16343.memLp_solProjC0Bound_linear_of_hasExponentialKernelMoments`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2505.16343/Papers/arxiv_2505_16343/ProjectedRegularity.lean#L294-L318) — `formal-papers-0388`

Snippet: `samples/formal-papers/formal-papers-0388.lean`

- `(hT : 0 < T)` (theorem): hT is used only as `hT.le`, to call `memLp_exp_κwn_mul_of_hasExponentialKernelMoments` at t = T. No other part of the statement mentions it: `solProjC0Bound .linear c P w f g v` (SpatialProjection.lean:878, which is `(κvn + κgn*T) * exp(κwn*T)`), `κgn`, `κvn` and `C(Set.Icc 0 T, _)` all use T but not hT. The proof still works for any real T. Since κwn P w ω = ‖…‖ ≥ 0 (`nonneg_κwn`), we have κwn*T ≤ κwn*max T 0, so exp(κwn*T) ≤ exp(κwn*max T 0). The existing lemma at t := max T 0 (with `le_max_right`) gives MemLp (exp(κwn*max T 0)) p μw. Measurability of exp(κwn*T) comes from `aestronglyMeasurable_κwn μw P hw_strong` composed with the continuous map exp(·*T). `MemLp.mono'` then gives MemLp (fun ω ↦ exp(κwn P w ω * T)) p μw. The rest of the proof does not use T > 0: `memLp_κgn`, `memLp_κvn`, `.mul_const T` and `.add` work for any T; `memLp_mul_prod_of_memLp` (FunctionSpaces.lean:1006) only needs IsFiniteMeasure on μg.prod μv and handles p = 0 and p = ∞; and the `heq` rewrite via `solProjC0Bound_linear` does not depend on the sign of T. For T ≤ 0 the exp factor is bounded by 1 = exp(κw*0), which is consistent with hw_exp.1 0 putting that constant in L^p(μw). So the conclusion is true and provable without hT.

### [`Papers.arxiv_2502_17359.lemma_2_1_concave_derivs_of_differentiable`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2502.17359/Papers/arxiv_2502_17359/ConcaveNewell.lean#L227-L272) — `formal-papers-0390`

Snippet: `samples/formal-papers/formal-papers-0390.lean`

- `(hkCont : ContinuousAt kInv (x / (t - s₀)))` (theorem): `hkCont` follows from `hkProp` and `D.hk`. By the definition in PaperLib's `TrafficNetwork/ConcaveFlux.lean`, `D.hk : IsConcaveTrafficFlux D.kj D.q` includes `StrictConcaveOn ℝ (Icc 0 kj) Q`.

Set w₀ = x/(t-s₀) and k₀ = kInv w₀. By `hkProp`, there is ε>0 such that for every w ∈ (w₀-ε, w₀+ε), kInv w ∈ (0,kj) and HasDerivAt Q w (kInv w).

(1) kInv is strictly antitone on that interval. Take w₁<w₂ and suppose kInv w₁ ≤ kInv w₂. If the two values are equal, uniqueness of derivatives gives w₁=w₂. Otherwise concavity gives Q'(kInv w₁) ≥ slope(kInv w₁, kInv w₂) ≥ Q'(kInv w₂), i.e. w₁ ≥ w₂. Both are contradictions. The slope inequalities are `ConcaveOn.slope_le_deriv` and `ConcaveOn.deriv_le_slope`, which the file already uses in `concave_tangent_bound`.

(2) Continuity at w₀. Let A be the infimum of kInv w over w ∈ (w₀-ε, w₀). It is the left limit and satisfies A ≥ k₀. Suppose A > k₀, and pick k₀ < k < k' < A. For every such w₁ we have a = kInv w₁ ≥ A > k'. Then w₁ = Q'(a) ≤ slope(k,a) ≤ slope(k,k'), because slopes of a concave function decrease. By strict concavity, slope(k,k') < slope(k₀,k), and slope(k₀,k) ≤ Q'(k₀) = w₀. So every w₁ ∈ (w₀-ε, w₀) satisfies w₁ ≤ c := slope(k,k') < w₀, which fails for w₁ close to w₀. Hence A = k₀. The symmetric argument gives the right limit. Together with monotonicity, this shows kInv is continuous at w₀.

No degenerate cases arise: k₀ lies in (0,kj) by `hkProp`, and t-s₀>0 by `hs₀`.

So `hkCont` can be derived inside the proof as a small auxiliary lemma. It can then be passed to `concaveNewellCharCount_hasDerivAt_x` and `concaveNewellCharCount_hasDerivAt_t`, and the rest of the proof stays as it is.

### [`Papers.arxiv_2105_07531.CtxNoRingQ.by_contra`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2105.07531/Papers/arxiv_2105_07531/FirstOrderDeduction.lean#L299-L309) — `formal-papers-0392`

Snippet: `samples/formal-papers/formal-papers-0392.lean`

- `(hAx : ∀ χ, Ax χ → χ.IsLC)` (theorem): `CtxNoRingQ Ax Γ φ` is defined as (∀ ψ ∈ Γ, ψ.IsLC) ∧ φ.IsLC ∧ FOLProvableNoRingQ Ax (ctxImp Γ φ), so `h` already says that φ.not (hence φ), Γ and falsum are locally closed. In the Hilbert system FOLProvableNoRingQ (SubformulaCalculus.lean), `mp` has no side conditions, and every axiom rule (lem, imp_s, or_inl, or_elim, not_not_elim, absurd_imp, eqInd_refl, ...) only asks that its own formulas be locally closed. The only use of hAx in this proof chain is `FOLProvableNoRingQ.isLC hAx`, which recovers that a provable formula is locally closed. This happens in two places. (1) `FOLProvableNoRingQ.imp_trans` uses it only to get LC of φ, ψ, χ for imp_s/imp_k. Its one caller, `foldr_mp`, already has these facts from hδ, hFG, hF, hG (IsLC of an implication is built from IsLC of its parts), so foldr_mp and CtxNoRingQ.mp hold without hAx. (2) `ofFOL` uses it only to get IsLC of the conclusion before calling `foldr_const`, which needs no hAx. At every place by_contra calls ofFOL, directly or through exfalso/or_elim, that fact is known: `.lem hφ` from hφ, `.eqInd_refl IndTerm.zero_isLC` from zero_isLC, `.absurd_imp` from its closed arguments, and `horZ`/`hcomb` in or_elim from hφ, hψ, hχ. Replacing imp_trans, foldr_mp, mp and ofFOL by versions that take the needed IsLC facts explicitly, the same proof (excluded middle, then exfalso, hyp and or_elim) derives ctxImp Γ φ from h with no assumption on Ax. So the theorem holds for any Ax.

### [`Papers.arxiv_2312_00904.singlePeriod_rationalPrice_sub_mul`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2312.00904/Papers/arxiv_2312_00904/SinglePeriodStructure.lean#L427-L452) — `formal-papers-0421`

Snippet: `samples/formal-papers/formal-papers-0421.lean`

- `(hy : y ∈ G.EY)` (theorem): `hy` is not mentioned in the rest of the statement. `singlePeriodMarginalProb G ξ y` is defined (SinglePeriodStructure.lean, line 221) as `if hy : y ∈ G.EY then G.orderFlowMarginalProb ξ ⟨0, G.T_pos⟩ (fun _ ↦ ⟨y, hy⟩) else 0`. So if `y ∉ G.EY`, the hypothesis `hpos : 0 < singlePeriodMarginalProb G ξ y` reduces to `0 < 0`, a contradiction. Hence `hy` follows from `hpos`: `have hy : y ∈ G.EY := by by_contra h; rw [singlePeriodMarginalProb, dif_neg h] at hpos; exact lt_irrefl _ hpos`. The existing proof then goes through unchanged.

### [`Papers.arxiv_2408_09250.isProbDist_directPiNP_of_pos`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2408.09250/Papers/arxiv_2408_09250/DirectStationary.lean#L541-L553) — `formal-papers-0432`

Snippet: `samples/formal-papers/formal-papers-0432.lean`

- `(hN : 1 ≤ N_sat)` (theorem): `hN` is only used to apply `directNonReorderUnnorm_nonneg`. Without it, split on `N_sat`. If `1 ≤ N_sat`, the existing proof works unchanged. If `N_sat = 0`, then `hpos` is false, so the goal holds vacuously.

Why `hpos` fails when `N_sat = 0`: in `failureMatrix (q+r) 0 lam`, `min (rev j) 0 = 0`. The first branch's condition becomes `rev i = rev j`, i.e. `i = j`, and its value is `1 - ∑ over range 0 = 1`. The second branch needs `rev j < rev i ≤ rev j`, which is impossible, so it gives 0. Hence `failureMatrix (q+r) 0 lam = 1` for every `lam`, and `failureRate` never enters.

So `A = failureMatrix * stateDivPos = C`, where `C = stateDivPos (q+r) r` is a diagonal 0/1 matrix (definition in MarkovCore.lean). There are two cases:
- If `C = 0`, then `directNonReorderUnnorm = C *ᵥ _ = 0`.
- Otherwise some diagonal entry of `C` is 1. Then `1 - C` is diagonal with a zero on the diagonal, so its determinant is 0 and it is not invertible. Mathlib's nonsingular inverse is then 0 (`Matrix.nonsing_inv_apply_not_isUnit`), so `directNonReorderUnnorm = C *ᵥ (0 *ᵥ pi_q) = 0`.

In both cases `directNonReorderDuration = ∑ 0 = 0`, which contradicts `hpos : 0 < directNonReorderDuration ...`. So the theorem stays true and provable with `hN` deleted, keeping `hlam`, `hpi` and `hpos`.

### [`Papers.arxiv_2610_19990.antitone_pressure_sub_mul_ergodicMaxAverage`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2610.19990/Papers/arxiv_2610_19990/ExtremalMeasures.lean#L528-L544) — `formal-papers-0435`

Snippet: `samples/formal-papers/formal-papers-0435.lean`

- `(hf : Continuous f)` (theorem): The proof uses `hf` in only one place: `integral_le_ergodicMaxAverage hf hinv2`, i.e. `le_csSup` with the BddAbove fact `bddAbove_integral_invariantShiftMeasures`, which comes from compactness and continuity. `hvar` gives that bound directly. Take any m in `invariantProbMeasures (oneSidedMarkovShift T)`. Then `hvar 1 m hm`, rewritten with the private lemma `measureFreeEnergy_smul_eq` (which only needs `[MeasurableSpace ι]`), gives `(ksEntropy m).toReal + 1 * ∫ f dm ≤ sftTopologicalPressure T (1 • f)`. Since `ENNReal.toReal_nonneg`, we get `∫ f dm ≤ sftTopologicalPressure T (1 • f)`. So the set `(fun m ↦ ∫ f dm) '' invariantProbMeasures …` is BddAbove with upper bound `sftTopologicalPressure T (1 • f)`. Then `le_csSup this ⟨m_eq t₂, hinv2, rfl⟩` gives `∫ f d(m_eq t₂) ≤ ergodicMaxAverage T f` (the definition is `sSup` of that image, see `ergodicMaxAverage_def`). The rest of the proof is unchanged: heq2 says P(t₂ f) = h₂ + t₂ I, hle1 says h₂ + t₁ I ≤ P(t₁ f), and with I ≤ β and t₁ ≤ t₂ nlinarith/linarith gives P(t₂ f) - t₂β ≤ P(t₁ f) - t₁β. No degenerate case causes trouble: if there are no invariant measures, `hm_eq` already supplies one. `f` is still bound as its own argument, so the statement still elaborates.
- `[DiscreteTopology ι]` (variable): No term in the statement needs it: `OneSidedMarkovSpace T`, `ProbabilityMeasure`, `IsEquilibriumMeasure`, `measureFreeEnergy`, `invariantProbMeasures`, `ergodicMaxAverage` and `sftTopologicalPressure` only need `[Fintype ι]`/`[MeasurableSpace ι]`, and `Continuous f` only needs `[TopologicalSpace ι]`. In the proof it is used only inside `integral_le_ergodicMaxAverage`, via weak-* compactness of the invariant measures. That step can be replaced by the BddAbove bound from `hvar 1` described for `hf`: ∫ f dm ≤ sftTopologicalPressure T (1 • f) for every invariant m, because the KS entropy toReal is ≥ 0. Then `le_csSup` finishes, so the theorem holds and is provable under `omit [DiscreteTopology ι] in`.
- `[MeasurableSingletonClass ι]` (variable): Same argument. Nothing in the statement requires it, and the proof needs it only for `integral_le_ergodicMaxAverage` (compactness of the space of invariant probability measures in the weak-* topology). Replace that step with the bound from `hvar 1`, rewritten with `measureFreeEnergy_smul_eq` (only `[MeasurableSpace ι]` needed) and `ENNReal.toReal_nonneg`: ∫ f dm ≤ sftTopologicalPressure T (1 • f) for all invariant m. Then `le_csSup` with the definition of `ergodicMaxAverage` as `sSup` gives ∫ f d(m_eq t₂) ≤ ergodicMaxAverage T f, and the final linear arithmetic is unchanged.

### [`Papers.arxiv_2305_04144.case2_item1_sub4`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2305.04144/Papers/arxiv_2305_04144/TrigFixedALinear.lean#L224-L246) — `formal-papers-0437`

Snippet: `samples/formal-papers/formal-papers-0437.lean`

- `(hA3 : θA 3 = 0)` (theorem): The proof only uses hA3 inside the `simp only` that simplifies `case2System 0 0 σ₂ θA θB`. It is not needed there. With δ = 0, every right-hand term `δ * ...` reduces to 0 by `zero_mul`. With σ₁ = 0, the terms `θA 3 * θB 0 * 0` and `θA 3 * θB 2 * 0` (and the θA 2 terms) reduce to 0 by `mul_zero`, whatever θA 3 is. So the system becomes θA0·θB1·σ₂ = 0, θA1·θB1·σ₂ = 0, θA0·θB3·σ₂ = 0, θA1·θB3·σ₂ = 0 even without hA3. The same rcases/resolve argument then applies, using σ₂ ≠ 0 from `trigSigma2_pos hα₁β₁` and `hA01`. The second conjunct goes through `case2_delta_zero_imp_comp_zero`, which does not take hA3. So the proof works unchanged once `hA3` is removed from the simp list.
- `(hα : α ≤ α₁)` (theorem): The first conjunct never uses hα. For the second conjunct, the proof goes through `case2_delta_zero_imp_comp_zero`, which takes hα, but a direct argument avoids it. From hσ₁ and hα₁β₁ we get ω = 0: `trigSigma1_pos hα₁β₁` gives σ₁ > 0 when ω ≠ 0, which is how `omega_orthog_of_sigma1_zero` argues. With ω = 0, `trigLeftFun α β 0 θB i t` = indicator · θB i · (sin 0 if i is even, else cos 0). This is 0 for i = 0, 2 because sin 0 = 0, and it is indicator · θB i for i = 1, 3. Under the hypothesis θB 1 = θB 3 = 0, all four left factors are therefore identically 0. By `coeFn_sepIntOp_sum` (Basic.lean), `trigFourOp ... θB u` equals ∑ i, 0 * pairingQ ... = 0 almost everywhere, so `trigFourOp ... θB = 0` by Lp ext. Hence A ∘L B = A ∘L 0 = 0 for any α and β, and no relation between α and α₁ is needed. hα and hβ can each be removed, and also both together.
- `(hβ : β₁ ≤ β)` (theorem): The argument is the same as for hα. σ₁ = 0 together with α₁ < β₁ forces ω = 0. With ω = 0 and θB 1 = θB 3 = 0, every left kernel factor `trigLeftFun α β 0 θB i` is identically zero: sin 0 = 0 for even i, and θB i = 0 for odd i. So by `coeFn_sepIntOp_sum`, `trigFourOp p q α β α₁ β₁ 0 θB = 0`, and the composition with A is 0 whatever β is. The first conjunct (the iff about case2System) never uses hβ. So hβ can be deleted, and the second conjunct is proved this way instead of through `case2_delta_zero_imp_comp_zero`.

### [`Papers.arxiv_2605_23260.linearizedSirVar_gamma`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2605.23260/Papers/arxiv_2605_23260/StatisticalSIR.lean#L773-L783) — `formal-papers-0440`

Snippet: `samples/formal-papers/formal-papers-0440.lean`

- `(hM : 0 < M_eff)` (theorem): Unfolded, the left side is (M/L^2)*(1 + (L/L^2)*(M*(M+1)/M)) and the right side is (M/L^2)*(1 + (M+1)/L). If M = 0, both sides have the factor 0/L^2 = 0, so both are 0 and the identity holds. If M ≠ 0, then M*(M+1)/M = M+1 and the identity holds as before. Proof without hM: `rcases eq_or_ne M_eff 0 with rfl | hM_ne`. In the first case, `simp [linearizedSirVar]` closes the goal. In the second, keep the existing proof (`unfold`, then `field_simp`, using hL or the case split for L). Both hypotheses can be deleted at the same time.
- `(hL : 0 < L)` (theorem): If L = 0, then M/L^2 = M/0 = 0 in Lean, so both sides are 0 * (...) = 0 and the identity holds. If L ≠ 0, then L/L^2 = 1/L, and (when M ≠ 0) M*(M+1)/M = M+1, so the two sides agree; the case M = 0 is trivial. Proof: case split on L = 0 and close with `simp [linearizedSirVar]`; otherwise use the existing `field_simp` proof with L ≠ 0. This works independently of hM, so both can be deleted together.

### [`Papers.arxiv_2109_04291.funcImageFactorizationIso_unique`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2109.04291/Papers/arxiv_2109_04291/ConsequenceCategory.lean#L590-L597) — `formal-papers-0457`

Snippet: `samples/formal-papers/formal-papers-0457.lean`

- `(h : IsFuncImageFactorization q i f)` (theorem): The proof uses `h` only through `h.1`, to show that `q` is epi. That fact already follows from `h₁`. Since `iso₁` is an isomorphism, `q = q ≫ iso₁.hom ≫ iso₁.inv = funcFactorSurj f ≫ iso₁.inv` (using `Iso.hom_inv_id` and `h₁`). The file declares an instance `Epi (funcFactorSurj f)` (lines 490–493, built from `isFuncSurjection_funcFactorSurj`). An isomorphism is epi, and a composite of epis is epi (`epi_comp`). So `q` is epi, and `(cancel_epi q).mp (h₁.trans h₂.symm)` followed by `Iso.ext` finishes the proof exactly as before. Removing `h` leaves `i` unused, but `i` is only an implicit argument, so the statement still elaborates. No degenerate case is affected, because the argument does not depend on what the functors or types are.

### [`Papers.arxiv_1904_11370.integrableOn_Ioc_of_isPiecewiseContinuousOnIci`](https://github.com/google-deepmind/formal-papers-2019/blob/9274a67ceb38922703dd3db367e7e84302c83026/arxiv/1904.11370/Papers/arxiv_1904_11370/MainProperties.lean#L232-L254) — `formal-papers-0463`

Snippet: `samples/formal-papers/formal-papers-0463.lean`

- `(hβ : 0 ≤ β)` (theorem): The second conjunct (AEStronglyMeasurable v on Ioi 0) does not involve β and comes from `aestronglyMeasurable_Ioi_of_isPiecewiseContinuousOnIci hv` alone. For the first conjunct, split on β. If β < 0, then `Ioc 0 β = ∅` (`Set.Ioc_eq_empty` with ¬ 0 < β), and integrability on the empty set is Mathlib's `integrableOn_empty`. If 0 ≤ β, the existing proof works unchanged, using this case assumption where it called `isPiecewiseContinuousOnIci_iff.mp hv β hβ`. The definition of IsPiecewiseContinuousOnIci quantifies over all β ≥ 0 and puts no constraint on negative β, so nothing else depends on hβ.

### [`Papers.arxiv_2508_08267.row_tiling_remainder_eq_zero`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2508.08267/Papers/arxiv_2508_08267/MainTheorems.lean#L191-L268) — `formal-papers-0467`

Snippet: `samples/formal-papers/formal-papers-0467.lean`

- `(hb : 1 ≤ b)` (theorem): The case b = 0 holds without it. hquad becomes n * 0^2 = a^2, so a^2 = 0 and a = 0. Then a % 0 = a = 0, because Nat.mod with divisor 0 returns the dividend. Taking k = 0 gives a = 0 = 0 * 0. The proof splits on b = 0: that case closes as just described, using pow_eq_zero_iff or simp. When b ≠ 0 we have 1 ≤ b and the existing proof runs as written; it uses hb only through omega, to get 0 < b.

### [`Papers.arxiv_1710_10875.ratExtSumPrimeFactorsDiv_div_of_coprime`](https://github.com/google-deepmind/formal-papers-2017/blob/694903d867ac6dd71a1f6e1deead8a460dfb68af/arxiv/1710.10875/Papers/arxiv_1710_10875/CyclesAndExtensions.lean#L973-L982) — `formal-papers-0468`

Snippet: `samples/formal-papers/formal-papers-0468.lean`

- `(hy : 0 < y)` (theorem): The theorem stays true when y = 0. By definition (line 954), `ratExtSumPrimeFactorsDiv a q = (intExtSumPrimeFactorsOdd a q.num : ℚ) / (intExtSumPrimeFactorsOdd a q.den : ℚ)`. If y = 0, the left side is `ratExtSumPrimeFactorsDiv a ((x:ℚ)/0) = ratExtSumPrimeFactorsDiv a 0` by `div_zero`. Here `(0:ℚ).num = 0`, and `intExtSumPrimeFactorsOdd a 0 = 0` (the simp lemma `intExtSumPrimeFactorsOdd_zero`, line 885), so the left side is `0 / _ = 0`. On the right side, `((0:ℕ):ℤ) = 0`, so the denominator is `intExtSumPrimeFactorsOdd a 0 = 0`, and the whole expression is `_ / 0 = 0` by `div_zero`. Both sides are 0 for every x, so the coprimality hypothesis is not needed in this case either. New proof: `rcases Nat.eq_zero_or_pos y with rfl | hy`. In the zero case, finish with `simp [ratExtSumPrimeFactorsDiv_def]` (using `div_zero`, `Rat.num_zero`, `intExtSumPrimeFactorsOdd_zero`). In the positive case, keep the existing proof.

### [`Papers.arxiv_2607_05928.dou_zhu_radial_concentration_negConjugate`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.05928/Papers/arxiv_2607_05928/RadialConcentration.lean#L917-L931) — `formal-papers-0471`

Snippet: `samples/formal-papers/formal-papers-0471.lean`

- `(hp0 : 0 < p)` (theorem): This follows from `ht0 : 0 < t` and `htp : t < p`, since `0 < t < p` gives `0 < p` (`ht0.trans htp`). The proof only passes `hp0` on to `dou_zhu_radial_concentration`, so supplying this term there instead is enough.
- `(hp1 : p < 1)` (theorem): `IsReversedHerbstCritical n α p q'` unfolds by `rfl` to `1/p + 1/q' - 2*α/(q'*n) = 1`. From `hn`, `(n:ℝ) > 0`, and `hq'0` gives `q'*n > 0`. With `hα : n < α`, this gives `2*α/(q'*n) > 2*n/(q'*n) = 2/q'`. Then `1/p = 1 - 1/q' + 2α/(q'n) > 1 + 1/q' > 1`. Since `p > 0` (from `ht0` and `htp`, or `hp0`), this gives `p < 1`. It is a short `field_simp`/`nlinarith` step, after which the proof goes on as before. This uses `hn`, so `hp1` and `hn` cannot both be deleted together.
- `(hn : 1 ≤ n)` (theorem): If `1 ≤ n` fails then `n = 0`, so `(n:ℝ) = 0` and `2*α/(q'*0) = 0` (Lean's convention that dividing by zero gives 0). Then `hcri` reads `1/p + 1/q' = 1`. But `0 < p < 1` (`hp0`, `hp1`) gives `1/p > 1`, and `hq'0` gives `1/q' > 0`, so the sum is greater than 1, a contradiction. So the remaining hypotheses force `n ≥ 1`, and the proof can derive `hn` by case analysis on `n` and then continue unchanged. This uses `hp1`, so `hn` and `hp1` can each be deleted alone but not both.

### [`Papers.arxiv_2207_04379.natCard_depressedCubic_odd`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2207.04379/Papers/arxiv_2207_04379/OddDepressedCubic.lean#L600-L664) — `formal-papers-0472`

Snippet: `samples/formal-papers/formal-papers-0472.lean`

- `(ha : a ≠ 0)` (theorem): Only the new case a = 0 (with b ≠ 0) needs checking. The equation becomes x^3 = b, and ‖a‖^3 = 0 < ‖b‖^2. So every disjunct that requires ‖a‖^3 = ‖b‖^2 or ‖b‖^2 < ‖a‖^3 is false, and the formula reduces to: 3 if 3 ∣ v(b), p % 3 = 1 and d^((p-1)/3) = 1; 1 if 3 ∣ v(b) and p % 3 = 2; 0 otherwise. Here d = canonicalDigit b 0, the residue of unitPart b = b·p^(-v(b)), a unit, so d ≠ 0 mod p. This count is correct. If 3 ∤ v(b), there is no solution, since v(x^3) = 3v(x). If v(b) = 3k, substituting x = p^k y turns the equation into y^3 = u with u a unit. Because p ≥ 5, p ≠ 3, so Hensel's lemma puts the cube roots of u in ℤ_p^× in bijection with the cube roots of ū in 𝔽_p^×. When p ≡ 2 (mod 3), cubing is a bijection on 𝔽_p^×, giving exactly 1. When p ≡ 1 (mod 3), there are 3 roots if ū^((p-1)/3) = 1 and 0 otherwise; the file's `natCard_zmod_cube_eq` gives this count mod p. The case p % 3 = 0 cannot occur because p ≥ 5 is prime. So the statement still holds for a = 0. The proof gains one case (x^3 = b); the cases with a ≠ 0 keep the existing proof. `ha` and `hb` cannot both be removed: for a = b = 0 the formula gives 2 but the true count is 1.
- `(hb : b ≠ 0)` (theorem): Only the new case b = 0 (with a ≠ 0) needs checking. Then ‖b‖^2 = 0 < ‖a‖^3, so only the last disjuncts apply, and the formula gives 3 if Even v(a) and legendreSym p (-d) = 1 (with d = canonicalDigit a 0, the nonzero residue of the unit part of a), and 1 otherwise. The solution set of x^3 + a x = 0 is {0} together with the roots of x^2 = -a. Since -a ≠ 0, x^2 = -a has 2 roots (both nonzero, and distinct because p is odd) if -a is a square in ℚ_p, and none otherwise. For odd p, -a = p^(v(a))·(-u) is a square iff v(a) is even and -ū is a nonzero square mod p (Hensel), i.e. legendreSym p (-d) = 1. So the count is 3 or 1 exactly as the formula says. The new proof uses `natCard_sq_eq` (PadicPrelims) on x^2 = -a, plus the point x = 0. `ha` and `hb` cannot both be removed: for a = b = 0, ‖a‖^3 = ‖b‖^2 and cubicUnitDisc 0 0 = 0 (since valuation 0 = 0), so the formula gives 2, but x^3 = 0 has exactly 1 solution.

### [`Papers.arxiv_2105_01170.tensorToMat_matToTensor_structWeighted`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2105.01170/Papers/arxiv_2105_01170/Basic.lean#L1240-L1248) — `formal-papers-0473`

Snippet: `samples/formal-papers/formal-papers-0473.lean`

- `(hne : ∀ k, (S k).Nonempty)` (theorem): The proof uses `hne` only to build `IsFrobOrthonormal` through `isFrobOrthonormal_normIndicator`, which needs unit norms. The statement holds without it. In PaperLib, `normIndicator S i j = if (i,j) ∈ S then (√|S|)⁻¹ else 0`, so an empty `S k` gives `normIndicator (S k) = 0` (`normIndicator_empty`). With E k = normIndicator (S k) and A = structWeighted S A_blk = ∑ⱼ E j ⊗ₖ (√|S j| • A_blk j), the left side is ∑ₖ E k ⊗ₖ kroneckerRightContract (E k) A. For empty S k, E k = 0, so its term vanishes on both sides; in A it is also killed by the factor √0 = 0. For nonempty S k, bilinearity gives kroneckerRightContract (E k) A = ∑ⱼ ⟪E k, E j⟫ • √|S j| • A_blk j (definition `∑ i j, star (A i j) * Y (i,k) (j,l)`). For j ≠ k the inner product is 0 by `frobenius_inner_normIndicator_of_disjoint`, which needs only `Disjoint`. For j = k it is |S k| · (√|S k|)⁻² = 1. So the contraction equals √|S k| • A_blk k, and the sum gives back A. An entrywise proof also works: simp with `tensorToMat_apply`, `matToTensor_apply`, `kroneckerRightContract_apply`, `normIndicator_apply`, `structWeighted_apply`; disjointness reduces the inner sum to block k, and |S k| · (√|S k|)⁻¹ · (√|S k|)⁻¹ ... reduces to the indicator of S k times A_blk k, where for (i,j) ∈ S k (so S k is nonempty) √|S k| ≠ 0. By contrast `hdisj` is needed: S 0 = S 1 = {(0,0)} with 1×1 blocks equal to 1 gives a left side of 4 against a right side of 2.

### [`Papers.arxiv_2210_15249.edist_cycleGraph_of_three_le`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2210.15249/Papers/arxiv_2210_15249/Preliminaries.lean#L622-L639) — `formal-papers-0474`

Snippet: `samples/formal-papers/formal-papers-0474.lean`

- `(hn : 3 ≤ n)` (theorem): The equality holds for every n.

Definitions: Mathlib's `cycleGraph` is ⊥ for n = 0 and n = 1, and for n+2 it has Adj a b := a - b = 1 ∨ b - a = 1. The library defines `cycDist i j := min (j - i).val (i - j).val`.

Cases with n < 3:
- n = 0: Fin 0 is empty, so the statement is vacuous (i.elim0).
- n = 1: i = j = 0. The left side is 0 by `edist_self` and the right side is min 0 0 = 0.
- n = 2: cycleGraph 2 is the complete graph on Fin 2, since 1 - 0 = 1. If i = j, both sides are 0. If i ≠ j, then i - j = j - i = 1, so i and j are adjacent. The left side is 1 by `SimpleGraph.edist_eq_one_iff_adj` and the right side is min 1 1 = 1.

Proof without hn: split on whether 3 ≤ n. If it holds, use the existing proof. Otherwise n ∈ {0, 1, 2}; close these by `fin_cases i <;> fin_cases j` with `edist_self`, `edist_eq_one_iff_adj`/`cycleGraph_adj` and `simp [cycDist]`. The existing proof uses 3 ≤ n only for the upper bound, through `exists_walk_cycleGraph_add_nat` and `TauCeti.cycleGraph_adj_add_one`.

### [`Papers.arxiv_2508_05760.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_nonneg_of_norm_eq_one`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2508.05760/Papers/arxiv_2508_05760/DirectedSpreadTheorem.lean#L259-L291) — `formal-papers-0477`

Snippet: `samples/formal-papers/formal-papers-0477.lean`

- `(hn : 1 ≤ n)` (theorem): `hnorm : ‖A‖ = 1` implies `hn`. Under `open scoped Matrix.Norms.Elementwise`, the norm on `Matrix (Fin n) (Fin n) ℝ` is Mathlib's elementwise sup norm (`Matrix.norm_def : ‖A‖ = ‖fun i j => A i j‖` in Mathlib/Analysis/Matrix/Normed.lean). If n = 0, `Matrix (Fin 0) (Fin 0) ℝ` has only one element, so `A = 0` (`Subsingleton.elim A 0`) and `‖A‖ = 0` by `norm_zero`. That contradicts `hnorm`, so the excluded case cannot occur. Proof without the binder: first recover it with `have hn : 1 ≤ n := by rcases Nat.eq_zero_or_pos n with rfl | h; · exact absurd hnorm (by rw [Subsingleton.elim A 0, norm_zero]; norm_num); · exact h` (not checked in Lean), then keep the existing proof unchanged.

### [`Papers.arxiv_2401_10143.CompatibleRoughContext.validOn_swSdfi`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2401.10143/Papers/arxiv_2401_10143/RoughSoundness.lean#L293-L312) — `formal-papers-0482`

Snippet: `samples/formal-papers/formal-papers-0482.lean`

- `(hba : b ≠ a)` (theorem): The proof uses `hba` in only one step: the rewrite `Function.update_of_ne hba.symm` when proving `hE`. Case-split on `b = a`; the case `b ≠ a` keeps the current proof. If `b = a`, after the rewrites the goal is `∀ b₀, G.E (α a) b₀ → G.I b₀ (χ x)`. For a given `b₀`, the needed fact `(eAtom a a).Sat G.toEnrichedContext V (Function.update α a b₀) χ` unfolds by `sat_eAtom_iff` and `Function.update_self` to `G.E b₀ b₀`. This holds by `G.equivE.refl b₀` (the field `equivE : Equivalence E` of `RoughContext`). Then `hPrem.forall_obj_imp hFresh hΓ.2 hΔ b₀ hE` applies unchanged; it needs only `ObjFresh b Γ Δ`, not `b ≠ a`. It gives `φ` at `b₀`, and `rel_extent_intent` with `hΓ.1` (`x:φ` at the original valuation) gives `G.I b₀ (χ x)`. So the statement stays true and provable for `b = a`, because `E` is reflexive. (`hFresh` is needed: without it, `Γ` could contain `b:φ`, the premise would hold trivially and the conclusion would fail.)

### [`Papers.arxiv_2310_19933.deriv_twField2D_space`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2310.19933/Papers/arxiv_2310_19933/TravellingWave.lean#L135-L141) — `formal-papers-0487`

Snippet: `samples/formal-papers/formal-papers-0487.lean`

- `(hF : DifferentiableAt ℝ F (travellingWaveCoord c t x))` (theorem): By definition, travellingWaveCoord c t x = x - c * t and twField2D c F t x = F (travellingWaveCoord c t x). So twField2D c F t is definitionally fun y ↦ F (y - c * t), and the goal is deriv (fun y ↦ F (y - c * t)) x = deriv F (x - c * t). This is exactly Mathlib's `deriv_comp_sub_const` (Mathlib/Analysis/Calculus/Deriv/Shift.lean:90): `deriv (fun x ↦ f (x - a)) x = deriv f (x - a)`, which has no differentiability hypothesis. It is proved via fderiv_comp_add_left: translation is a homeomorphism, so the shifted function and F are differentiable at corresponding points simultaneously, and when neither is differentiable both derivatives are 0. Proof without hF: `show deriv (fun y ↦ F (y - c * t)) x = deriv F (x - c * t); exact deriv_comp_sub_const F (c * t) x`. Nothing else in the statement mentions hF.

### [`Papers.arxiv_2103_16763.injective_toricPolyEval_emptyTetrahedron`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2103.16763/Papers/arxiv_2103_16763/Dim4Unimodular.lean#L56-L92) — `formal-papers-0491`

Snippet: `samples/formal-papers/formal-papers-0491.lean`

- `(ht : 1 ≤ t)` (theorem): The proof uses `ht` only to derive `ht0 : t ≠ 0`. Every helper lemma it calls takes only `t ≠ 0`: `eq_emptyTetrahedronCoeff`, `toricZeroCount_emptyTetrahedron_of_exists_zero` and `toricZeroCount_emptyTetrahedron_of_ne_zero`. The bound `Nat.gcd t.natAbs (q-1) ≤ q-1` holds for every t. So the existing proof works verbatim for every t ≠ 0, including negative t. For t = 0, `IsCoprime s 0` forces s to be a unit, so s = 1 or s = -1. Monomials are evaluated as integer powers in `Fˣ`. If s = 1, the vertices are (0,0,0), (1,0,0), (0,0,1), (1,0,1), which are distinct. The polynomial a + b·x + c·z + d·x·z has degree at most 1 in each of x and z. Since q ≥ 3 gives |Fˣ| ≥ 2, its vanishing on all of (Fˣ)² forces a = b = c = d = 0, so the evaluation map is injective. If s = -1, multiplying by x turns a + b·x + c·z + d·x⁻¹·z into x(a + b·x) + (c·x + d)·z. Vanishing for at least 2 values of z, and then of x, forces a = b = c = d = 0. So the theorem holds without `ht`. The new proof splits on t = 0 (where s = ±1 by `IsCoprime s 0`, handled by the short argument above) versus t ≠ 0 (the existing proof).

### [`Papers.arxiv_2104_06542.GBMPParams.bNNReal_haarRightTime`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2104.06542/Papers/arxiv_2104_06542/HaarBasis.lean#L816-L825) — `formal-papers-0492`

Snippet: `samples/formal-papers/formal-papers-0492.lean`

- `(hn : n ≠ 0)` (theorem): `haarRightTime n` sets m := Nat.log 2 n and k := n - 2^m. If `2*k+2 ≤ 2^(m+1)` it returns `P.bInvTime (P.dyadicGrid_mem_Icc (m+1) h)`, otherwise `P.endTime`. Case n = 0: Nat.log 2 0 = 0 and k = 0 - 1 = 0 (truncated subtraction), so the guard is 2 ≤ 2, which holds. The left side is then bNNReal (bInvTime (dyadicGrid 1 2)) and the right side is dyadicGrid 1 2 (since 2*(0-1)+2 = 2). They are equal by `P.b_bInv` applied to `P.dyadicGrid_mem_Icc 1 (le_refl 2)`. In the proof, `hn` is used only for `hge : 2^log ≤ n` (via Nat.pow_log_le_self), which feeds omega for `hk2`. But hk2 holds for all n. `hlt : n < 2^(m+1)` comes from Nat.lt_pow_succ_log_self, which does not need hn. If n ≥ 2^m, then n - 2^m < 2^m. If n < 2^m, then k = 0 and 2 ≤ 2*2^m because 2^m ≥ 1. So replace `hge` by `1 ≤ 2 ^ Nat.log 2 n` (e.g. Nat.one_le_two_pow) and omega still proves hk2. The final ext/simp only step is unchanged.

### [`Papers.arxiv_2505_18633.scaledSpacetimeCutoffPow_eq_one_on_half_box`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2505.18633/Papers/arxiv_2505_18633/TestFunctions.lean#L454-L466) — `formal-papers-0501`

Snippet: `samples/formal-papers/formal-papers-0501.lean`

- `(hR : 0 < R)` (theorem): `hR` is implied by `hx` except in the case R = 0, and the statement also holds there. From `hx : ‖x‖ ≤ R / 2` and `norm_nonneg x` we get 0 ≤ R. The definitions are scaledSpacetimeCutoffPow R p' t x = (timeCutoff (t / R) * spaceCutoff (R⁻¹ • x)) ^ p'. The closing step `simp [..., timeCutoff_eq_one_of_le ht', spaceCutoff_eq_one_of_norm_le hx']` only needs `ht' : t / R ≤ 1/2` and `hx' : ‖R⁻¹ • x‖ ≤ 1/2`. Then the base is 1 * 1, and 1 ^ p' = 1 by `Real.one_rpow`. Proof of the case R = 0: Lean's junk value gives t / 0 = 0 ≤ 1/2, and 0⁻¹ = 0 gives ‖0⁻¹ • x‖ = 0 ≤ 1/2. So both auxiliary facts hold and the value is 1 (here `hx` forces x = 0 and `ht` forces t ≤ 0, but that is not even needed). Case R > 0: this is the existing proof, with the positivity of R taken from 0 ≤ R and R ≠ 0. So the new proof starts with `rcases (show 0 ≤ R by linarith [norm_nonneg x]).eq_or_lt with h | h`, handles R = 0 by `subst; simp`, and reuses the existing proof otherwise. The other hypotheses are needed. Without `ht`, a large t makes timeCutoff equal 0, and 0 ^ p' = 0 for p' ≠ 0. Without `hx`, a large ‖x‖ makes spaceCutoff equal 0 in the same way.

### [`Papers.arxiv_2109_10793.isAdmissibleControlOn_shiftedInput`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2109.10793/Papers/arxiv_2109_10793/Discretization.lean#L421-L433) — `formal-papers-0510`

Snippet: `samples/formal-papers/formal-papers-0510.lean`

- `(hτ : 0 ≤ τ)` (theorem): The conclusion is IsAdmissibleControlOn (Icc 0 τ) U (shiftedInput u t₀ τ k), i.e. MemLp _ ⊤ (volume.restrict (Icc 0 τ)) ∧ ∀ᵐ t ∂(volume.restrict (Icc 0 τ)), _ ∈ U. Proof without hτ: by_cases h : 0 ≤ τ. If 0 ≤ τ, use the existing proof. If τ < 0, then Icc 0 τ = ∅ (Set.Icc_eq_empty), so volume.restrict (Icc 0 τ) = 0 (Measure.restrict_empty). The MemLp part then follows from Mathlib's `memLp_measure_zero` (LpSeminorm/Basic.lean), and the ae part holds because `ae_zero` gives `ae 0 = ⊥` and every predicate holds eventually on ⊥. So the statement is true for every τ. The other hypothesis hk is genuinely needed: with τ = 1, N = 0, k = 0, hu only constrains u on the null set Icc t₀ t₀, but the conclusion asks that u ∈ U a.e. on [t₀, t₀+1].

### [`Papers.arxiv_2508_17743.hookImmanantPoly_of_card_lt`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2508.17743/Papers/arxiv_2508_17743/HookImmanant.lean#L437-L440) — `formal-papers-0511`

Snippet: `samples/formal-papers/formal-papers-0511.lean`

- `[Nonempty V]` (theorem): The theorem stays true without `[Nonempty V]`. The only case this binder excludes is an empty `V`. There `Fintype.card V = 0`, so `hk` gives `0 < k`. The existing lemma `hookImmanantPoly_isEmpty` (same file, line 428) says `hookImmanantPoly k M = if k ≤ 0 then ((Int.negOnePow k : ℤ) : R[X]) else 0`. Since `k ≤ 0` is false, this reduces to `0`, as claimed.

The same is visible from the definition `hookChar σ k = if card V = 0 then (if k ≤ 0 then negOnePow k else 0) else if 1 ≤ k ∧ k ≤ card V then ... else 0`: when `card V < k`, every branch gives 0, whether or not `V` is empty.

Proof without the binder: `cases isEmpty_or_nonempty V`. In the nonempty case, use the current proof. In the empty case, `rw [hookImmanantPoly_isEmpty, if_neg (by simp at hk; omega)]`, or equivalently show `¬ k ≤ 0` from `hk` together with `Fintype.card_eq_zero`.

`[DecidableEq V]` must stay, because `hookImmanantPoly` needs it to elaborate.

### [`Papers.arxiv_2606_14019.integrableOn_Ioo_rpow_neg_sub_one_mul_cdf_iff_lt`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2606.14019/Papers/arxiv_2606_14019/InverseMoment.lean#L410-L475) — `formal-papers-0524`

Snippet: `samples/formal-papers/formal-papers-0524.lean`

- `(hc : 0 < c)` (theorem): `hc` follows from `htend`. The filter 𝓝[>] 0 on ℝ is non-trivial, so `htend` gives r > 0 with cdf μ t / (c * t ^ α) ∈ Ioo (1/2) 2 for all t ∈ Ioo 0 r. This is exactly the `hev`/`hsub` step at the start of the proof, which does not use `hc`. Take t = r/2: then t ^ α > 0, and `cdf_nonneg` holds for any measure μ. If c ≤ 0, the denominator c * t ^ α is ≤ 0, so the ratio is ≤ 0 by `div_nonpos_of_nonneg_of_nonpos`. That contradicts ratio > 1/2. So 0 < c can be derived first, and the existing proof then runs unchanged. Both `hc` and `hq` can be deleted, separately or together.
- `(hq : 0 < q)` (theorem): `hq` is used only to pass through `integrableOn_Ioi_zero_rpow_neg_sub_one_mul_cdf_iff_Ioo`, which needs integrability at +∞. The statement itself is about the bounded set Ioo 0 1, and it holds for every real q.

Alternative proof: replace r by r' = min r 1. The bounds `hLower`/`hUpper` and the equivalence `hiff` never use `hq`, so they hold on Ioo 0 r', and `intervalIntegral.integrableOn_Ioo_rpow_iff` gives the step integrable on Ioo 0 r' ↔ α - q - 1 > -1 ↔ q < α.

It remains to show that integrability on Ioo 0 1 is equivalent to integrability on Ioo 0 r'. On Ico r' 1, t ^ (-q - 1) is continuous on the compact set Icc r' 1 (since r' > 0), hence integrable there. `cdf μ` is measurable (it is monotone) and lies in [0,1] for any measure μ. So the product is integrable on Ico r' 1 (bounded times integrable). Then Ioo 0 1 = Ioo 0 r' ∪ Ico r' 1 together with `integrableOn_union` gives the equivalence.

Degenerate cases: q ≤ 0 and any α are covered by this argument. (`htend` together with cdf ≤ 1 forces α ≥ 0, but that is not needed.)

### [`Papers.arxiv_2012_14081.prod_gammaPDFReal_eq_mul_gammaEntropyLikelihood`](https://github.com/google-deepmind/formal-papers-2020/blob/342492a20651e670a8f1390efded7cc0f9f37a10/arxiv/2012.14081/Papers/arxiv_2012_14081/Reparametrization.lean#L257-L280) — `formal-papers-0531`

Snippet: `samples/formal-papers/formal-papers-0531.lean`

- `(hw : 0 < w)` (theorem): The proof uses `hw` in one place only: it builds `hG : Real.Gamma w ≠ 0`, and `hG` is used only as a hint to the final `field_simp`. The rate positivity `hδ` comes from `InformationTheory.gammaRateOfEntropy_pos w h`, which needs no hypothesis because `gammaRateOfEntropy w h` is defined as `Real.exp (...)`. That positivity is what `Real.rpow_mul hδ.le` needs to rewrite δ^(w*n) as (δ^w)^n. The other rewrites need no hypothesis on `w`: `hxi` uses `hx`, `TauCeti.Probability.gammaPDFReal_of_nonneg` uses `0 ≤ x i`, and `div_pow` holds in any field. After the `simp_rw` and `rw` steps, both sides are products of (δ^w)^n / Γ(w)^n, ∏ (x i)⁻¹, ∏ x i ^ w and the same `exp` term, arranged differently. That is an identity of commutative-ring expressions with `/` read as multiplication by an inverse, so `ring` closes it without knowing that Γ(w) ≠ 0. The degenerate cases are consistent with this. If Γ(w) = 0 (w a non-positive integer) and n ≥ 1, both sides are 0 because Lean defines a / 0 = 0. If n = 0, both sides equal 1. So the statement holds for every real `w`, and the proof works without `hw` once `field_simp [hG]` is replaced by `ring`.

### [`Papers.arxiv_2512_24915.melanLowerUpperSeq_monotone`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2512.24915/Papers/arxiv_2512_24915/MonotoneIteration.lean#L722-L803) — `formal-papers-0536`

Snippet: `samples/formal-papers/formal-papers-0536.lean`

- `(hM : 0 < M)` (theorem): Implied by hN0 and hN_sigma. If M ≤ 0 then √M = 0 (Real.sqrt_eq_zero_of_nonpos), so √M * L = 0. Since melanSigma z = 3 * z ^ 3 / melanSigmaDenom z, melanSigma 0 = 0 / _ = 0, so the right side of hN_sigma is 4 * M / L ^ 3 * 0 = 0. Then N ≤ 0, contradicting hN0 : 0 < N. So the proof can recover `hM` with a short by_contra and the rest is unchanged.
- `(hL : 0 < L)` (theorem): Case on the sign of L. If L = 0 then L ^ 3 = 0 and 4 * M / 0 = 0 (div_zero), so hN_sigma gives N ≤ 0, contradicting hN0. If L < 0 then Icc 0 L = ∅ (Set.Icc_eq_empty_of_lt), and every conjunct of the conclusion holds vacuously. InOrderSector L α β u unfolds to ContDiffOn ℝ 2 u (Icc 0 L) ∧ ∀ x ∈ Icc 0 L, …, which holds by contDiffOn_empty and the empty quantifier. The remaining three conjuncts all have the form ∀ x ∈ Icc 0 L, …, so they are vacuous. If L > 0 the existing proof applies unchanged. This also works when hM is deleted as well, since no case uses hM.

### [`Papers.arxiv_2410_20977.dualFirst_infDist_succ_le`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2410.20977/Papers/arxiv_2410_20977/DualFirstAlgorithm.lean#L527-L553) — `formal-papers-0539`

Snippet: `samples/formal-papers/formal-papers-0539.lean`

- `(hnondeg : 0 < ρ ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ))` (theorem): The proof uses `hnondeg` only to get `hAM : A < M` from `contractCoeff_lt_max`. That fact feeds `hMA` and the call to `dualFirst_infDist_le_radius`. Neither is needed.

Notation: d₀ = infDist (z n) S, d₁ = infDist (z (n+1)) S, A = the min coefficient, M = the max coefficient.

Three facts are available without `hnondeg`:
- `dualFirst_dist_sq_recurrence` does not take `hnondeg`. It gives A·d₁² + μ·d₁ ≤ M·d₀².
- `contractCoeff_pos L hσ hτ hstep hL` gives 0 < A.
- `hsharp.2.1` gives 0 < μ, by the definition of `IsInfSharpLagrangian` in LagrangianSharpness.lean: `(saddlePointSet K).Nonempty ∧ 0 < μ ∧ ...`.

Step 1: (M − A)·d₀ ≤ μ in every case. If M − A > 0, it follows from the hypothesis d₀ ≤ R = μ/(M − A). If M − A ≤ 0, then (M − A)·d₀ ≤ 0 < μ because d₀ ≥ 0. This covers the junk case M − A = 0, where R = μ/0 = 0, which is exactly the excluded degenerate situation ρ = 0, L = 0, σ = τ.

Step 2: multiplying by d₀ ≥ 0 gives (M − A)·d₀² ≤ μ·d₀.

Step 3: suppose d₁ > d₀ ≥ 0. Since A > 0 and μ > 0, A·d₁² + μ·d₁ > A·d₀² + μ·d₀ ≥ A·d₀² + (M − A)·d₀² = M·d₀². This contradicts the recurrence, so d₁ ≤ d₀.

This is a short `nlinarith` argument from `hrec`, `contractCoeff_pos`, `hsharp.2.1`, `Metric.infDist_nonneg` and a case split on the sign of M − A. It needs neither `contractCoeff_lt_max` nor `dualFirst_infDist_le_radius`.

### [`Papers.arxiv_2512_09857.orthonormal_compact_op_frechet_tfae`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2512.09857/Papers/arxiv_2512_09857/OrthonormalCompactOperators.lean#L633-L661) — `formal-papers-0551`

Snippet: `samples/formal-papers/formal-papers-0551.lean`

- `(hH : ¬ FiniteDimensional ℝ H)` (theorem): The TFAE also holds when H is finite-dimensional, because all five statements are then true. Proof without hH: split on `FiniteDimensional ℝ H`. In the infinite-dimensional case, use the existing proof. In the finite-dimensional case, show each item directly.

Setup from `IsFrechetSpace`, as in the existing proof: `isUniformAddGroup`, `t2Space`, and `WithSeminorms q` (from `exists_monotone_nat`). From `hq.continuousSMul`, F is a Hausdorff topological vector space over ℝ.

(1) Mathlib's `LinearMap.continuous_of_finiteDimensional` needs `[T2Space E] [FiniteDimensional 𝕜 E]` on the domain and a topological vector space as the codomain, so T is continuous. The closed ball in finite-dimensional H is compact (H is a proper space). Its image under T is compact, hence closed in the T2 space F, so the closure equals the image and is compact.

(5) Follows from (1) by `isCompactOperator_iff_isCompact_closure_image_closedBall` (needs only `[ContinuousConstSMul]` and `[T2Space]`), the same lemma the existing proof uses.

(2) By definition, `IsOrthonormalBasisSet ℰ` includes `Orthonormal ℝ ((↑) : ℰ → H)`. An orthonormal family is linearly independent, so ℰ is finite in finite dimension. Then T '' ℰ is finite, hence closed in the T2 space F (closure is itself) and compact.

(3) An orthonormal family indexed by ℕ would be linearly independent, which is impossible in finite dimension. So the hypothesis is never satisfied and the statement holds vacuously.

(4) By definition, `IsBoundedOrthogonalSeq x` includes pairwise orthogonality. The nonzero terms are pairwise orthogonal nonzero vectors, hence linearly independent, so there are at most finrank of them. So x n = 0 for all large n, and T (x n) = 0 eventually, so it tends to 0.

Degenerate case H = 0: every item still holds by the same arguments. Since all five items hold, the TFAE holds, and hH is only needed in the infinite-dimensional branch, where it is available from the case split.

### [`Papers.arxiv_2406_01959.svrgStorm_memLp`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2406.01959/Papers/arxiv_2406_01959/SVRG/Recursion.lean#L671-L697) — `formal-papers-0552`

Snippet: `samples/formal-papers/formal-papers-0552.lean`

- `(hn : 0 < n)` (theorem): Degenerate case: if n = 0 then `idx 0 ω : Fin 0` forces Ω to be empty and the claim is trivial. More generally, svrgStormTrace (Recursion.lean:88) builds step t+1 only from step t and `idx t`, so x_t, v_t and err_t = finiteSumGrad gradf x_t - v_t all equal `G (fun k : Fin t ↦ idx k ω)` for some G on the finite type `Fin t → Fin n`. The map ω ↦ (idx k ω)_{k<t} is measurable by `measurable_pi_lambda` and `hidx_meas`, and every function on a finite type whose points are measurable is measurable (`measurable_of_finite`). So each iterate is strongly measurable and takes finitely many values, hence is bounded, and `MemLp.of_bound` under the probability measure gives L². This needs neither hn nor any other analytic hypothesis; the current proof only uses hn through `svrgStorm_norm_bounded` and `hasLipschitzGrad_finiteSumObj`.
- `(hM : 0 ≤ M)` (theorem): Used only to call `svrgStorm_norm_bounded`. The iterates at step t depend only on `idx 0 … idx (t-1)`, which take values in the finite set Fin n. So each random variable has finite range and is bounded whatever the value of M, and it is measurable because it factors through a finite type (`measurable_of_finite`). `MemLp.of_bound` under the probability measure P then gives L², with no condition on M.
- `(hα : 0 < α)` (theorem): Used only by `svrgStorm_norm_bounded`. The same finite-range argument applies: x_t, v_t and err_t are functions of the finitely many possible values of `(idx k ω)_{k<t}`. They are therefore bounded and measurable (`measurable_of_finite` composed with the measurable map `measurable_pi_lambda _ hidx_meas`), so they are in L² for the probability measure P for any α, including junk values of the rpow step size.
- `(hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))` (theorem): The proof uses hsmooth for two things: continuity of gradf (to get measurability) and Lipschitz bounds (to get boundedness). Neither is needed. Because the trace at step t depends only on idx 0..t-1 with values in the finite type Fin n, each of x_t, v_t and err_t equals `G ∘ (ω ↦ (idx k ω)_{k:Fin t})` for an arbitrary function G on the finite type `Fin t → Fin n`. Any such G is measurable / strongly measurable (`measurable_of_finite`, since the Pi type has measurable singletons) and has finite range, so it is bounded. Composing with the measurable map from `hidx_meas` gives bounded, strongly measurable functions, which are in L² by `MemLp.of_bound` under IsProbabilityMeasure P. f and L remain in the statement as unused binders, which is fine.

### [`Papers.arxiv_2412_11234.kBip_maxDegree`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2412.11234/Papers/arxiv_2412_11234/Counterexamples.lean#L614-L621) — `formal-papers-0555`

Snippet: `samples/formal-papers/formal-papers-0555.lean`

- `(hΔ : 0 < Δ)` (theorem): The statement also holds for Δ = 0. The upper bound `maxDegree ≤ Δ` comes from Mathlib's `SimpleGraph.maxDegree_le_of_forall_degree_le` (Finite.lean:512). That lemma has no nonemptiness hypothesis; it handles an empty vertex type itself. It is applied together with `kBip_degree Δ v`, which holds for every `Δ` with no positivity assumption. So that half of the proof does not use hΔ. Only the lower bound `Δ ≤ maxDegree` uses hΔ, to build the vertex `⟨0, _⟩ : Fin (2*Δ)`. Without hΔ, split on Δ: if Δ = 0, the goal is `0 ≤ maxDegree`, which is `Nat.zero_le`. If Δ = n+1, then 0 < 2*Δ, and the existing argument (`degree_le_maxDegree v₀` plus `kBip_degree`) goes through unchanged. The degenerate case checks out: `kBip 0` is the graph on `Fin 0`, whose maxDegree is 0 = Δ.

### [`Papers.arxiv_2603_18867.rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2603.18867/Papers/arxiv_2603_18867/MainIdentity.lean#L669-L705) — `formal-papers-0558`

Snippet: `samples/formal-papers/formal-papers-0558.lean`

- `(hn : 1 ≤ n)` (theorem): The only excluded case is n = 0, and there the identity holds by direct computation. Take x : Fin 1 → ℝ. By definition rectIntegral in dimension 0 is evaluation at 0 (`rectIntegral_zero`, rfl). So the LHS is vandermondeProd (0 : Fin 0 → ℝ) * iteratedDerivWithin 0 f J (sumCoord 0). Here vandermondeProd over Fin 0 is an empty product, so it is 1; `iteratedDerivWithin_zero` (Mathlib, IteratedDeriv/Defs.lean) gives f; and sumCoord over Fin 0 is an empty sum, so it is 0. Hence LHS = f 0. On the RHS, vandermondeProd x over Fin 1 is 1: PaperLib defines it as ∏ r, ∏ s ∈ filter (r < ·), (n s - n r), and the inner filter is empty. Also yNodes x 0 = sumCoord (seqVertex x 0) with seqVertex x 0 : Fin 0 → ℝ, so it is 0. And dividedDiff y f = ∑ i, f (y i) * ∏ j ∈ univ.erase i, (y i - y j)⁻¹ gives f (y 0) * 1 = f 0 for a single node. So RHS = f 0 = LHS. A proof without hn splits on n. The case n = 0 is settled by unfolding as above (rectIntegral_zero, iteratedDerivWithin_zero, dividedDiff_apply, vandermondeProd_def, yNodes, Fin.sum_univ_zero/one). For n ≥ 1 the existing proof is used unchanged; there hn only feeds yNodes_zero_lt_last for UniqueDiffOn of J. Note that hx is genuinely needed: for n = 1 with x 0 > x 1, J is empty, the LHS is 0 and the RHS is f (x 1) - f (x 0).

### [`Papers.arxiv_2302_02214.tendsto_fidelityInf_of_tendsto_L1`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2302.02214/Papers/arxiv_2302_02214/VariationalExistence.lean#L303-L323) — `formal-papers-0578`

Snippet: `samples/formal-papers/formal-papers-0578.lean`

- `[OpensMeasurableSpace E]` (variable): This instance-implicit section variable mentions only E, which is already an argument, so the theorem takes it; no `omit ... in` precedes this theorem. The theorem also takes `[BorelSpace E]`. Mathlib's instance `BorelSpace.opensMeasurable : OpensMeasurableSpace α` (Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean:184) derives it from `[BorelSpace α]`. `OpensMeasurableSpace` is a Prop-valued class (line 107). Without the separate argument, instance search finds it through BorelSpace E, and proof irrelevance means the statement and proof are unchanged. The proof works as written with `omit [OpensMeasurableSpace E] in`.

### [`Papers.arxiv_2310_16101.mixedSlope1D_of_abs_le_one`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2310.16101/Papers/arxiv_2310_16101/OneStepError1D.lean#L187-L189) — `formal-papers-0582`

Snippet: `samples/formal-papers/formal-papers-0582.lean`

- `(hi : |i| ≤ 1)` (theorem): `mixedSlope1D α h S i` is defined as `if |i| ≤ 1 then leastSquaresSlope1D α h S i else centralDiff h S i`. The two sides are also equal when |i| > 1.

**Case h ≠ 0.** The library already proves `mixedSlope1D_eq_leastSquaresSlope1D (α) {h} (hh : h ≠ 0) (S) (i)` in the same file, directly after this theorem. It gives the equation for all `i` and does not need `hi`. It uses `leastSquaresSlope1D_eq_centralDiff` (Defs.lean:382) for i ∉ {-1, 0, 1}.

**Case h = 0.** All cut-cell edges are multiples of h (`cutCellLeftEdge` is `i*h` or `(α+i-1)*h`), so every `cutCellCenter α 0 j` is 0. Then `dxR = dxL = 0`, and `leastSquaresSlope1D α 0 S i = (0 + 0)/(0 + 0) = 0`. On the other side, `centralDiff 0 S i = (2*0)⁻¹ • (S (i+1) - S (i-1)) = 0`. So both branches of the `if` equal `leastSquaresSlope1D` here too.

**Proof without `hi`.** Do `rw [mixedSlope1D_def]; split_ifs`. The first branch is `rfl`. In the second branch, split on `h = 0`. If h ≠ 0, apply `leastSquaresSlope1D_eq_centralDiff` with `omega` for the side conditions. If h = 0, `subst` it and close the goal with `simp [leastSquaresSlope1D, centralDiff, cutCellCenter, cutCellLeftEdge, cutCellRightEdge]`, which reduces both sides to 0.

### [`Papers.arxiv_2108_01368.bind_gaussianMeasKernel_eq_withDensity`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2108.01368/Papers/arxiv_2108_01368/GaussianSeparation.lean#L357-L414) — `formal-papers-0594`

Snippet: `samples/formal-papers/formal-papers-0594.lean`

- `(hm : 1 ≤ m)` (theorem): The statement also holds for m = 0, so the proof can split on m = 0 and keep the existing proof when m ≥ 1. If m = 0, EuclideanSpace ℝ (Fin 0) has a single point, so its only measurable sets are ∅ and univ. volume on it is a probability measure: EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp carries it to volume on Fin 0 → ℝ, an empty product measure, i.e. a point mass. Each gaussianMeasKernel A σ x is a probability measure (instance isMarkovKernel_gaussianMeasKernel, which holds for any σ and m), so it equals volume. Hence (P.bind κ) s = ∫⁻ x, volume s ∂P = volume s, using P univ = 1. TauCeti's multivariateGaussianPDFReal is (2π)^(-card/2) * det S^(-1/2) * exp(-⟪x-μ, S⁻¹(x-μ)⟫/2). For m = 0: card = 0 gives (2π)^0 = 1; the determinant of a 0×0 matrix is 1, so 1^(-1/2) = 1; the inner product in a zero-dimensional space is 0, so exp 0 = 1. So mixtureMeasDensity P σ A y = ∫ 1 ∂P = 1, and volume.withDensity (fun _ => ofReal 1) = volume. Both sides are volume. The other hypotheses are needed: σ = 0 with m ≥ 1 makes the density 0 (since 0^(-1/2) = 0) while the left side is a probability measure, and an infinite P makes the Bochner integral in mixtureMeasDensity the junk value 0.

### [`Papers.arxiv_2308_11734.SparseBVTree.ensureCapacityM_time_le`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2308.11734/Papers/arxiv_2308_11734/SparseBVQuery.lean#L692-L701) — `formal-papers-0602`

Snippet: `samples/formal-papers/formal-papers-0602.lean`

- `(hm : 3 ≤ m)` (theorem): hm is used only to call addTrailingZerosM_time_le. That lemma uses it only through `Occupied.rootValid hm`, to turn each child's Occupied fact into RootValid so it can recurse. The time bound itself never needs m ≥ 3. Proof without it: generalise the lemma to trees that are RootValid or Occupied, and prove time ≤ (m+1)*height by the same well-founded recursion. Leaf: time is 1 and height is 1 by definition, so 1 ≤ m+1. Empty node `node []` (reachable through Occupied only when m = 0): the list function's time on [] is 1 and the height is heightList [] + 1 = 1. Node e :: rest: both RootValid and Occupied give entries.length ≤ m, and every child is Occupied, so the induction hypothesis applies. Height is defined through heightList, a maximum over the children, so each child's height is at most height - 1. The existing addTrailingZerosListM_time then gives time ≤ len + (m+1)(height-1) ≤ m + (m+1)(height-1) ≤ (m+1)*height. Degenerate case: for m ≤ 1, RootValid rules out a node at the root (a node needs 2 ≤ len ≤ m), so the root is a leaf, and ensureCapacityM's time is at most 1 + 1 ≤ (m+1)*1 + 1. So the statement holds for every m. The hypothesis h : RootValid m l t is needed: a root with many children breaks the bound.

### [`Papers.arxiv_2103_13633.traceCodeMap_injective_of_ne_zero`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2103.13633/Papers/arxiv_2103_13633/CodeWeights.lean#L528-L552) — `formal-papers-0616`

Snippet: `samples/formal-papers/formal-papers-0616.lean`

- `[Finite E]` (theorem): Not needed to state the theorem: traceCodeMap/DefiningCoord/definingSet are defined in section CodeDefs of Defs.lean with only [Finite K] (no Finite E). It is derivable from the other hypotheses: from hs and hm, 0 < 2*s = Module.finrank K E, so Module.finite_of_finrank_pos (Mathlib/LinearAlgebra/Dimension/Free.lean:279) gives Module.Finite K E, and Module.finite_of_finite (Mathlib/RingTheory/Finiteness/Cardinality.lean:70) with [Finite K] gives Finite E. Adding `haveI : Finite E := ...` at the start, the existing proof (which uses hammingNorm_traceCodeMap_of_ne_zero_of_charTwo / _of_odd requiring Finite E) goes through unchanged. Note: [Finite E] and hs are mutually redundant — each can be deleted alone, but not both (for s = 0 and E an infinite field like 𝔽_p(t), finrank = 0 junk, definingSet is empty for c ≠ 0 and the map is not injective).
- `(hs : 0 < s)` (theorem): Implied by [Finite E] and hm: E is a finite field, hence a finite-dimensional, nontrivial K-module, so Module.finrank_pos (Mathlib/LinearAlgebra/Dimension/Finite.lean:393) gives 0 < Module.finrank K E = 2 * s, hence 0 < s by omega. Derive hs this way at the start of the proof; the rest is unchanged. This is the alternative to deleting [Finite E]; they cannot both be deleted.

### [`Papers.arxiv_2603_18080.sum_subsetSelChannel_mem_self`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2603.18080/Papers/arxiv_2603_18080/SubsetSelection.lean#L469-L486) — `formal-papers-0618`

Snippet: `samples/formal-papers/formal-papers-0618.lean`

- `(hlam : 0 ≤ lam)` (theorem): The sum equals C(d-1,s-1) · (d / (C(d,s)·D)) · lam, where D = lam·s + d − s. The right side is ssHitProb d s lam = lam·s / (d + s(lam−1)) = lam·s / D. hlam is used only through ssDenom_pos, to get D ≠ 0 for field_simp. Without it, split on whether D = 0. If D = 0, every summand is (d/(C(d,s)·0))·lam = 0, so the left side is 0, and the right side is lam·s/0 = 0 (division by zero gives 0 in Lean). If D ≠ 0, the existing proof goes through with that fact in place of hden.ne'. It also needs C(d,s) ≠ 0 (from s ≤ d, i.e. hsd plus d ≥ 1, which holds because x : Fin d exists) and the private lemma choose_one_sub_nat, d·C(d-1,s-1) = s·C(d,s), which needs only d ≥ 1 and s ≥ 1. Neither uses lam. So the identity holds for every real lam, negative values included.
- `(hs : 1 ≤ s)` (theorem): If s = 0, the type SubsetAlphabet d 0 = {S : Finset (Fin d) // S.card = 0} has only S.1 = ∅ (Finset.card_eq_zero). So `x ∈ S.1` is always false and the left side is a sum of zeros, i.e. 0. The right side is ssHitProb d 0 lam = lam·0/(d + 0) = 0. So the statement holds for s = 0. Proof without hs: case split on s = 0, close that case with simp using Finset.card_eq_zero / Finset.notMem_empty, and otherwise get 1 ≤ s and run the existing proof. This deletion can be made on its own, and it also works together with deleting hlam. hsd (s ≤ d − 1) is needed: with d = 1, s = 2, lam = 1 the left side is 0 and the right side is 2.

### [`Papers.arxiv_2407_15585.DEA.buildHull_totalLPCount_add_frame_sub_le_ehd`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2407.15585/Papers/arxiv_2407_15585/Comparison.lean#L488-L494) — `formal-papers-0628`

Snippet: `samples/formal-papers/formal-papers-0628.lean`

- `[Nonempty m]` (theorem): The instance is only used through `frame_card_sub_le_ehdStep4Count` (via `frame_card_le_ehdStep4Size` and `extremePoints_subset_ehdStep2_union_ehdStep3`). When `m` is empty the conclusion still holds, so a proof can split on `isEmpty_or_nonempty m`. If `m` is nonempty, the existing proof works unchanged.

If `m` is empty, `m → ℝ` is a subsingleton. Split on `F_hat`:
(a) `F_hat` nonempty: `(frameFinset A).card ≤ 1 ≤ F_hat.card` (`Finset.card_le_one_of_subsingleton`), so the truncated subtraction is 0. The goal becomes `T ≤ ehdTotalLPCount A A_S F_hat`, which is `buildHull_totalLPCount_le_ehdTotalLPCount hF_sub hA_S htrace`; that lemma does not assume `Nonempty`.
(b) `F_hat = ∅` and `A = ∅`: `frameFinset ∅` is a filter of `∅`, so its card is 0, and the same lemma closes the goal.
(c) `F_hat = ∅` and `A` nonempty: no such trace exists, for any `m`. `htrace.1` gives `(tr 0).barA = A \ ∅ = A ≠ ∅`, so `T ≠ 0` because `(tr T).barA = ∅`. The step at `t = 0` needs some `b ∈ A` with `barF = ∅`. The first branch of `IsBuildHullStep` needs `b ∈ freeDisposabilityHull ℝ ∅ = {z | ∃ y ∈ convexHull ℝ ∅, z ≤ y} = ∅` (`convexHull_empty`), which is false. The second branch needs `IsSlackSepDualOptimal` over an empty index family. Feasibility then puts no constraint on `β`, so `(w, β+1)` is also feasible, and optimality would give `β + 1 ≤ β`, a contradiction. So `htrace` is absurd in this case.

Hence the theorem holds without `[Nonempty m]`.

### [`Papers.arxiv_2312_12931.pfmOmega_eq_sum_oldBasisOmega`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2312.12931/Papers/arxiv_2312_12931/PFMSchauderBasis.lean#L376-L402) — `formal-papers-0630`

Snippet: `samples/formal-papers/formal-papers-0630.lean`

- `(hn : n.natAbs ≤ m)` (theorem): Without `hn`, split into two cases. If `n.natAbs ≤ m`, the existing proof applies unchanged. If `m < n.natAbs`, both sides are zero. Left side: `pfmOmega_eq_zero_of_lt` (PoissonFourierModes.lean:589, `(h : m < n.natAbs) : pfmOmega m n = 0`) gives `pfmOmega m n = 0`; that file defines `pfmOmega`, so the lemma is available here. Right side: subtraction on ℕ is truncated, so `m - n.natAbs + 1 = 0 + 1 = 1` and `range 1 = {0}`. The sum is then the single j = 0 term, whose coefficient is `(m.choose (n.natAbs + 0) : ℂ) * …`. That is 0 by `Nat.choose_eq_zero_of_lt`, since `m < n.natAbs`. The term is therefore `0 • _ = 0`; `zero_smul` applies because `holomorphicFunctionsOmega` is a ℂ-module. So the sum is 0 and `(-1)^n • 0 = 0` by `smul_zero`. The proof just adds `by_cases hn : n.natAbs ≤ m`, keeps the current argument in the first branch, and in the second branch runs `simp [pfmOmega_eq_zero_of_lt, Nat.choose_eq_zero_of_lt, …]` after reducing `m - n.natAbs` to 0.

### [`Papers.arxiv_2609_07265.FluxCrossSection.disjoint_inv_diagonal_linPart_partMatrix`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2609.07265/Papers/arxiv_2609_07265/FluxAndAltDefs.lean#L235-L252) — `formal-papers-0633`

Snippet: `samples/formal-papers/formal-papers-0633.lean`

- `(hα₀ : α₀ ∈ CS.domain)` (theorem): The disjointness holds for every α₀, even outside CS.domain, where some entries of h(α₀) = CS.toFun α₀ may be zero or negative. Under Mathlib's convention 0⁻¹ = 0, the diagonal matrix D⁻¹ = diagonal (h(α₀))⁻¹ is zero at those coordinates.

Setup: H = CS.linPart, b = CS.basePoint, and B_i is block i of P. Suppose D⁻¹(H q) = partMatrix *ᵥ t. It is enough to show t = 0, since the vector then equals partMatrix *ᵥ 0 = 0.

Assume t_i ≠ 0 for some i.

Step 1. For j ∈ B_i, `partMatrix_mulVec_apply_mem` gives h(α₀)_j⁻¹ (H q)_j = t_i ≠ 0. So h(α₀)_j ≠ 0 and (H q)_j = t_i h(α₀)_j. Hence blockProj_i (H q) = t_i blockProj_i (b + H α₀).

Step 2. The structure field `factors_linPart` (SubspaceFactorsOver: blockProj_i maps range H into range H) puts blockProj_i (H q) and blockProj_i (H α₀) in range H. Dividing by t_i, blockProj_i b ∈ range H.

Step 3. Take α ∈ CS.domain, which exists by `domain_nonempty`. Then blockProj_i h(α) = blockProj_i b + blockProj_i (H α) ∈ range H, say it equals H w.

Step 4. `isOpen_domain` gives a small ε > 0 with α + ε w ∈ domain. Then h(α + ε w) = h(α) + ε blockProj_i h(α) = (partMatrix *ᵥ (1 + ε e_i)) * h(α). This uses that the blocks are disjoint and cover Fin m. Also h(α + ε w) ∈ posFluxCone M by `mapsTo_posFluxCone`.

Step 5. The ray decomposition of this vector therefore has two witnesses: (α + ε w, 1), via `partMatrix_mulVec_one`, and (α, 1 + ε e_i). Here 1 + ε e_i ∈ PosOrthant p because ε > 0. The uniqueness in `ray_decomp` forces 1 = 1 + ε e_i, so ε = 0, a contradiction.

Hence t = 0 and the intersection is {0}. The proof uses only the structure fields of CS, not hα₀.

### [`Papers.arxiv_2302_00452.discreteFDiv_alphaDiv_half_eq_four_mul_hellinger`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2302.00452/Papers/arxiv_2302_00452/DivergenceBounds.lean#L1168-L1199) — `formal-papers-0640`

Snippet: `samples/formal-papers/formal-papers-0640.lean`

- `(hp_pos : ∀ ω, 0 < p ω)` (theorem): Key fact: alphaDivGen (1/2) u = 4 * hellingerHalfGen u for every real u (definitions in DivergenceFamilies.lean and PortfolioOptimization.lean). For u < 0 both are ⊤ and 4*⊤ = ⊤. For u = 0 the left side is 1/(1/2) = 2 and the right side is 4*((√0-1)^2/2) = 2. For u > 0, (u^(1/2) - 1 - (u-1)/2)/((1/2)(-1/2)) = 2(√u-1)^2 = 4*((√u-1)^2/2), using Real.sqrt_eq_rpow. discreteFDiv (PaperLib DivergenceDuality.lean:98) is ⊤ unless every ω with p ω = 0 has q ω = 0; otherwise it is the sum over {ω | p ω ≠ 0} of (p ω) * φ(q ω / p ω). Proof without hp_pos: if that condition fails, both sides are ⊤ (discreteFDiv_of_not_ac), and 4*⊤ = ⊤. If it holds, by hp (p ≥ 0) and hq (q ≥ 0) every summand has p ω > 0 and q ω / p ω ≥ 0, so every term is a real number. Then p*(4*h) = 4*(p*h) termwise as reals, and the real sum factors after coe_finset_sum_ereal. hp_pos is only needed for the route through discreteFDiv_of_pos and the Amari formula.
- `(hp : IsProbDist p)` (theorem): With hp_pos and hq, discreteFDiv_of_pos rewrites both sides as sums over all ω of (p ω) * φ(q ω / p ω). Here p ω > 0 and u = q ω / p ω ≥ 0, so each term is a real number. By the pointwise identity alphaDivGen (1/2) u = 4 * hellingerHalfGen u for u ≥ 0 (u = 0: 2 = 4*(1/2); u > 0: 2(√u-1)^2 = 4*((√u-1)^2/2)), each left term equals 4 times the matching right term. Summing gives the equation without ever using ∑ p = 1. The original proof uses hp only to rewrite ∑ p = 1 after going through the Amari formula; that step cancels anyway in the direct term-by-term argument. Nonnegativity of p is not needed because hp_pos supplies it.
- `(hq : IsProbDist q)` (theorem): With hp_pos, discreteFDiv_of_pos gives LHS = ∑ (p ω) * alphaDivGen (1/2) (q ω / p ω) and RHS = 4 * ∑ (p ω) * hellingerHalfGen (q ω / p ω). The pointwise identity alphaDivGen (1/2) u = 4 * hellingerHalfGen u holds for every real u (u < 0: ⊤ = 4*⊤; u = 0: 2 = 4*(1/2); u > 0: 2(√u-1)^2 = 4*(√u-1)^2/2). If some q ω < 0, that summand is p ω * ⊤ = ⊤ on both sides (p ω > 0). All other summands are finite and nonnegative, since hellingerHalfGen ≥ 0 off the negative axis. So both sums are ⊤ and 4*⊤ = ⊤. Otherwise all summands are finite reals and the equality is the real identity summed. So neither q ≥ 0 nor ∑ q = 1 is needed. The original proof uses ∑ q = 1 only because it goes through the Amari closed form.

### [`Papers.arxiv_2604_10467.linearExtremalNumber_crown_le_of_attains`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2604.10467/Papers/arxiv_2604_10467/CrownBound.lean#L469-L482) — `formal-papers-0649`

Snippet: `samples/formal-papers/formal-papers-0649.lean`

- `(hk1 : 1 ≤ k)` (theorem): The only case `hk1` excludes is k = 0. In that case `crownHypergraph r 0 hr hk` lives on `CrownVertex r 0 = Fin r ⊕ Fin 0 × Fin (r-1)`, and its only edge is `crownBaseEdge r 0` (the leaf edges are indexed by the empty `Fin 0`), which has r vertices (`card_crownBaseEdge`). `Embeds` is `∃ f, Injective f ∧ IsHom`, where `IsHom` (TauCeti Hypergraph/Basic.lean) means `∀ e ∈ F.edges, e.image f ∈ H.edges`. Suppose H had an edge e'. It has exactly r vertices (`H.edge_card`), so a bijection Fin r ≃ e', extended trivially on the empty right summand, is an injective map sending the base edge onto e'. Then the crown embeds in H, contradicting `hfree`. So `H.edges = ∅`, and by `hatt` the left side is `(0 : ℝ)`. The right side is a product of nonnegative casts of naturals divided by `(r : ℝ)` with r ≥ 2, so it is ≥ 0 (`positivity`). Proof: split on k = 0. If k = 0, use the argument above. Otherwise 1 ≤ k and the existing proof via `card_edges_le_crown_bound hr hk1 hk hH hfree` applies unchanged.

### [`Papers.arxiv_2608_28332.isBounded_neg_div_log_abs_indepCountTorus_sub_pow_nonExceptional`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2608.28332/Papers/arxiv_2608_28332/Summary.lean#L126-L139) — `formal-papers-0679`

Snippet: `samples/formal-papers/formal-papers-0679.lean`

- `(hd : 1 ≤ d)` (theorem): Split on d. If d ≥ 1, the existing proof works unchanged. If d = 0: for every n ≥ 1, `two_le_indepCountTorus` (Defs.lean:238, whose only hypothesis is 1 ≤ n) gives 2 ≤ indepCountTorus 0 n. `indepCountTorus_le_two_pow` (Defs.lean:247, no hypotheses) gives indepCountTorus 0 n ≤ 2^(n^0) = 2. Hence indepCountTorus 0 n = 2. Also (n:ℝ)^0 = 1 and n^0 = 1, so on the set {n | 1 ≤ n ∧ n ∉ exceptionalSet 0} the function is the constant -(1/1) * Real.log |2 - hardCoreConst 0|. Its image is therefore contained in a singleton, and a singleton is bounded (Bornology.isBounded_singleton.subset). The statement does not need hd to elaborate. hd is used only inside the helper lemma, for hardCoreConst_pos and hardCoreConst_le_two, and the d = 0 case does not need those bounds.

### [`Papers.arxiv_2306_12644.isClosed_dispatchCVaRFeasibleSet`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2306.12644/Papers/arxiv_2306_12644/VariationalGame.lean#L737-L753) — `formal-papers-0684`

Snippet: `samples/formal-papers/formal-papers-0684.lean`

- `(hnS : 0 < M.nS)` (theorem): The only use of hnS is to call `isClosed_setOf_exists_isCVaRRepaired`. If `M.nS = 0`, the sum over `Fin 0` is 0 and `0 / 0 = 0`. Each `IsCVaRRepaired` constraint then becomes `0 ≤ -η_i - ε_i⁻¹ * (ν * l_i)` together with `‖toLp ⊤ (dt • rup i)‖ ≤ l_i`; the `∀ s` conditions are vacuous. Taking `l_i = ‖…‖` and `η_i = -ε_i⁻¹ * ν * l_i` satisfies them for every `rup`, so `S = univ`. Proof without hnS: split on `M.nS = 0`. In that case `S = univ`, so `L ⁻¹' S = univ` and the result is `isClosed_dispatchFeasibleSet M` intersected with `univ`. Otherwise use the existing proof with `Nat.pos_of_ne_zero`.
- `(hnu : 0 ≤ M.nu)` (theorem): If `M.nu < 0` (with `heps` kept, so `ε_i⁻¹ > 0`), `S = univ`. For any `rup`, take `η_i = 0` and `W_i s = max (L_s) 0`, where `L_s = dt * Σ_t samples s t * rup i t - rFupMax`; this satisfies the second and third constraints. Then take `l_i = max ‖toLp ⊤ (dt • rup i)‖ ((Σ_s W_i s / nS) / (-ν))`. This gives `ν * l_i + Σ W / nS ≤ 0`, so `0 ≤ -0 - ε⁻¹ * (…)` holds, and the norm constraint holds as well. Proof without hnu: split on the sign of `M.nu`. When it is negative, `S = univ` and the result follows from `isClosed_dispatchFeasibleSet`; otherwise use the existing proof.
- `(heps : ∀ i : Fin M.nMG, epsInd i ∈ Set.Ioc (0 : ℝ) 1)` (theorem): The components of `c` separate by `i`, so `S = ⋂ i, S_i`, where `S_i` is the set of `rup` admitting some `(η, l, W)` that satisfies the `i`-th block. Then `S_i = univ` for each `i` with `ε_i ∉ (0,1]`. If `ε_i ≤ 0`, then `ε_i⁻¹ ≤ 0` (since `0⁻¹ = 0`). Take `η = 0`, `l = ‖…‖` and `W_s = max (L_s) 0`; then `-ε⁻¹ * (ν l + ΣW/nS) ≥ 0`, using `ν ≥ 0`, `l ≥ 0` and `W ≥ 0`. If `ε_i > 1`, then `a = ε_i⁻¹ ∈ (0,1)`. Take `η = -T`, `W_s = max (L_s + T) 0` and `l = ‖…‖`. For `T ≥ -min L` the condition reads `(1 - a) T ≥ a (ν l + mean L)`, which holds for `T` large (using `nS > 0`). For `ε_i ∈ (0,1]`, the existing breakpoint argument shows `S_i` is closed: the proof of `exists_isCVaRRepaired_iff_breakpoints` and of `isClosed_setOf_exists_isCVaRRepaired` uses `heps i` only for that same `i`. So `S` is a finite intersection of closed sets and the theorem holds without heps. This hypothesis needs the most extra work of the three, because the existing lemma must be redone per index.

### [`Papers.arxiv_2405_10698.dimlessMFPT2_length`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2405.10698/Papers/arxiv_2405_10698/MFPTAndStopStart.lean#L185-L192) — `formal-papers-0696`

Snippet: `samples/formal-papers/formal-papers-0696.lean`

- `(hℓ : ℓ ≠ 0)` (theorem): By `dimlessMFPT2_def`, the value is `(ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1))) * (...)`. If ℓ = 0, the numerator `ℓ * (1 - δ)` is 0, so the first factor is `0 / _ = 0` and the whole product is 0, regardless of junk values like `0/0` inside the bracket. Proof: `by_cases hℓ : ℓ = 0`; in that case `subst hℓ; simp [dimlessMFPT2_def]` (zero_mul, zero_div, zero_mul); otherwise use the existing proof. Removable together with hδ1 as well.
- `(hδ1 : 1 - δ ≠ 0)` (theorem): If 1 - δ = 0, the prefactor `ℓ * (1 - δ) / (κ ^ 2 * (Real.exp κ - 1))` becomes `ℓ * 0 / _ = 0`, so `dimlessMFPT2 ℓ κ δ ℓ = 0 * (...) = 0`; the other occurrences of `1 - δ` inside the bracket do not matter. Proof: `by_cases h : 1 - δ = 0`; in that case `rw [dimlessMFPT2_def, h]; simp` (mul_zero, zero_div, zero_mul); otherwise use the existing proof. Removable together with hℓ as well.

### [`Papers.arxiv_2402_16426.gelfandShilov_remarkWeight_bound`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2402.16426/Papers/arxiv_2402_16426/PaleyWiener.lean#L770-L783) — `formal-papers-0714`

Snippet: `samples/formal-papers/formal-papers-0714.lean`

- `(hC : 0 < C)` (theorem): The statement stays true without `hC`. Split on the sign of C.

**Case C < 0.** Specialise `hbd` to k = 0, q = 0. It gives 0 ≤ ‖φ x‖ ≤ C · 1 · 1 · remarkWeight s τ σ 0 0. The weight is positive by `remarkWeight_pos`, so the right-hand side is negative, a contradiction. The goal follows by `exfalso`.

**Case 0 ≤ C.** The key lemma `gelfandShilov_mul_pow_iteratedDeriv_bound_at_explicit` (line 444) only asks for `hC : 0 ≤ C`. It needs nothing else that depends on `hC`: `hA`, `hB`, γ > 0 and θ = 1 − s ≤ 1 (from `hs0`), and `hcond hs0 hs1` from `remarkWeight_satisfies_cond hτ hσ`. It bounds the left-hand side by C · A₁^k · B₁^q · w, with A₁ = A·exp(γ/(AB)) > 0 and B₁ = B·exp(γ/(AB)) > 0. Take C₁ = max C 1 > 0. Since A₁^k · B₁^q · w ≥ 0, we have C · A₁^k · B₁^q · w ≤ C₁ · A₁^k · B₁^q · w.

The existing proof applies the uniform theorem, which takes `0 < C`. Instead, the cases above apply the explicit lemma directly, exactly as `gelfandShilov_remarkWeight_bound_uniform` does at line 767.
- `(hs1 : s ≤ 1)` (theorem): The statement stays true for s > 1, so `hs1` can be deleted on its own. The only step that uses s ≤ 1 is the Remark 3.6 condition (`remarkWeight_satisfies_cond`) with θ = 1 − s.

**Case s ≤ 1.** Use the existing proof.

**Case s > 1.** Apply `gelfandShilov_mul_pow_iteratedDeriv_bound_at_explicit` with θ = 0 (which is ≤ 1), the γ from `remarkWeight_satisfies_cond hτ hσ`, m = remarkWeight s τ σ, `remarkWeight_pos`, `hA`, `hB` and `hC.le`. The condition still has to be checked. For k, q ≥ 1, write k! = k · (k−1)!, so (k!)^s = k^s · ((k−1)!)^s (`Real.mul_rpow`). The left-hand side then factors, as in `hlhs_eq`, into

k^{1−s} · q · M_{q−1}/M_q.

- Since k ≥ 1 and 1 − s < 0, k^{1−s} ≤ 1 (`Real.rpow_le_one_of_one_le_of_nonpos`).
- q · M_{q−1}/M_q ≤ γ. This is the bound `hq_ratio_bound` inside the proof of `remarkWeight_satisfies_cond`. That bound depends only on τ, σ and q (via `extendedGevreyM_ratio_le hτ hσ hq`), not on s.

So the left-hand side is ≤ γ = γ · (k+q)^0, which is the condition with θ = 0. The rest of the proof is unchanged.

`hs0` is still needed in the case s ≤ 1, for θ = 1 − s ≤ 1.

### [`Papers.arxiv_2303_15073.eq_zero_of_extremePoint_active_quad_eq_zero`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2303.15073/Papers/arxiv_2303_15073/Duality.lean#L114-L187) — `formal-papers-0718`

Snippet: `samples/formal-papers/formal-papers-0718.lean`

- `[Finite p]` (theorem): **The statement elaborates without it.** `qpFeasible` (Defs.lean:406) is `{x | Gᵀ *ᵥ x ≤ g ∧ Hᵀ *ᵥ x = h}`. Its `mulVec` only sums over `n`. The products `Hᵀ * W.toMatrix` and `Gᵀ * W.toMatrix * G` also only sum over `n`, and `activeIneq` only needs `[Fintype n]`. So nothing in the statement depends on `p` being finite.

**Why it stays true for infinite `p`.** The columns `H_k` span a subspace of the finite-dimensional space ℝⁿ. That subspace is already spanned by finitely many columns, indexed by some finite `K ⊆ p`. Every `H_k` is a combination `Σ_{j∈K} c_j H_j`. If `x` satisfies `H_jᵀ x = h_j` for all `j ∈ K`, then `H_kᵀ x = Σ c_j h_j = Σ c_j H_jᵀ v = H_kᵀ v = h_k`, using that `v` is feasible. So `qpFeasible G g H h = qpFeasible G g (H restricted to K) (h restricted to K)`. Restriction keeps both the extreme-point hypothesis `hv` and the active set. `hHW` gives `H_Kᵀ * W = 0`, and `hGW` is unchanged. The theorem with the finite index type `K` (exactly the current statement) then gives `W = 0`.

**A direct proof also works.** Only `Finite m` is needed to show that an extreme point has trivial joint kernel `{d | G_iᵀ d = 0 for active i, Hᵀ d = 0}`: perturb `v` by `±εd`, where ε is small because there are finitely many inactive inequalities. So the span of the active `G` columns and all `H` columns is ℝⁿ. Since `W` is symmetric and `W H_k = 0`, the bilinear form `uᵀ W u'` vanishes on all pairs of generators, so `W = 0`.

**Degenerate cases.** If `p` is empty there are no equality constraints and the argument is unchanged. If `m` or `n` is empty, the conclusion is trivial or handled as before.

**By contrast, `[Finite m]` is genuinely needed.** Take the unit disk as the intersection of infinitely many tangent half-planes: a boundary point has only one active constraint, so a nonzero `W` with `W₁₁ = 0` is a counterexample.

### [`Papers.arxiv_2603_09923.witness_optEMAM_zero_noise_rate`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2603.09923/Papers/arxiv_2603_09923/Witnesses.lean#L540-L554) — `formal-papers-0728`

Snippet: `samples/formal-papers/formal-papers-0728.lean`

- `(hT : 1 ≤ T)` (theorem): The only excluded case is T = 0, and there the inequality is 0 ≤ 0. Left side: the integrand is (0:ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 0, … . The sum is over an empty set and (0:ℝ)⁻¹ = 0 anyway, so the integrand is zero for every ω. Its integral is 0 against any measure (integral_zero), so it does not matter that witnessMeasure 0 is not a probability measure; witnessMeasure is defined for every T. Right side: the last factor is (0:ℝ)^(-(1/2:ℝ)) * Real.log (Real.exp 1 + 0)^2. Since the exponent is nonzero, Real.zero_rpow gives 0^(-(1/2)) = 0, so the right side is 0. Proof without hT: split on T = 0. If T = 0, substitute and close with simp [Real.zero_rpow]. Otherwise recover 1 ≤ T from Nat.one_le_iff_ne_zero and run the existing proof unchanged.

### [`Papers.arxiv_2110_12366.hasDerivAt_inner_mean_homogSphereSol`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2110.12366/Papers/arxiv_2110_12366/ContinuousSphere.lean#L188-L202) — `formal-papers-0734`

Snippet: `samples/formal-papers/formal-papers-0734.lean`

- `(hy₀ : ∀ k, ‖y k 0‖ = 1)` (theorem): The derivative formula is an algebraic identity that holds whatever the norms are, so the unit-norm initial condition is not needed.

**What the solution hypothesis gives.** `IsContinuousLoheSphereSol (fun _ ↦ 0) κ y` provides, for every `t > 0`, `HasDerivAt (y i) (toEuclideanLin 0 (y i t) + κ • sphereTangentProj (y i t) m) t`. Here `m = sphereMean (fun k ↦ y k t)`, and by definition `sphereTangentProj x v = v - ⟪x, v⟫ • x`. With Ω = 0 this simplifies to `y_i' = κ (m - ⟪y_i, m⟫ y_i)`.

**The algebra.** By the product rule for the inner product:
- d/dt ⟪y_i, y_j⟫ = ⟪y_i', y_j⟫ + ⟪y_i, y_j'⟫
- = κ(⟪m, y_j⟫ - ⟪y_i, m⟫⟪y_i, y_j⟫) + κ(⟪y_i, m⟫ - ⟪y_j, m⟫⟪y_i, y_j⟫)
- = κ ⟪y_i + y_j, m⟫ (1 - ⟪y_i, y_j⟫).

This is a ring identity once the inner products are expanded. No norm appears, and ⟪y_i, y_i⟫ = 1 is never used.

**Where `hy₀` is used now.** Only through the helper `hasDerivAt_inner_homogSphereSol`. There it serves to build `hnorm : ∀ k, ‖y k t‖ = 1`, which that proof never uses afterwards. The rest of that proof is `hi.inner ℝ hj`, then `congr_deriv` closed by `simp only [sphereTangentProj_def, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_left, conj_trivial]`, `real_inner_comm` and `ring`, none of which uses `hnorm`.

**Proof without it.** Copy that helper's proof with the `hnorm` line removed (or drop `hy₀` from the helper too). Then, as in the current proof, rewrite the function with `inner_mean_eq_avg'`, sum with `HasDerivAt.fun_sum`, and finish with `const_mul (N : ℝ)⁻¹`. This still needs `hy` and `ht : 0 < t`, since the derivative is only given for t > 0.

**Degenerate cases.** When N = 0 both sides are 0, because the sum is empty and the mean is 0•0 = 0, so the derivative of a constant function is 0. The identity holds for every d and every κ.

### [`Papers.arxiv_2401_07834.universalSubgroupD_le_universalMaximalM`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2401.07834/Papers/arxiv_2401_07834/UniversalGroup.lean#L685-L688) — `formal-papers-0748`

Snippet: `samples/formal-papers/formal-papers-0748.lean`

- `(hm : 2 ≤ m)` (theorem): By definition (UniversalGroupBase.lean), universalSubgroupD p m = Subgroup.zpowers (uGenD p m), with uGenD p m = uGenA p m ⟨0,_⟩ ^ (p^(m-1)) * uGenA p m ⟨p-1,_⟩ ^ (p^(m-2)). Also uGenA p m i = SemidirectProduct.inl (wGenA p m i), and universalMaximalM p m = Subgroup.zpowers (uGenB p m ^ p) ⊔ SemidirectProduct.inl.range. So uGenD p m = inl (wGenA .. ^ .. * wGenA .. ^ ..) ∈ inl.range ≤ universalMaximalM p m for every m. The cases m = 0 and m = 1 only change the exponents (truncated subtraction), so the argument is unchanged. Proof without hm: rw [universalSubgroupD_def, Subgroup.zpowers_le, uGenD_def, uGenA_def, uGenA_def, ← map_pow, ← map_pow, ← map_mul]; exact le_sup_right (MonoidHom.mem_range_self _ _). This replaces the route through the Frattini subgroup, which is where hm was used.

### [`Papers.arxiv_2508_16344.natCard_symplecticSelfOrthogonal_finrank_eq_of_field`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2508.16344/Papers/arxiv_2508_16344/SymplecticEnumeration.lean#L558-L569) — `formal-papers-0754`

Snippet: `samples/formal-papers/formal-papers-0754.lean`

- `[Finite F]` (theorem): Without `[Finite F]` the statement still holds. If F is infinite, `Nat.card F = 0`, and in ℕ `0 ^ n - 1 = 0` for every n. For k = 0 both products are empty, so RHS = 1/1 = 1; LHS = 1 because ⊥ is the unique finrank-0 subspace and it is self-orthogonal. For k ≥ 1 the i = 0 numerator factor is `0^(2m) - 1 = 0`, so RHS = 0/… = 0. LHS: `IsSymplecticSelfOrthogonal C` is `C ≤ symplecticDual C`, the orthogonal complement for the standard form `symplecticDot`, which is nondegenerate (`nondegenerate_symplecticBilin`). If k > m, then finrank C + finrank C^⊥ = 2m together with C ≤ C^⊥ forces k ≤ m, so the set is empty and has card 0. If 1 ≤ k ≤ m, fix a k-dim subspace A of F^m and let W_t = {x | sympLeft x ∈ A, sympRight x = t • sympLeft x} for t ∈ F. Each W_t has dimension k and is isotropic, since Σ(a_i·t·b_i − t·a_i·b_i) = 0. Different t give different W_t, so the set is infinite and Nat.card = 0. Both sides agree in every case. The proof would split on `Finite F`: the finite branch keeps the current argument, and the infinite branch is the argument above. The existing proof uses Finite only via `natCard_..._isotropicSubspaceCount_of_field` and `Finite.one_lt_card`, neither of which is needed in the infinite branch. No ready-made lemma for the infinite case was found, so it needs its own proof.

### [`Papers.arxiv_2312_13800.rieszCapacity_pos_graphOn_of_diffKernelEnergyCapacity_pos`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2312.13800/Papers/arxiv_2312_13800/GraphKernelBounds.lean#L325-L337) — `formal-papers-0757`

Snippet: `samples/formal-papers/formal-papers-0757.lean`

- `(hf : Measurable f)` (theorem): In the proof of `lemma_converted_kernel_graph_of_stationary` (through which this theorem goes), `hf` is used only in `hanal` (line 301). That step proves the shifted graph is an AnalyticSet so `MeasureTheory.ofReal_le_dimH_of_rieszCapacity_pos` can be applied. The first conclusion (`hid`, `hae_fin`, `hcap` in that proof) never uses `hf`: shift measurability comes from `hX_unc`, `hμ_ge0` uses `ae_iff` and `hT0` (valid for any set), and `hmap` uses `MeasurableEmbedding.map_apply` (valid for any set). The second conclusion follows from the first with no analyticity: by `rieszCapacity_pos_iff_exists_probabilityMeasure` there is a probability measure ν with ν Aᶜ = 0 and rieszKernelEnergy ν β < ⊤. `MeasureTheory.ofReal_le_dimH_of_rieszEnergy_lt_top` (PaperLib RieszEnergy.lean:903) takes 0 ≤ s, a finite measure with μ univ ≠ 0, μ Fᶜ = 0 for an arbitrary set F, and rieszEnergy s μ < ⊤, and gives ofReal s ≤ dimH F. Here `rieszEnergy s μ` is definitionally `∫⁻∫⁻ edist^(-s)`, the same as `rieszKernelEnergy μ s`. If β < 0, ofReal β = 0 and the bound is trivial. So the statement holds and can be proved without `hf` (also jointly with `hT`).
- `(hT : MeasurableSet T)` (theorem): Same argument as for `hf`. `hT` is used only in `hanal` (`analyticSet_graphOn_of_measurable ((hX_path ω).add hf) hT`) to obtain analyticity for the dimension bound. The a.s. positive-capacity conclusion is proved without it: the energy identity, `ae_iff`, and `MeasurableEmbedding.map_apply` work for arbitrary sets T. The dimension conclusion then follows from positive capacity by `MeasureTheory.ofReal_le_dimH_of_rieszEnergy_lt_top`, which takes an arbitrary set F with μ Fᶜ = 0. For β < 0 the bound is trivial because ofReal β = 0. So `hT` can be deleted, alone or together with `hf`.

### [`Papers.arxiv_2406_17597.ae_isSkewPermInvariant_multivariateGaussian`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2406.17597/Papers/arxiv_2406_17597/SkewCovariance.lean#L440-L451) — `formal-papers-0758`

Snippet: `samples/formal-papers/formal-papers-0758.lean`

- `(hEven : Even (permOrder P))` (theorem): Keep hP, so K = orderOf P ≥ 1 (`one_le_permOrder`). If K is even, the current proof applies. If K is odd, the covariance Σ = K⁻¹ • ∑_{k=1}^K (-1)^k P^k is not positive semidefinite when ι is nonempty. Each P^k is a permutation matrix, so P^k *ᵥ 1 = 1, and Σ *ᵥ 1 = K⁻¹(∑_{k=1}^K (-1)^k)·1 = -(1/K)·1. Then 1 ⬝ᵥ Σ *ᵥ 1 = -card ι / K < 0, which contradicts positive semidefiniteness. Mathlib's `multivariateGaussian_of_not_posSemidef` then gives multivariateGaussian w₀ Σ = dirac w₀, and the a.e. statement reduces to IsSkewPermInvariant P w₀, which is hw₀. If ι is empty, every vector satisfies P *ᵥ w = -w, so the conclusion is trivial. So the proof splits on the parity of K: the even case keeps the current proof, and the odd case uses the Dirac collapse. hEven and hP can each be deleted on its own, but I have not shown that both can be deleted together.
- `(hP : P.IsPermutationMatrix)` (theorem): Keep hEven, so K = orderOf P is even. Case K = 0 (P has infinite order): Σ = (0:ℝ)⁻¹ • (sum over the empty range Icc 1 0) = 0. Since CFC.sqrt 0 = 0, multivariateGaussian w₀ 0 is the image of a probability measure under a constant map, i.e. dirac w₀, and hw₀ gives the conclusion. Case K ≥ 2 even: P^K = 1 (`pow_orderOf_eq_one`). Then P * Σ = K⁻¹ ∑_{k=1}^K (-1)^k P^{k+1}. Reindexing and using P^{K+1} = P with (-1)^{K+1} = -1 = (-1)^1 gives P * Σ = -Σ; this is the identity `mul_skewPermCovMatrix`, which only uses P^K = 1 and K even. So every vector in the range of Σ is skew-invariant. If Σ is positive semidefinite, TauCeti's `ae_mem_affineRange_multivariateGaussian` gives w ∈ w₀ + range Σ for almost every w, and then P(w₀ + Σx) = -w₀ - Σx = -(w₀ + Σx). If Σ is not positive semidefinite, `multivariateGaussian_of_not_posSemidef` gives dirac w₀ and hw₀ finishes. So the statement holds for every P whose order is even. As noted for hEven, the two can each be deleted, but I have not shown both can be deleted together.

### [`Papers.arxiv_2412_02080.wWeight_mul_le`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2412.02080/Papers/arxiv_2412_02080/MultiBlockGcd.lean#L48-L83) — `formal-papers-0789`

Snippet: `samples/formal-papers/formal-papers-0789.lean`

- `(hd : d ≠ 0)` (theorem): `wWeight` is defined in BlockProd.lean as `if n = 0 then 0 else n.factorization.prod fun _ k ↦ k.factorial`, so `wWeight 0 = 0` (lemma `wWeight_zero`, rfl, @[simp]). If d = 0, the left side is `0 * wWeight n = 0`, and `0 ≤ wWeight (0 * n)` holds in ℕ (`Nat.zero_le`). New proof: `by_cases hd : d = 0` then `simp [hd]`; otherwise run the existing proof. This can be done together with removing hn.
- `(hn : n ≠ 0)` (theorem): Symmetric to hd. If n = 0, `wWeight n = wWeight 0 = 0` by definition (`wWeight_zero`), so the left side is `wWeight d * 0 = 0 ≤ wWeight (d * 0)` by `Nat.zero_le`. New proof: case split on `n = 0` and close that case with `simp [hn]`; the nonzero case uses the existing proof. Both hd and hn can be dropped at the same time.

### [`Papers.arxiv_2208_07840.posSemidef_spatialCorrelationMatrix`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2208.07840/Papers/arxiv_2208_07840/SystemModel.lean#L402-L419) — `formal-papers-0790`

Snippet: `samples/formal-papers/formal-papers-0790.lean`

- `(hlam : 0 < lam)` (theorem): Each entry is `Real.sinc (2π·sqrt(...) / lam)` (spatialCorrelationEntry, SystemModel.lean line 138). If lam < 0: since a / lam = -(a / (-lam)) and Mathlib's `Real.sinc_neg : sinc (-x) = sinc x` (Sinc.lean line 53) makes sinc even, the matrix for lam equals the matrix for -lam > 0, which the existing proof shows is PSD. If lam = 0: by the junk value a / 0 = 0 every entry is `Real.sinc 0 = 1` (`Real.sinc_zero`), so the matrix is the all-ones matrix J. J is Hermitian (real and symmetric), and star x ⬝ᵥ (J *ᵥ x) = (∑ i, x i)^2 ≥ 0, so J is PSD (N = 0 is trivial). So the statement holds for every real lam. Proof: case split with lt_trichotomy; use the current proof for lam > 0, reduce lam < 0 to -lam via Real.sinc_neg, and settle lam = 0 directly as the all-ones matrix.

### [`Papers.arxiv_0803_0433.covariance_comp_coord_nonneg_of_isUnconditional`](https://github.com/google-deepmind/formal-papers-2008/blob/f350ee0841943bc3517626f0c3b6fc75730b0f26/arxiv/0803.0433/Papers/arxiv_0803_0433/GeneralFormula.lean#L755-L777) — `formal-papers-0791`

Snippet: `samples/formal-papers/formal-papers-0791.lean`

- `(hij : i ≠ j)` (theorem): The proof uses `hij` only to call `covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos`, which needs i ≠ j. The statement also holds when i = j. Proof: if i ≠ j, keep the existing proof. If i = j, the hypotheses `hunc` and `hmass` are not needed, and the claim is Chebyshev's association inequality (two functions that both increase with the same quantity have nonnegative covariance).

Setup. `IsCenteredSymmetricConvexBody K` (PaperLib MinkowskiNorm.lean:85) says K is convex, closed and bounded, with 0 ∈ interior K. So 0 < volume K < ∞, and `uniformBodyMeasure K = (volume K)⁻¹ • volume.restrict K` is a probability measure.

Integrability. Put F x = f (x i) and G x = g (x i). Both are in L² by `memLp_two_comp_coord_of_even_monotoneOn` (Defs.lean:932). That lemma does not need i ≠ j. It only needs a measurable, bounded K and an even f that is monotone on [0, ∞).

Key step. Because f is even, f t = f |t|, and f is monotone on Ici 0. Hence F x = f |x i| and G x = g |x i| are both nondecreasing functions of |x i|. So for every x and y, (F x − F y) * (G x − G y) ≥ 0. Mathlib's covariance is ∫ (X − μ[X]) * (Y − μ[Y]) dμ, which equals E[FG] − E[F]·E[G] for a probability measure and L² functions. Then cov(F, G) = ½ ∫∫ (F x − F y)(G x − G y) dμ(x) dμ(y) ≥ 0.

Degenerate cases. If n = 0, Fin 0 is empty, so no i exists and the statement is vacuous. If n = 1, i = j is forced and the argument above applies.

So after deleting `hij`, the theorem remains true and provable: case-split on i = j, use the existing proof when i ≠ j, and the Chebyshev argument when i = j.

### [`Papers.arxiv_2409_16796.muGap_flStep_le`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2409.16796/Papers/arxiv_2409_16796/NuMuGapBounds.lean#L1294-L1324) — `formal-papers-0795`

Snippet: `samples/formal-papers/formal-papers-0795.lean`

- `(hε : 0 ≤ ε)` (theorem): Case n ≥ 1: hε follows from hδp. For i = ⟨0, h⟩, 0 ≤ |δpMul i| ≤ ε by abs_nonneg and (hδp i).1, so the existing proof runs unchanged with this derived hε. Case n = 0: the statement holds for every ε, negative ones included. Here flInner x y δ η = FloatingPoint.flDot x.ofLp y.ofLp δ η, and PaperLib's flDot_zero shows flDot on Fin 0 is 0 (by rfl). So μCurr = σCurr = 0 and muGap μCurr σCurr = |0 - 0| = 0. EuclideanSpace ℝ (Fin 0) is a subsingleton, so all vectors are 0 and every norm and inner product on the right is 0. Then muGapBound 0 ε β 0 0 0 0 0 = |β|*|0| + ε*0*(...) = 0, and the extra term (...)*‖sCurr‖*ε^2 = 0. The goal is 0 ≤ 0. Proof without hε: split on n = 0 (subst, then simp to zero as above) versus 0 < n (derive hε from hδp, then the original proof).

### [`Papers.arxiv_2509_22860.ringleader_fixedTime_ergodic_complexity`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2509.22860/Papers/arxiv_2509_22860/TimeComplexity.lean#L197-L306) — `formal-papers-0800`

Snippet: `samples/formal-papers/formal-papers-0800.lean`

- `(hε : 0 < ε)` (theorem): `hε` follows from `hsmooth`, `hlow` and `hgap`.

1. `HasJointSmoothness L _` is defined as `0 < L ∧ IsJointSmooth L _` (Defs.lean:177), so `hsmooth` gives `0 < L`. The proof already extracts this as `hL_pos` via `hasJointSmoothness_iff`.
2. `hlow` gives `0 ≤ Δ`, where `Δ = suboptimalityGap (globalObj loss μ) fStar x₀`. The proof already uses `suboptimalityGap_nonneg_of_hasLowerBound` for this.
3. Hence `0 ≤ L * Δ`.
4. Suppose `ε ≤ 0`. Then Mathlib's `div_nonpos_of_nonneg_of_nonpos` gives `L * Δ / ε ≤ 0`. This covers `ε = 0` through the junk value `x / 0 = 0`, and `ε < 0` because a nonnegative number divided by a negative one is nonpositive. That contradicts `hgap : 1 / 2 ≤ L * Δ / ε`.

So the replacement proof starts with `have hε : 0 < ε := by by_contra h; push_neg at h; have := div_nonpos_of_nonneg_of_nonpos (mul_nonneg hL_pos.le hΔ_nn) h; linarith`, after deriving `hL_pos` and `hΔ_nn` as the current proof does. The rest of the proof is unchanged.

### [`Papers.arxiv_2603_05809.seqQ_two_mul_of_odd`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2603.05809/Papers/arxiv_2603_05809/Sequence.lean#L512-L520) — `formal-papers-0807`

Snippet: `samples/formal-papers/formal-papers-0807.lean`

- `(hk : Odd k)` (theorem): The identity seqQ t (2*k) = 2 * seqP t k * seqQ t k holds for every integer k. The same file proves it for even k as `seqQ_two_mul_of_even (t : ℤ) {k : ℤ} (hk : Even k) : seqQ t (2 * k) = 2 * seqP t k * seqQ t k` (line 496), with the same conclusion and no other assumptions. The odd case is the current proof. Mathlib's `Int.even_or_odd (n : ℤ) : Even n ∨ Odd n` (Mathlib/Algebra/Ring/Int/Parity.lean:39) says every integer falls into one of the two cases. So without hk the proof is `rcases Int.even_or_odd k with h | h`, using `seqQ_two_mul_of_even t h` in the even case and the existing argument (rcases h with ⟨m, rfl⟩; ...) in the odd case. No degenerate case is excluded: k and t range over all of ℤ, and k = 0 is even.

### [`Papers.arxiv_2504_19196.isMProductSeq_buildSeq_of_dvd`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2504.19196/Papers/arxiv_2504_19196/Defs.lean#L468-L489) — `formal-papers-0811`

Snippet: `samples/formal-papers/formal-papers-0811.lean`

- `(hm : 2 ≤ m)` (theorem): The other hypotheses already imply `2 ≤ m`. From `hhead : terms.head? = some (n, r₁)` we get `(n, r₁) ∈ terms` (`List.mem_of_mem_head?`, which the same file uses in `IsMProductSeq.count_bounds_of_head?`). Then `hterms (n, r₁)` gives `r₁ ≤ m - 1`, and with `hr₁ : 1 ≤ r₁` this yields `1 ≤ m - 1` in truncated subtraction on ℕ, so `2 ≤ m` by omega. There is no degenerate case: `hhead` rules out an empty `terms`. The proof uses `hm` only once, to supply `0 < m` (via `by omega`) to `exists_prod_eq_pow_iff_forall_prime_dvd_sum`. Without `hm`, first derive `have hm : 2 ≤ m := by have := (hterms _ (List.mem_of_mem_head? hhead)).2; simp at this; omega` (or an equivalent omega step), and the rest of the proof is unchanged. The other binders are needed: `hr₁` and `hrₖ` (counterexamples with m = 2: terms = [(1,0),(4,1)] and [(1,1),(2,0)]), `hpw` (for sortedness), `hdvd` (for the m-th power), and `hterms` (its multiplicity bound is needed).

### [`Papers.arxiv_2605_25278.upcrossingDensity1_statKernel_eq`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2605.25278/Papers/arxiv_2605_25278/VarianceIntegrability.lean#L237-L246) — `formal-papers-0815`

Snippet: `samples/formal-papers/formal-papers-0815.lean`

- `(hq_pos : 0 < -deriv^[2] r 0)` (theorem): Let q = -deriv^[2] r 0. If q > 0, the current proof applies. If q ≤ 0 and r 0 > 0: by r10_statKernel, r11_statKernel and deriv_r_zero hX, kacCovPair (statKernel r) s has entries r 0, 0, 0, q. By det_kacCovPair its determinant is r 0 * q ≤ 0. If the determinant is 0, Real.zero_rpow gives det^(-1/2) = 0. If it is negative, Real.rpow_def_of_neg gives det^(-1/2) = exp(..) * cos(-π/2) = 0. So multivariateGaussianPDFReal (TauCeti Density.lean:83, which has the factor S.det ^ (-(1:ℝ)/2)) is identically 0, and upcrossingDensity1 = 0. On the right, q / r 0 ≤ 0, so √(q / r 0) = 0 and the right side is 0. If r 0 ≤ 0, the argument given for hr_pos applies. The proof is a case split on q > 0 that uses upcrossingDensity1_eq_of_r10_eq_zero in the positive case. This hypothesis can be deleted on its own, and also together with hr_pos.
- `(hr_pos : 0 < r 0)` (theorem): hX already gives r 0 ≥ 0: hX.2.2 s 0 says ∫ X s ω * X (s+0) ω ∂P = r 0, and integral_nonneg with mul_self_nonneg shows this integral is ≥ 0. So the only excluded case is r 0 = 0. Then r10 = 0 (deriv_r_zero hX), and by det_kacCovPair the determinant of kacCovPair (statKernel r) s is 0 * r11 - 0^2 = 0. Real.zero_rpow (exponent -1/2 ≠ 0) gives det^(-1/2) = 0, so the Gaussian density factor is 0, the integrand is 0, and upcrossingDensity1 = 0. On the right, (-deriv^[2] r 0) / 0 = 0 and √0 = 0, so the right side is 0. If r 0 > 0, either the current proof applies or, when q ≤ 0, the argument given for hq_pos does. This hypothesis can be deleted on its own, and also together with hq_pos.

### [`Papers.arxiv_2601_18671.isAdaptiveTrajectoryOn_strategyInversion_neg`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2601.18671/Papers/arxiv_2601_18671/Symmetries.lean#L1279-L1307) — `formal-papers-0833`

Snippet: `samples/formal-papers/formal-papers-0833.lean`

- `(hs : IsOpen s)` (theorem): `IsAdaptiveTrajectoryOn N f s γ` means: for all `t ∈ s` and all `i`, `HasDerivWithinAt (fun τ ↦ γ τ i) (adaptiveDynamicsField N f (γ t) i) s t` (Setup.lean:1162). `hs` is used only to pass between this and `HasDerivAt` via `IsOpen.isAdaptiveTrajectoryOn_iff`, and the within-set argument works for any set. Proof without `hs`: the first conjunct is unchanged, since it uses only `hstoch`. For the second, fix `t` with `-t ∈ s` and an index `i`. Then `htraj (-t) ht i.rev` gives a derivative of `τ ↦ γ τ i.rev` within `s` at `-t`. Negation has derivative `-1` within any set (`hasDerivAt_neg` then `.hasDerivWithinAt`), and it maps `Neg.neg ⁻¹' s` into `s` trivially. Mathlib's `HasDerivWithinAt.comp (hh₂ : HasDerivWithinAt h₂ h₂' s' (h x)) (hh : HasDerivWithinAt h h' s x) (hst : MapsTo h s s')` (Analysis/Calculus/Deriv/Comp.lean:229) needs no openness. It gives a derivative of `τ ↦ γ (-τ) i.rev` within `Neg.neg ⁻¹' s` at `t`, with value `field(γ(-t)) i.rev * (-1)`. `HasDerivWithinAt.const_sub` then gives `field(γ(-t)) i.rev` for `τ ↦ 1 - γ (-τ) i.rev`. Finally, `adaptiveDynamicsField_strategyInversion hEq hN (hstoch (-t) ht)` with `reversalMatrix_mulVec` rewrites this as `field(strategyInversion N (γ (-t))) i`; that lemma is pointwise and does not involve `s`. If `s` is empty, both conjuncts hold vacuously.

### [`Papers.arxiv_2502_10564.exists_isClfLmiSolution`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2502.10564/Papers/arxiv_2502_10564/CLF.lean#L654-L705) — `formal-papers-0839`

Snippet: `samples/formal-papers/formal-papers-0839.lean`

- `(_hε : 0 < ε)` (theorem): The proof never mentions `_hε`, and its underscore prefix marks it as unused. `IsClfLmiSolution` (line 379) is a conjunction of three facts. Each is proved without any assumption on ε. (1) `Q.IsSymm` comes from `isSymm_blockSymmMat`. (2) The Lyapunov matrix is shown to equal 0 entrywise for every real ε, using only `ext`, `simp only` with definition lemmas, `by_cases`, `simp [hrs, eq_comm]` and `ring`. None of these tactics reads hypotheses from the local context, and 0 is positive semidefinite by `Matrix.PosSemidef.zero`. (3) `Q - σ•1` is rewritten as `blockSymmMat N d σ (-ε*σ) (σ*(1+ε^2))`, again by entrywise `simp`/`ring`. Its quadratic form equals σ·Σ((z_inl - ε z_inr)^2 + z_inr^2), which is nonnegative by `mul_nonneg hσ.le` and sums of squares. That step needs `hσ` but not ε > 0. So the statement holds for every real ε, including ε ≤ 0, and the current proof works unchanged once the binder is deleted.

### [`Papers.arxiv_2504_00618.Dynamics.exists_dc_decomp_of_contDiffOn_isCompact`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2504.00618/Papers/arxiv_2504_00618/ProblemFormulation.lean#L243-L304) — `formal-papers-0860`

Snippet: `samples/formal-papers/formal-papers-0860.lean`

- `(hU : IsOpen U)` (theorem): The other hypotheses are all needed. `Convex ℝ K` is part of the conclusion `ConvexOn ℝ K g`. Without compactness the result fails: take f x = -x^4 with K = U = ℝ. Without K ⊆ U, f is arbitrary on K. Openness of U is not needed, though the proof has to change. The current proof uses hU in two places: `ContinuousOn.continuousOn_iteratedFDeriv` and the PaperLib lemma `taylorRemainder_bound_of_contDiffOn`. The argument below replaces both.

Why the statement still holds: the conclusion forces g = f + h with h = (M/2)‖·‖², and `ContDiffOn ℝ 2 g U` follows from `hf.add` with no openness. So all that is needed is an M ≥ 0 that makes f + (M/2)‖·‖² convex on K. If K is empty or a single point, any M works.

Getting a uniform bound M: by the definition of `ContDiffWithinAt` (Mathlib, ContDiff/Defs.lean, line 130), each x ∈ K ⊆ U has a neighbourhood u_x ∈ 𝓝[U] x and a series p^x with `HasFTaylorSeriesUpToOn 2 f p^x u_x` (here insert x U = U). Each p^x 2 is continuous on u_x, so it is bounded near x within U. Since K is compact, finitely many balls B_i cover K, each with a series p^i whose second term satisfies ‖p^i 2‖ ≤ M_i on B_i ∩ U. Take M = max(0, max_i M_i).

Convexity along a segment: take x, y ∈ K, v = y - x and γ(t) = x + t v for t ∈ [0,1]. The segment lies in K ⊆ U. Near each t, γ maps into some B_i ∩ K ⊆ u_i. So f ∘ γ has a local Taylor series of order 2 within [0,1] whose second term is p^i 2(γ s)(v,v). Because [0,1] has unique derivatives (for v ≠ 0), (f∘γ)'' is determined, so |(f∘γ)''(t)| ≤ M‖v‖². The second derivative of t ↦ (M/2)‖γ t‖² is M‖v‖². Hence φ = (f + (M/2)‖·‖²) ∘ γ is continuous on [0,1] with φ'' ≥ 0 on the interior, and Mathlib's `convexOn_of_deriv2_nonneg` makes it convex. Convexity along every segment in the convex set K gives `ConvexOn ℝ K g`.

So the theorem stays true and provable without hU, and the remaining conclusions (h convex and C² everywhere, f = g - h) do not depend on U at all.

### [`Papers.arxiv_2306_06114.isLeast_booleanIdeal_booleanPrimeNormalInf`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2306.06114/Papers/arxiv_2306_06114/StrictIdeals.lean#L642-L648) — `formal-papers-0862`

Snippet: `samples/formal-papers/formal-papers-0862.lean`

- `(hrep : IsRepresentablePseudoMV M)` (theorem): Membership is unchanged: `isBooleanIdeal_booleanPrimeNormalInf M` needs no representability. For the lower-bound part, take a Boolean ideal J and x ∈ booleanPrimeNormalInf M. The proof uses hrep in only one place: `mem_of_forall_primeNormal_ge`, which needs it just to get `IsRepresentablePseudoMV J.Quotient` (through `PseudoMVIdeal.isRepresentablePseudoMV_quotient hrep I`). We can get that fact directly from the Boolean ideal J:

1. Since J is normal, `isBooleanIdeal_iff_quotient_isBooleanPseudoMV J` gives `IsBooleanPseudoMV J.Quotient`, i.e. every element of the quotient is a Boolean element.
2. `IsBooleanElement.add_comm` (PaperLib Basic.lean:957) then gives `∀ a b, a + b = b + a` in J.Quotient.
3. `PseudoMVAlgebra.isRepresentablePseudoMV_of_add_comm` (PaperLib Representable.lean:565) then shows J.Quotient is representable.

The file already uses this combination at StrictIdeals.lean:331 and :1273.

With that fact in place, the body of `mem_of_forall_primeNormal_ge` goes through unchanged: rewrite `x ∈ J` as `quotientMk x ∈ sInf {prime normal ideals of J.Quotient}`, then pull each quotient prime back along `quotientIdealOrderIso` to a prime normal ideal P ≥ J. Each such P is Boolean by `hJ.of_le hJP hP.2`, so it lies in `booleanPrimeNormalIdeals M` and x ∈ P by `mem_booleanPrimeNormalInf`.

In mathematical terms: M/J is a Boolean algebra, Boolean algebras are representable, so J is the intersection of the prime (normal) ideals above it. Those ideals are all Boolean, so their intersection, J, contains booleanPrimeNormalInf M.

Degenerate cases also hold. If J = ⊤ or M is trivial, the quotient has no proper primes, the intersection is ⊤, and x ∈ J holds trivially.

### [`Papers.arxiv_2605_29037.FirstKindMeridianSurface.covDerivY_X_eq`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2605.29037/Papers/arxiv_2605_29037/Invariants.lean#L377-L388) — `formal-papers-0885`

Snippet: `samples/formal-papers/formal-papers-0885.lean`

- `(hv : v ∈ S.J)` (theorem): The proof only uses hv to get differentiability of S.l at v (for hasDerivAt_embedE31 and frameY_eq). It is not needed. Let D := deriv (fun t ↦ embedE31 (S.l t)) v. For u ∈ S.I, frameX_eq (which needs only hu) gives frameX u t = deriv S.f u • embedE31 (S.l t) + deriv S.g u • stdE1 for all t. By Mathlib's `deriv_add_const` and `deriv_fun_const_smul_field` (Deriv/Add.lean, Deriv/Mul.lean; field scalars, no differentiability hypothesis), partialV S.frameX u v = deriv S.f u • D, so LHS = (S.f u)⁻¹ • (deriv S.f u • D). Unfolding frameY_def/immersion_def and using the same two lemmas: frameY u v = (S.f u)⁻¹ • (S.f u • D) = D, since S.f u ≠ 0 by f_ne_zero hu. Hence RHS = (deriv S.f u / S.f u) • D, which equals the LHS by smul_smul and div_eq_inv_mul. This holds whether or not l is differentiable at v; if it is not, D = 0 and both sides are 0. (By contrast hu is needed: with I = (0,1), f s = 1 + 3s/5, g s = (4/5)|s−5|, u = 5, frameX 5 t = 0, so the LHS is 0 while the RHS is (3/5)/4 • embedE31 (l' v) ≠ 0.)

### [`Papers.arxiv_2607_22211.fullSingleEscapeProb_pos`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.22211/Papers/arxiv_2607_22211/FullMemory.lean#L512-L523) — `formal-papers-0888`

Snippet: `samples/formal-papers/formal-papers-0888.lean`

- `(hε : 0 ≤ ε)` (theorem): The proof uses `hε` only to show that `escapeSet φ k` is nonempty: it takes a point of `targetSet φ ε` and applies `lt_targetLevel_iff φ hε`. That fact follows from `hkt` alone, for any ε.

Why the statement still holds: by `le_lastLevel` (Framework.lean), `targetLevel φ ε ≤ lastLevel φ`. So `hkt.trans_le (le_lastLevel φ _)` gives `k < lastLevel φ`. Then `levelVal_lt_iff` gives `levelVal φ k < levelVal φ (lastLevel φ)`, and `levelVal_last_eq_optimalFitness` rewrites the right side as `optimalFitness φ`. `exists_eq_optimalFitness φ` gives an `x` with `φ x = optimalFitness φ`, so `x ∈ escapeSet φ k` by `mem_escapeSet_iff`. Hence `0 < (escapeSet φ k).ncard` without `hε`.

Degenerate case ε < 0: the filter in `targetLevel` is empty, so `targetLevel φ ε = lastLevel φ`. The argument above covers this case, since it never uses the value of ε.

The rest of the proof stays as written: `(hpos 0 _).pos` gives `0 < α`, and `mul_ncard_le_fullSingleEscapeProb`, which has no `hε` argument, gives `α * ncard ≤ fullSingleEscapeProb φ ε F k`. The ε in the conclusion is still bound by its own implicit binder `{ε : ℝ}`.

### [`Papers.arxiv_2112_00349.integrableOn_toL0`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2112.00349/Papers/arxiv_2112_00349/MetricApproximation.lean#L1015-L1065) — `formal-papers-0890`

Snippet: `samples/formal-papers/formal-papers-0890.lean`

- `(hAm : MeasurableSet A)` (theorem): `hAm` does not appear in the conclusion `IntegrableOn (BanachFunctionSpace.toL0 x) A α.measure`, so deleting it leaves the statement well-formed. The statement stays true. Let A' := toMeasurable α.measure A. Mathlib gives: `measurableSet_toMeasurable` (A' is measurable), `measure_toMeasurable` (α.measure A' = α.measure A < ⊤) and `subset_toMeasurable` (A ⊆ A'). Run the current proof on A', with `measurableSet_toMeasurable _ _` as its measurability input and `(measure_toMeasurable A).symm ▸ hAf` as its finiteness input. This gives IntegrableOn on A'. Then `IntegrableOn.mono_set h (subset_toMeasurable _ _)` gives IntegrableOn on A. The zero-measure case is unaffected, since A' then has measure 0 as well. The other hypotheses are needed. hAf: the constant 1 in L^∞ on [0,∞) is not integrable on a set of infinite measure. IsSymmetricSpace: weighted L^∞ with weight t on [0,1) is a Banach function space in the sense of the class (complete, ideal property, contains the positive constant 1) and contains 1/t, which is not integrable on (0,1). NormedSpace ℝ E and CompleteSpace E: the `BanachFunctionSpace` class requires both, and the statement uses its `toL0`.

### [`Papers.arxiv_2107_10766.erratum5_repaired_exceedance`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2107.10766/Papers/arxiv_2107_10766/ErrataKolmogorov.lean#L726-L780) — `formal-papers-0891`

Snippet: `samples/formal-papers/formal-papers-0891.lean`

- `(hαγ : α + γ < 1)` (theorem): If α + γ ≥ 1, the conclusion holds trivially. `hkol` together with `measureReal_nonneg` gives 0 ≤ P.real(...) ≤ δ, so δ ≥ 0. Then α + γ + δ ≥ 1. Since P is a probability measure, `measureReal_le_one` gives P.real {ω | bootstrapCriticalValue … < …} ≤ 1 ≤ α + γ + δ. So the new proof first splits on `lt_or_ge (α + γ) 1`. In the case α + γ ≥ 1 it uses the short argument above (`measureReal_le_one.trans` and `linarith` with `measureReal_nonneg.trans hkol`). In the case α + γ < 1 the existing proof runs unchanged, with the case hypothesis taking the place of hαγ: it is the only place hαγ is used, through `le_cdf_quantile` (which needs 1 - α - γ < 1) and `erratum5_repaired_quantile`. There are no degenerate cases to worry about: P is a probability measure, so measureReal is between 0 and 1. The other hypotheses are needed. With α < 0 (e.g. α = -10, γ = 1/2, δ = 1), or with γ < 0 (e.g. α = 0, γ = -10, δ = 1), all remaining hypotheses hold (hkol holds trivially because δ = 1), but the bound α + γ + δ is negative, so the conclusion fails.

### [`Papers.arxiv_2401_07862.weightedL2Sq01_le_exp_mul_l2Sq01_of_continuousOn`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2401.07862/Papers/arxiv_2401_07862/L2Bounds.lean#L229-L232) — `formal-papers-0917`

Snippet: `samples/formal-papers/formal-papers-0917.lean`

- `(hw : ContinuousOn w (Icc (0 : ℝ) 1))` (theorem): hw is used only to get interval-integrability of w^2 on [0,1] so that weightedL2Sq01_le_exp_mul_l2Sq01 applies. The inequality also holds without it. Proof: `by_cases h : IntervalIntegrable (fun x => w x ^ 2) volume 0 1`. If h holds, use `weightedL2Sq01_le_exp_mul_l2Sq01 hc h`. Otherwise, x ↦ exp(c*x) * w x^2 is not interval-integrable either: if it were, `IntervalIntegrable.continuousOn_mul` (Mathlib IntervalIntegral/Basic.lean) applied with the continuous g x = exp(-(c*x)) would make x ↦ exp(-(c*x)) * (exp(c*x) * w x^2) = w x^2 integrable (by Real.exp_neg and exp ≠ 0), contradicting h. Then `intervalIntegral.integral_undef` makes both integrals 0, so weightedL2Sq01 c w = 0 and l2Sq01 w = 0, and the goal is 0 ≤ exp c * 0, which holds. The interval [0,1] is fixed and non-degenerate, so there are no other edge cases. (hc, by contrast, is necessary: for c < 0 and w = 1 the left side (e^c - 1)/c exceeds e^c.)

### [`Papers.arxiv_2509_18567.thm_3_star`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2509.18567/Papers/arxiv_2509_18567/Case27AndBlowup.lean#L555-L570) — `formal-papers-0920`

Snippet: `samples/formal-papers/formal-papers-0920.lean`

- `(hn_pos : 0 < n)` (theorem): The only new case without hn_pos is n = 0 (with 27 ∣ n, i.e. n = 27*t, t = 0). Then completeKStarForestNumber 3 0 = (⊤ : SimpleGraph (Fin 0)).kStarForestNumber 3 by `completeKStarForestNumber_def`. `kStarForestNumber` (PaperLib StarForest.lean:701) is the sInf of the set of m for which some F : Fin m → SimpleGraph V has (∀ i, IsKStarForest) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧ pairwise-disjoint edge sets. With m = 0 and F = Fin.elim0, the ∀/Pairwise conditions are vacuous. The supremum over the empty index is ⊥, and SimpleGraph (Fin 0) is a subsingleton, so ⊥ = ⊤. Hence 0 is in the set, Nat.sInf_le gives value ≤ 0, so the LHS is 0 = 5*0/9. For t ≥ 1 the existing proof (which uses hn_pos only to derive 1 ≤ t) goes through unchanged. So the proof just splits on t = 0 instead of deriving a contradiction.

### [`Papers.arxiv_2508_16149.sturm_compare_le_model`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2508.16149/Papers/arxiv_2508_16149/ToponogovHinge.lean#L410-L433) — `formal-papers-0921`

Snippet: `samples/formal-papers/formal-papers-0921.lean`

- `(hL_pos : 0 < L)` (theorem): The conclusion only quantifies over t ∈ Icc 0 L. If L < 0, Icc 0 L is empty and the statement is vacuous. If L = 0, Icc 0 0 = {0}, and u 0 ≤ u_mod 0 follows from h0 : u_mod 0 = u 0 (le_of_eq). So the new proof starts with `rcases le_or_gt L 0`. In the L ≤ 0 branch, t ∈ Icc 0 L gives 0 ≤ t ≤ L ≤ 0, hence t = 0 (and L = 0), and h0.ge closes the goal. In the 0 < L branch, the existing proof runs unchanged, with the case hypothesis passed to sturm_two_point_nonneg in place of hL_pos. No other hypothesis is affected.

### [`Papers.arxiv_2201_06232.weil_mulChar_sum_bound`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2201.06232/Papers/arxiv_2201_06232/WeilCharacterBound.lean#L879-L1049) — `formal-papers-0925`

Snippet: `samples/formal-papers/formal-papers-0925.lean`

- `(hχ : χ ≠ 1)` (theorem): `hχ` follows from `hf`. Suppose χ = 1. Then `orderOf χ = orderOf 1 = 1` by `orderOf_one`. Taking `k = 1` and `g = f` in `hf` gives `f ≠ C 1 * f ^ 1`. But `C 1 * f ^ 1 = f` (by `map_one`/`C_1`, `one_mul`, `pow_one`), which is a contradiction. So the proof can begin with `have hχ : χ ≠ 1 := fun h => hf 1 f (by simp [h])` and continue unchanged. The proof only uses `hχ` to show `orderOf χ ≠ 1`, via `orderOf_eq_one_iff`. The same argument works for every f, including f = 0, and when F is trivial, so there is no degenerate case to check.

### [`Papers.arxiv_2603_14105.first_born_zone_center_vanishing`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2603.14105/Papers/arxiv_2603_14105/PhotoemissionModels.lean#L510-L520) — `formal-papers-0937`

Snippet: `samples/formal-papers/formal-papers-0937.lean`

- `(hψ0 : ψ0 ≠ 0)` (theorem): If ψ0 = 0, the conclusion `inner ℂ 0 (dipoleOp ψi) = 0` holds by `inner_zero_left`. So the new proof is `by_cases h : ψ0 = 0`: in the case ψ0 = 0, rewrite with `inner_zero_left`; otherwise run the existing proof with `h` in place of hψ0. The statement does not change and nothing else in it refers to hψ0. This deletion is independent of the one for hInv: either can be dropped alone, and both can be dropped together.
- `(hInv : IsInversionOperator invOp)` (theorem): hInv (invOp ∘ invOp = id) is only used to get η*η = 1 and conj η = η. The proof of `zone_center_matrix_element_eq_zero_of_parity` actually only needs conj η * η = 1, because after `inner_smul_left` and `inner_smul_right` its h2 becomes ⟪I ψf, O(I ψi)⟫ = conj η * η * ⟪ψf, O ψi⟫. That fact follows from invOp being a linear isometry (`H →ₗᵢ[ℂ] H`, so `LinearIsometry.norm_map` applies): ‖ψ0‖ = ‖invOp ψ0‖ = ‖η • ψ0‖ = ‖η‖·‖ψ0‖ by `norm_smul`. Since ψ0 ≠ 0 this gives ‖η‖ = 1, and so conj η * η = ‖η‖² = 1 (Complex/RCLike `conj_mul`). Then ⟪ψ0, Oψi⟫ = ⟪Iψ0, O Iψi⟫ = -⟪ψ0, Oψi⟫ by hOdd, so ⟪ψ0, Oψi⟫ = 0. Degenerate case: if ψ0 = 0 the conclusion is trivial anyway. hInv appears nowhere else in the statement.

### [`Papers.arxiv_2507_14971.trapezoidal_rule_unitCircle_exact_zpow`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2507.14971/Papers/arxiv_2507_14971/ContourAndMatrixApplications.lean#L745-L818) — `formal-papers-0939`

Snippet: `samples/formal-papers/formal-papers-0939.lean`

- `(hn : 1 ≤ n)` (theorem): The other hypotheses imply it. From hm_lo and hm_hi, -(n:ℤ) ≤ m ≤ (n:ℤ) - 2, so -(n:ℤ) ≤ (n:ℤ) - 2, i.e. 2 ≤ 2n, so 1 ≤ n. In particular n = 0 cannot occur, since it would require 0 ≤ m ≤ -2. The proof uses hn only in `have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)`. That omega call reads all local hypotheses, including hm_lo and hm_hi with the cast (n:ℤ), so it can prove n ≠ 0 without hn. Nothing else in the proof refers to hn.

### [`Papers.arxiv_2203_06674.TensorLeavittPathAlgebra.invEdge_ne_zero`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2203.06674/Papers/arxiv_2203_06674/GraphCStar.lean#L514-L515) — `formal-papers-0947`

Snippet: `samples/formal-papers/formal-papers-0947.lean`

- `[Finite V]` (variable): `TensorLeavittPathAlgebra F V`, `invEdge` and `invEdge_mul_edge_self` (LeavittPath.lean:587) are all stated for an arbitrary quiver. The proof only needs `vertex F w ≠ 0`. The existing `vertex_ne_zero` (GraphCStar.lean:508) uses `[Finite V]` only because it goes through `tensorLeavittEquivOp` and the unital PaperLib `Quiver.LeavittPathAlgebra.vertex_ne_zero`. For arbitrary V there is another route. PaperLib's `NonUnitalLeavittPathAlgebra F V` has `isNonUnitalCuntzKriegerFamily_universal` for any quiver and `vertex_ne_zero [Nontrivial k]` with no finiteness assumption (LocalUnits.lean:952, 'even when V is infinite'). The relations of `IsNonUnitalCuntzKriegerFamily` mirror those of `IsTensorCKFamily`, so `(op ∘ vertex, op ∘ arrow, op ∘ ghostArrow)` is an `IsTensorCKFamily` in the opposite ring. The cross-source clause `t e * s f = 0` follows from vertex orthogonality, as in `isTensorCKFamily_iff_isCuntzKriegerFamily_op`; the regular-vertex clause follows by mapping the finite sum through `op`. `liftNonUnital` (no Finite needed; the Module, IsScalarTower and SMulCommClass instances on the opposite ring follow from those on the algebra) sends `vertex F v` to `op (vertex F v) ≠ 0`, so `vertex F v ≠ 0`. Then `invEdge F e ≠ 0` follows as before: `invEdge F e = 0` would give `vertex F w = invEdge F e * edge F e = 0`. Degenerate cases: empty V makes the statement vacuous; nontriviality of F is kept. Not compiled (no Lean available); every cited lemma was checked in the sources.

### [`Papers.arxiv_2408_11171.neutral_dnwr_laplace_two_iter_convergence`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2408.11171/Papers/arxiv_2408_11171/LaplaceBounded.lean#L1173-L1191) — `formal-papers-0949`

Snippet: `samples/formal-papers/formal-papers-0949.lean`

- `(hμ : 0 < μ)` (theorem): μ does not appear in the conclusion. In the hypotheses it enters only through `neutralDelayOp μ c r d τ u x t = timeDeriv u x t - μ ^ 2 * spatialDeriv2 u x t - μ ^ 2 * c ^ 2 * spatialDeriv2 u x (t - τ) - r * u x t - d * u x (t - τ)` (Defs.lean:426), which depends only on μ^2. Case μ < 0: every hypothesis is unchanged when μ is replaced by -μ, so the existing theorem applied at -μ > 0 gives the conclusion. Case μ = 0: for interior x (in Ioo (-a) 0 or Ioo 0 b) the equation becomes u_t(t) = r u(t) + d u(t-τ) for t > 0. Admissibility gives u x t = 0 for t ≤ 0, `ContinuousOn (u x) (Ici 0)` (HasIntervalLaplaceReg) and `HasDerivAt (u x) (timeDeriv u x t) t` for t > 0 (HasNeutralSliceReg). With τ ≥ 0 (hτ is kept), solving on successive intervals of length τ forces u x ≡ 0: on [nτ, (n+1)τ] the delayed term is already zero, leaving u' = r u with zero initial value. If τ = 0 the equation is u' = (r+d) u with u(0) = 0. So every interior value is 0. At x = 0, HasIntervalLaplaceReg gives continuity of x ↦ laplaceTransform (u x) s on Icc (-a) 0 and on Icc 0 b. Since a = b > 0, the point 0 is a limit of interior points, so the transform at x = 0 is 0 for all real s ≥ s₀. The library's uniqueness lemma `eq_pow_mul_of_laplace_eq` (LaplaceBVP.lean:906) with ρ = 0, using the continuity and exp-weighted integrability that admissibility supplies, gives e₁ (k+1) 0 t = 0 and e₂ (k+1) 0 t = 0 for t > 0. Then h k t = e₁ (k+1) 0 t = 0 for all k. The endpoints x = -a and x = b are zero by admissibility. So all three conclusions hold without hμ. The current proof uses hμ only to get Re(neutralDispersion) > 0 (`re_neutralDispersion_ofReal_pos`); the replacement is the case split above.

### [`Papers.arxiv_2607_05800.mulP_neg`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.05800/Papers/arxiv_2607_05800/GaloisRingSNF.lean#L313-L318) — `formal-papers-0950`

Snippet: `samples/formal-papers/formal-papers-0950.lean`

- `[Fact p.Prime]` (variable): Unfolding mulP (mulP p f hf x = p * liftRing p f hf x), the claim is p * (liftRing(-x) + liftRing x) = 0. This holds for every natural p. If p = 0, the cast of p is 0 and the product is 0. If p = 1, the ring is trivial. Otherwise, y := liftRing(-x) + liftRing x has residue -x + x = 0 (residue_liftRing, which takes no primality). So y lies in the kernel of GaloisRing.residue, which equals Ideal.span {p} by GaloisRing.ker_residue hf. That lemma sits under a [Fact p.Prime] variable in cslib-frontier, but its proof (dvd_of_castHom_eq_zero via ZMod.natCast_eq_zero_iff, C_dvd_iff_dvd_coeff, AdjoinRoot.mk_leftInverse, ZMod.natCast_self) never uses primality. So y = p*z and p*y = p^2*z = 0 by galoisRing_p_sq_eq_zero / galoisRing_p_mul_p, both stated before the [Fact p.Prime] variable. If one prefers not to rely on ker_residue, the same follows by a direct coefficient argument: for monic f, take degree < deg f representatives; reduction mod p is then 0 as a polynomial, so every coefficient is divisible by p, and multiplying by p kills it in ZMod (p^2). The current proof uses primality only through mulP_residue -> galoisRing_p_mul_eq_zero_iff. Of that iff, only the backward direction is needed, and it is the primality-free direction just described. Hence the theorem stays true and provable with `omit [Fact p.Prime] in`. The other binders (p, f, hf, x) all appear in the statement and are needed for it to elaborate.

### [`Papers.arxiv_2306_05699.isKSTI_hpqGraph`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2306.05699/Papers/arxiv_2306_05699/CycleChainFamilies.lean#L712-L740) — `formal-papers-0951`

Snippet: `samples/formal-papers/formal-papers-0951.lean`

- `(hq : 3 ≤ q)` (theorem): Given `hq_odd : Odd q`, the only case `hq` excludes is q = 1. Unfolding `hpqGraph p 1` (line 601): the backbone is Fin 2 = {inl 0, inl 1}. Each `inr (inl (0, j))` (j < p) is adjacent to backbone vertices with index 0 or 1, i.e. both. Each `inr (inr (0, j))` (j < 2) is adjacent to backbone vertices with index 1 or (2 % 2) = 0, i.e. both. There are no other edges. So the graph is K_{2,p+2}. Transmissions: a backbone vertex has 1·(p+2) + 2·1 = p+4; an other-side vertex has 2·1 + 2·(p+1) = 2p+4. Every edge joins the two kinds, so its imbalance is exactly p. The graph is connected and nontrivial, and 1 ≤ p follows from hp. Hence IsKSTI (hpqGraph p 1) p holds. Proof without hq: after `obtain ⟨k, rfl⟩ := hq_odd`, split on k = 0. If k ≥ 1, the existing proof works unchanged; it uses hq only for `hq2 : 2 ≤ 2*k+1`. If k = 0, build a graph isomorphism from hpqGraph p 1 to completeBipartiteGraph (Fin (p+2)) (Fin 2). Then apply `Iso.isKSTI_iff` (Basic.lean:126) and `isKSTI_completeBipartiteGraph` (Basic.lean:352), whose hypotheses 1 ≤ 2 and 2 < p+2 follow from hp; it gives imbalance (p+2) - 2 = p. Alternatively, compute the transmissions directly as above.

### [`Papers.arxiv_2411_03216.cp_sign_split_lower_bound`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2411.03216/Papers/arxiv_2411_03216/Constrained.lean#L541-L652) — `formal-papers-0962`

Snippet: `samples/formal-papers/formal-papers-0962.lean`

- `(hk : k ≤ m)` (theorem): cpObjective τ x = l1Norm x - τ * l2Norm x, with l1Norm x = ∑|x i| and l2Norm x = ‖x‖. If k > m, every i : Fin m has i.val < m < k. So I_neg = univ, the positive index set is empty and the truncated subtraction (m - k : ℕ) is 0. For each i, u i = 1 - v i with u i ≥ 0 and v i ≤ 0, so |u i| + |v i| = 1 - 2 v i, and the l1 norm of joinPair u v is m - 2∑_{I_neg} v i. The squared l2 norm is ∑ (u i² + v i²) = ∑_{I_neg} ((1 - v i)² + v i²), and adding the zero term (m - k : ℕ) leaves it unchanged. So the objective equals the stated bound exactly. The first conjunct then holds with equality. In the iff the left side is true and the right side is vacuous, since no i : Fin m has k ≤ i.val. The proof uses hk only in card_filter_val_lt hk and Nat.cast_sub hk. Split on k ≤ m: keep the existing proof when it holds. Otherwise rewrite I_neg to univ (Finset.filter_true_of_mem) and (m - k : ℕ) to 0 (Nat.sub_eq_zero_of_le), redo the term-by-term computations from hneg_sum and hsq_split over univ, and close the iff with the equality and the vacuous right side.

### [`Papers.arxiv_2506_16045.alphaStarStar_pos`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2506.16045/Papers/arxiv_2506_16045/Defs.lean#L959-L962) — `formal-papers-0968`

Snippet: `samples/formal-papers/formal-papers-0968.lean`

- `[NeZero μ]` (theorem): The zero-measure case is already ruled out by `hmin`. `essSup f μ` is defined as `(ae μ).limsup f`, and `limsup_eq` gives `sInf {a | ∀ᶠ n in ae μ, f n ≤ a}`. For μ = 0, `ae_zero` gives `ae 0 = ⊥`, so the set is all of ℝ, and `Real.sInf_univ` gives `sInf univ = 0`. Hence `etaMin η 0 = -essSup (fun x ↦ -η x) 0 = -0 = 0`, which contradicts `hmin : 0 < etaMin η μ`. Proof without the hypothesis: `by_cases hμ : μ = 0`. If `μ = 0`, `subst` and `simp [etaMin_def, essSup, Filter.limsup_eq, ae_zero, Real.sInf_univ] at hmin` closes the goal. Otherwise `haveI : NeZero μ := ⟨hμ⟩` and the original proof `mul_pos lambdaPlus_pos (pow_pos (etaMax_pos hη hmin) 3)` applies.

### [`Papers.arxiv_2201_04521.contractingWith_stage2YellowSliceOp`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2201.04521/Papers/arxiv_2201_04521/NumericsStage2Yellow.lean#L491-L560) — `formal-papers-0970`

Snippet: `samples/formal-papers/formal-papers-0970.lean`

- `(hm : ∃ m, ∀ x, m ≤ UR_int x)` (theorem): hm is used only to build hbddU/hbddV through bddBelow_yellowSlice. These are the BddBelow side conditions of abs_slNodeUpdate_sub_le_of_bddBelow. slNodeUpdate G τ W i j = sInf (slControlObj … τ W '' gridControlSet j), where slControlObj S x τ W a = τ * runningCost S x a + W (slFoot x a τ). The U and V objectives therefore differ only by W_U(foot) - W_V(foot). The proof already bounds this difference by C = (1 - τ/dtSlice) * dist U V in absolute value for every control a, without hm (foot_mem_yellow, abs_gridYellowCutInterp_sub_le, abs_spaceTimeCutCellEval_sub_le_weighted). So the U-image is bounded below iff the V-image is, and C ≥ 0 because τ ≤ dtSlice and dist ≥ 0. Changed proof: case split on boundedness of the U-image. If it is bounded below, both images are, and the existing proof applies. If not, neither is, and Real.sInf_of_not_bddBelow (Mathlib/Algebra/Order/Archimedean/Real/Basic.lean) makes both sInf equal 0, so |0 - 0| = 0 ≤ C. The rest of the proof (the bound on the contraction constant, yellowSliceContractConst_lt_one) does not involve UR_int, so the theorem holds for arbitrary UR_int.

### [`Papers.arxiv_2507_08777.davis_domke_cubic_circulant`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2507.08777/Papers/arxiv_2507_08777/DavisDomke.lean#L587-L631) — `formal-papers-0998`

Snippet: `samples/formal-papers/formal-papers-0998.lean`

- `(hn : 3 ≤ n)` (theorem): Implied by hconn and hcub. `Connected` includes `Nonempty (Fin n)`, so n ≥ 1. Mathlib's `SimpleGraph.degree_lt_card_verts` (Mathlib/Combinatorics/SimpleGraph/Finite.lean, line 373) gives degree v < Fintype.card (Fin n) = n, and the degree is 3 by hcub, so n ≥ 4 > 3. The degenerate case n = 0 (empty graph, vacuously regular) is excluded because the empty graph is not connected. The degree in hcub uses the LocallyFinite instance while the lemma uses DecidableRel; the counts agree because Fintype instances form a subsingleton (`convert`). The only use of hn is the call `two_element_jump_set_of_degree_three hn hS hcub`; pass it this derived bound instead.
- `(hS : S ⊆ Set.Icc 1 (n / 2))` (theorem): By definition, finCirculantGraph n S has i ~ j iff i ≠ j ∧ (d ∈ S ∨ n - d ∈ S), where d = |i - j| ∈ [1, n-1]; elements of S equal to 0 or ≥ n never matter. Let S' = {k | 1 ≤ k ≤ n/2 ∧ (k ∈ S ∨ n - k ∈ S)} and e = n - d. Adjacency under S' unfolds to (d ∈ S ∨ e ∈ S) ∧ (d ≤ n/2 ∨ e ≤ n/2). Since d + e = n, the smaller of d and e is at most ⌊n/2⌋, so the second conjunct always holds. Hence finCirculantGraph n S = finCirculantGraph n S' as simple graphs, and S' ⊆ Icc 1 (n/2) by construction. Rewriting along this equality transfers hcub (neighbour Finsets agree by Fintype subsingleton), hconn and the conclusion, which mentions only finCirculantGraph n S. The existing proof applied to S' then gives the result. This hypothesis can be removed independently of hn; I have not checked whether both can be removed together.

