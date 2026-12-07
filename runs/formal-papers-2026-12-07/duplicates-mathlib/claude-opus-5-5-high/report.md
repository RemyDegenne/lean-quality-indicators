# duplicates-mathlib: run `formal-papers-2026-12-07`, judge `claude-opus-5-5-high`

| Library | Sampled | Judged | Flagged | `duplicate` | `special_case` | `proof_uses_it` | Rate | 95% CI | Cost |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| PaperLib (DeepMind) | 1000 | 1000 | 47 | 4 | 43 | 26 | 4.7% | 3.6%–6.2% | $33.87 |
| Formal Papers (DeepMind) | 1000 | 1000 | 38 | 1 | 37 | 16 | 3.8% | 2.8%–5.2% | $31.21 |

A flag is the judge's claim, not a verified fact: audit the list below. `none_found` means the judge found nothing it could justify.

## PaperLib (DeepMind) (47 flagged)

### [`LefschetzHeckeCutout.frob_mem_range`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/GaloisRepresentations/KottwitzPointCount/LefschetzHecke.lean#L652-L657) — `paperlib-0023`

Snippet: `samples/paperlib/paperlib-0023.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Function.Semiconj.mapsTo_range
- **file**: Mathlib/Data/Set/Function.lean
- **derivation**: fun _ hx ↦ (Function.Semiconj.mapsTo_range (f := e.op i) (fa := C.frob i) (fb := C.frob i)
  fun y ↦ LinearMap.congr_fun (e.comm i).eq y) hx
- **explanation**: Function.Semiconj.mapsTo_range states: if f (fa x) = fb (f x) for all x, then fb maps Set.range f into itself. Take f := e.op i and fa := fb := C.frob i. The hypothesis comes from the commutation e.comm i : Commute (e.op i) (C.frob i): applying (e.comm i).eq pointwise with LinearMap.congr_fun gives e.op i (C.frob i y) = C.frob i (e.op i y), which is exactly the Semiconj condition. Membership in LinearMap.range should unfold definitionally to membership in Set.range, because LinearMap.range f is defined as (map f ⊤).copy (Set.range f) and coe_range is proved by rfl. This is borderline: the lemma is stated for plain functions and sets, and the step from Commute to Semiconj is needed as glue. I found no exact linear-map version. The idempotent-projection lemmas in LinearAlgebra/Projection.lean (range_mem_invtSubmodule_iff, commute_iff) all assume idempotence, and Algebra/Module/Submodule/Invariant.lean has nothing about commuting maps. The library's current proof shows the range membership by hand rather than using this lemma.

### [`Graph.ncard_edgeVertexSpan_union_add_one_le_of_inter_nonempty`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/RigiditySymmetricFrameworks/SparsityMatroid.lean#L346-L357) — `paperlib-0035`

Snippet: `samples/paperlib/paperlib-0035.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Set.ncard_union_lt
- **file**: Mathlib/Data/Set/Card.lean
- **derivation**: by rw [edgeVertexSpan_union]; exact Set.ncard_union_lt (G.finite_edgeVertexSpan hA) (G.finite_edgeVertexSpan hB) (Set.not_disjoint_iff_nonempty_inter.mpr hne)
- **explanation**: This is a special case of `Set.ncard_union_lt`. That lemma says `(s ∪ t).ncard < s.ncard + t.ncard` for finite sets `s` and `t` that are not disjoint. Take `s = G.edgeVertexSpan A` and `t = G.edgeVertexSpan B`. For natural numbers, `a + 1 ≤ b` is definitionally `a < b`, so the conclusion matches as stated. The hypothesis that the intersection is nonempty becomes "not disjoint" through `Set.not_disjoint_iff_nonempty_inter.mpr`, which is used in Mathlib, though I did not open the file where it is declared. The only other step is a rewrite with the library's own `edgeVertexSpan_union`, which turns `G.edgeVertexSpan (A ∪ B)` into `G.edgeVertexSpan A ∪ G.edgeVertexSpan B`. The current proof does not use `Set.ncard_union_lt`. Instead it combines the inclusion–exclusion identity `ncard_union_add_ncard_inter` with the fact that the intersection has positive `ncard` (`ncard_pos`) and closes the goal with `omega`. I could not run Lean, so the derivation above has not been compiled.

### [`PaperLib.LinearMap.isCorankOne_iff_rank_quotient_range_eq_one`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/LinearAlgebra/Dimension/CorankOne.lean#L160-L164) — `paperlib-0042`

Snippet: `samples/paperlib/paperlib-0042.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Module.rank_eq_one_iff_finrank_eq_one
- **file**: Mathlib/LinearAlgebra/Dimension/Finrank.lean
- **derivation**: Module.rank_eq_one_iff_finrank_eq_one.symm
- **proof_uses_it**: True
- **explanation**: This is a special case of a Mathlib lemma. `IsCorankOne f` is the library's own definition, and it unfolds by definition (`Iff.rfl`) to `Module.finrank K (N ⧸ range f) = 1`. The Mathlib lemma `Module.rank_eq_one_iff_finrank_eq_one` states `Module.rank R M = 1 ↔ finrank R M = 1` for an arbitrary module. Taking `M := N ⧸ range f`, its `.symm` is exactly the theorem once the definition is unfolded, so the term `Module.rank_eq_one_iff_finrank_eq_one.symm` should typecheck as the whole proof, as `isCorankOne_iff` is `Iff.rfl`. I checked the lemma's statement in the Mathlib source but could not compile this. The library's current proof already applies this lemma, chained with `isCorankOne_iff`.

### [`PaperLib.ODE.PeriodicC1.derivVal_of_mem_Icc`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/ODE/VariablePLaplacian/PeriodicC1Space.lean#L412-L417) — `paperlib-0060`

Snippet: `samples/paperlib/paperlib-0060.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Set.IccExtend_of_mem
- **file**: Mathlib/Order/Interval/Set/ProjIcc.lean
- **derivation**: Set.IccExtend_of_mem hT u.derivFun ht
- **proof_uses_it**: True
- **explanation**: The library defines `u.derivVal hT` as `Set.IccExtend hT u.derivFun`. Once that is unfolded, the theorem is Mathlib's `Set.IccExtend_of_mem : IccExtend h f x = f ⟨x, hx⟩` with a := 0, b := T, h := hT and f := u.derivFun. The library's current proof is exactly this application. It is a special case rather than a duplicate because it is stated through the library's wrapper definition `derivVal` with a specific f.

### [`PaperLib.ProbabilityTheory.posDef_hilbertMalliavinMatrix_iff_linearIndependent`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Malliavin/MalliavinDensity.lean#L580-L590) — `paperlib-0066`

Snippet: `samples/paperlib/paperlib-0066.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.posDef_gram_iff_linearIndependent
- **file**: Mathlib/Analysis/InnerProductSpace/GramMatrix.lean
- **derivation**: exact Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℝ) (v := fun j : κ ↦ D (fun ω' ↦ F ω' j) ω)
- **proof_uses_it**: True
- **explanation**: The library defines `hilbertMalliavinMatrix D F ω` as `Matrix.of fun j k ↦ ⟪D (F · j) ω, D (F · k) ω⟫_ℝ`. Mathlib defines `Matrix.gram 𝕜 v` as `of fun i j ↦ ⟪v i, v j⟫_𝕜`, so the library's matrix unfolds to `Matrix.gram ℝ v` with `v := fun j ↦ D (fun ω' ↦ F ω' j) ω`. Mathlib's lemma states `PosDef (gram 𝕜 v) ↔ LinearIndependent 𝕜 v` for any `v` into a normed inner product space, with no finiteness assumption. Taking 𝕜 = ℝ, E = H and that specific `v` gives exactly the theorem. The current proof rewrites the matrix into `gram` form and then applies this same lemma. The suggested derivation relies on unfolding the definitions and has not been compiled; if the bare `exact` fails, add `unfold hilbertMalliavinMatrix` before it.

### [`BoxIntegral.integrable_riemann_of_continuousOn`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/BoxIntegral/LebesgueCriterion.lean#L410-L416) — `paperlib-0114`

Snippet: `samples/paperlib/paperlib-0114.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: BoxIntegral.integrable_of_continuousOn
- **file**: Mathlib/Analysis/BoxIntegral/Basic.lean
- **derivation**: integrable_of_continuousOn IntegrationParams.Riemann hc volume
- **proof_uses_it**: True
- **explanation**: This is a special case of a Mathlib lemma. `BoxIntegral.integrable_of_continuousOn` says that a function continuous on `Box.Icc I` is box-integrable for any integration parameters `l`, any complete normed space `E` and any locally finite measure `μ`. The library theorem fixes `l := IntegrationParams.Riemann`, `E := ℝ` and `μ := volume`. The current proof is exactly that one application of the Mathlib lemma.

### [`Matrix.IsSymm.transpose_mul_add_mul`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Matrix/DiagonalStability.lean#L99-L102) — `paperlib-0121`

Snippet: `samples/paperlib/paperlib-0121.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.isSymm_transpose_add_self
- **file**: Mathlib/LinearAlgebra/Matrix/Symmetric.lean
- **derivation**: by have h := isSymm_transpose_add_self (D * A); rwa [transpose_mul, hD.eq] at h
- **explanation**: Mathlib's `isSymm_transpose_add_self (B : Matrix n n α) : (Bᵀ + B).IsSymm` is stated for any `AddCommSemigroup`. Taking `B := D * A` gives `((D * A)ᵀ + D * A).IsSymm`. Rewriting with `transpose_mul` turns `(D * A)ᵀ` into `Aᵀ * Dᵀ`, and the hypothesis `Dᵀ = D` (`hD.eq`) then gives exactly `(Aᵀ * D + D * A).IsSymm`. The library's proof does not use this lemma; it unfolds `IsSymm` and rewrites with transpose lemmas and `add_comm`, which repeats the lemma's one-line proof (`add_comm _ _`).

### [`DifferenceEquation.tendsto_pow_nat_mul_rpow_zero`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/DifferenceEquation/BirkhoffAdams.lean#L309-L313) — `paperlib-0124`

Snippet: `samples/paperlib/paperlib-0124.lean`

- **verdict**: `duplicate`
- **mathlib_declaration**: tendsto_pow_const_mul_const_pow_of_lt_one
- **file**: Mathlib/Analysis/SpecificLimits/Normed.lean
- **derivation**: tendsto_pow_const_mul_const_pow_of_lt_one K hq0 hq1
- **proof_uses_it**: True
- **explanation**: Mathlib's `tendsto_pow_const_mul_const_pow_of_lt_one (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (h'r : r < 1) : Tendsto (fun n ↦ n ^ k * r ^ n : ℕ → ℝ) atTop (𝓝 0)` is the same statement. Only the variable names, the argument order and how the cast is written differ. The library's proof is exactly this lemma applied.

### [`NumberTheory.UnitaryShimura.VerschiebungRankLocus.isUnit_zmodPrimePowToPrimeHom_iff`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/UnitaryShimura/VerschiebungRankCore/HasseModularWeight.lean#L732-L739) — `paperlib-0146`

Snippet: `samples/paperlib/paperlib-0146.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: ZMod.isLocalHom_castHom_pow
- **file**: Mathlib/RingTheory/ZMod/LocalRing.lean
- **derivation**: haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩; haveI := ZMod.isLocalHom_castHom_pow (n := p) (Nat.ne_of_gt hk)
exact isUnit_map_iff (ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)) u
- **explanation**: The library defines `zmodPrimePowToPrimeHom p hk := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)`. Mathlib's `ZMod.isLocalHom_castHom_pow {n r} [NeZero n] (hr : r ≠ 0) : IsLocalHom (castHom (dvd_pow_self n hr) (ZMod n))` says this reduction map is a local ring homomorphism. Here it is instantiated with n := p, which is nonzero because p is prime. The generic `isUnit_map_iff f [IsLocalHom f] a : IsUnit (f a) ↔ IsUnit a` then gives the theorem's iff. That step only unfolds the meaning of IsLocalHom; the mathematical content is in `isLocalHom_castHom_pow`. Mathlib's lemma is more general (any nonzero n, not only primes) but is stated as IsLocalHom rather than as an iff, hence special_case. The library's proof does not use it: it goes through its own lemma about surjective maps with nilpotent kernel and a hand-made nilpotency argument. The derivation has not been compiled.

### [`PaperLib.List.isPrefixClosedTree_iff_append_singleton`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/Enumerative/HeapTree/Basic.lean#L72-L79) — `paperlib-0154`

Snippet: `samples/paperlib/paperlib-0154.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Descriptive.Tree.mem_of_prefix
- **file**: Mathlib/SetTheory/Descriptive/Tree.lean
- **derivation**: ⟨fun hT _ _ h ↦ hT (prefix_append _ _) h, fun h _ _ hxy hy ↦
  Descriptive.Tree.mem_of_prefix (T := ⟨(T : Set (List α)), h⟩) hxy hy⟩
- **explanation**: I found a close match but no exact duplicate. Mathlib's `Descriptive.tree A` is defined as the sets `T : Set (List A)` with `∀ ⦃x⦄ ⦃a⦄, x ++ [a] ∈ T → x ∈ T`. The library's one-step hypothesis has exactly this form, applied to the `Finset` coerced to a set. `Descriptive.Tree.mem_of_prefix` says `x <+: y → y ∈ T → x ∈ T` for such a tree, which is what `IsPrefixClosedTree` asks for.

So the hard direction (the one-step condition implies prefix-closure) is Mathlib's lemma applied to the tree `⟨↑T, h⟩`. That lemma does the same induction over appended elements that the library proof does by hand. The easy direction is immediate from `prefix_append`.

The library's own proof does not use this lemma; it repeats the induction with `List.reverseRecOn`. I could not compile the derivation. It assumes that membership in `⟨↑T, h⟩` reduces to `x ∈ T` by definition, and that `h` is accepted as a proof of `↑T ∈ Descriptive.tree α`; both should hold by unfolding `CompleteSublattice.mk'` and `SetLike.instSubtypeSet`.

### [`ProbabilityTheory.DiscreteFactorGraph.minEnergy_le_energy`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/GraphicalModel/MinSum.lean#L200-L206) — `paperlib-0160`

Snippet: `samples/paperlib/paperlib-0160.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.inf'_le
- **file**: Mathlib/Order/Finset/Lattice/Fold.lean
- **derivation**: by classical; rw [minEnergy_def]; exact Finset.inf'_le FG.energy (Finset.mem_univ x)
- **proof_uses_it**: True
- **explanation**: This theorem is a special case of `Finset.inf'_le`. The library defines `minEnergy` as `Finset.univ.inf' Finset.univ_nonempty FG.energy`, a thin wrapper around `Finset.inf'`. Unfolding it turns the goal into `Finset.univ.inf' _ FG.energy ≤ FG.energy x`. That is `Finset.inf'_le` (`a ∈ s → s.inf' H f ≤ f a`) with `s := Finset.univ`, `f := FG.energy` and membership given by `Finset.mem_univ x`. The current proof already does exactly this, using only the unfolding lemma `minEnergy_def` as glue. I took the file path from memory and did not open the Mathlib source to check `Finset.inf'_le`'s statement.

### [`WeightedGraph.vertexSetMeasure_union_le`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/WeightedGraph/NormalizedLaplacian.lean#L147-L156) — `paperlib-0169`

Snippet: `samples/paperlib/paperlib-0169.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: ENNReal.tsum_union_le
- **file**: Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean
- **derivation**: ENNReal.tsum_union_le (fun x ↦ ENNReal.ofReal (μ x)) A B
- **explanation**: The library defines `vertexSetMeasure μ B` as `∑' x : B, ENNReal.ofReal (μ x)`, and `vertexSetMeasure_def` holds by `rfl`. Mathlib's `ENNReal.tsum_union_le (f : α → ℝ≥0∞) (s t : Set α)` states `∑' x : ↑(s ∪ t), f x ≤ ∑' x : s, f x + ∑' x : t, f x`. Taking `f := fun x ↦ ENNReal.ofReal (μ x)` gives the theorem once the definition is unfolded, so the term above should typecheck by definitional unfolding (I could not run Lean to confirm). Otherwise, `rw [vertexSetMeasure_def, vertexSetMeasure_def, vertexSetMeasure_def]; exact ENNReal.tsum_union_le _ A B` works. The general `tsum_union_le` in `Mathlib/Topology/Algebra/InfiniteSum/Order.lean` would also do. The library's current proof does not use either lemma: it rewrites the sums as indicator sums and compares them term by term.

### [`PaperLib.Semigroup.finite_polycyclicGeneratingSet_polycyclicSubmonoid`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/GroupTheory/InverseSemigroup/PolycyclicMonoid/Submonoid.lean#L735-L738) — `paperlib-0174`

Snippet: `samples/paperlib/paperlib-0174.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Set.Finite.preimage
- **file**: Mathlib/Data/Set/Finite/Basic.lean
- **derivation**: hFfin.preimage Subtype.coe_injective.injOn
- **proof_uses_it**: True
- **explanation**: This is a special case of `Set.Finite.preimage`. That lemma says: if `f` is injective on `f ⁻¹' s` and `s` is finite, then `f ⁻¹' s` is finite. The set `{x : polycyclicSubmonoid F | (x : S) ∈ F}` is, by definition, the preimage `Subtype.val ⁻¹' F`. Taking `f := Subtype.val` and `s := F` gives the theorem, and injectivity comes from `Subtype.coe_injective.injOn`. The library's current proof already does exactly this in one line. Nothing about polycyclic monoids is used: the theorem only says that the preimage of a finite set under the coercion from a subtype is finite. I also checked the variants `Finite.preimage_embedding` and `Finite.preimage'` and searched for a lemma stated directly for `Subtype.val` preimages, but found none.

### [`InformationTheory.logb_eq_logb_mul_logb`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/InformationTheory/Entropy/MultivariateGaussian.lean#L352-L356) — `paperlib-0177`

Snippet: `samples/paperlib/paperlib-0177.lean`

- **verdict**: `duplicate`
- **mathlib_declaration**: Real.mul_logb
- **file**: Mathlib/Analysis/SpecialFunctions/Log/Base.lean
- **derivation**: (Real.mul_logb ha_pos.ne' ha_ne (by linarith)).symm
- **proof_uses_it**: True
- **explanation**: Real.mul_logb (h₁ : b ≠ 0) (h₂ : b ≠ 1) (h₃ : b ≠ -1) : logb a b * logb b c = logb a c. With a,b,c ↦ b,a,x, this is the library's equation with the two sides swapped. Mathlib's hypotheses (base ≠ 0, ≠ 1, ≠ -1) are weaker than the library's (0 < a, a ≠ 1) and follow from them by routine glue (ne', linarith). So Mathlib's lemma covers the theorem's own setting without specialising anything. The current proof is exactly this application.

### [`ProbabilityTheory.complexGramMatrix_isHermitian`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/LinearModel/ComplexOLS.lean#L88-L92) — `paperlib-0182`

Snippet: `samples/paperlib/paperlib-0182.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.isHermitian_conjTranspose_mul_self
- **file**: Mathlib/LinearAlgebra/Matrix/Hermitian.lean
- **derivation**: Matrix.isHermitian_conjTranspose_mul_self A
- **explanation**: The library defines `complexGramMatrix A` as `Aᴴ * A` (`complexGramMatrix_def` holds by rfl). Mathlib's `Matrix.isHermitian_conjTranspose_mul_self` proves `(Aᴴ * A).IsHermitian` for any `A : Matrix m n α` with `[Fintype m]`, where `α` is a general star-semiring. The library theorem is that lemma with `α := ℂ`, after unfolding the library's wrapper definition. The library proof repeats Mathlib's own proof of the lemma (the same `rw` chain) rather than citing it.

### [`UnitaryShimura.RallisDoubling.det_sigmaConjTranspose`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/UnitaryShimura/RallisPolarization.lean#L159-L164) — `paperlib-0196`

Snippet: `samples/paperlib/paperlib-0196.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: RingHom.map_det
- **file**: Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean
- **derivation**: by rw [sigmaConjTranspose_def, Matrix.det_transpose]; exact (RingHom.map_det σ A).symm
- **proof_uses_it**: True
- **explanation**: This is a special case of `RingHom.map_det`. The library defines `sigmaConjTranspose σ A` as `(A.map σ)ᵀ`, so the theorem says `det (A.map σ)ᵀ = σ (det A)`. Mathlib's `RingHom.map_det` states `f M.det = Matrix.det (f.mapMatrix M)`, and `f.mapMatrix M` is `M.map f`. The derivation unfolds the definition, removes the transpose by rewriting with the simp lemma `Matrix.det_transpose`, and then applies `RingHom.map_det σ A` in the symmetric direction. The library's current proof does exactly this. This is a borderline call: it counts the `Matrix.det_transpose` rewrite as routine glue, not as a second substantial Mathlib result. Mathlib's `Matrix.det_conjTranspose` does not apply here, because it requires a `StarRing` rather than an arbitrary ring endomorphism σ.

### [`windingAngleSum_add`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Topology/BorsukUlam/WindingDegree.lean#L308-L314) — `paperlib-0219`

Snippet: `samples/paperlib/paperlib-0219.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.sum_range_add
- **file**: Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean
- **derivation**: Finset.sum_range_add _ m₁ m₂
- **proof_uses_it**: True
- **explanation**: This is a special case of `Finset.sum_range_add`. The library defines `windingAngleSum z hN m t` as `∑ k ∈ Finset.range m, Complex.arg (windingStep z hN t k)`, and the two are equal by definition (`rfl`). `Finset.sum_range_add` is the additive form, generated by `to_additive`, of `Finset.prod_range_add (f : ℕ → M) (n m : ℕ)`, which states `∏ x ∈ range (n + m), f x = (∏ x ∈ range n, f x) * ∏ x ∈ range m, f (n + x)`. Taking `f k := Complex.arg (windingStep z hN t k)`, `n := m₁` and `m := m₂`, and unfolding the definition, gives exactly this lemma. The library's current proof is already this single application, `Finset.sum_range_add _ m₁ m₂`. Nothing in the statement goes beyond splitting a sum over a range, so the lemma only restates the Mathlib result for this particular function.

### [`PaperLib.Algebra.KTheory.MilnorMoore.totalProj_one_zero`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Algebra/KTheory/QuillenFiniteness/MilnorMoorePrimitive.lean#L261-L263) — `paperlib-0261`

Snippet: `samples/paperlib/paperlib-0261.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: DirectSum.decompose_of_mem_same
- **file**: Mathlib/Algebra/DirectSum/Decomposition.lean
- **derivation**: Subtype.ext (DirectSum.decompose_of_mem_same (GradedComponent V) (one_mem_gradedComponent_zero V))
- **explanation**: This is a special case of `DirectSum.decompose_of_mem_same`. The library's `totalProj V m` is defined as `(DFinsupp.lapply m).comp (DirectSum.decomposeAlgEquiv (GradedComponent V)).toLinearMap`, so `totalProj V m x` unfolds by definition to `DirectSum.decompose (GradedComponent V) x m`. Mathlib's `DirectSum.decompose_of_mem_same` says `(decompose ℳ x i : M) = x` whenever `x ∈ ℳ i`. Taking `x = 1`, `i = 0`, and the library's membership proof `one_mem_gradedComponent_zero V` gives the coerced version of the statement; `Subtype.ext` then gives the equality of subtype elements. The library proof goes through its own lemma `totalProj_coe_same` instead, which is itself just Mathlib's `DirectSum.decompose_coe` / `decompose_of_mem_same` behind the library wrapper. I could not run Lean, so I have not checked the one-line derivation. It depends on the elaborator seeing through `totalProj` and `weightedDecomposeAlgEquiv` by definitional unfolding. If it does not, it can be unfolded first with `simp only [totalProj, weightedDecomposeAlgEquiv]`. The `special_case` verdict is a judgment call: `totalProj` is a thin wrapper around Mathlib's `decompose`, so I counted the content as Mathlib's, not the library's own.

### [`ProbabilityTheory.projectedDrift_zero`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Diffusion/ProjectedDiffusion.lean#L113-L116) — `paperlib-0279`

Snippet: `samples/paperlib/paperlib-0279.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: MeasureTheory.integral_zero
- **file**: Mathlib/MeasureTheory/Integral/Bochner/Basic.lean
- **derivation**: by simpa [projectedDrift_apply] using MeasureTheory.integral_zero F G (μ := κ x)
- **proof_uses_it**: True
- **explanation**: The library defines `projectedDrift κ f x` as `∫ y, f (x, y) ∂(κ x)`, so it is a thin wrapper around the Bochner integral. Unfolding it with `projectedDrift_apply` and simplifying `Pi.zero_apply` turns the statement into `∫ _ , (0 : G) ∂(κ x) = 0`. That is `MeasureTheory.integral_zero` with the measure set to `κ x`. The library's proof (`simp [projectedDrift_apply]`) already uses this lemma through the simp set. The result does nothing more than restate Mathlib's `integral_zero` for this wrapper definition. This is a borderline case, since `integral_zero` is also a generic simp lemma.

### [`MetricGraph.strictMono_intrinsicCechThresholds`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/MetricGraph/IntrinsicCechDiagram.lean#L117-L119) — `paperlib-0292`

Snippet: `samples/paperlib/paperlib-0292.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: OrderEmbedding.strictMono
- **file**: Mathlib/Order/Hom/Basic.lean
- **derivation**: G.intrinsicCechThresholds.strictMono
- **proof_uses_it**: True
- **explanation**: This is a special case of `OrderEmbedding.strictMono`, and the current proof already uses it. The library defines `G.intrinsicCechThresholds : Fin G.intrinsicCechThresholdSet.card ↪o ℝ` as `G.intrinsicCechThresholdSet.orderEmbOfFin rfl`, which is Mathlib's sorted enumeration of a finset. Mathlib's `OrderEmbedding.strictMono` (`protected theorem strictMono : StrictMono f` for `f : α ↪o β` between preorders) gives the result by taking `f := G.intrinsicCechThresholds`. That is exactly what the one-line proof does.

The match is close to the borderline. `OrderEmbedding.strictMono` is a generic structure lemma, much like the excluded homomorphism laws. I still chose `special_case` rather than `none_found`: the library definition is only a wrapper around Mathlib's `Finset.orderEmbOfFin`. So the content (the sorted enumeration of a finite set of reals is strictly increasing) comes from Mathlib, not from the library.

### [`PaperLib.Polynomial.pairwise_le_sortedRootsAsc`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/Polynomial/HyperbolicPolynomial/Basic.lean#L270-L271) — `paperlib-0311`

Snippet: `samples/paperlib/paperlib-0311.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Multiset.pairwise_sort
- **file**: Mathlib/Data/Multiset/Sort.lean
- **derivation**: Multiset.pairwise_sort P.roots (· ≤ ·)
- **proof_uses_it**: True
- **explanation**: This is a special case of `Multiset.pairwise_sort`, and the library's proof already applies that lemma directly. The library defines `sortedRootsAsc P := P.roots.sort (· ≤ ·)`, which simply renames Mathlib's `Multiset.sort` applied to `P.roots`. Mathlib's `Multiset.pairwise_sort : (sort s r).Pairwise r` states that sorting a multiset produces a list ordered by the relation it was sorted with. Taking `s := P.roots` and `r := (· ≤ ·)` gives exactly this theorem, after unfolding the definition, which holds by `rfl`. The mathematical content, that the result of a sort is ordered, comes entirely from the Mathlib lemma.

### [`Finset.toGroupRing_union_disjoint`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/InformationTheory/Coding/MooreCayleySets.lean#L92-L95) — `paperlib-0321`

Snippet: `samples/paperlib/paperlib-0321.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.sum_union
- **file**: Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean
- **derivation**: by rw [toGroupRing_def, toGroupRing_def, toGroupRing_def, sum_union h]
- **proof_uses_it**: True
- **explanation**: The library defines `Finset.toGroupRing D` as `∑ g ∈ D, MonoidAlgebra.single g (1 : ℤ)`. Once that definition is unfolded, the statement is `Finset.sum_union` (the additive form of `Finset.prod_union`: the sum over `s₁ ∪ s₂` equals the sum over `s₁` plus the sum over `s₂` when the two are disjoint), with `f := fun g => single g 1`. The current proof already does exactly this. It is borderline because `toGroupRing` is the library's own definition. I chose special_case because `sum_union` carries all of the mathematical content.

### [`ProbabilityTheory.gramMatrix_apply`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/LinearModel/MultipleOLS.lean#L80-L83) — `paperlib-0368`

Snippet: `samples/paperlib/paperlib-0368.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.mul_apply
- **file**: Mathlib/Data/Matrix/Mul.lean
- **derivation**: by rw [gramMatrix_def, Matrix.mul_apply]; rfl
- **proof_uses_it**: True
- **explanation**: The library defines `gramMatrix X := Xᵀ * X`; `gramMatrix_def` holds by rfl. Mathlib's `Matrix.mul_apply` states `(M * N) i k = ∑ j, M i j * N j k`. Instantiating M := Xᵀ and N := X gives `∑ i, Xᵀ j i * X i k`, which is definitionally `∑ i, X i j * X i k` (`transpose_apply` is rfl). So the lemma is `Matrix.mul_apply` applied to Xᵀ * X after unfolding the library's abbreviation. The current proof already uses it via `simp [gramMatrix_def, Matrix.mul_apply]`. The suggested derivation uses only `rw` and `rfl` but has not been compiled. This is borderline: `Matrix.mul_apply` is itself an rfl unfolding lemma. I found no dedicated Mathlib lemma for the entries of `Aᵀ * B` or `Aᵀ * A`; Mathlib's `Matrix.gram` is a different (inner-product) object.

### [`TauCeti.Manifold.foliatedFrameVec_mem`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Foliation/Operators.lean#L852-L855) — `paperlib-0400`

Snippet: `samples/paperlib/paperlib-0400.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Submodule.starProjection_apply_mem
- **file**: Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean
- **derivation**: Submodule.starProjection_apply_mem _ _
- **proof_uses_it**: True
- **explanation**: `foliatedFrameVec I D f i x` is by definition (rfl) `(D x).starProjection (ambientTangentVec I f i x)`. Mathlib's `Submodule.starProjection_apply_mem (U) [U.HasOrthogonalProjection] (x) : U.starProjection x ∈ U` gives the theorem by instantiating `U := D x` and the vector `ambientTangentVec I f i x`. The projection-lands-in-subspace content is entirely Mathlib's; the library definition only fixes the particular submodule and vector.

### [`PaperLib.SimpleGraph.hasNoIsolatedVertices_of_connected_nontrivial`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/SimpleGraph/DistinguishingColoring/Basic.lean#L347-L356) — `paperlib-0462`

Snippet: `samples/paperlib/paperlib-0462.lean`

- **verdict**: `duplicate`
- **mathlib_declaration**: SimpleGraph.Preconnected.exists_adj_of_nontrivial
- **file**: Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean
- **derivation**: fun v => h.preconnected.exists_adj_of_nontrivial v
- **explanation**: The library defines `SimpleGraph.HasNoIsolatedVertices G` as `∀ v, ∃ w, G.Adj v w`, and its `hasNoIsolatedVertices_iff` is `Iff.rfl`. Mathlib's `Preconnected.exists_adj_of_nontrivial [Nontrivial V] (h : G.Preconnected) (v : V) : ∃ u, G.Adj v u` states exactly this unfolded conclusion. It assumes only `Preconnected`, which is weaker than the theorem's `Connected`. Mathlib's proof uses the same argument: pick a vertex different from `v`, take a walk to it, and use its first edge.

### [`Matrix.map_comp_mem_linearSolSet`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/Diophantine/LinearSystem.lean#L246-L254) — `paperlib-0508`

Snippet: `samples/paperlib/paperlib-0508.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: RingHom.map_mulVec
- **file**: Mathlib/Data/Matrix/Mul.lean
- **derivation**: by rw [mem_linearSolSet_iff] at hx ⊢; ext i; rw [← RingHom.map_mulVec, hx, Function.comp_apply]
- **explanation**: `linearSolSet A b` is the library's own wrapper `{x | A *ᵥ x = b}` (`mem_linearSolSet_iff` holds by `rfl`). Unfolded, the theorem says: if `A *ᵥ x = b`, then `A.map f *ᵥ (f ∘ x) = f ∘ b`. Mathlib's `RingHom.map_mulVec` states `f ((M *ᵥ v) i) = (M.map f *ᵥ (f ∘ v)) i` for `f : R →+* S` over `NonAssocSemiring`, which is weaker than the theorem's `CommSemiring`. The theorem follows by rewriting backwards with this lemma at each index `i` and then substituting `hx`. The library's proof does not use it: it re-derives it by unfolding `mulVec` and `dotProduct` and applying `map_sum` and `map_mul`. Mathlib has no `linearSolSet`, so this is not an exact duplicate.

### [`NumericalAnalysis.blockMatrixOf_mul`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumericalAnalysis/TimeIntegration/OscillatoryBlockExp.lean#L400-L403) — `paperlib-0556`

Snippet: `samples/paperlib/paperlib-0556.lean`

- **verdict**: `duplicate`
- **mathlib_declaration**: Matrix.compRingEquiv
- **file**: Mathlib/Data/Matrix/Composition.lean
- **derivation**: (map_mul (Matrix.compRingEquiv s n R) (Matrix.of M) (Matrix.of N)).symm
- **explanation**: The library's `blockMatrixOf M = Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2` is definitionally Mathlib's `Matrix.comp s s n n R (Matrix.of M)`, since `comp` has `toFun m ik jl := m ik.1 jl.1 ik.2 jl.2`. `Matrix.compRingEquiv I J R : Matrix I I (Matrix J J R) ≃+* Matrix (I × J) (I × J) R` bundles `comp` as a ring equivalence, and its multiplicativity (`map_mul'`, proved with `Matrix.sum_apply` and `Fintype.sum_prod_type`) is exactly block-matrix multiplication: comp (A * B) = comp A * comp B. The right-hand side `blockMatrixOf fun i j ↦ ∑ k, M i k * N k j` is comp of `Matrix.of M * Matrix.of N`, since that product's (i,j) entry unfolds to `∑ k, M i k * N k j`. Mathlib's assumptions `[AddCommMonoid R] [Mul R] [Fintype I] [Fintype J]` are weaker than the theorem's, so it applies in the theorem's own setting. There is no standalone `comp_mul` lemma: the content sits in `compRingEquiv`'s multiplicativity. The library proof re-derives it by an entrywise `ext`/`simp` and does not use it. The replacement term was not run; it should check by unfolding definitions.

### [`PaperLib.Order.isAntichain_maximals`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Order/Lattice/MinimalUpperBound/MubCompletePoset.lean#L632-L636) — `paperlib-0591`

Snippet: `samples/paperlib/paperlib-0591.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: setOfPred_maximal_antichain
- **file**: Mathlib/Order/Antichain.lean
- **derivation**: setOfPred_maximal_antichain (· ∈ S)
- **explanation**: The theorem is a special case of `setOfPred_maximal_antichain`, with `P := (· ∈ S)`. In a partial order, Mathlib's lemma states `setOfPred_maximal_antichain (P : α → Prop) : IsAntichain (· ≤ ·) {x | Maximal P x}`. Taking `P := (· ∈ S)` gives the library statement exactly. Because this fixes an argument to a specific predicate, it counts as a special case rather than a duplicate. The older name `setOf_maximal_antichain` is a deprecated alias of this lemma. The library's proof does not use the Mathlib lemma; it unfolds `IsAntichain` and argues with `Maximal.eq_of_le` directly.

### [`Metric.exists_mem_dist_eq_infDist`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Euclidean/PointCloudMetric.lean#L147-L152) — `paperlib-0610`

Snippet: `samples/paperlib/paperlib-0610.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: IsCompact.exists_infDist_eq_dist
- **file**: Mathlib/Topology/MetricSpace/HausdorffDistance.lean
- **derivation**: let ⟨y, hy, h⟩ := B.finite_toSet.isCompact.exists_infDist_eq_dist (Finset.coe_nonempty.mpr hB) x
⟨y, hy, h.symm⟩
- **explanation**: Mathlib's `IsCompact.exists_infDist_eq_dist` (with `[PseudoMetricSpace α]`) states that for a compact, nonempty `s` and any `x`, `∃ y ∈ s, infDist x s = dist x y`. Taking `s := (B : Set X)` gives the library's theorem. Compactness comes from `Finset.finite_toSet` then `Set.Finite.isCompact`, nonemptiness from `Finset.coe_nonempty.mpr hB`, and `.symm` flips the equation to the library's `dist x y = infDist x B`. The library's proof does not use this lemma: it applies `Finset.exists_min_image` and proves the equality by antisymmetry with `infDist_le_dist_of_mem` and `le_infDist`. The derivation has not been compiled.

### [`PaperLib.Optimization.trace_diagonal_conjTranspose_mul_diagonal_mul`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/Nonconvex/MajorizationMinimization/TorusQuadraticMM.lean#L596-L606) — `paperlib-0666`

Snippet: `samples/paperlib/paperlib-0666.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.dotProduct_vecMul_hadamard
- **file**: Mathlib/LinearAlgebra/Matrix/Hadamard.lean
- **derivation**: by rw [dotProduct_mulVec, dotProduct_vecMul_hadamard, diagonal_conjTranspose, transpose_mul, transpose_transpose, diagonal_transpose]; simp only [Matrix.mul_assoc]
- **proof_uses_it**: True
- **explanation**: The theorem is a special case of Mathlib's `Matrix.dotProduct_vecMul_hadamard`, which states `v ᵥ* (A ⊙ B) ⬝ᵥ w = trace (diagonal v * A * (B * diagonal w)ᵀ)`. Take `A := P`, `B := Qᵀ`, `v := star v` and `w := v`. The right-hand side then becomes `trace (diagonal (star v) * P * (Qᵀ * diagonal v)ᵀ)`, which simplifies to `trace (diagonal (star v) * P * (diagonal v * Q))`.

The rest is routine rewriting:
- `dotProduct_mulVec` turns the theorem's `star v ⬝ᵥ (M *ᵥ v)` into `star v ᵥ* M ⬝ᵥ v`.
- `diagonal_conjTranspose` turns `(diagonal v)ᴴ` into `diagonal (star v)`.
- `transpose_mul`, `transpose_transpose` and `diagonal_transpose` simplify the transposes.
- `mul_assoc` regroups the products.

The library's proof already applies this lemma, with the same rewrites. I could not run Lean, so the one-line derivation is unchecked.

### [`PaperLib.InformationTheory.det_one_add_mul_comm`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/InformationTheory/ChannelCapacity/GaussianMIMO/Channel.lean#L587-L594) — `paperlib-0674`

Snippet: `samples/paperlib/paperlib-0674.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.det_one_add_mul_comm
- **file**: Mathlib/LinearAlgebra/Matrix/SchurComplement.lean
- **derivation**: Matrix.det_one_add_mul_comm A B
- **explanation**: Mathlib's `Matrix.det_one_add_mul_comm` (the Weinstein–Aronszajn identity) states, for any commutative ring α and any finite index types m and n with decidable equality, that for A : Matrix m n α and B : Matrix n m α we have det (1 + A * B) = det (1 + B * A). The library theorem is this statement with α := ℂ and with the index types set to Fin m and Fin n. Because those arguments are instantiated, the verdict is special_case rather than duplicate, but the derivation is the single term `Matrix.det_one_add_mul_comm A B`. The library's own proof does not use this declaration. It splits into the cases m ≤ n and n ≤ m and applies its own lemma `det_one_add_mul_comm_of_le` in each.

### [`PaperLib.Matrix.exists_isMinOn_abs_comp_add_Icc`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Optimization/Nonconvex/SparseRecovery/SliceActiveIndex.lean#L611-L622) — `paperlib-0680`

Snippet: `samples/paperlib/paperlib-0680.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: IsCompact.exists_isMinOn
- **file**: Mathlib/Topology/Order/Compact.lean
- **derivation**: isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by linarith)) (by fun_prop)
- **proof_uses_it**: True
- **explanation**: The theorem is Mathlib's extreme value theorem `IsCompact.exists_isMinOn` (a continuous function on a nonempty compact set attains its minimum), applied with s = Icc (-κ - t) (κ - t) and f = fun s' ↦ |g (t + s')|. The only side goals are that the interval is nonempty (follows from 0 ≤ κ by linarith) and that f is continuous (fun_prop or continuity). The library's proof already applies this lemma directly to these two facts.

### [`TauCeti.PopovProof.mkTypeDMatrix_inr_inl`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/AlgebraicGeometry/SphericalFlagVariety/PopovOppD.lean#L133-L136) — `paperlib-0689`

Snippet: `samples/paperlib/paperlib-0689.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.fromBlocks_apply₂₁
- **file**: Mathlib/Data/Matrix/Block.lean
- **derivation**: Matrix.fromBlocks_apply₂₁ A B C (-Aᵀ) a b
- **explanation**: The library defines `mkTypeDMatrix K A B C := Matrix.fromBlocks A B C (-Aᵀ)`. Mathlib's `Matrix.fromBlocks_apply₂₁` says `fromBlocks A B C D (Sum.inr i) (Sum.inl j) = C i j` for any `D`. Setting `D := -Aᵀ` and unfolding the library's definition gives this theorem. Both proofs are `rfl`. The library's proof is `by rfl` and does not cite the Mathlib lemma. This is borderline: the definition is a thin wrapper around `fromBlocks`, and all the content is the `fromBlocks` entry lemma.

### [`LieAlgebra.DeformedSl2.sigmaE_C`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Algebra/Lie/Sl2Deformation/Basic.lean#L59-L60) — `paperlib-0690`

Snippet: `samples/paperlib/paperlib-0690.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Polynomial.aeval_C
- **file**: Mathlib/Algebra/Polynomial/AlgebraMap.lean
- **derivation**: Polynomial.aeval_C _ a
- **proof_uses_it**: True
- **explanation**: This is a special case of `Polynomial.aeval_C`, and the current proof already applies it directly. The library defines `sigmaE R u` as `Polynomial.aeval (X - C (2 * u))`, with `A := R[X]`. Mathlib's `Polynomial.aeval_C` states `aeval x (C r) = algebraMap R A r`. Taking `x := X - C (2 * u)` gives the theorem: `algebraMap R R[X] a` is `C a` by definition, so the term proof type-checks as written. Admittedly, the result has very little content beyond this unfolding.

### [`FiniteFieldRestriction.dotProd_smul_left`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/FiniteFieldRestriction/Basic.lean#L76-L78) — `paperlib-0712`

Snippet: `samples/paperlib/paperlib-0712.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: smul_dotProduct
- **file**: Mathlib/Data/Matrix/Mul.lean
- **derivation**: smul_dotProduct a x y
- **explanation**: The library's `dotProd x y := ∑ i : Fin m, x i * y i` is definitionally Mathlib's `dotProduct` (`x ⬝ᵥ y`, defined as `∑ i, v i * w i`) with the index type fixed to `Fin m`. Mathlib's `smul_dotProduct [IsScalarTower R α α] (x : R) (v w : m → α) : x • v ⬝ᵥ w = x • (v ⬝ᵥ w)` gives the theorem with index type `Fin m`, `α := F` and `R := F`; the scalar-tower condition holds automatically because `F` is a commutative semiring. `a • (x ⬝ᵥ y)` is definitionally `a * dotProd x y` (smul_eq_mul). This needs Lean to unfold `dotProd` and fixes arguments to specific values, hence special_case rather than duplicate. The derivation is untested because Lean could not be run; if it does not typecheck by unfolding, use `by simpa [dotProd, dotProduct] using smul_dotProduct a x y`. The library's current proof unfolds `dotProd` and uses `Finset.mul_sum` instead of this lemma.

### [`SimpleGraph.isPath_append_of_disjoint_tail`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/GroupTheory/HyperbolicProjectionHierarchy/BowditchBoundary/Basic.lean#L101-L108) — `paperlib-0776`

Snippet: `samples/paperlib/paperlib-0776.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: SimpleGraph.Walk.isPath_append
- **file**: Mathlib/Combinatorics/SimpleGraph/Paths.lean
- **derivation**: (Walk.isPath_append p₁ p₂).mpr ⟨hp₁, hp₂.tail, fun x hx hy ↦ hdisj x hy hx⟩
- **explanation**: Mathlib's `Walk.isPath_append` states `(p.append q).IsPath ↔ p.IsPath ∧ q.tail.IsPath ∧ p.support.Disjoint q.support.tail`. The library theorem is a weaker form of the `.mpr` direction. It assumes `p₂.IsPath`, which is stronger than `p₂.tail.IsPath`; Mathlib's `IsPath.tail` bridges the two. Its pointwise hypothesis `hdisj` is `List.Disjoint` with the two membership arguments swapped. This is a one-line derivation, not compiled here. The library's current proof unfolds to `List.nodup_append` instead of using this lemma.

### [`EuclideanGeometry.planarCurveSpeed_pos_iff`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/Euclidean/SignedDistance/PlanarCurve.lean#L189-L190) — `paperlib-0801`

Snippet: `samples/paperlib/paperlib-0801.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: norm_pos_iff
- **file**: Mathlib/Analysis/Normed/Group/Basic.lean
- **derivation**: norm_pos_iff
- **proof_uses_it**: True
- **explanation**: The library defines `planarCurveSpeed γ θ := ‖deriv γ θ‖`, which unfolds by `rfl`. So the lemma reads `0 < ‖deriv γ θ‖ ↔ deriv γ θ ≠ 0`. That is Mathlib's `norm_pos_iff` (`0 < ‖a‖ ↔ a ≠ 0`, the additive version of `norm_pos_iff'`) with `a := deriv γ θ` in `EuclideanSpace ℝ (Fin 2)`. The only glue is unfolding the library's wrapper definition. The library's proof is already the bare term `norm_pos_iff`.

### [`UnitaryShimura.HenselHermitianDensity.splitSwapInvolution_involutive`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/UnitaryShimura/HermitianDensity/SesquilinearGramCount.lean#L404-L409) — `paperlib-0839`

Snippet: `samples/paperlib/paperlib-0839.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Prod.swap_swap
- **file**: Init/Data/Prod.lean
- **derivation**: fun p => Prod.swap_swap p
- **explanation**: `splitSwapInvolution N` is a library ring hom whose underlying function is `p ↦ (p.2, p.1)`, i.e. `Prod.swap` (Mathlib's `RingEquiv.prodComm` packages the same map). `Function.Involutive f` unfolds to `∀ x, f (f x) = x`. Core's `Prod.swap_swap : ∀ x : α × β, swap (swap x) = x` at `α = β = ZMod N` gives exactly this, since the ring-hom application reduces by definition to `Prod.swap`. The suggested derivation relies on that definitional unfolding and was not compiled. The library proves it instead by `ext` and `rfl` on each component. I found no Mathlib lemma named `Prod.swap_involutive` or `involutive_swap`; core's `Prod.swap_swap` carries the content.

### [`Units.isIntegral_zmodFourShearUnit`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/RingTheory/Adjoin/Unit.lean#L495-L509) — `paperlib-0845`

Snippet: `samples/paperlib/paperlib-0845.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.isIntegral
- **file**: Mathlib/LinearAlgebra/Matrix/Charpoly/Minpoly.lean
- **derivation**: Matrix.isIntegral _
- **explanation**: The theorem is a special case of `Matrix.isIntegral`, which says every square matrix over a commutative ring is integral over that ring: `theorem isIntegral : IsIntegral R M`, with `M : Matrix n n R`, `[CommRing R]`, `[DecidableEq n] [Fintype n]`. Mathlib proves it from Cayley–Hamilton, using the characteristic polynomial as the witness. Taking `R := ZMod 4`, `n := Fin 2` and `M := ↑zmodFourShearUnit` gives exactly the library's statement, so `Matrix.isIntegral _` should work as the whole proof. I have not compiled this. The library's proof does not use this lemma: it supplies the polynomial X² − 2X + 1 by hand, proves it is monic, and checks entry by entry that the matrix is a root.

### [`ProbabilityTheory.abs_graphCenteredRowVec_le_graphMaxAbsCenteredRowSum`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Statistics/TwoSampleTest/GraphAsymptotic.lean#L183-L192) — `paperlib-0848`

Snippet: `samples/paperlib/paperlib-0848.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: norm_le_pi_norm
- **file**: Mathlib/Analysis/Normed/Group/Constructions.lean
- **derivation**: (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (graphCenteredRowVec W) i)
- **explanation**: The theorem is a special case of Mathlib's `norm_le_pi_norm`, applied to `f := graphCenteredRowVec W : Fin N → ℝ`. I did not compile the derivation.

`graphCenteredRowVec W` is a function `Fin N → ℝ`, and `graphMaxAbsCenteredRowSum W` is defined as `((Finset.univ.sup fun i ↦ ‖graphCenteredRowVec W i‖₊ : ℝ≥0) : ℝ)`. That is exactly Mathlib's sup norm on functions, whose unfolding is `Pi.norm_def` (`‖f‖ = ↑(Finset.univ.sup fun b => ‖f b‖₊)`, proved by `rfl`). So `graphMaxAbsCenteredRowSum W` is definitionally `‖graphCenteredRowVec W‖`.

`norm_le_pi_norm` (the additive form of `norm_le_pi_norm'`) says `‖f i‖ ≤ ‖f‖`. With this `f`, and `Real.norm_eq_abs` turning `‖·‖` into `|·|` on the left, this is the theorem. The library's current proof does not use this lemma: it applies `Finset.le_sup` directly and then casts from `ℝ≥0` to `ℝ`.

### [`Finset.subset_symmDiffFamily_iff`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Combinatorics/SetFamily/Snevily.lean#L399-L409) — `paperlib-0851`

Snippet: `samples/paperlib/paperlib-0851.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.subset_map_symm
- **file**: Mathlib/Data/Finset/Image.lean
- **derivation**: by simpa [symmDiffFamily, map_eq_image] using
  subset_map_symm (f := (symmDiff_right_involutive S).toPerm _)
- **explanation**: The library defines `symmDiffFamily S 𝒜` as `𝒜.image (S ∆ ·)`. Mathlib's `Finset.subset_map_symm {f : α ≃ β} : s ⊆ t.map f.symm ↔ s.map f ⊆ t` gives the result once `f` is the equivalence `(symmDiff_right_involutive S).toPerm _`. Its inverse is the same map by definition (`toPerm_symm` holds by `rfl`). So `t.map f.symm` and `s.map f` become `symmDiffFamily S 𝒢` and `symmDiffFamily S ℱ` after rewriting with `map_eq_image` and the coercion simp lemmas. The derivation has not been compiled. The library's current proof argues directly from membership in `symmDiffFamily` instead.

### [`Language.PushdownAutomaton.Step.head`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Computability/Automata/PushdownAutomata.lean#L131-L134) — `paperlib-0860`

Snippet: `samples/paperlib/paperlib-0860.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Relation.ReflTransGen.head
- **file**: Mathlib/Logic/Relation.lean
- **derivation**: Relation.ReflTransGen.head h₁ h₂
- **proof_uses_it**: True
- **explanation**: `P.Steps` is defined as `Relation.ReflTransGen P.Step`. Mathlib's `Relation.ReflTransGen.head : r a b → ReflTransGen r b c → ReflTransGen r a c` holds for any relation `r`. Instantiating `r := P.Step` and unfolding `Steps` gives the theorem exactly. The library's proof is this application of the lemma.

### [`EuclideanSpace.Grassmannian.le_dim`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Geometry/BlaschkePetkantschin/Grassmannian.lean#L209-L211) — `paperlib-0879`

Snippet: `samples/paperlib/paperlib-0879.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Submodule.finrank_le
- **file**: Mathlib/LinearAlgebra/Dimension/Constructions.lean
- **derivation**: by simpa [L.finrank_eq] using Submodule.finrank_le L.toSubmodule
- **proof_uses_it**: True
- **explanation**: This is a special case of `Submodule.finrank_le`, and the library's proof already uses that lemma. `EuclideanSpace.Grassmannian n q` is the library's own structure: a submodule `toSubmodule` of `EuclideanSpace ℝ (Fin n)` together with the field `finrank_eq : finrank ℝ toSubmodule = q`. The theorem says q ≤ n, which is the statement "a subspace's dimension is at most the ambient dimension" in this setting.

Mathlib's `Submodule.finrank_le (s : Submodule R M) [Module.Finite R M] : finrank R s ≤ finrank R M` gives `finrank ℝ L.toSubmodule ≤ finrank ℝ (EuclideanSpace ℝ (Fin n))`. Two routine rewrites then finish the proof: `L.finrank_eq` turns the left side into q, and the simp lemma `finrank_euclideanSpace_fin` turns the right side into n. That is exactly what the current proof does.

The only content beyond unpacking the library's structure is Mathlib's inequality. Mathlib has no lemma about this particular structure, so the verdict is `special_case` rather than `duplicate`.

### [`PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.heckeJointEigenspace_orthogonalFamily`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/Automorphic/DefiniteUnitaryBaseChange/AlgebraicModularForms.lean#L781-L787) — `paperlib-0882`

Snippet: `samples/paperlib/paperlib-0882.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
- **file**: Mathlib/Analysis/InnerProductSpace/JointEigenspace.lean
- **derivation**: LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hSymm
- **proof_uses_it**: True
- **explanation**: Mathlib's lemma states that for symmetric operators `T : n → Module.End 𝕜 E` on an inner product space over an RCLike field 𝕜, the joint eigenspaces `⨅ j, eigenspace (T j) (γ j)` form an `OrthogonalFamily` with the `subtypeₗᵢ` embeddings. The library's `heckeJointEigenspace T χ` is by definition `⨅ h, Module.End.eigenspace (T h) (χ h)`. The theorem is therefore the lemma with 𝕜 := ℂ, E := AlgModFormSpace I Γ ρ and n := ℋ. The library's proof is exactly this application, which works because the definition unfolds definitionally. The lemma is not deprecated.

### [`PaperLib.LinearAlgebra.RankHierarchy.endShiftUp_single`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/LinearAlgebra/FreeModule/CohnRankHierarchy.lean#L458-L459) — `paperlib-0909`

Snippet: `samples/paperlib/paperlib-0909.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finsupp.mapDomain_single
- **file**: Mathlib/Data/Finsupp/Basic.lean
- **derivation**: Finsupp.mapDomain_single (f := Nat.succ)
- **proof_uses_it**: True
- **explanation**: The library defines `endShiftUp K` as `Finsupp.lmapDomain K K Nat.succ`. `Finsupp.lmapDomain_apply` holds by `rfl`, so `endShiftUp K (single n c)` is definitionally `Finsupp.mapDomain Nat.succ (single n c)`. Mathlib's `Finsupp.mapDomain_single` says `mapDomain f (single a b) = single (f a) b`. Taking `f := Nat.succ` gives `single (Nat.succ n) c`, which is `single (n + 1) c`. So the theorem is that lemma with a specific function, once the definition is unfolded. I did not compile the one-line derivation; it depends on Lean seeing these unfoldings as definitional, which they are (`rfl` lemmas). The current proof, `simp [endShiftUp_def]`, presumably goes through the simp lemmas `lmapDomain_apply` and `mapDomain_single`; I inferred this from the simp set and did not trace it. The content is thin and is mostly the library's own wrapper definition, but the mathematical fact (pushing a single forward along `Nat.succ`) is exactly `Finsupp.mapDomain_single`.

### [`FiniteField.card_monoidHom_complex`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/FieldTheory/Finite/FrobeniusOrbitPairing.lean#L600-L602) — `paperlib-0912`

Snippet: `samples/paperlib/paperlib-0912.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: AddChar.card_eq
- **file**: Mathlib/Analysis/Fourier/FiniteAbelian/PontryaginDuality.lean
- **derivation**: simpa [Fintype.card_additive] using
  (Fintype.card_congr (AddChar.toMonoidHomEquiv (A := Additive M) (M := ℂ))).symm.trans AddChar.card_eq
- **proof_uses_it**: True
- **explanation**: Mathlib's `AddChar.card_eq : card (AddChar α ℂ) = card α` holds for any finite additive commutative group `α`. Take `α := Additive M`. Mathlib's `AddChar.toMonoidHomEquiv : AddChar A M ≃ (Multiplicative A →* M)` then identifies `AddChar (Additive M) ℂ` with `Multiplicative (Additive M) →* ℂ`, which is definitionally `M →* ℂ`. `Fintype.card_additive` rewrites `card (Additive M)` back to `card M`. The library's proof does exactly this with its own equivalence `mulCharEquivAddChar` in place of Mathlib's `toMonoidHomEquiv`, so all of the mathematical content comes from `AddChar.card_eq`. The derivation was not compiled; it assumes Lean accepts `Multiplicative (Additive M)` as `M` during elaboration. I also considered `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` (about `G →* Mˣ`, stated with `Nat.card`). Using it would also need the units equivalence and a roots-of-unity instance for ℂ, which is more than two lines, so it is not cited.

### [`PiTensorProduct.isLocallyClosed_image_continuousLinearEquiv`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/LinearAlgebra/PiTensorProduct/SmoothLocus.lean#L299-L304) — `paperlib-0964`

Snippet: `samples/paperlib/paperlib-0964.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: IsLocallyClosed.preimage
- **file**: Mathlib/Topology/LocallyClosed.lean
- **derivation**: by rw [e.image_eq_preimage_symm]; exact hX.preimage e.symm.continuous
- **proof_uses_it**: True
- **explanation**: `IsLocallyClosed.preimage` says that if `s` is locally closed and `f` is continuous, then `f ⁻¹' s` is locally closed. Take `f := e.symm` and rewrite the image `e '' X` as `e.symm ⁻¹' X` with `ContinuousLinearEquiv.image_eq_preimage_symm`; that gives the theorem, and the library proof does exactly this. `IsLocallyClosed.image` would also work, since `e` is inducing and its range is all of `F` (`univ`). Grepping Mathlib for `IsLocallyClosed` lemmas about images, homeomorphisms and equivalences turned up no direct version for `Homeomorph` or `ContinuousLinearEquiv`.


## Formal Papers (DeepMind) (38 flagged)

### [`Papers.arxiv_2608_00482.adaGradPrecond_eq_sqrt_inv`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2608.00482/Papers/arxiv_2608_00482/Defs.lean#L588-L595) — `formal-papers-0024`

Snippet: `samples/formal-papers/formal-papers-0024.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.PosSemidef.inv_sqrt
- **file**: Mathlib/Analysis/Matrix/Order.lean
- **derivation**: (posSemidef_adaGradAccumulator variant f δ η x₀ k).inv_sqrt
- **proof_uses_it**: True
- **explanation**: Mathlib's `Matrix.PosSemidef.inv_sqrt` states `(CFC.sqrt A)⁻¹ = CFC.sqrt A⁻¹` for any positive semidefinite square matrix `A`. `adaGradPrecond` is by definition `(CFC.sqrt (adaGradAccumulator …))⁻¹`, so the theorem is this lemma with `A := adaGradAccumulator variant f δ η x₀ k`. The positive-semidefiniteness hypothesis is supplied by the library's own `posSemidef_adaGradAccumulator`. The current proof does exactly this. The matrix identity itself is Mathlib's; the only library-specific input is that the accumulator is positive semidefinite. That input is a library lemma rather than routine glue, which makes this a borderline call.

### [`Papers.arxiv_2505_16037.observedUtility_eq_sum_treatmentIndicator_mul`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2505.16037/Papers/arxiv_2505_16037/CausalEstimation.lean#L358-L365) — `formal-papers-0027`

Snippet: `samples/formal-papers/formal-papers-0027.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.sum_boole_mul
- **file**: Mathlib/Algebra/BigOperators/Ring/Finset.lean
- **derivation**: classical
simpa [observedUtility_apply, treatmentIndicator_eq_ite] using (Finset.sum_boole_mul Finset.univ (Ypot ω) (A ω)).symm
- **explanation**: I'm calling this a special case, though it's a borderline one. Once the library's definitions are unfolded, `observedUtility A Ypot ω` is just `Ypot ω (A ω)`. By the library lemma `treatmentIndicator_eq_ite`, `treatmentIndicator A t ω` equals `if A ω = t then 1 else 0`. So the theorem says `Ypot ω (A ω) = ∑ t, (if A ω = t then 1 else 0) * Ypot ω t`, the sifting property of the Kronecker delta.

Mathlib's `Finset.sum_boole_mul` states `∑ j ∈ s, ite (i = j) 1 0 * f j = ite (i ∈ s) (f i) 0`. Taking `s = Finset.univ`, `f = Ypot ω` and `i = A ω`, the right side reduces by simp to `Ypot ω (A ω)`, which is the theorem after unfolding. I did not compile the derivation; it relies on simp closing the `i ∈ univ` side.

The library's proof does not cite this lemma. It rewrites with `ite_mul` and lets simp finish, presumably through `Finset.sum_ite_eq`. Much of the statement comes from the library's own definitions, and the Mathlib content is a basic big-operator simp lemma, so `none_found` would also be a defensible verdict.

### [`Papers.arxiv_2307_06305.DACSR.rowptr_castSucc_le_succ`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2307.06305/Papers/arxiv_2307_06305/Storage.lean#L154-L157) — `formal-papers-0038`

Snippet: `samples/formal-papers/formal-papers-0038.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Fin.monotone_iff_le_succ
- **file**: Mathlib/Order/Fin/Basic.lean
- **derivation**: Fin.monotone_iff_le_succ.mp D.rowptr_mono r
- **explanation**: Borderline call. Mathlib's `Fin.monotone_iff_le_succ` states that `f` on `Fin (n + 1)` is `Monotone f` iff `∀ i : Fin n, f (castSucc i) ≤ f i.succ`. The library theorem is the forward direction with `f := D.rowptr`, where `D.rowptr_mono : Monotone D.rowptr` is a field of the DACSR structure. The library's proof instead applies `D.rowptr_mono` directly to `Fin.castSucc_le_succ r`. The forward direction is mathematically shallow, since it is just monotonicity applied to castSucc ≤ succ. The theorem could therefore also be read as a basic order fact about the library's own definition, which would make it `none_found`.

### [`Papers.arxiv_1810_10868.orderDiffXi_nonneg_trans`](https://github.com/google-deepmind/formal-papers-2018/blob/f049b067bc61c28892c6aa83ca78c45e88ed4389/arxiv/1810.10868/Papers/arxiv_1810_10868/BoundaryValueProblem.lean#L731-L734) — `formal-papers-0072`

Snippet: `samples/formal-papers/formal-papers-0072.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: le_trans
- **file**: Mathlib/Order/Defs/PartialOrder.lean
- **derivation**: by simp only [orderDiffXi_apply, sub_nonneg] at *; exact le_trans hab hbc
- **explanation**: `orderDiffXi a b` is defined as `b - a`. Rewriting each hypothesis and the goal with `sub_nonneg` (`0 ≤ y - x ↔ x ≤ y`) turns the statement into `a ≤ b → b ≤ c → a ≤ c` on ℝ, which is `le_trans` with `α := ℝ`. The library's definition contributes nothing beyond `b - a`. The current proof unfolds the definition and uses `linarith` rather than applying `le_trans`. Caveat: `le_trans` is a basic order axiom, so this is close to the "general principles" exclusion; I count it because the theorem's only content is transitivity of `≤`.

### [`Papers.arxiv_2212_05308.mem_poincareControlSet_iff`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2212.05308/Papers/arxiv_2212_05308/PoincareControl.lean#L215-L221) — `formal-papers-0079`

Snippet: `samples/formal-papers/formal-papers-0079.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Set.mem_image_equiv
- **file**: Mathlib/Logic/Equiv/Set.lean
- **derivation**: by rw [poincareControlSet_def]; exact Set.mem_image_equiv (f := (poincareHomeomorph T d).toEquiv)
- **explanation**: In the library, `poincareControlSet A B U T` is defined as `poincareHomeomorph T d '' autonomizedControlSet A B U T`, which `poincareControlSet_def` restates by `rfl`. Mathlib's `Set.mem_image_equiv` states `x ∈ f '' S ↔ f.symm x ∈ S` for any `f : α ≃ β`. Taking `f := (poincareHomeomorph T d).toEquiv` and `S := autonomizedControlSet A B U T` gives the theorem. The homeomorphism and its `.toEquiv`, and their inverses, should coerce to the same functions without rewriting; Mathlib uses `Set.mem_image_equiv` with `f.toEquiv` in the same way. The derivation has not been compiled. If `exact` fails on the coercions, `rw [poincareControlSet_def, Homeomorph.image_eq_preimage_symm]` followed by `rfl` should work instead. The library's proof does not use this lemma: it unfolds `Set.mem_image` and proves both directions by hand with `apply_symm_apply`.

### [`Papers.arxiv_2610_24425.IsUnitDataSites.injective`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2610.24425/Papers/arxiv_2610_24425/Preliminaries.lean#L128-L130) — `formal-papers-0113`

Snippet: `samples/formal-papers/formal-papers-0113.lean`

- **verdict**: `duplicate`
- **mathlib_declaration**: StrictMono.injective
- **file**: Mathlib/Order/Monotone/Basic.lean
- **derivation**: ht.1.injective
- **proof_uses_it**: True
- **explanation**: `IsUnitDataSites t` is defined as `StrictMono t ∧ t 0 = 0 ∧ t (Fin.last s) = 1`, and the theorem states that such a `t` is injective. Mathlib's `StrictMono.injective (hf : StrictMono f) : Injective f` states the same result with a weaker hypothesis (only the first conjunct). It applies to `t : Fin (s + 1) → ℝ` as it stands, with no arguments instantiated. The mathematical content, that strictly monotone maps are injective, is all in Mathlib's lemma; the library predicate only bundles it with endpoint conditions the result does not use. The current proof `ht.strictMono.injective` already applies this lemma.

### [`Papers.arxiv_2607_04361.memLinfIci0_const`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2607.04361/Papers/arxiv_2607_04361/TransportSystem.lean#L81-L82) — `formal-papers-0116`

Snippet: `samples/formal-papers/formal-papers-0116.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: MeasureTheory.memLp_top_const
- **file**: Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean
- **derivation**: memLp_top_const (μ := volume.restrict (Set.Ici 0)) c
- **proof_uses_it**: True
- **explanation**: This is a special case of Mathlib's `MeasureTheory.memLp_top_const`. The library defines `MemLinfIci0 b` as `MemLp b ⊤ (volume.restrict (Set.Ici 0))`. Mathlib's lemma says `MemLp (fun _ => c) ∞ μ` holds for any constant `c : E` and any measure `μ`. Taking `E = ℝ` and `μ = volume.restrict (Set.Ici 0)`, then unfolding the definition, gives exactly this theorem. The library's current proof already does this: `rw [memLinfIci0_def]; exact memLp_top_const c`. Since `MemLinfIci0` unfolds by `rfl`, the single term in the derivation should also work, though I could not run Lean to confirm it.

### [`Papers.arxiv_2207_14779.ScenarioTree.prob_mul_transProb`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2207.14779/Papers/arxiv_2207_14779/ScenarioTree.lean#L264-L267) — `formal-papers-0179`

Snippet: `samples/formal-papers/formal-papers-0179.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: mul_div_cancel₀
- **file**: Mathlib/Algebra/GroupWithZero/Units/Basic.lean
- **derivation**: mul_div_cancel₀ (T.prob n') (T.prob_pos n).ne'
- **proof_uses_it**: True
- **explanation**: The theorem is a special case of Mathlib's `mul_div_cancel₀`. The library defines `transProb n n' := T.prob n' / T.prob n`, which holds by `rfl`. After unfolding, the statement is `T.prob n * (T.prob n' / T.prob n) = T.prob n'`. That is `mul_div_cancel₀ (a : G₀) (hb : b ≠ 0) : b * (a / b) = a` with `G₀ := ℝ`, `a := T.prob n'` and `b := T.prob n`. The side condition `T.prob n ≠ 0` comes from the structure field `prob_pos` via `.ne'`. The library's current proof is already this one-line application. Apart from the definitional unfolding of `transProb`, the content is just the cancellation `b * (a / b) = a`.

### [`Papers.arxiv_2301_05602.integral_counterexampleG2_Ioi_eq_one`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2301.05602/Papers/arxiv_2301_05602/GeneralHybrid.lean#L652-L656) — `formal-papers-0200`

Snippet: `samples/formal-papers/formal-papers-0200.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: integral_exp_neg_Ioi
- **file**: Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean
- **derivation**: simp_rw [counterexampleG2_def, neg_sub, sub_eq_add_neg, Real.exp_add]
rw [integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
- **explanation**: `counterexampleG2 u` is defined as `Real.exp (-(u - 4))`. Mathlib's `integral_exp_neg_Ioi (c : ℝ) : ∫ x in Ioi c, exp (-x) = exp (-c)` already gives the integral. Rewrite the integrand as `exp 4 * exp (-u)` and pull out the constant factor. With c = 4 the integral becomes `exp 4 * exp (-4)`, which equals 1. Every step of the derivation is a rewrite of the exponential plus `integral_const_mul`. The proof in the library does not use this lemma: it applies the fundamental theorem of calculus (`integral_Ioi_of_hasDerivAt_of_tendsto'`) to the antiderivative `-exp (-(t - 4))`, with separate integrability and limit lemmas. Mathlib has no direct lemma for the translated integrand (I searched for `Ioi`-shift lemmas such as `integral_comp_sub_right_Ioi`), so this is a special case of `integral_exp_neg_Ioi` and not an exact duplicate. I could not compile the derivation; it is written from the lemma statements.

### [`Papers.arxiv_2507_09808.convex_closedConvexHull`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2507.09808/Papers/arxiv_2507_09808/Objective.lean#L659-L660) — `formal-papers-0227`

Snippet: `samples/formal-papers/formal-papers-0227.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: convex_closedConvexHull
- **file**: Mathlib/Analysis/Convex/Topology.lean
- **derivation**: _root_.convex_closedConvexHull (𝕜 := ℝ) (E := Plane2) (s := S)
- **proof_uses_it**: True
- **explanation**: This is a special case of Mathlib's `convex_closedConvexHull`, and the library's proof just applies that lemma. In the library, `closedConvexHull S` is a local abbrev for `_root_.closedConvexHull ℝ S`, and `Plane2` is `EuclideanSpace ℝ (Fin 2)`. Mathlib's `convex_closedConvexHull {s : Set E} : Convex 𝕜 (closedConvexHull 𝕜 s)` (Mathlib/Analysis/Convex/Topology.lean, line 315) holds for a general scalar field 𝕜 and space E. Setting 𝕜 := ℝ and E := Plane2 gives exactly the library's statement.

### [`Papers.arxiv_2306_12644.posDef_dispatchQuadHessian`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2306.12644/Papers/arxiv_2306_12644/PotentialGame.lean#L253-L273) — `formal-papers-0253`

Snippet: `samples/formal-papers/formal-papers-0253.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.PosDef.diagonal
- **file**: Mathlib/LinearAlgebra/Matrix/PosDef.lean
- **derivation**: Matrix.PosDef.diagonal fun a => by rcases a with ⟨_, k⟩ | ⟨i, _⟩ <;> [exact mul_pos (mul_pos two_pos (hgen k)) (pow_pos hdt 2);
  exact mul_pos (mul_pos two_pos (hmg i)) (pow_pos hdt 2)]
- **explanation**: `dispatchQuadHessian M` is defined as `Matrix.diagonal (dispatchQuadDiag M)`. Its diagonal entries are `2 * genCostQuad k * dt^2` and `2 * mgCostquad i * dt^2`. Mathlib's `Matrix.PosDef.diagonal` (with iff form `Matrix.posDef_diagonal_iff`) states that `(diagonal d).PosDef` holds when `∀ i, 0 < d i`. Taking `d := dispatchQuadDiag M` gives the theorem; the remaining side goals are positivity of each entry, one `mul_pos` per index case. The library's proof does not use the lemma: it redoes the quadratic-form argument by hand (symmetry plus `Finset.sum_pos'` and `nlinarith`). The suggested derivation has not been compiled.

### [`Papers.arxiv_2202_09628.norm_mFourier_le_one`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2202.09628/Papers/arxiv_2202_09628/FlatTorusSobolev.lean#L146-L148) — `formal-papers-0255`

Snippet: `samples/formal-papers/formal-papers-0255.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: UnitAddTorus.mFourier_norm
- **file**: Mathlib/Analysis/Fourier/AddCircleMulti.lean
- **derivation**: ((mFourier k).norm_coe_le_norm z).trans_eq mFourier_norm
- **proof_uses_it**: True
- **explanation**: Mathlib's `UnitAddTorus.mFourier_norm` says the sup norm of the continuous map `mFourier n` is 1, i.e. `‖mFourier n‖ = 1`. The theorem is the pointwise bound `‖mFourier k z‖ ≤ 1` with `d := Fin 2`. Mathlib has no pointwise version: the only norm lemma for `mFourier` in that file is this sup-norm one. The step from the sup norm to a single point is the generic `ContinuousMap.norm_coe_le_norm`, which is how the library's one-line proof already goes. All of the mathematical content comes from `mFourier_norm`. This is a borderline call: `norm_coe_le_norm` is not on the listed glue, but it is the generic fact that a value is bounded by the sup norm, so I counted it as routine. If it is not accepted as glue, the verdict would be `none_found`.

### [`Papers.arxiv_2507_19023.smoothKernelNd_tendsto_cocompact`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2507.19023/Papers/arxiv_2507_19023/RegionalNdDisproof.lean#L1030-L1038) — `formal-papers-0263`

Snippet: `samples/formal-papers/formal-papers-0263.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: HasCompactSupport.is_zero_at_infty
- **file**: Mathlib/Topology/Algebra/Support.lean
- **derivation**: (smoothKernelNd_hasCompactSupport hη).is_zero_at_infty
- **explanation**: The theorem is `HasCompactSupport.is_zero_at_infty` with `f := smoothKernelNd n η`. That declaration is the additive version of `HasCompactMulSupport.is_one_at_infty`, generated by `to_additive`. It states that `HasCompactSupport f → Tendsto f (cocompact α) (𝓝 0)`.

The compact-support hypothesis is already proved in the library as `smoothKernelNd_hasCompactSupport`, a few lines above this theorem. With it, the result is a one-line term.

The current proof does not use that lemma. Instead it repeats the general argument by hand: the function vanishes outside the compact closed ball of radius 1/2 + η, so it is eventually zero along `cocompact`.

### [`Papers.arxiv_2610_22247.exists_openNormalSubgroup_le_openSubgroup`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2610.22247/Papers/arxiv_2610_22247/ProfiniteGaloisExtension.lean#L144-L153) — `formal-papers-0277`

Snippet: `samples/formal-papers/formal-papers-0277.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
- **file**: Mathlib/Topology/Algebra/ClopenNhdofOne.lean
- **derivation**: let ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one H.isClopen (one_mem H)
⟨N, fun _ hx => hN hx⟩
- **explanation**: The Mathlib lemma says that in a compact topological group, any clopen set W containing 1 contains some open normal subgroup N (as sets, `(N : Set G) ⊆ W`). An open subgroup is clopen (`OpenSubgroup.isClopen`) and contains 1. So taking W := H gives the theorem; the set inclusion turns into `N.toSubgroup ≤ H.toSubgroup` by definitional unfolding. The library's proof does not cite this lemma, but it repeats that lemma's own proof (normalCore, finite index, closed implies open), skipping only the step that first finds an open subgroup inside W. The ProfiniteGrp lemma for open neighbourhoods is not used because it needs ZeroDimensionalSpace, which the theorem does not assume.

### [`Papers.arxiv_2609_29898.Complex.upperIncompleteGamma_zero_right`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2609.29898/Papers/arxiv_2609_29898/ComplexUpperGamma.lean#L180-L186) — `formal-papers-0349`

Snippet: `samples/formal-papers/formal-papers-0349.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Complex.Gamma_eq_integral
- **file**: Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean
- **derivation**: rw [upperIncompleteGamma_def, max_self, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
simp_rw [ofReal_exp, ofReal_neg, mul_comm]
- **explanation**: This is a borderline call, and the derivation above has not been compiled. Mathlib has no incomplete gamma function, so `upperIncompleteGamma` is the library's own definition: the integral over `Ioi (max x 0)` of `(t:ℂ)^(s-1) * cexp(-t)`. At x = 0 the bound `max 0 0` is 0, so the statement says the integral over Ioi 0 equals Gamma s when 0 < s.re. That is Euler's integral for Gamma, which Mathlib proves as `Complex.Gamma_eq_integral (hs : 0 < s.re) : Gamma s = GammaIntegral s`, where `GammaIntegral s = ∫ x in Ioi 0, ↑(Real.exp (-x)) * ↑x ^ (s - 1)`. The two integrands differ only in the order of the factors and in writing the exponential as a cast real exp rather than cexp; `ofReal_exp`, `ofReal_neg` and commuting the product remove both differences. The risky step is `simp_rw [mul_comm]`, which may need replacing by an explicit congruence on the integrands. The current proof does not cite `Complex.Gamma_eq_integral` directly: it applies the library's lemma `partialGamma_add_upperIncompleteGamma` at x = 0 and uses that the partial integral over [0, 0] is zero. `Complex.Gamma_eq_integral` is only used inside that helper lemma.

### [`Papers.arxiv_2307_03023.weightedBarycenterCost_eq_pairwise`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2307.03023/Papers/arxiv_2307_03023/ExampleCosts.lean#L330-L353) — `formal-papers-0379`

Snippet: `samples/formal-papers/formal-papers-0379.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: EuclideanGeometry.dist_affineCombination_const_sq
- **file**: Mathlib/Geometry/Euclidean/Basic.lean
- **derivation**: have h := EuclideanGeometry.dist_affineCombination_const_sq x (Finset.univ.affineCombination ℝ x lam) hlam
simp only [dist_self, Finset.affineCombination_eq_linear_combination _ _ _ hlam, dist_eq_norm] at h; rw [weightedBarycenterCost_apply]; linarith
- **explanation**: The Mathlib lemma `EuclideanGeometry.dist_affineCombination_const_sq` states, for weights `w` with `∑ w = 1`, points `p` and any point `q`: `dist (s.affineCombination ℝ p w) q ^ 2 = ∑ i ∈ s, w i * dist (p i) q ^ 2 - (∑ i ∈ s, ∑ j ∈ s, w i * w j * dist (p i) (p j) ^ 2) / 2`. Take `s = univ`, `p = x`, `w = lam`, and let `q` be the barycenter itself. The left side is then `dist q q ^ 2 = 0`. `Finset.affineCombination_eq_linear_combination` rewrites the affine combination as `∑ j, lam j • x j`, and `dist_eq_norm` turns distances into norms. This gives `0 = ∑ i, lam i * ‖x i - b‖ ^ 2 - (pairwise sum) / 2`, which is exactly the claim (weighted variance equals half the weighted pairwise sum) after unfolding `weightedBarycenterCost`. The library proof does not use this lemma: it expands norms and inner products by hand from its own lemma `weightedBarycenterCost_eq_sub_norm_sq`. The derivation was not compiled, and it closes with `linarith`, which is not on the allowed glue list but plays the same routine role.

### [`Papers.arxiv_2301_01072.qLower_le_neg`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2301.01072/Papers/arxiv_2301_01072/Assumptions.lean#L331-L333) — `formal-papers-0389`

Snippet: `samples/formal-papers/formal-papers-0389.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: min_le_right
- **file**: Mathlib/Order/Defs/LinearOrder.lean
- **derivation**: min_le_right qPos qNeg
- **proof_uses_it**: True
- **explanation**: This is a special case of Mathlib's `min_le_right`. The library defines `qLower qPos qNeg := min qPos qNeg` on ℝ (Assumptions.lean:304). Once that definition is unfolded, the theorem says `min qPos qNeg ≤ qNeg`. That is `min_le_right (a b : α) : min a b ≤ b` with the linear order α taken to be ℝ. The current proof already uses exactly this term, `min_le_right qPos qNeg`, so nothing needs to change.

### [`Papers.arxiv_1110_1416.principalBlock_apply`](https://github.com/google-deepmind/formal-papers-2011/blob/21319a761c2cd4756ca2b5c301849058c6bc8737/arxiv/1110.1416/Papers/arxiv_1110_1416/Defs.lean#L374-L378) — `formal-papers-0433`

Snippet: `samples/formal-papers/formal-papers-0433.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.submatrix_apply
- **file**: Mathlib/LinearAlgebra/Matrix/Defs.lean
- **derivation**: Matrix.submatrix_apply M idx idx r c
- **explanation**: The library defines `principalBlock M idx` as `M.submatrix idx idx`, a thin wrapper with no other content. Mathlib's `Matrix.submatrix_apply` states `A.submatrix r c i j = A (r i) (c j)`. Setting r = c = idx and unfolding the wrapper gives exactly `principalBlock M idx r c = M (idx r) (idx c)`. The library proves it by `rfl` instead of calling the lemma, which is itself proved by `rfl`. This is borderline: one could argue the theorem only records the library's own definition. But since the definition is just `Matrix.submatrix`, the content is Mathlib's lemma.

### [`Papers.arxiv_2504_10233.nat_land_two_pow_eq_ite_ne_zero`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2504.10233/Papers/arxiv_2504_10233/Defs.lean#L299-L305) — `formal-papers-0436`

Snippet: `samples/formal-papers/formal-papers-0436.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Nat.and_two_pow
- **file**: Mathlib/Data/Nat/Bitwise.lean
- **derivation**: by rw [Nat.and_two_pow]; cases w.testBit k <;> simp
- **explanation**: Mathlib's `Nat.and_two_pow : n &&& 2 ^ i = (n.testBit i).toNat * 2 ^ i` carries the theorem's whole content: `w &&& 2^k` is `2^k` if bit k is set and `0` otherwise. The library's statement only recasts this in the self-referential form `if w &&& 2^k ≠ 0 then 2^k else 0`. Rewriting with `Nat.and_two_pow` and splitting on `w.testBit k` should close both cases by `simp`: `0 = 0` when the bit is false, and `1 * 2^k = 2^k` (using `2^k ≠ 0`) when it is true. This derivation was not compiled. The current proof does not cite the Mathlib lemma. It goes through the library's own `nat_land_two_pow`, which is proved from scratch and is essentially a restatement of `Nat.and_two_pow`. Lean core and Mathlib have no other lemma saying `n &&& 2 ^ k` is `0` or `2 ^ k`; the only related core lemmas concern the mask `2^n - 1`.

### [`Papers.arxiv_2306_17644.hasDerivAt_phaseDensity`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2306.17644/Papers/arxiv_2306_17644/Defs.lean#L447-L449) — `formal-papers-0450`

Snippet: `samples/formal-papers/formal-papers-0450.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: AffineMap.hasDerivAt_lineMap
- **file**: Mathlib/Analysis/Calculus/Deriv/AffineMap.lean
- **derivation**: by convert AffineMap.hasDerivAt_lineMap (a := ρ₂) (b := ρ₁) (x := u) using 1
   ext t; rw [phaseDensity, AffineMap.lineMap_apply_ring]; ring
- **explanation**: This is a special case of `AffineMap.hasDerivAt_lineMap`, with 𝕜 = E = ℝ, a = ρ₂ and b = ρ₁.

- **Definitions.** The library defines `phaseDensity ρ₁ ρ₂ u := ρ₁ * u + ρ₂ * (1 - u)`. By `AffineMap.lineMap_apply_ring`, `lineMap ρ₂ ρ₁ u = (1 - u) * ρ₂ + u * ρ₁`, which is the same function up to `ring`.
- **Mathlib statement.** `AffineMap.hasDerivAt_lineMap : HasDerivAt (lineMap a b) (b - a) x`, for a nontrivially normed field 𝕜 and a normed 𝕜-space E. With these arguments it gives `HasDerivAt (lineMap ρ₂ ρ₁) (ρ₁ - ρ₂) u`, which is the theorem's statement.
- **Derivation.** It takes two lines: `convert` with the lemma, then show the two functions are equal with `ext`, `lineMap_apply_ring` and `ring`. Strictly, `ring` is not on the list of allowed glue steps; I counted it as routine, which makes this verdict slightly generous.
- **Current proof.** The library does not use this lemma. It goes through a private helper, `hasDerivAt_linearInterp`, which builds the derivative by hand from `hasDerivAt_id'`, `const_mul`, `fun_sub` and `fun_add`.

### [`Papers.arxiv_2508_08267.row_tiling_remainder_eq_zero`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2508.08267/Papers/arxiv_2508_08267/MainTheorems.lean#L191-L268) — `formal-papers-0467`

Snippet: `samples/formal-papers/formal-papers-0467.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Nat.pow_dvd_pow_iff
- **file**: Init/Data/Nat/Gcd.lean
- **derivation**: have h := (Nat.pow_dvd_pow_iff two_ne_zero).mp (Dvd.intro_left n hquad)
exact ⟨Nat.mod_eq_zero_of_dvd h, a / b, (Nat.div_mul_cancel h).symm⟩
- **proof_uses_it**: True
- **explanation**: The theorem's real content is that `b ∣ a` whenever `n * b^2 = a^2`. Lean core's `Nat.pow_dvd_pow_iff (h : n ≠ 0) : a ^ n ∣ b ^ n ↔ a ∣ b` gives exactly this once the exponent is set to 2. The hypothesis `hquad` already says `b^2 ∣ a^2`: `Dvd.intro_left n hquad` turns it into that divisibility. Both conjuncts of the conclusion then follow by routine glue: `Nat.mod_eq_zero_of_dvd` gives `a % b = 0`, and `Nat.div_mul_cancel` gives `a = (a / b) * b`. The library proof takes a long route through the rationals. It does call `Nat.pow_dvd_pow_iff`, but on `q.den` and `q.num.natAbs` rather than on `b` and `a`. I could not run Lean, so the two-line derivation above has not been compiled.

### [`Papers.arxiv_2201_07782.exists_contextualRate_eq`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2201.07782/Papers/arxiv_2201_07782/OptimalAllocation.lean#L379-L385) — `formal-papers-0469`

Snippet: `samples/formal-papers/formal-papers-0469.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.exists_mem_eq_inf'
- **file**: Mathlib/Data/Finset/Lattice/Fold.lean
- **derivation**: let ⟨kc, hkc, heq⟩ := Finset.exists_mem_eq_inf' (suboptimalPairs_nonempty πStar) (fun kc ↦ rateTerm F σSq πStar p kc.1 kc.2)
⟨kc.1, kc.2, (mem_suboptimalPairs πStar kc).mp hkc, heq⟩
- **proof_uses_it**: True
- **explanation**: `contextualRate` is defined as `(suboptimalPairs πStar).inf' _ (fun kc ↦ rateTerm … kc.1 kc.2)`. `Finset.exists_mem_eq_inf'` is generated from `exists_mem_eq_sup'` via `@[to_dual]`. It states that for a nonempty finset `s` and `f` into a linear order, there is `i ∈ s` with `s.inf' H f = f i`. Instantiating it at the library's finset and function gives the theorem. The only glue is unfolding membership in the filtered finset (`mem_suboptimalPairs`: kc.1 ≠ πStar kc.2) and splitting the pair. The current proof is exactly this application.

### [`Papers.arxiv_2310_19933.deriv_twField2D_space`](https://github.com/google-deepmind/formal-papers-2023/blob/1e4c7d23e361139bdff36f2cbcafacf8fba34ad2/arxiv/2310.19933/Papers/arxiv_2310_19933/TravellingWave.lean#L135-L141) — `formal-papers-0487`

Snippet: `samples/formal-papers/formal-papers-0487.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: deriv_comp_sub_const
- **file**: Mathlib/Analysis/Calculus/Deriv/Shift.lean
- **derivation**: deriv_comp_sub_const F (c * t) x
- **explanation**: `twField2D c F t` unfolds to `fun x ↦ F (x - c * t)`, because `travellingWaveCoord c t x = x - c * t`. Mathlib's `deriv_comp_sub_const : deriv (fun x ↦ f (x - a)) x = deriv f (x - a)` holds over any nontrivially normed field and needs no differentiability hypothesis. Taking 𝕜 = ℝ, f = F and a = c * t gives the theorem exactly; its hypothesis `hF` is unnecessary. The library's proof applies the chain rule with `hasDerivAt_travellingWaveCoord_space` instead of this lemma. The one-line derivation relies on definitional unfolding and has not been compiled.

### [`Papers.arxiv_2101_05895.wordSlice_succ_singleton`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2101.05895/Papers/arxiv_2101_05895/Defs.lean#L172-L180) — `formal-papers-0488`

Snippet: `samples/formal-papers/formal-papers-0488.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: List.take_one_drop_eq_of_lt_length
- **file**: Mathlib/Data/List/TakeDrop.lean
- **derivation**: by simpa [wordSlice] using List.take_one_drop_eq_of_lt_length hi
- **explanation**: The library defines `wordSlice u i j := (u.drop i).take (j - i)`, so the theorem says `(u.drop i).take (i + 1 - i) = [u[i]]`. Mathlib's `List.take_one_drop_eq_of_lt_length (h : n < l.length) : (l.drop n).take 1 = [l.get ⟨n, h⟩]` is the same fact. The only glue needed is unfolding `wordSlice`, simplifying `i + 1 - i` to `1`, and rewriting `get` to `getElem` with simp. The library's proof instead argues directly with `List.ext_getElem`. The `simpa` line has not been compiled.

### [`Papers.arxiv_2006_00469.etaMin_le_etaMax`](https://github.com/google-deepmind/formal-papers-2020/blob/342492a20651e670a8f1390efded7cc0f9f37a10/arxiv/2006.00469/Papers/arxiv_2006_00469/CIGContextuality.lean#L405-L412) — `formal-papers-0543`

Snippet: `samples/formal-papers/formal-papers-0543.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Real.sInf_le_sSup
- **file**: Mathlib/Algebra/Order/Archimedean/Real/Basic.lean
- **derivation**: Real.sInf_le_sSup _ (msgPairEtaSet_finite N enc).bddBelow (msgPairEtaSet_finite N enc).bddAbove
- **explanation**: In the library, etaMin N enc and etaMax N enc are defined directly (by rfl) as sInf and sSup of the same set, msgPairEtaSet N enc. Real.sInf_le_sSup (s : Set ℝ) (h₁ : BddBelow s) (h₂ : BddAbove s) : sInf s ≤ sSup s gives the theorem with s := msgPairEtaSet N enc, and it also covers the empty set. The two boundedness hypotheses come from the library's own lemma msgPairEtaSet_finite, via .bddBelow and .bddAbove. That library lemma goes slightly beyond pure glue, but the mathematical content is Mathlib's. The current proof does not call Real.sInf_le_sSup. It repeats that lemma's proof by hand: a case split on nonemptiness, csInf_le chained with le_csSup in the nonempty case, and Real.sInf_empty/Real.sSup_empty in the empty case.

### [`Papers.arxiv_2601_18232.permanent_eq_sum_row`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2601.18232/Papers/arxiv_2601_18232/Defs.lean#L54-L63) — `formal-papers-0562`

Snippet: `samples/formal-papers/formal-papers-0562.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.permanent_transpose
- **file**: Mathlib/LinearAlgebra/Matrix/Permanent.lean
- **derivation**: by rw [← Matrix.permanent_transpose]; rfl
- **explanation**: Mathlib defines `permanent M = ∑ σ : Perm n, ∏ i, M (σ i) i` (column form) and proves `permanent_transpose : Mᵀ.permanent = M.permanent`. Rewriting M.permanent backwards to Mᵀ.permanent gives `∑ σ, ∏ i, Mᵀ (σ i) i` by definition. Since `Mᵀ (σ i) i` reduces to `M i (σ i)` by definition, this is the row form the theorem states. The library's proof re-indexes by permutation inverse itself, which is essentially Mathlib's own proof of `permanent_transpose`, but it does not cite that lemma. Mathlib has no lemma stating the row form directly: `Permanent.lean` is the only file about the matrix permanent. The derivation was not checked with Lean; if `rfl` fails, `simp [permanent]` should close the goal.

### [`Papers.arxiv_2111_09989.AsympEq.mono_filter`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2111.09989/Papers/arxiv_2111_09989/Defs.lean#L376-L379) — `formal-papers-0575`

Snippet: `samples/formal-papers/formal-papers-0575.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Filter.Tendsto.mono_left
- **file**: Mathlib/Order/Filter/Tendsto.lean
- **derivation**: h.mono_left hF
- **proof_uses_it**: True
- **explanation**: This is a special case of `Filter.Tendsto.mono_left`. The library defines `AsympEq f g F` as `Tendsto (fun p ↦ f p / g p) F (𝓝 1)`. `Filter.Tendsto.mono_left` says that `Tendsto f x z` and `y ≤ x` give `Tendsto f y z`. Take the function to be `fun p ↦ f p / g p`, the target filter to be `𝓝 1`, x := F₂ and y := F₁; this gives the theorem once the definition is unfolded. The library's proof is already exactly `h.mono_left hF`. `AsympEq` itself is only a thin wrapper around `Tendsto`, so the result's content is Mathlib's monotonicity of `Tendsto` in the source filter. The match is special_case rather than duplicate because it fixes Mathlib's function and target filter to specific values.

### [`Papers.arxiv_2208_00312.WeightedDigraph.pathCost_nil`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2208.00312/Papers/arxiv_2208_00312/Defs.lean#L145-L148) — `formal-papers-0603`

Snippet: `samples/formal-papers/formal-papers-0603.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Quiver.Path.addWeight_nil
- **file**: Mathlib/Combinatorics/Quiver/Path/Weight.lean
- **derivation**: Quiver.Path.addWeight_nil G.arrowWeight u
- **proof_uses_it**: True
- **explanation**: This is a special case of Mathlib's `Quiver.Path.addWeight_nil`. The library defines `G.pathCost p` as `p.addWeight G.arrowWeight`, so `pathCost` only wraps Mathlib's `addWeight`. `Quiver.Path.addWeight_nil` is the additive version of `weight_nil`, generated by `to_additive`. It says `addWeight w (Path.nil : Path a a) = 0` for any weight function `w`. Taking `w := G.arrowWeight` gives the theorem exactly, and the library's proof already applies that lemma.

### [`Papers.arxiv_2211_02312.scaledRandomCoveringCdf_nonneg`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2211.02312/Papers/arxiv_2211_02312/RandomCoveringAsymptotics.lean#L191-L194) — `formal-papers-0631`

Snippet: `samples/formal-papers/formal-papers-0631.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: MeasureTheory.measureReal_nonneg
- **file**: Mathlib/MeasureTheory/Measure/Real.lean
- **derivation**: measureReal_nonneg
- **proof_uses_it**: True
- **explanation**: This is a special case of Mathlib's `measureReal_nonneg`, and the library's proof already applies that lemma directly. `scaledRandomCoveringCdf d n X t` is defined as `(randomCoveringMeasure d n X).real {p | …}`, the real-valued measure of a set. `MeasureTheory.measureReal_nonneg : 0 ≤ μ.real s` says exactly that such a value is nonnegative. Taking `μ := randomCoveringMeasure d n X` and `s :=` that set gives the theorem once the definition is unfolded, which Lean does on its own here (the current proof is just `measureReal_nonneg`). Nothing in the statement depends on the particular measure or set, so the whole content of the theorem is Mathlib's lemma.

### [`Papers.arxiv_2504_02445.det_glRatToReal`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2504.02445/Papers/arxiv_2504_02445/MeasureTheory.lean#L313-L319) — `formal-papers-0692`

Snippet: `samples/formal-papers/formal-papers-0692.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: RingHom.map_det
- **file**: Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean
- **derivation**: (RingHom.map_det (Rat.castHom ℝ) (M : Matrix (Fin n) (Fin n) ℚ)).symm
- **proof_uses_it**: True
- **explanation**: This is a special case of `RingHom.map_det`. That lemma says `f M.det = (f.mapMatrix M).det` for any ring hom `f`. The library's `glRatToReal M` is `Units.map (RingHom.mapMatrix (Rat.castHom ℝ)).toMonoidHom M`, so its underlying matrix is by definition `(Rat.castHom ℝ).mapMatrix ↑M` (the library proves this by `rfl` in `val_glRatToReal`). Also, `Rat.castHom ℝ q` is definitionally `(q : ℝ)`. Taking `f := Rat.castHom ℝ` and using `.symm` gives the theorem once `glRatToReal` is unfolded. The current proof already uses this lemma: it rewrites with `val_glRatToReal` and applies `simpa` to `(RingHom.map_det (Rat.castHom ℝ) _).symm`. The one-line term in the derivation field assumes Lean accepts these definitional equalities without a rewrite. I could not run Lean to check this. If it fails, the current two-line `rw`/`simpa` form is the fallback. I also checked `Matrix.det_map` and `Matrix.det_map'`. Both are about algebra automorphisms of matrix algebras, not ring-hom casts, so they do not fit.

### [`Papers.arxiv_1511_03448.IsSpaceTimeSmooth.mul`](https://github.com/google-deepmind/formal-papers-2015/blob/86526e0c537b5df6b755a4ef734b7e76619cf309/arxiv/1511.03448/Papers/arxiv_1511_03448/Defs.lean#L124-L126) — `formal-papers-0706`

Snippet: `samples/formal-papers/formal-papers-0706.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: ContDiffOn.mul
- **file**: Mathlib/Analysis/Calculus/ContDiff/Operations.lean
- **derivation**: ContDiffOn.mul hF hG
- **proof_uses_it**: True
- **explanation**: This is a special case of Mathlib's `ContDiffOn.mul`. The library's `IsSpaceTimeSmooth F` unfolds to `ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (toTorus 3 q.1) q.2) (univ ×ˢ Icc 0 1)`. `ContDiffOn.mul` says that if `f` and `g : E → 𝔸` are `ContDiffOn 𝕜 n` on `s`, then so is `fun x => f x * g x`, for any normed algebra `𝔸`. The theorem is that lemma with `𝕜 = ℝ`, `E = Vec3 × ℝ`, `n = ∞`, `s = univ ×ˢ Icc 0 1`, and `f`, `g` the uncurried versions of `F` and `G`. The only glue is unfolding the library definition, which Lean does by definitional unfolding, and the library's proof is exactly `ContDiffOn.mul hF hG`. The library definition only repackages the smoothness condition, so the mathematical content is entirely Mathlib's product rule for `ContDiffOn`.

### [`Papers.arxiv_2405_10491.AssociationScheme.elemAbelBilin_add_left`](https://github.com/google-deepmind/formal-papers-2024/blob/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2405.10491/Papers/arxiv_2405_10491/ElementaryAbelianGroupScheme.lean#L200-L202) — `formal-papers-0750`

Snippet: `samples/formal-papers/formal-papers-0750.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: add_dotProduct
- **file**: Mathlib/Data/Matrix/Mul.lean
- **derivation**: add_dotProduct x₁ x₂ y
- **explanation**: This is a special case of Mathlib's `add_dotProduct`. The library defines `elemAbelBilin m x y := ∑ i : Fin m, x i * y i`. Mathlib defines `dotProduct v w := ∑ i, v i * w i`, so `elemAbelBilin m x y` is definitionally `x ⬝ᵥ y` on `Fin m → ZMod 2`. `add_dotProduct` (root namespace, explicit `u v w`) states `(u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w` for any `NonUnitalNonAssocSemiring α`. Taking α = ZMod 2 and index type `Fin m` gives the theorem, once the library's definition is unfolded. I expect the term `add_dotProduct x₁ x₂ y` to typecheck by definitional unfolding, but I could not run Lean to confirm it. If it does not, `by simpa [elemAbelBilin_apply, dotProduct] using add_dotProduct x₁ x₂ y` should work. The library's current proof does not use `add_dotProduct`; it re-proves the fact with `simp` (`add_mul`, `Finset.sum_add_distrib`), which is exactly how Mathlib proves `add_dotProduct`.

### [`Papers.arxiv_2605_19871.le_prefixMax`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2605.19871/Papers/arxiv_2605_19871/TailDominance.lean#L73-L87) — `formal-papers-0772`

Snippet: `samples/formal-papers/formal-papers-0772.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.le_fold_max
- **file**: Mathlib/Data/Finset/Fold.lean
- **derivation**: Finset.le_fold_max.mpr (Or.inr ⟨j, Finset.mem_Iio.mpr hji, le_rfl⟩)
- **explanation**: The library defines `prefixMax X i ω` as `Finset.fold max 0 (fun j ↦ X j ω) (Finset.Iio i)` (by `rfl`, via `prefixMax_def`). Mathlib's `Finset.le_fold_max` says `c ≤ s.fold max b f ↔ c ≤ b ∨ ∃ x ∈ s, c ≤ f x`. To get the theorem, take `s := Iio i`, `b := 0`, `f := fun j ↦ X j ω` and `c := X j ω`, then use the right disjunct with witness `j`. Membership in `Iio i` comes from `hji`, and `X j ω ≤ X j ω` holds by `le_rfl`. Because `prefixMax` unfolds definitionally, this one-line term replaces the library's hand-written induction over `Finset.Iio i`. That proof does not use `le_fold_max`.

### [`Papers.arxiv_1008_4254.tanhHalf_lt_one`](https://github.com/google-deepmind/formal-papers-2010/blob/fce07941ab404b8455757e9f1cc73bd5e43565b3/arxiv/1008.4254/Papers/arxiv_1008_4254/Defs.lean#L101-L104) — `formal-papers-0804`

Snippet: `samples/formal-papers/formal-papers-0804.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Real.tanh_lt_one
- **file**: Mathlib/Analysis/Complex/Trigonometric.lean
- **derivation**: by rw [tanhHalf_eq_tanh]; exact Real.tanh_lt_one (1 / 2)
- **proof_uses_it**: True
- **explanation**: This is a borderline case. Mathlib's `Real.tanh_lt_one (x : ℝ) : tanh x < 1` gives the theorem once x is set to 1/2. The library defines `tanhHalf` as `(exp 1 - 1) / (exp 1 + 1)`. Its own lemma `tanhHalf_eq_tanh` rewrites that as `tanh (1/2)`, and the current proof is exactly that rewrite followed by `tanh_lt_one (1/2)`. Two caveats. First, the rewrite step relies on a library lemma whose proof takes some work, not just unfolding the definition. Second, the statement is really the elementary inequality `(e-1)/(e+1) < 1`, which `div_lt_one` and `linarith` would also prove. Neither caveat changes the fact that the result is an instance of `tanh_lt_one`.

### [`Papers.arxiv_2609_32937.edgeExpectation_const`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2609.32937/Papers/arxiv_2609_32937/Defs.lean#L984-L990) — `formal-papers-0870`

Snippet: `samples/formal-papers/formal-papers-0870.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Finset.expect_const
- **file**: Mathlib/Algebra/BigOperators/Expect.lean
- **derivation**: rw [edgeExpectation_def, ← Finset.expect_eq_sum_div_card]; exact Finset.expect_const hG c
- **explanation**: The library's `edgeExpectation G W` is defined as `(∑ p ∈ bipEdges G, W p.1 p.2) / #(bipEdges G)`, so it is the mean of `W` over the finset `bipEdges G`. Mathlib's `Finset.expect_eq_sum_div_card` (in the same file) rewrites that sum-over-card expression into Mathlib's `𝔼 p ∈ s, f p`. `Finset.expect_const (hs : s.Nonempty) (a : M) : 𝔼 _i ∈ s, a = a` then gives the result, with `s := bipEdges G` and `a := c`. The derivation uses `expect_eq_sum_div_card` only as the bridge from the library's definition to Mathlib's `𝔼`. The mathematical content, that the mean of a constant over a nonempty finset is that constant, is `Finset.expect_const`. The derivation is untested, since Lean could not be run here. The library's current proof does not use `expect_const`. It rewrites with `Finset.sum_const` and `nsmul_eq_mul`, then closes the goal with `field_simp`. This is a borderline case: the result is so elementary that it also follows from generic algebra (`sum_const` and then `mul_div_cancel_left₀`).

### [`Papers.arxiv_2507_22386.mem_spechtIdealCommRing_iff`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2507.22386/Papers/arxiv_2507_22386/SpechtStandardCommRing.lean#L578-L582) — `formal-papers-0928`

Snippet: `samples/formal-papers/formal-papers-0928.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Ideal.mem_span_singleton'
- **file**: Mathlib/RingTheory/Ideal/Span.lean
- **derivation**: by rw [spechtIdealCommRing, Ideal.mem_span_singleton']
- **proof_uses_it**: True
- **explanation**: The library defines `spechtIdealCommRing R t` as `Ideal.span {youngSymmetrizer t}` (line 574 of the same file), and nothing more. Mathlib's `Ideal.mem_span_singleton'` says `x ∈ span ({y} : Set α) ↔ ∃ a, a * y = x`. Unfold the definition and set `y := youngSymmetrizer t` in the group algebra `MonoidAlgebra R (Perm (Fin μ.card))`, and you get exactly this theorem. The library's current proof does just that: it unfolds the definition, then rewrites with that lemma.

### [`Papers.arxiv_2109_11396.binomPrefixSum_succ_self`](https://github.com/google-deepmind/formal-papers-2021/blob/d4ca9d07245d647a7eda14468002f2cd8b870042/arxiv/2109.11396/Papers/arxiv_2109_11396/Basic.lean#L160-L163) — `formal-papers-0942`

Snippet: `samples/formal-papers/formal-papers-0942.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Nat.sum_range_choose
- **file**: Mathlib/Data/Nat/Choose/Sum.lean
- **derivation**: by rw [binomPrefixSum, Finset.sum_range_succ, Nat.sum_range_choose, Nat.choose_succ_self, add_zero]
- **explanation**: binomPrefixSum m r is defined as ∑ i ∈ range (r+1), m.choose i, so the theorem says ∑ i ∈ range (m+2), m.choose i = 2^m. Mathlib's Nat.sum_range_choose says ∑ i ∈ range (n+1), n.choose i = 2^n. The extra term m.choose (m+1) is zero by the simp lemma Nat.choose_succ_self, so peeling it off with Finset.sum_range_succ leaves exactly Nat.sum_range_choose m. The derivation is a single rw chain (not compiled). Borderline: it needs this extra-term step, which I count as routine glue. The current proof reaches Nat.sum_range_choose only indirectly: it goes through the library's own binomPrefixSum_self (itself proved by Nat.sum_range_choose) plus Nat.choose_eq_zero_of_lt. A search of Mathlib/Data/Nat/Choose for results equal to 2 ^ … found no lemma for summing n.choose i over a range longer than n+1, so this is not a duplicate.

### [`Papers.arxiv_2507_15733.eq_msoQ`](https://github.com/google-deepmind/formal-papers-2025/blob/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2507.15733/Papers/arxiv_2507_15733/MSOGrid.lean#L58-L60) — `formal-papers-0964`

Snippet: `samples/formal-papers/formal-papers-0964.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Fin.eq_zero
- **file**: Mathlib/Data/Fin/Basic.lean
- **derivation**: Fin.eq_zero (n := q)   -- or: by have := Fin.eq_zero (q : Fin 1); exact this
- **explanation**: This is a special case of `Fin.eq_zero` in Mathlib, which states `theorem Fin.eq_zero (n : Fin 1) : n = 0`. In the library, `msoTPDS.numStates := 1` (so `msoTPDS_numStates` holds by `rfl`) and `msoQ := ⟨0, _⟩`, so `Fin msoTPDS.numStates` unfolds to `Fin 1` and `msoQ` is definitionally `(0 : Fin 1)`. The theorem's only content is that `Fin 1` has a single element, which is exactly what `Fin.eq_zero` says. Getting the theorem from it only requires unfolding the library's definitions. I have not compiled the derivation: whether the term goes through as written depends on Lean seeing `msoQ` and `0 : Fin 1` as definitionally equal. If it does not, `Fin.ext (by simp [Fin.eq_zero, msoQ])` or rewriting with `msoTPDS_numStates` should work. The current proof does not use the lemma; it argues by hand with `Fin.ext` and `omega`, using `q.val < 1`.

