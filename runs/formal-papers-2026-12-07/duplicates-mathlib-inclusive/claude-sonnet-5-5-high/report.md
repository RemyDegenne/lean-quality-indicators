# duplicates-mathlib-inclusive: run `formal-papers-2026-12-07`, judge `claude-sonnet-5-5-high`

| Library | Sampled | Judged | Flagged | `duplicate` | `special_case` | `proof_uses_it` | Rate | 95% CI | Cost |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| PaperLib (DeepMind) | 1000 | 100 | 3 | 0 | 3 | 2 | 3.0% | 1.0%–8.5% | $1.72 |
| Formal Papers (DeepMind) | 1000 | 100 | 3 | 0 | 3 | 1 | 3.0% | 1.0%–8.5% | $1.39 |

A flag is the judge's claim, not a verified fact: audit the list below. `none_found` means the judge found nothing it could justify.

## PaperLib (DeepMind) (3 flagged)

### [`LefschetzHeckeCutout.frob_mem_range`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/NumberTheory/GaloisRepresentations/KottwitzPointCount/LefschetzHecke.lean#L652-L657) — `paperlib-0023`

Snippet: `samples/paperlib/paperlib-0023.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Function.Semiconj.mapsTo_range
- **file**: Mathlib/Data/Set/Function.lean
- **derivation**: fun x hx => Function.Semiconj.mapsTo_range (f := ⇑(e.op i)) (fa := ⇑(C.frob i)) (fb := ⇑(C.frob i)) (fun y => LinearMap.congr_fun (e.comm i).eq y) hx
- **explanation**: The theorem says that if op commutes with frob (as endomorphisms), then frob maps range(op) into itself. Mathlib's `Function.Semiconj.mapsTo_range` says that if `Semiconj f fa fb` (that is, f (fa x) = fb (f x)), then `fb` maps `Set.range f` into itself. Take f = ⇑(e.op i) and fa = fb = ⇑(C.frob i). The semiconjugacy hypothesis is `LinearMap.congr_fun (e.comm i).eq y`, which holds up to defeq because `(op * frob) y` unfolds to `op (frob y)`. Membership in `LinearMap.range` unfolds to membership in `Set.range` of the coercion. I found no linear-map-specific lemma in Mathlib: the idempotent-only `Commute f T ↔ range f ∈ invtSubmodule T ∧ …` in `LinearAlgebra/Projection.lean` needs f to be idempotent. I have not checked the derivation by compiling it.

### [`PaperLib.ODE.PeriodicC1.derivVal_of_mem_Icc`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Analysis/ODE/VariablePLaplacian/PeriodicC1Space.lean#L412-L417) — `paperlib-0060`

Snippet: `samples/paperlib/paperlib-0060.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Set.IccExtend_of_mem
- **file**: Mathlib/Order/Interval/Set/ProjIcc.lean
- **derivation**: Set.IccExtend_of_mem hT u.derivFun ht
- **proof_uses_it**: True
- **explanation**: `derivVal u hT` is defined as `Set.IccExtend hT u.derivFun` (see `derivVal_def`, proved by `rfl`). Mathlib's `Set.IccExtend_of_mem (f : Icc a b → β) (hx : x ∈ Icc a b) : IccExtend h f x = f ⟨x, hx⟩` gives the statement once `f` is instantiated with `u.derivFun`. The library's proof is exactly this application, up to unfolding the definition.

### [`PaperLib.ProbabilityTheory.posDef_hilbertMalliavinMatrix_iff_linearIndependent`](https://github.com/google-deepmind/formal-papers/blob/d081ab71d92aad862e8210b75907fd7dde874dd7/PaperLib/Probability/Malliavin/MalliavinDensity.lean#L580-L590) — `paperlib-0066`

Snippet: `samples/paperlib/paperlib-0066.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.posDef_gram_iff_linearIndependent
- **file**: Mathlib/Analysis/InnerProductSpace/GramMatrix.lean
- **derivation**: cases nonempty_fintype κ
exact Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℝ) (v := fun j : κ ↦ D (fun ω' ↦ F ω' j) ω)
- **proof_uses_it**: True
- **explanation**: `hilbertMalliavinMatrix D F ω` is defined as `Matrix.of fun j k ↦ ⟪D (F· j) ω, D (F· k) ω⟫_ℝ`. This is definitionally `Matrix.gram ℝ (fun j ↦ D (F· j) ω)`, because `Matrix.gram` is defined by the same formula. Mathlib's `Matrix.posDef_gram_iff_linearIndependent` states `PosDef (gram 𝕜 v) ↔ LinearIndependent 𝕜 v`. Instantiating it with `𝕜 = ℝ` and `v = fun j ↦ D (F· j) ω` gives the theorem. The library's proof already applies this declaration. It first rewrites the matrix to a Gram matrix, which holds by `rfl`, and it picks a `Fintype` instance from `Finite κ`. I did not check whether the Mathlib lemma needs `Fintype`. I could not run Lean, so I have not confirmed that the `exact` term elaborates.


## Formal Papers (DeepMind) (3 flagged)

### [`Papers.arxiv_2608_00482.adaGradPrecond_eq_sqrt_inv`](https://github.com/google-deepmind/formal-papers-2026/blob/8cd73ceae7ea5b64c09aafdc37ce69971b5175cc/arxiv/2608.00482/Papers/arxiv_2608_00482/Defs.lean#L588-L595) — `formal-papers-0024`

Snippet: `samples/formal-papers/formal-papers-0024.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Matrix.PosSemidef.inv_sqrt
- **file**: Mathlib/Analysis/Matrix/Order.lean
- **derivation**: (posSemidef_adaGradAccumulator variant f δ η x₀ k).inv_sqrt
- **proof_uses_it**: True
- **explanation**: Mathlib's `Matrix.PosSemidef.inv_sqrt` says `(CFC.sqrt A)⁻¹ = CFC.sqrt A⁻¹` for `A` positive semidefinite. The theorem is this with `A` set to the AdaGrad accumulator. The definition `adaGradPrecond` is by definition `(CFC.sqrt G)⁻¹`, so the term above should typecheck up to unfolding, which is what `rw [adaGradPrecond_eq]` does in the current proof. The positive-semidefiniteness hypothesis comes from the library's own lemma `posSemidef_adaGradAccumulator`. I only read the `inv_sqrt` statement, and did not check that library lemma.

### [`Papers.arxiv_1810_10868.orderDiffXi_nonneg_trans`](https://github.com/google-deepmind/formal-papers-2018/blob/f049b067bc61c28892c6aa83ca78c45e88ed4389/arxiv/1810.10868/Papers/arxiv_1810_10868/BoundaryValueProblem.lean#L731-L734) — `formal-papers-0072`

Snippet: `samples/formal-papers/formal-papers-0072.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: le_trans
- **file**: Mathlib/Order/Defs/PartialOrder.lean
- **derivation**: by simp only [orderDiffXi_apply, sub_nonneg] at hab hbc ⊢; exact hab.trans hbc
- **explanation**: I did not open the Mathlib source to confirm the file path. It is where I remember `le_trans` being defined. Since `orderDiffXi a b = b - a`, the statement is `0 ≤ b - a → 0 ≤ c - b → 0 ≤ c - a`. Rewriting with `sub_nonneg` turns it into `a ≤ b → b ≤ c → a ≤ c`, which is transitivity of `≤` on ℝ. The library's own proof uses `linarith` instead.

### [`Papers.arxiv_2212_05308.mem_poincareControlSet_iff`](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2212.05308/Papers/arxiv_2212_05308/PoincareControl.lean#L215-L221) — `formal-papers-0079`

Snippet: `samples/formal-papers/formal-papers-0079.lean`

- **verdict**: `special_case`
- **mathlib_declaration**: Homeomorph.image_eq_preimage_symm
- **file**: Mathlib/Topology/Homeomorph/Defs.lean
- **derivation**: by rw [poincareControlSet_def, Homeomorph.image_eq_preimage_symm]; rfl
- **explanation**: `poincareControlSet A B U T` is by definition `poincareHomeomorph T d '' autonomizedControlSet A B U T`, the image of a set under a homeomorphism. The theorem says `q ∈ h '' S ↔ h.symm q ∈ S`. Mathlib's `Homeomorph.image_eq_preimage_symm (h : X ≃ₜ Y) (s) : h '' s = h.symm ⁻¹' s` gives this once `Set.mem_preimage` is unfolded, which `rfl` does. `Set.mem_image_equiv` (with `h.toEquiv`) is an equivalent route. The current proof does not use either one. It unfolds the image and applies `apply_symm_apply` by hand.

