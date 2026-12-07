module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.Defs
public import Papers.arxiv_2211_02756.VectorTensorTraces

/-!
# Tensor Product Homomorphisms and Vector Functoriality

Formalizes Proposition 5.6 (`\label{proposition:tensor-homomorphism}`) and Proposition 4.4
(`\label{prop:vector-functoral}`) from Sections 4 (`\label{section:vector}`) and 5
(`\label{section:tensor}`) of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor
networks* (`arXiv:2211.02756`, `enumerators_journal.tex`) under
standard Lean axioms:

* **Disjoint tensor-product matrix and leg equivalence**: `disjTensorMatrix`, `disjLegsEquiv`.
* **Tensor product homomorphism**: `tensorEnumA_disjSum`, `tensorEnumB_disjSum`
  (`\label{proposition:tensor-homomorphism}`).
* **Vector functoriality**: `vectorEnumA_inl`, `vectorEnumA_inr`, `vectorEnumB_inl`,
  `vectorEnumB_inr` (`\label{prop:vector-functoral}`).

## Main declarations

* `Papers.«arxiv-2211.02756».disjTensorMatrix`, `Papers.«arxiv-2211.02756».disjLegsEquiv`.
* `Papers.«arxiv-2211.02756».tensorEnumA_disjSum`, `Papers.«arxiv-2211.02756».tensorEnumB_disjSum`.
* `Papers.«arxiv-2211.02756».vectorEnumA_inl`, `Papers.«arxiv-2211.02756».vectorEnumA_inr`,
  `Papers.«arxiv-2211.02756».vectorEnumB_inl`, `Papers.«arxiv-2211.02756».vectorEnumB_inr`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 4 (`\label{section:vector}`): Proposition 4.4 (`\label{prop:vector-functoral}`,
    lines 364–376).
  * Section 5 (`\label{section:tensor}`): Proposition 5.6
    (`\label{proposition:tensor-homomorphism}`, lines 623–643).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### Tensor product homomorphisms (`Proposition 5.6` and `Proposition 4.4`) -/

section TensorHomomorphisms

section DisjDefinitions
variable {σ₁ σ₂ α ι R : Type*}

/-- Disjoint tensor product matrix `M ⊗ₖ N` on `(σ₁ ⊕ σ₂) → α`, obtained by conjugating
`M ⊗ₖ N` with `Equiv.sumArrowEquivProdArrow σ₁ σ₂ α`. -/
def disjTensorMatrix [Mul R] (M : Matrix (σ₁ → α) (σ₁ → α) R) (N : Matrix (σ₂ → α) (σ₂ → α) R) :
    Matrix ((σ₁ ⊕ σ₂) → α) ((σ₁ ⊕ σ₂) → α) R :=
  (M ⊗ₖ N).submatrix
    (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α) (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α)

/-- Definitional expansion of `disjTensorMatrix`. -/
theorem disjTensorMatrix_def [Mul R]
    (M : Matrix (σ₁ → α) (σ₁ → α) R) (N : Matrix (σ₂ → α) (σ₂ → α) R) :
    disjTensorMatrix M N = (M ⊗ₖ N).submatrix
      (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α) (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α) := by rfl

@[simp]
theorem disjTensorMatrix_apply [Mul R] (M : Matrix (σ₁ → α) (σ₁ → α) R)
    (N : Matrix (σ₂ → α) (σ₂ → α) R) (x y : (σ₁ ⊕ σ₂) → α) :
    disjTensorMatrix M N x y =
      M (x ∘ Sum.inl) (y ∘ Sum.inl) * N (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  rfl

/-- Canonical bijection `(J.disjSum K → ι) ≃ (J → ι) × (K → ι)`. -/
def disjLegsEquiv (J : Finset σ₁) (K : Finset σ₂) :
    (↥(J.disjSum K : Finset (σ₁ ⊕ σ₂)) → ι) ≃ (J → ι) × (K → ι) where
  toFun e := (fun j ↦ e ⟨Sum.inl j.1, Finset.inl_mem_disjSum.mpr j.2⟩,
    fun k ↦ e ⟨Sum.inr k.1, Finset.inr_mem_disjSum.mpr k.2⟩)
  invFun p := fun
    | ⟨Sum.inl a, ha⟩ => p.1 ⟨a, (Finset.inl_mem_disjSum (s := J) (t := K)).mp ha⟩
    | ⟨Sum.inr b, hb⟩ => p.2 ⟨b, (Finset.inr_mem_disjSum (s := J) (t := K)).mp hb⟩
  left_inv _ := by ext ⟨x, _⟩; cases x <;> rfl
  right_inv _ := by ext _ <;> rfl

@[simp]
theorem disjLegsEquiv_apply_fst (J : Finset σ₁) (K : Finset σ₂)
    (e : ↥(J.disjSum K : Finset (σ₁ ⊕ σ₂)) → ι) (j : J) :
    (disjLegsEquiv J K e).1 j = e ⟨Sum.inl j.1, Finset.inl_mem_disjSum.mpr j.2⟩ := by rfl

@[simp]
theorem disjLegsEquiv_apply_snd (J : Finset σ₁) (K : Finset σ₂)
    (e : ↥(J.disjSum K : Finset (σ₁ ⊕ σ₂)) → ι) (k : K) :
    (disjLegsEquiv J K e).2 k = e ⟨Sum.inr k.1, Finset.inr_mem_disjSum.mpr k.2⟩ := by rfl

end DisjDefinitions

section HomomorphismProofs

private lemma disjTensorMatrix_conjTranspose {σ₁ σ₂ α : Type*}
    (M : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    (disjTensorMatrix M N)ᴴ = disjTensorMatrix Mᴴ Nᴴ := by
  rw [disjTensorMatrix_def, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    disjTensorMatrix_def]

private lemma disjTensorMatrix_mul {σ₁ σ₂ α : Type*} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂]
    [DecidableEq σ₂] [Fintype α] (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ)
    (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    disjTensorMatrix M₁ N₁ * disjTensorMatrix M₂ N₂ =
      disjTensorMatrix (M₁ * M₂) (N₁ * N₂) := by
  rw [disjTensorMatrix_def, disjTensorMatrix_def,
    Matrix.submatrix_mul_equiv (M₁ ⊗ₖ N₁) (M₂ ⊗ₖ N₂) _ (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α) _,
    ← Matrix.mul_kronecker_mul, disjTensorMatrix_def]

private lemma disjTensorMatrix_trace {σ₁ σ₂ α : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α]
    (M : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    (disjTensorMatrix M N).trace = M.trace * N.trace := by
  change ∑ x : (σ₁ ⊕ σ₂) → α, disjTensorMatrix M N x x = _
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow σ₁ σ₂ α)
    (fun x ↦ disjTensorMatrix M N x x) (fun p ↦ (M ⊗ₖ N) p p) (fun _ ↦ rfl)]
  exact Matrix.trace_kronecker M N

private lemma multiOp_sum_eq_disjTensorMatrix {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [Fintype σ₂]
    (op : ι → Matrix α α ℂ) (v : σ₁ ⊕ σ₂ → ι) :
    multiOp op v = disjTensorMatrix (multiOp op (v ∘ Sum.inl)) (multiOp op (v ∘ Sum.inr)) := by
  ext x y; simp only [multiOp_apply, disjTensorMatrix_apply, Function.comp_apply]
  exact Fintype.prod_sum_type fun s ↦ op (v s) (x s) (y s)

private def kernelA' {β : Type*} [Fintype β] (M₁ M₂ X Y : Matrix β β ℂ) : ℂ :=
  (X * M₁).trace * (Y * M₂).trace

private def kernelB' {β : Type*} [Fintype β] (M₁ M₂ X Y : Matrix β β ℂ) : ℂ :=
  (X * M₁ * Y * M₂).trace

private lemma kernelA'_disjTensorMatrix {σ₁ σ₂ α : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] (M₁ M₂ X₁ X₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ)
    (N₁ N₂ Y₁ Y₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    kernelA' (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂)
        (disjTensorMatrix X₁ Y₁) (disjTensorMatrix X₂ Y₂) =
      kernelA' M₁ M₂ X₁ X₂ * kernelA' N₁ N₂ Y₁ Y₂ := by
  simp only [kernelA', disjTensorMatrix_mul, disjTensorMatrix_trace]; ring

private lemma kernelB'_disjTensorMatrix {σ₁ σ₂ α : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] (M₁ M₂ X₁ X₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ)
    (N₁ N₂ Y₁ Y₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    kernelB' (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂)
        (disjTensorMatrix X₁ Y₁) (disjTensorMatrix X₂ Y₂) =
      kernelB' M₁ M₂ X₁ X₂ * kernelB' N₁ N₂ Y₁ Y₂ := by
  simp only [kernelB', disjTensorMatrix_mul, disjTensorMatrix_trace]

private def disjOffSiteEquiv {σ₁ σ₂ : Type*} (J : Finset σ₁) (K : Finset σ₂) :
    ({s : σ₁ // s ∉ J} ⊕ {s : σ₂ // s ∉ K}) ≃ {s : σ₁ ⊕ σ₂ // s ∉ J.disjSum K} where
  toFun := Sum.elim (fun a ↦ ⟨Sum.inl a.1, by simpa using a.2⟩)
    (fun b ↦ ⟨Sum.inr b.1, by simpa using b.2⟩)
  invFun := fun
    | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, by simpa using ha⟩
    | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, by simpa using hb⟩
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv s := by rcases s with ⟨_ | _, _⟩ <;> rfl

private def disjOffLegsEquiv {σ₁ σ₂ ι : Type*} (J : Finset σ₁) (K : Finset σ₂) :
    (({s : σ₁ // s ∉ J} → ι) × ({s : σ₂ // s ∉ K} → ι)) ≃
      ({s : σ₁ ⊕ σ₂ // s ∉ J.disjSum K} → ι) where
  toFun p := fun
    | ⟨Sum.inl a, ha⟩ => p.1 ⟨a, by simpa using ha⟩
    | ⟨Sum.inr b, hb⟩ => p.2 ⟨b, by simpa using hb⟩
  invFun h := (fun a ↦ h ⟨Sum.inl a.1, by simpa using a.2⟩,
    fun b ↦ h ⟨Sum.inr b.1, by simpa using b.2⟩)
  left_inv _ := by ext _ <;> rfl
  right_inv _ := by ext ⟨x, _⟩; cases x <;> rfl

private lemma legsInsert_disjSum_inl {σ₁ σ₂ ι : Type*} [DecidableEq σ₁] [DecidableEq σ₂]
    (J : Finset σ₁) (K : Finset σ₂) (e : ↥(J.disjSum K : Finset (σ₁ ⊕ σ₂)) → ι)
    (g : {s : σ₁ // s ∉ J} → ι) (h : {s : σ₂ // s ∉ K} → ι) :
    legsInsert (J.disjSum K) e (disjOffLegsEquiv J K (g, h)) ∘ Sum.inl =
      legsInsert J (disjLegsEquiv J K e).1 g := by
  ext a; by_cases ha : a ∈ J
  · simp [legsInsert_of_mem (Finset.inl_mem_disjSum.mpr ha), legsInsert_of_mem ha]
  · simp [legsInsert_of_notMem (by simpa using ha : Sum.inl a ∉ J.disjSum K),
      legsInsert_of_notMem ha, disjOffLegsEquiv]

private lemma legsInsert_disjSum_inr {σ₁ σ₂ ι : Type*} [DecidableEq σ₁] [DecidableEq σ₂]
    (J : Finset σ₁) (K : Finset σ₂) (e : ↥(J.disjSum K : Finset (σ₁ ⊕ σ₂)) → ι)
    (g : {s : σ₁ // s ∉ J} → ι) (h : {s : σ₂ // s ∉ K} → ι) :
    legsInsert (J.disjSum K) e (disjOffLegsEquiv J K (g, h)) ∘ Sum.inr =
      legsInsert K (disjLegsEquiv J K e).2 h := by
  ext b; by_cases hb : b ∈ K
  · simp [legsInsert_of_mem (Finset.inr_mem_disjSum.mpr hb), legsInsert_of_mem hb]
  · simp [legsInsert_of_notMem (by simpa using hb : Sum.inr b ∉ J.disjSum K),
      legsInsert_of_notMem hb, disjOffLegsEquiv]

private lemma opWeight_disjOffLegsEquiv {σ₁ σ₂ ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [DecidableEq ι] (idIdx : ι) (J : Finset σ₁) (K : Finset σ₂)
    (g : {s : σ₁ // s ∉ J} → ι) (h : {s : σ₂ // s ∉ K} → ι) :
    opWeight idIdx (disjOffLegsEquiv J K (g, h)) = opWeight idIdx g + opWeight idIdx h := by
  rw [← opWeight_comp_equiv idIdx (disjOffSiteEquiv J K), opWeight_sum]
  rw [show (disjOffLegsEquiv J K (g, h) ∘ disjOffSiteEquiv J K) ∘ Sum.inl = g from
      by ext ⟨_, _⟩; rfl,
    show (disjOffLegsEquiv J K (g, h) ∘ disjOffSiteEquiv J K) ∘ Sum.inr = h from
      by ext ⟨_, _⟩; rfl]

private lemma tensorEnum_disjSum_aux {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ₁) (K : Finset σ₂)
    (K₁ : Matrix (σ₁ → α) (σ₁ → α) ℂ → Matrix (σ₁ → α) (σ₁ → α) ℂ → ℂ)
    (K₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ → Matrix (σ₂ → α) (σ₂ → α) ℂ → ℂ)
    (K₁₂ : Matrix ((σ₁ ⊕ σ₂) → α) ((σ₁ ⊕ σ₂) → α) ℂ →
      Matrix ((σ₁ ⊕ σ₂) → α) ((σ₁ ⊕ σ₂) → α) ℂ → ℂ)
    (hK : ∀ X₁ X₂ Y₁ Y₂,
      K₁₂ (disjTensorMatrix X₁ Y₁) (disjTensorMatrix X₂ Y₂) = K₁ X₁ X₂ * K₂ Y₁ Y₂)
    (e e' : ↥(J.disjSum K : Finset (σ₁ ⊕ σ₂)) → ι) :
    (∑ f : {s : σ₁ ⊕ σ₂ // s ∉ J.disjSum K} → ι,
      Polynomial.C (K₁₂ (multiOp op (legsInsert (J.disjSum K) e f))ᴴ
        (multiOp op (legsInsert (J.disjSum K) e' f))) * Polynomial.X ^ opWeight idIdx f) =
    (∑ g : {s : σ₁ // s ∉ J} → ι,
      Polynomial.C (K₁ (multiOp op (legsInsert J (disjLegsEquiv J K e).1 g))ᴴ
        (multiOp op (legsInsert J (disjLegsEquiv J K e').1 g))) *
        Polynomial.X ^ opWeight idIdx g) *
    (∑ h : {s : σ₂ // s ∉ K} → ι,
      Polynomial.C (K₂ (multiOp op (legsInsert K (disjLegsEquiv J K e).2 h))ᴴ
        (multiOp op (legsInsert K (disjLegsEquiv J K e').2 h))) *
        Polynomial.X ^ opWeight idIdx h) := by
  rw [← (disjOffLegsEquiv J K).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [opWeight_disjOffLegsEquiv, pow_add,
    multiOp_sum_eq_disjTensorMatrix op (legsInsert (J.disjSum K) e _),
    multiOp_sum_eq_disjTensorMatrix op (legsInsert (J.disjSum K) e' _),
    disjTensorMatrix_conjTranspose, legsInsert_disjSum_inl, legsInsert_disjSum_inr,
    legsInsert_disjSum_inl, legsInsert_disjSum_inr, hK, map_mul]; ring

private lemma tensorEnumA_const_eq {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) {J₁ J₂ : Finset σ} (hJ : J₁ = J₂) (e e' : ι) :
    tensorEnumA op idIdx J₁ M₁ M₂ (fun _ ↦ e) (fun _ ↦ e') =
      tensorEnumA op idIdx J₂ M₁ M₂ (fun _ ↦ e) (fun _ ↦ e') := by subst hJ; rfl

private lemma tensorEnumB_const_eq {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) {J₁ J₂ : Finset σ} (hJ : J₁ = J₂) (e e' : ι) :
    tensorEnumB op idIdx J₁ M₁ M₂ (fun _ ↦ e) (fun _ ↦ e') =
      tensorEnumB op idIdx J₂ M₁ M₂ (fun _ ↦ e) (fun _ ↦ e') := by subst hJ; rfl

private lemma tensorEnumA_singleton_const {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    tensorEnumA op idIdx {j} M₁ M₂ (fun _ ↦ e) (fun _ ↦ e') =
      vectorEnumA op idIdx j M₁ M₂ e e' := by
  rw [show (fun _ : ({j} : Finset σ) ↦ e) = singletonLegEquiv j ι e from
      funext fun s ↦ (singletonLegEquiv_apply j e s).symm,
    show (fun _ : ({j} : Finset σ) ↦ e') = singletonLegEquiv j ι e' from
      funext fun s ↦ (singletonLegEquiv_apply j e' s).symm,
    tensorEnumA_singleton_apply]

private lemma tensorEnumB_singleton_const {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    tensorEnumB op idIdx {j} M₁ M₂ (fun _ ↦ e) (fun _ ↦ e') =
      vectorEnumB op idIdx j M₁ M₂ e e' := by
  rw [show (fun _ : ({j} : Finset σ) ↦ e) = singletonLegEquiv j ι e from
      funext fun s ↦ (singletonLegEquiv_apply j e s).symm,
    show (fun _ : ({j} : Finset σ) ↦ e') = singletonLegEquiv j ι e' from
      funext fun s ↦ (singletonLegEquiv_apply j e' s).symm,
    tensorEnumB_singleton_apply]

variable {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
  [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **Proposition 5.6** (`\label{proposition:tensor-homomorphism}`): `tensorEnumA` factors across
disjoint tensor products. -/
theorem tensorEnumA_disjSum (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ₁) (K : Finset σ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    tensorEnumA op idIdx (J.disjSum K) (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂) =
      (tensorEnumA op idIdx J M₁ M₂ ⊗ₖ tensorEnumA op idIdx K N₁ N₂).submatrix
        (disjLegsEquiv J K) (disjLegsEquiv J K) := by
  refine Matrix.ext fun e e' ↦ ?_
  simp only [tensorEnumA_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simpa only [kernelA'] using tensorEnum_disjSum_aux op idIdx J K
    (kernelA' M₁ M₂) (kernelA' N₁ N₂)
    (kernelA' (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂))
    (fun X₁ X₂ Y₁ Y₂ ↦ kernelA'_disjTensorMatrix M₁ M₂ X₁ X₂ N₁ N₂ Y₁ Y₂) e e'

/-- **Proposition 5.6** (`\label{proposition:tensor-homomorphism}`): `tensorEnumB` factors across
disjoint tensor products. -/
theorem tensorEnumB_disjSum (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ₁) (K : Finset σ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    tensorEnumB op idIdx (J.disjSum K) (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂) =
      (tensorEnumB op idIdx J M₁ M₂ ⊗ₖ tensorEnumB op idIdx K N₁ N₂).submatrix
        (disjLegsEquiv J K) (disjLegsEquiv J K) := by
  refine Matrix.ext fun e e' ↦ ?_
  simp only [tensorEnumB_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simpa only [kernelB'] using tensorEnum_disjSum_aux op idIdx J K
    (kernelB' M₁ M₂) (kernelB' N₁ N₂)
    (kernelB' (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂))
    (fun X₁ X₂ Y₁ Y₂ ↦ kernelB'_disjTensorMatrix M₁ M₂ X₁ X₂ N₁ N₂ Y₁ Y₂) e e'

/-- **Proposition 4.4** (`\label{prop:vector-functoral}`, first part for `A`): `vectorEnumA` at a
left leg `Sum.inl j` scales by `scalarEnumA` of the right factor. -/
theorem vectorEnumA_inl (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ₁)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    vectorEnumA op idIdx (Sum.inl j) (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂) =
      scalarEnumA op idIdx N₁ N₂ • vectorEnumA op idIdx j M₁ M₂ := by
  have hS : ({j} : Finset σ₁).disjSum (∅ : Finset σ₂) = {Sum.inl j} := by
    ext x; cases x <;> simp
  refine Matrix.ext fun e e' ↦ ?_
  have h := congr_fun (congr_fun (tensorEnumA_disjSum op idIdx {j} ∅ M₁ M₂ N₁ N₂)
    (fun _ ↦ e)) (fun _ ↦ e')
  have h1 : ∀ x : ι, (disjLegsEquiv {j} (∅ : Finset σ₂) fun _ ↦ x).1 = fun _ ↦ x :=
    fun x ↦ funext fun s ↦ disjLegsEquiv_apply_fst {j} ∅ _ s
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorEnumA_empty, h1] at h
  rw [← tensorEnumA_singleton_const, ← tensorEnumA_const_eq op idIdx _ _ hS e e', h, mul_comm,
    tensorEnumA_singleton_const]; rfl

/-- **Proposition 4.4** (`\label{prop:vector-functoral}`, second part for `A`): `vectorEnumA` at a
right leg `Sum.inr k` scales by `scalarEnumA` of the left factor. -/
theorem vectorEnumA_inr (op : ι → Matrix α α ℂ) (idIdx : ι) (k : σ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    vectorEnumA op idIdx (Sum.inr k) (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂) =
      scalarEnumA op idIdx M₁ M₂ • vectorEnumA op idIdx k N₁ N₂ := by
  have hS : (∅ : Finset σ₁).disjSum ({k} : Finset σ₂) = {Sum.inr k} := by
    ext x; cases x <;> simp
  refine Matrix.ext fun e e' ↦ ?_
  have h := congr_fun (congr_fun (tensorEnumA_disjSum op idIdx ∅ {k} M₁ M₂ N₁ N₂)
    (fun _ ↦ e)) (fun _ ↦ e')
  have h2 : ∀ x : ι, (disjLegsEquiv (∅ : Finset σ₁) {k} fun _ ↦ x).2 = fun _ ↦ x :=
    fun x ↦ funext fun s ↦ disjLegsEquiv_apply_snd ∅ {k} _ s
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorEnumA_empty, h2] at h
  rw [← tensorEnumA_singleton_const, ← tensorEnumA_const_eq op idIdx _ _ hS e e', h,
    tensorEnumA_singleton_const]; rfl

/-- **Proposition 4.4** (`\label{prop:vector-functoral}`, first part for `B`): `vectorEnumB` at a
left leg `Sum.inl j` scales by `scalarEnumB` of the right factor. -/
theorem vectorEnumB_inl (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ₁)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    vectorEnumB op idIdx (Sum.inl j) (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂) =
      scalarEnumB op idIdx N₁ N₂ • vectorEnumB op idIdx j M₁ M₂ := by
  have hS : ({j} : Finset σ₁).disjSum (∅ : Finset σ₂) = {Sum.inl j} := by
    ext x; cases x <;> simp
  refine Matrix.ext fun e e' ↦ ?_
  have h := congr_fun (congr_fun (tensorEnumB_disjSum op idIdx {j} ∅ M₁ M₂ N₁ N₂)
    (fun _ ↦ e)) (fun _ ↦ e')
  have h1 : ∀ x : ι, (disjLegsEquiv {j} (∅ : Finset σ₂) fun _ ↦ x).1 = fun _ ↦ x :=
    fun x ↦ funext fun s ↦ disjLegsEquiv_apply_fst {j} ∅ _ s
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorEnumB_empty, h1] at h
  rw [← tensorEnumB_singleton_const, ← tensorEnumB_const_eq op idIdx _ _ hS e e', h, mul_comm,
    tensorEnumB_singleton_const]; rfl

/-- **Proposition 4.4** (`\label{prop:vector-functoral}`, second part for `B`): `vectorEnumB` at a
right leg `Sum.inr k` scales by `scalarEnumB` of the left factor. -/
theorem vectorEnumB_inr (op : ι → Matrix α α ℂ) (idIdx : ι) (k : σ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    vectorEnumB op idIdx (Sum.inr k) (disjTensorMatrix M₁ N₁) (disjTensorMatrix M₂ N₂) =
      scalarEnumB op idIdx M₁ M₂ • vectorEnumB op idIdx k N₁ N₂ := by
  have hS : (∅ : Finset σ₁).disjSum ({k} : Finset σ₂) = {Sum.inr k} := by
    ext x; cases x <;> simp
  refine Matrix.ext fun e e' ↦ ?_
  have h := congr_fun (congr_fun (tensorEnumB_disjSum op idIdx ∅ {k} M₁ M₂ N₁ N₂)
    (fun _ ↦ e)) (fun _ ↦ e')
  have h2 : ∀ x : ι, (disjLegsEquiv (∅ : Finset σ₁) {k} fun _ ↦ x).2 = fun _ ↦ x :=
    fun x ↦ funext fun s ↦ disjLegsEquiv_apply_snd ∅ {k} _ s
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorEnumB_empty, h2] at h
  rw [← tensorEnumB_singleton_const, ← tensorEnumB_const_eq op idIdx _ _ hS e e', h,
    tensorEnumB_singleton_const]; rfl

end HomomorphismProofs

end TensorHomomorphisms

end Papers.arxiv_2211_02756
