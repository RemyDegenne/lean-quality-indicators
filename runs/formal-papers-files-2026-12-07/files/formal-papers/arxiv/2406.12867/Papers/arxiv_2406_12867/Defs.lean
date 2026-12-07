module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengtang Tan, Shouchuan Zhang,
   "Classification of quasi-affine Generalized Dynkin Diagrams with Rank $3$ and Rank $2$",
   arXiv:2406.12867 (v1), https://arxiv.org/abs/2406.12867. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.NicholsAlgebra.HeckenbergerClassification

/-!
# Shared Definitions for `arXiv:2406.12867`

Shared canonical carriers, diagram constructors, simple-chain notions, classical/exceptional/
quasi-affine predicates, rank-2 order triples, and Heckenberger Table A1/A2/C predicates for
Zhengtang Tan and Shouchuan Zhang, *"Classification of quasi-affine Generalized Dynkin Diagrams
with Rank $3$ and Rank $2$"* (`arXiv:2406.12867v1`), Section 0 (`Introduction and Preliminaries`,
`main.tex` L54–190) and downstream shards `p1` (Section 1), `p2` (Section 2), and `p3`
(Sections 3–4).
-/

public section

open scoped Matrix
open NicholsAlgebra
open NicholsAlgebra.GeneralizedDynkinDiagram
open PaperLib.NicholsAlgebra
open PaperLib.NicholsAlgebra.GeneralizedDynkinDiagram

namespace Papers.arxiv_2406_12867

/-! ### 1. Primitive roots of unity `R_m` and multiplicative order `ord(x)` -/

/-- `IsPrimRoot m x` (`x ∈ R_m` in `main.tex` L183): `(x : K)` is a primitive `m`-th root of unity
in the base ring `K`. -/
def IsPrimRoot {K : Type*} [CommRing K] (m : ℕ) (x : Kˣ) : Prop :=
  IsPrimitiveRoot (x : K) m

theorem isPrimRoot_def {K : Type*} [CommRing K] (m : ℕ) (x : Kˣ) :
    IsPrimRoot m x = IsPrimitiveRoot (x : K) m := by
  rfl

@[simp]
theorem isPrimRoot_iff {K : Type*} [CommRing K] {m : ℕ} {x : Kˣ} :
    IsPrimRoot m x ↔ IsPrimitiveRoot (x : K) m := by
  rfl

/-- The set `R_m ⊆ Kˣ` of primitive `m`-th roots of unity in `Kˣ`. -/
def primRootsSet (K : Type*) [CommRing K] (m : ℕ) : Set Kˣ :=
  { x : Kˣ | IsPrimRoot m x }

@[simp]
theorem mem_primRootsSet_iff {K : Type*} [CommRing K] {m : ℕ} {x : Kˣ} :
    x ∈ primRootsSet K m ↔ IsPrimRoot m x := by
  rfl

/-- Multiplicative order `ord(x) ∈ ℕ∞` (`ℕ ∪ {∞}`, `main.tex` L166847): finite positive order when
`IsOfFinOrder x`, and `⊤` (`∞`) otherwise. -/
noncomputable def elemOrder {G : Type*} [CommGroup G] (x : G) : ℕ∞ :=
  mulOrderENat x

theorem elemOrder_def {G : Type*} [CommGroup G] (x : G) :
    elemOrder x = mulOrderENat x := by
  rfl

/-! ### 2. Generalized Dynkin diagrams (`GDD`) of diagonal braidings (`main.tex` L67–75) -/

/-- Generalized Dynkin diagram of rank `n` on `Fin n` with labels in `Kˣ` (`main.tex` L72–73). -/
abbrev GDD (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  GeneralizedDynkinDiagram (Fin n) Kˣ

/-- Generalized Dynkin diagram associated with an `n × n` diagonal braiding matrix
`q : Matrix (Fin n) (Fin n) Kˣ` (`main.tex` L72–73). -/
noncomputable abbrev gddOfBraiding {n : ℕ} {K : Type*} [CommRing K]
    (q : Matrix (Fin n) (Fin n) Kˣ) : GDD n K :=
  ofBraiding q

@[simp]
theorem gddOfBraiding_eq {n : ℕ} {K : Type*} [CommRing K]
    (q : Matrix (Fin n) (Fin n) Kˣ) : gddOfBraiding q = ofBraiding q := by
  rfl

/-- Rank-1 GDD constructor `[d₀]` on `Fin 1`. -/
abbrev mkGDD1 {K : Type*} [CommRing K] (d₀ : Kˣ) : GDD 1 K :=
  mkFin1 d₀

@[simp]
theorem mkGDD1_eq {K : Type*} [CommRing K] (d₀ : Kˣ) : mkGDD1 d₀ = mkFin1 d₀ := by
  rfl

/-- Rank-2 GDD constructor `[d₀] —(e₀₁)— [d₁]` on `Fin 2`. -/
abbrev mkGDD2 {K : Type*} [CommRing K] (d₀ e₀₁ d₁ : Kˣ) : GDD 2 K :=
  mkFin2 d₀ e₀₁ d₁

@[simp]
theorem mkGDD2_eq {K : Type*} [CommRing K] (d₀ e₀₁ d₁ : Kˣ) :
    mkGDD2 d₀ e₀₁ d₁ = mkFin2 d₀ e₀₁ d₁ := by
  rfl

/-- Rank-3 linear chain GDD constructor `[d₀] —(e₀₁)— [d₁] —(e₁₂)— [d₂]` on `Fin 3`. -/
abbrev mkChainGDD3 {K : Type*} [CommRing K] (d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ) : GDD 3 K :=
  mkChain3 d₀ e₀₁ d₁ e₁₂ d₂

@[simp]
theorem mkChainGDD3_eq {K : Type*} [CommRing K] (d₀ e₀₁ d₁ e₁₂ d₂ : Kˣ) :
    mkChainGDD3 d₀ e₀₁ d₁ e₁₂ d₂ = mkChain3 d₀ e₀₁ d₁ e₁₂ d₂ := by
  rfl

/-- Rank-3 triangle/cycle GDD constructor on `Fin 3` with vertices `(d₀, d₁, d₂)` and edges
`(e₀₁, e₁₂, e₀₂)`. -/
abbrev mkCycleGDD3 {K : Type*} [CommRing K] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ) : GDD 3 K :=
  mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂

@[simp]
theorem mkCycleGDD3_eq {K : Type*} [CommRing K] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : Kˣ) :
    mkCycleGDD3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ = mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ := by
  rfl

/-- Right-attached chain extension `C_{n-1, q, S} —(eR)— [dR]` on `Fin n`. -/
noncomputable abbrev chainAttachRightGDD {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) : GDD n K :=
  chainAttachRight n q S eR dR

@[simp]
theorem chainAttachRightGDD_eq {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) :
    chainAttachRightGDD n q S eR dR = chainAttachRight n q S eR dR := by
  rfl

/-- Fork-attached chain extension over `C_{n-2, q, S}` on `Fin n`. -/
noncomputable abbrev chainAttachForkGDD {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) : GDD n K :=
  chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL

@[simp]
theorem chainAttachForkGDD_eq {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    chainAttachForkGDD n q S eF₁ eF₂ dF₁ dF₂ eL =
      chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL := by
  rfl

/-! ### 3. Labelled chains, simple chain conditions, and `C_{n, q, S}` (`main.tex` L77–163) -/

/-- A rank-`n` GDD is a labelled chain (`main.tex` L77–80) when `edgeLabel i j ≠ 1 ↔ |j - i| = 1`
for all `i ≠ j`. -/
def IsLabelledChainGDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  D.IsLabelledChain

@[simp]
theorem isLabelledChainGDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsLabelledChainGDD D ↔ D.IsLabelledChain := by
  rfl

/-- Local simple-chain condition at vertex `k : Fin n` (`n ≥ 2`), formalizing equations `(1)`,
`(2)`, and `(3)` (`\label{ppe1}`, `\label{ppe2}`, `\label{ppe3}`) of `main.tex` L81–89. -/
def SimpleChainCondAt {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (D : GDD n K) (k : Fin n) : Prop :=
  SimpleChainVertexCond hn D k

@[simp]
theorem simpleChainCondAt_iff {K : Type*} [CommRing K] {n : ℕ} {hn : 2 ≤ n}
    {D : GDD n K} {k : Fin n} :
    SimpleChainCondAt hn D k ↔ SimpleChainVertexCond hn D k := by
  rfl

/-- Simple chain predicate (`main.tex` L81–89): `D` is a labelled chain satisfying
`SimpleChainCondAt hn D k` at every vertex `k : Fin n`. -/
def IsSimpleChainGDD {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (D : GDD n K) : Prop :=
  IsSimpleChain hn D

@[simp]
theorem isSimpleChainGDD_iff {K : Type*} [CommRing K] {n : ℕ} {hn : 2 ≤ n} {D : GDD n K} :
    IsSimpleChainGDD hn D ↔ IsSimpleChain hn D := by
  rfl

/-- Right-endpoint simple-chain parameter `q := q_{n,n}^2 \widetilde{q}_{n-1,n}`
(`main.tex` L90). -/
def simpleChainRightParam {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (D : GDD n K) : Kˣ :=
  (D.vertexLabel ⟨n - 1, by omega⟩) ^ 2 * D.edgeLabel ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩

theorem simpleChainRightParam_def {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (D : GDD n K) :
    simpleChainRightParam hn D =
      (D.vertexLabel ⟨n - 1, by omega⟩) ^ 2 *
        D.edgeLabel ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ := by
  rfl

/-- Virtual left-boundary edge `\widetilde{q}_{1,0} := (q_{1,1}^2 \widetilde{q}_{1,2})⁻¹`
(`main.tex` L95). -/
def simpleChainLeftVirtualEdge {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (D : GDD n K) : Kˣ :=
  ((D.vertexLabel ⟨0, by omega⟩) ^ 2 * D.edgeLabel ⟨0, by omega⟩ ⟨1, by omega⟩)⁻¹

theorem simpleChainLeftVirtualEdge_def {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (D : GDD n K) :
    simpleChainLeftVirtualEdge hn D =
      ((D.vertexLabel ⟨0, by omega⟩) ^ 2 * D.edgeLabel ⟨0, by omega⟩ ⟨1, by omega⟩)⁻¹ := by
  rfl

/-- Heckenberger–Tan–Zhang simple chain `C_{n, q, S}` (`main.tex` L93–163), where `S ⊆ Fin n`
indexes the 0-based positions `{i₁ - 1, …, iⱼ - 1}` at which `\widetilde{q}_{i, i-1} = q`. -/
noncomputable abbrev simpleChainC {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin n)) : GDD n K :=
  simpleChainGDD n q S

@[simp]
theorem simpleChainC_eq {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ) (S : Finset (Fin n)) :
    simpleChainC n q S = simpleChainGDD n q S := by
  rfl

/-- Failure of the simple chain condition at left vertex `0` of a rank-2 GDD
(`main.tex` L166891). -/
def SimpleChainFailsAt0 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ¬ SimpleChainCondAt (by decide : 2 ≤ 2) D 0

theorem simpleChainFailsAt0_def {K : Type*} [CommRing K] (D : GDD 2 K) :
    SimpleChainFailsAt0 D = ¬ SimpleChainCondAt (by decide : 2 ≤ 2) D 0 := by
  rfl

/-- Failure of the simple chain condition at right vertex `1` of a rank-2 GDD
(`main.tex` L166891). -/
def SimpleChainFailsAt1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ¬ SimpleChainCondAt (by decide : 2 ≤ 2) D 1

theorem simpleChainFailsAt1_def {K : Type*} [CommRing K] (D : GDD 2 K) :
    SimpleChainFailsAt1 D = ¬ SimpleChainCondAt (by decide : 2 ≤ 2) D 1 := by
  rfl

/-- Rank-2 GDD having two places where simple chain conditions fail (`Lemma 3.2` and
`Mainrank2 (ii)`, `main.tex` L166891, L167764). -/
def HasTwoSimpleChainFailures {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  SimpleChainFailsAt0 D ∧ SimpleChainFailsAt1 D

@[simp]
theorem hasTwoSimpleChainFailures_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    HasTwoSimpleChainFailures D ↔ SimpleChainFailsAt0 D ∧ SimpleChainFailsAt1 D := by
  rfl

/-- Rank-2 GDD having exactly one place where the simple chain condition fails (`Mainrank2 (iii)`
and `Remark`, `main.tex` L167767, L167783). -/
def HasOneSimpleChainFailure {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  (SimpleChainFailsAt0 D ∧ ¬ SimpleChainFailsAt1 D) ∨
    (¬ SimpleChainFailsAt0 D ∧ SimpleChainFailsAt1 D)

@[simp]
theorem hasOneSimpleChainFailure_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    HasOneSimpleChainFailure D ↔
      (SimpleChainFailsAt0 D ∧ ¬ SimpleChainFailsAt1 D) ∨
        (¬ SimpleChainFailsAt0 D ∧ SimpleChainFailsAt1 D) := by
  rfl

/-! ### 4. Arithmetic, classical, exceptional, and quasi-affine GDDs & Nichols algebras -/

/-- Arithmetic GDD predicate (`main.tex` L74–75): `D` is realized by an arithmetic diagonal
braiding matrix. -/
def IsArithmeticGDD {K : Type*} [Field K] {n : ℕ} (D : GDD n K) : Prop :=
  D.IsArithmetic

@[simp]
theorem isArithmeticGDD_iff {K : Type*} [Field K] {n : ℕ} {D : GDD n K} :
    IsArithmeticGDD D ↔ D.IsArithmetic := by
  rfl

/-- Membership in Rows 1–10 of Heckenberger's Table C (`main.tex` L164–165, rank `m ≥ 5`). -/
def IsTableCGDD {K : Type*} [CommRing K] {m : ℕ} (E : GDD m K) : Prop :=
  IsTableCDiagram E

@[simp]
theorem isTableCGDD_iff {K : Type*} [CommRing K] {m : ℕ} {E : GDD m K} :
    IsTableCGDD E ↔ IsTableCDiagram E := by
  rfl

/-- Classical GDD (`main.tex` L164–165): `D` is connected and isomorphic to an induced sub-GDD of
an arithmetic GDD in Rows 1–10 of Heckenberger's Table C. (Defined directly from Table C without
referencing Types 1–7, so `Lemma 1.1` / `mainlemma` in Section 1 is a genuine theorem.) -/
def IsClassicalGDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsHeckenbergerClassical D

@[simp]
theorem isClassicalGDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalGDD D ↔ IsHeckenbergerClassical D := by
  rfl

/-- Exceptional GDD (`main.tex` L165): a connected GDD that is not classical. -/
def IsExceptionalGDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  D.IsConnected ∧ ¬ IsClassicalGDD D

@[simp]
theorem isExceptionalGDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsExceptionalGDD D ↔ D.IsConnected ∧ ¬ IsClassicalGDD D := by
  rfl

/-- Classical Type 1–7 predicates (`main.tex` L195–413, Section 1 `Lemma 1.1`). Note that in
Type 4 (`main.tex` L320), `q` must be a primitive cube root of unity (`IsPrimRoot 3 q`, i.e.,
`q^3 = 1 ∧ q ≠ 1`, matching Rows 5–6 of Heckenberger's Table C and `main.tex` L183, L167768). -/
def IsClassicalType1GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType1 D

@[simp]
theorem isClassicalType1GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType1GDD D ↔ IsClassicalType1 D := by rfl

/-- Classical rank-`n` GDD of Type 2 in Lemma 1.1 (`main.tex` L306–310). -/
def IsClassicalType2GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType2 D

@[simp]
theorem isClassicalType2GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType2GDD D ↔ IsClassicalType2 D := by rfl

/-- Classical rank-`n` GDD of Type 3 in Lemma 1.1 (`main.tex` L311–315). -/
def IsClassicalType3GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType3 D

@[simp]
theorem isClassicalType3GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType3GDD D ↔ IsClassicalType3 D := by rfl

/-- Classical rank-`n` GDD of Type 4 in Lemma 1.1 (`main.tex` L316–321). -/
def IsClassicalType4GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType4 D

@[simp]
theorem isClassicalType4GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType4GDD D ↔ IsClassicalType4 D := by rfl

/-- Classical rank-`n` GDD of Type 5 in Lemma 1.1 (`main.tex` L322–329). -/
def IsClassicalType5GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType5 D

@[simp]
theorem isClassicalType5GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType5GDD D ↔ IsClassicalType5 D := by rfl

/-- Classical rank-`n` GDD of Type 6 in Lemma 1.1 (`main.tex` L330–337). -/
def IsClassicalType6GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType6 D

@[simp]
theorem isClassicalType6GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType6GDD D ↔ IsClassicalType6 D := by rfl

/-- Classical rank-`n` GDD of Type 7 in Lemma 1.1 (`main.tex` L338–345). -/
def IsClassicalType7GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType7 D

@[simp]
theorem isClassicalType7GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType7GDD D ↔ IsClassicalType7 D := by rfl

/-- Disjunction of Classical Types 1 through 7 in Lemma 1.1 (`main.tex` L297–345). -/
def IsClassicalType1To7GDD {K : Type*} [CommRing K] {n : ℕ} (D : GDD n K) : Prop :=
  IsClassicalType1To7 D

@[simp]
theorem isClassicalType1To7GDD_iff {K : Type*} [CommRing K] {n : ℕ} {D : GDD n K} :
    IsClassicalType1To7GDD D ↔ IsClassicalType1To7 D := by rfl

/-- Quasi-affine GDD (`main.tex` L168): a connected GDD of rank `n > 1` that is not arithmetic and
whose every `(n - 1)`-vertex sub-GDD obtained by omitting one vertex is arithmetic. -/
def IsQuasiAffineGDD {K : Type*} [Field K] {n : ℕ} (D : GDD n K) : Prop :=
  D.IsQuasiAffine

@[simp]
theorem isQuasiAffineGDD_iff {K : Type*} [Field K] {n : ℕ} {D : GDD n K} :
    IsQuasiAffineGDD D ↔ D.IsQuasiAffine := by
  rfl

/-- Quasi-affine diagonal braiding (`main.tex` L168–173): the braiding `q` whose associated GDD is
quasi-affine, making both `NicholsAlgebra (valMatrix q)` (`𝔅(V)`) and
`nicholsBraidedLieAlgebra (valMatrix q)` (`𝔏(V)`) quasi-affine. -/
def IsQuasiAffineBraiding {I K : Type*} [Field K] (q : Matrix I I Kˣ) : Prop :=
  (ofBraiding q).IsQuasiAffine

@[simp]
theorem isQuasiAffineBraiding_iff {I K : Type*} [Field K] {q : Matrix I I Kˣ} :
    IsQuasiAffineBraiding q ↔ (ofBraiding q).IsQuasiAffine := by
  rfl

/-! ### 5. Rank-2 order triples, `Ω`, and individual Table A1 / A2 diagram predicates -/

/-- Order `(ord(q₁₁), ord(\widetilde{q}_{12}), ord(q₂₂))` of a rank-2 GDD (`main.tex` L166847). -/
noncomputable def gddOrder2 {K : Type*} [CommRing K] (D : GDD 2 K) : ℕ∞ × ℕ∞ × ℕ∞ :=
  gddOrderTriple D

@[simp]
theorem gddOrder2_eq {K : Type*} [CommRing K] (D : GDD 2 K) :
    gddOrder2 D = gddOrderTriple D := by
  rfl

/-- Set `Ω` of order triples of the sporadic rank-2 arithmetic GDDs in Rows 8, 9, 10, 12, 13, 14,
15, 16, 17 of Heckenberger's Table 1 (`main.tex` L166879–166881). -/
def SporadicOrderOmega : Set (ℕ∞ × ℕ∞ × ℕ∞) :=
  heckenbergerSporadicOrderTriples

@[simp]
theorem mem_sporadicOrderOmega_iff {t : ℕ∞ × ℕ∞ × ℕ∞} :
    t ∈ SporadicOrderOmega ↔ t ∈ heckenbergerSporadicOrderTriples := by
  rfl

/-- Connected rank-2 arithmetic GDD predicate from Heckenberger's Table 1. -/
def IsRankTwoTableA1GDD {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  IsHeckenbergerRankTwoGDD D

@[simp]
theorem isRankTwoTableA1GDD_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRankTwoTableA1GDD D ↔ IsHeckenbergerRankTwoGDD D := by
  rfl

/-- Connected rank-3 arithmetic GDD predicate from Heckenberger's Table 2. -/
def IsRankThreeTableA2GDD {K : Type*} [Field K] (D : GDD 3 K) : Prop :=
  IsHeckenbergerRankThreeGDD D

@[simp]
theorem isRankThreeTableA2GDD_iff {K : Type*} [Field K] {D : GDD 3 K} :
    IsRankThreeTableA2GDD D ↔ IsHeckenbergerRankThreeGDD D := by
  rfl

/-- GDD 1 of Row 6 in Table A1 (`[ξ] —(q⁻¹)— [q]`, `ξ ∈ R_3`, `q ∈ R_2` or `ord(q) > 3`). -/
def IsRow6GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  IsTableA1Row6 D

@[simp]
theorem isRow6GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow6GDD1 D ↔ IsTableA1Row6 D := by rfl

/-- GDD 1 of Row 11 in Table A1 (`[q] —(q⁻³)— [q^3]`, `ord(q) > 3`). -/
def IsRow11GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  IsTableA1Row11 D

@[simp]
theorem isRow11GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow11GDD1 D ↔ IsTableA1Row11 D := by rfl

/-- Individual sporadic rank-2 GDDs in Rows 8–10 and 12–17 of Heckenberger's Table 1 (`main.tex`
L166891–167760). Note: for `IsRow8GDD4`, Heckenberger's Table 1 and `main.tex` L88026 have vertex
`-q^3` (order 4), matching the `(4, 12, 2)` header at `main.tex` L166994 (`main.tex` L167010 has a
typographical `-q^2`, which has order 3). -/
def IsRow8GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2))

@[simp]
theorem isRow8GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow8GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)) := by
  rfl

/-- GDD 2 of Row 8 in Heckenberger's Table 1 (`q ∈ R_{12}`). -/
def IsRow8GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1))

@[simp]
theorem isRow8GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow8GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1)) := by rfl

/-- GDD 3 of Row 8 in Heckenberger's Table 1 (`q ∈ R_{12}`). -/
def IsRow8GDD3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 2) (-q) (-1))

@[simp]
theorem isRow8GDD3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow8GDD3 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 2) (-q) (-1)) := by rfl

/-- GDD 4 of Row 8 in Heckenberger's Table 1 (`q ∈ R_{12}`, vertex `-q^3`). -/
def IsRow8GDD4 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 3) q (-1))

@[simp]
theorem isRow8GDD4_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow8GDD4 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 3) q (-1)) := by rfl

/-- GDD 5 of Row 8 in Heckenberger's Table 1 (`q ∈ R_{12}`). -/
def IsRow8GDD5 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 3) (-q⁻¹) (-1))

@[simp]
theorem isRow8GDD5_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow8GDD5 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 3) (-q⁻¹) (-1)) := by rfl

/-- GDD 1 of Row 9 in Heckenberger's Table 1 (`q ∈ R_{12}`). -/
def IsRow9GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 2) q (-q ^ 2))

@[simp]
theorem isRow9GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow9GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 2) q (-q ^ 2)) := by rfl

/-- GDD 2 of Row 9 in Heckenberger's Table 1 (`q ∈ R_{12}`). -/
def IsRow9GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 2) (q ^ 3) (-1))

@[simp]
theorem isRow9GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow9GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q ^ 2) (q ^ 3) (-1)) := by rfl

/-- GDD 3 of Row 9 in Heckenberger's Table 1 (`q ∈ R_{12}`). -/
def IsRow9GDD3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q⁻¹) (-q ^ 3) (-1))

@[simp]
theorem isRow9GDD3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow9GDD3 D ↔ ∃ q : Kˣ, IsPrimRoot 12 q ∧ D.IsIso (mkFin2 (-q⁻¹) (-q ^ 3) (-1)) := by rfl

/-- GDD 1 of Row 10 in Heckenberger's Table 1 (`q ∈ R_9`). -/
def IsRow10GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 9 q ∧ D.IsIso (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3))

@[simp]
theorem isRow10GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow10GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 9 q ∧ D.IsIso (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)) := by rfl

/-- GDD 2 of Row 10 in Heckenberger's Table 1 (`q ∈ R_9`). -/
def IsRow10GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 9 q ∧ D.IsIso (mkFin2 (q ^ 3) q⁻¹ (-1))

@[simp]
theorem isRow10GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow10GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 9 q ∧ D.IsIso (mkFin2 (q ^ 3) q⁻¹ (-1)) := by rfl

/-- GDD 3 of Row 10 in Heckenberger's Table 1 (`q ∈ R_9`). -/
def IsRow10GDD3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 9 q ∧ D.IsIso (mkFin2 (-q ^ 2) q (-1))

@[simp]
theorem isRow10GDD3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow10GDD3 D ↔ ∃ q : Kˣ, IsPrimRoot 9 q ∧ D.IsIso (mkFin2 (-q ^ 2) q (-1)) := by rfl

/-- GDD 1 of Row 12 in Heckenberger's Table 1 (`q ∈ R_8`). -/
def IsRow12GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 8 q ∧ D.IsIso (mkFin2 (q ^ 2) q q⁻¹)

@[simp]
theorem isRow12GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow12GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 8 q ∧ D.IsIso (mkFin2 (q ^ 2) q q⁻¹) := by rfl

/-- GDD 2 of Row 12 in Heckenberger's Table 1 (`q ∈ R_8`). -/
def IsRow12GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 8 q ∧ D.IsIso (mkFin2 (q ^ 2) (-q⁻¹) (-1))

@[simp]
theorem isRow12GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow12GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 8 q ∧ D.IsIso (mkFin2 (q ^ 2) (-q⁻¹) (-1)) := by rfl

/-- GDD 3 of Row 12 in Heckenberger's Table 1 (`q ∈ R_8`). -/
def IsRow12GDD3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 8 q ∧ D.IsIso (mkFin2 q (-q) (-1))

@[simp]
theorem isRow12GDD3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow12GDD3 D ↔ ∃ q : Kˣ, IsPrimRoot 8 q ∧ D.IsIso (mkFin2 q (-q) (-1)) := by rfl

/-- GDD 1 of Row 13 in Heckenberger's Table 1 (`q ∈ R_{24}`). -/
def IsRow13GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4))

@[simp]
theorem isRow13GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow13GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)) := by
  rfl

/-- GDD 2 of Row 13 in Heckenberger's Table 1 (`q ∈ R_{24}`). -/
def IsRow13GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 (q ^ 6) q q⁻¹)

@[simp]
theorem isRow13GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow13GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 (q ^ 6) q q⁻¹) := by rfl

/-- GDD 3 of Row 13 in Heckenberger's Table 1 (`q ∈ R_{24}`). -/
def IsRow13GDD3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1))

@[simp]
theorem isRow13GDD3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow13GDD3 D ↔ ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1)) := by rfl

/-- GDD 4 of Row 13 in Heckenberger's Table 1 (`q ∈ R_{24}`). -/
def IsRow13GDD4 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 q (q⁻¹ ^ 5) (-1))

@[simp]
theorem isRow13GDD4_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow13GDD4 D ↔ ∃ q : Kˣ, IsPrimRoot 24 q ∧ D.IsIso (mkFin2 q (q⁻¹ ^ 5) (-1)) := by rfl

/-- GDD 1 of Row 14 in Heckenberger's Table 1 (`q ∈ R_5`). -/
def IsRow14GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 5 q ∧ D.IsIso (mkFin2 q (q ^ 2) (-1))

@[simp]
theorem isRow14GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow14GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 5 q ∧ D.IsIso (mkFin2 q (q ^ 2) (-1)) := by rfl

/-- GDD 2 of Row 14 in Heckenberger's Table 1 (`q ∈ R_5`). -/
def IsRow14GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 5 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1))

@[simp]
theorem isRow14GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow14GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 5 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1)) := by rfl

/-- GDD 1 of Row 15 in Heckenberger's Table 1 (`q ∈ R_{20}`). -/
def IsRow15GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 q (q⁻¹ ^ 3) (-1))

@[simp]
theorem isRow15GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow15GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 q (q⁻¹ ^ 3) (-1)) := by rfl

/-- GDD 2 of Row 15 in Heckenberger's Table 1 (`q ∈ R_{20}`). -/
def IsRow15GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1))

@[simp]
theorem isRow15GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow15GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) := by rfl

/-- GDD 3 of Row 15 in Heckenberger's Table 1 (`q ∈ R_{20}`). -/
def IsRow15GDD3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1))

@[simp]
theorem isRow15GDD3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow15GDD3 D ↔ ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1)) := by rfl

/-- GDD 4 of Row 15 in Heckenberger's Table 1 (`q ∈ R_{20}`). -/
def IsRow15GDD4 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1))

@[simp]
theorem isRow15GDD4_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow15GDD4 D ↔ ∃ q : Kˣ, IsPrimRoot 20 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)) := by rfl

/-- GDD 1 of Row 16 in Heckenberger's Table 1 (`q ∈ R_{15}`). -/
def IsRow16GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5))

@[simp]
theorem isRow16GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow16GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)) := by rfl

/-- GDD 2 of Row 16 in Heckenberger's Table 1 (`q ∈ R_{15}`). -/
def IsRow16GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4))

@[simp]
theorem isRow16GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow16GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4)) := by
  rfl

/-- GDD 3 of Row 16 in Heckenberger's Table 1 (`q ∈ R_{15}`). -/
def IsRow16GDD3 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1))

@[simp]
theorem isRow16GDD3_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow16GDD3 D ↔ ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1)) := by rfl

/-- GDD 4 of Row 16 in Heckenberger's Table 1 (`q ∈ R_{15}`). -/
def IsRow16GDD4 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (q ^ 3) (-q ^ 2) (-1))

@[simp]
theorem isRow16GDD4_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow16GDD4 D ↔ ∃ q : Kˣ, IsPrimRoot 15 q ∧ D.IsIso (mkFin2 (q ^ 3) (-q ^ 2) (-1)) := by rfl

/-- GDD 1 of Row 17 in Heckenberger's Table 1 (`q ∈ R_7`). -/
def IsRow17GDD1 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 7 q ∧ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1))

@[simp]
theorem isRow17GDD1_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow17GDD1 D ↔ ∃ q : Kˣ, IsPrimRoot 7 q ∧ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) := by rfl

/-- GDD 2 of Row 17 in Heckenberger's Table 1 (`q ∈ R_7`). -/
def IsRow17GDD2 {K : Type*} [CommRing K] (D : GDD 2 K) : Prop :=
  ∃ q : Kˣ, IsPrimRoot 7 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1))

@[simp]
theorem isRow17GDD2_iff {K : Type*} [CommRing K] {D : GDD 2 K} :
    IsRow17GDD2 D ↔ ∃ q : Kˣ, IsPrimRoot 7 q ∧ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)) := by rfl

end Papers.arxiv_2406_12867
