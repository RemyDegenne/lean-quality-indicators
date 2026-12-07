module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LocalRing.Defs

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.HorrocksLinear
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.LocalRing.Module

/-!
# Affine Horrocks Theorem

Idempotent-matrix proof of the Affine Horrocks Theorem via linearization, used in the proof of the
Quillen–Suslin theorem.

## Main declarations

- `Matrix.exists_idempotent_factor_of_monic_factor`: over a local commutative ring `A`, if an
  idempotent matrix `E ∈ M_m(A[X])` factors over `A[X]_g` for a monic polynomial `g ∈ A[X]`
  (witnessed by `U₀ * V₀ = g • E` and `V₀ * U₀ = g • 1`), then `E` factors over `A[X]` as
  `U * V = E` and `V * U = 1`.
- `Matrix.exists_idempotent_factor_diagOneZero`: proved under standard Lean axioms,
  active-hypothesis witness instantiating
  `exists_idempotent_factor_of_monic_factor` on the nontrivial rank-`1` idempotent `diag(1, 0)`
  with monic polynomial `Polynomial.X` over any local commutative ring.
-/

public section

noncomputable section

universe u

namespace Matrix

section HorrocksTheoremHelpers

private theorem toMatrix'_mulVecLin_eq {R : Type u} [CommSemiring R] {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ R) :
    LinearMap.toMatrix' M.mulVecLin = M := by
  refine Matrix.ext fun i j ↦ ?_
  simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem add_modByMonic {A : Type u} [CommRing A] [Nontrivial A] (p q g : Polynomial A)
    (hg : g.Monic) : (p + q) %ₘ g = p %ₘ g + q %ₘ g := by
  refine (Polynomial.div_modByMonic_unique (p /ₘ g + q /ₘ g) (p %ₘ g + q %ₘ g) hg ⟨?_, ?_⟩).2
  · calc (p %ₘ g + q %ₘ g) + g * (p /ₘ g + q /ₘ g)
        = (p %ₘ g + g * (p /ₘ g)) + (q %ₘ g + g * (q /ₘ g)) := by ring
      _ = p + q := by rw [Polynomial.modByMonic_add_div, Polynomial.modByMonic_add_div]
  · exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_modByMonic_lt p hg) (Polynomial.degree_modByMonic_lt q hg))

private theorem C_mul_modByMonic {A : Type u} [CommRing A] [Nontrivial A] (a : A)
    (p g : Polynomial A) (hg : g.Monic) :
    (Polynomial.C a * p) %ₘ g = Polynomial.C a * (p %ₘ g) := by
  refine (Polynomial.div_modByMonic_unique (Polynomial.C a * (p /ₘ g))
    (Polynomial.C a * (p %ₘ g)) hg ⟨?_, ?_⟩).2
  · calc Polynomial.C a * (p %ₘ g) + g * (Polynomial.C a * (p /ₘ g))
        = Polynomial.C a * (p %ₘ g + g * (p /ₘ g)) := by rw [mul_add, mul_left_comm g]
      _ = Polynomial.C a * p := by rw [Polynomial.modByMonic_add_div]
  · have hdeg1 : (Polynomial.C a * (p %ₘ g)).degree ≤ (p %ₘ g).degree := by
      have hC : (Polynomial.C a).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
      calc (Polynomial.C a * (p %ₘ g)).degree
          ≤ (Polynomial.C a).degree + (p %ₘ g).degree := Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (p %ₘ g).degree := add_le_add hC le_rfl
        _ = (p %ₘ g).degree := zero_add _
    exact hdeg1.trans_lt (Polynomial.degree_modByMonic_lt p hg)

private def modMonicEquiv {A : Type u} [CommRing A] [Nontrivial A] (g : Polynomial A)
    (hg : g.Monic) :
    (Polynomial A ⧸ Ideal.span ({g} : Set (Polynomial A))) ≃ₗ[A] (Fin g.natDegree → A) := by
  let I : Ideal (Polynomial A) := Ideal.span ({g} : Set (Polynomial A))
  let toFun0 : Polynomial A →ₗ[A] (Fin g.natDegree → A) :=
    { toFun p i := (p %ₘ g).coeff i.1
      map_add' p q := by ext i; simp [add_modByMonic p q g hg]
      map_smul' a p := by
        funext i
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Polynomial.smul_eq_C_mul, C_mul_modByMonic a p g hg, Polynomial.coeff_C_mul] }
  have hker : I.restrictScalars A ≤ LinearMap.ker toFun0 := by
    intro p hp
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    ext i
    simp [toFun0, Polynomial.self_mul_modByMonic hg]
  let fwd : (Polynomial A ⧸ I) →ₗ[A] (Fin g.natDegree → A) :=
    Submodule.liftQ (I.restrictScalars A) toFun0 hker
  let bwd : (Fin g.natDegree → A) →ₗ[A] (Polynomial A ⧸ I) :=
    { toFun c := Submodule.Quotient.mk (∑ i : Fin g.natDegree, Polynomial.monomial i.1 (c i))
      map_add' c₁ c₂ := by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        exact map_add (Submodule.mkQ (I.restrictScalars A)) _ _
      map_smul' a c := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ i : Fin g.natDegree, Polynomial.monomial i.1 (a * c i)) =
            a • (∑ i : Fin g.natDegree, Polynomial.monomial i.1 (c i)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.smul_monomial, smul_eq_mul]
        rw [hsum]
        exact map_smul (Submodule.mkQ (I.restrictScalars A)) a _ }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro c; ext i
    change ((∑ j : Fin g.natDegree, Polynomial.monomial j.1 (c j)) %ₘ g).coeff i.1 = c i
    have hdeg : (∑ j : Fin g.natDegree, Polynomial.monomial j.1 (c j)).degree < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg.ne_zero]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro j _
      exact (Polynomial.degree_monomial_le j.1 (c j)).trans_lt (Nat.cast_lt.mpr j.2)
    rw [(Polynomial.modByMonic_eq_self_iff hg).mpr hdeg, Polynomial.finsetSum_coeff]
    simp [Finsupp.single_apply, Fin.val_eq_val]
  · apply LinearMap.ext; intro x
    refine Quotient.inductionOn' x fun p ↦ ?_
    change Submodule.Quotient.mk
      (∑ i : Fin g.natDegree, Polynomial.monomial i.1 ((p %ₘ g).coeff i.1)) =
      Submodule.Quotient.mk p
    rw [Polynomial.sum_modByMonic_coeff hg (le_of_eq (Polynomial.degree_eq_natDegree hg.ne_zero))]
    rw [Submodule.Quotient.eq]
    have hsub : p %ₘ g - p = g * -(p /ₘ g) := by
      calc p %ₘ g - p
          = p %ₘ g - (p %ₘ g + g * (p /ₘ g)) := by rw [Polynomial.modByMonic_add_div]
        _ = -(g * (p /ₘ g)) := sub_add_cancel_left _ _
        _ = g * -(p /ₘ g) := (mul_neg g _).symm
    exact Ideal.mem_span_singleton.mpr ⟨-(p /ₘ g), hsub⟩

private theorem free_quotient_of_local_pure {A : Type u} [CommRing A] [IsLocalRing A] {N : ℕ}
    (L : Submodule A (Fin N → A)) [Module.Finite A L]
    (hpure : L ⊓ (IsLocalRing.maximalIdeal A • (⊤ : Submodule A (Fin N → A))) ≤
      IsLocalRing.maximalIdeal A • L) :
    ∃ d : ℕ, Nonempty (((Fin N → A) ⧸ L) ≃ₗ[A] (Fin d → A)) := by
  let k := IsLocalRing.ResidueField A
  let π : A →+* k := IsLocalRing.residue A
  let 𝔪 := IsLocalRing.maximalIdeal A
  let red : (Fin N → A) →ₗ[A] (Fin N → k) :=
    { toFun v i := π (v i)
      map_add' v w := by ext i; exact map_add π (v i) (w i)
      map_smul' a v := by
        ext i; change π (a * v i) = π a * π (v i); exact map_mul π a (v i) }
  have hker_red : LinearMap.ker red = 𝔪 • (⊤ : Submodule A (Fin N → A)) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      have hvi : ∀ i, v i ∈ 𝔪 := fun i ↦
        (IsLocalRing.residue_eq_zero_iff (v i)).mp (congrFun hv i)
      have hvsum : v = ∑ i : Fin N, (v i) • (Pi.single i (1 : A)) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hvsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hvi i) Submodule.mem_top
    · rw [Submodule.smul_le]
      intro a ha v _
      ext i
      change π (a * v i) = 0
      rw [map_mul, (IsLocalRing.residue_eq_zero_iff a).mpr ha, zero_mul]
  let W : Submodule k (Fin N → k) :=
    { carrier := red '' (L : Set (Fin N → A))
      zero_mem' := ⟨0, L.zero_mem, map_zero red⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, L.add_mem hx hy, map_add red x y⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        exact ⟨a • x, L.smul_mem a hx, by ext i; exact map_mul π a (x i)⟩ }
  let a := Module.finrank k W
  let bW : Module.Basis (Fin a) k W := Module.finBasis k W
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let d := Module.finrank k W'
  let bW' : Module.Basis (Fin d) k W' := Module.finBasis k W'
  have had : a + d = N := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    rwa [Module.finrank_fin_fun k] at h
  have hu_ex : ∀ i : Fin a, ∃ u ∈ L, red u = (bW i : Fin N → k) := fun i ↦ (bW i).2
  choose u huL hured using hu_ex
  have hv_ex : ∀ j : Fin d, ∃ v : Fin N → A, red v = (bW' j : Fin N → k) := fun j ↦ by
    choose f hf using fun r : Fin N ↦ IsLocalRing.residue_surjective ((bW' j : Fin N → k) r)
    exact ⟨f, funext hf⟩
  choose v hvred using hv_ex
  let eIdx : Fin a ⊕ Fin d ≃ Fin N := finSumFinEquiv.trans (finCongr had)
  let M : Matrix (Fin N) (Fin N) A :=
    Matrix.of fun row col ↦ match eIdx.symm col with
      | Sum.inl i => u i row
      | Sum.inr j => v j row
  let eCompl : (W × W') ≃ₗ[k] (Fin N → k) := Submodule.prodEquivOfIsCompl W W' hcompl
  let eAll : (Fin N → k) ≃ₗ[k] (Fin N → k) :=
    (LinearEquiv.funCongrLeft k k eIdx).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin d) k k).trans
        ((bW.equivFun.symm.prodCongr bW'.equivFun.symm).trans eCompl))
  have hMπ_eq : (M.map π).mulVecLin = eAll.toLinearMap := by
    apply LinearMap.ext; intro z
    have hz : z = ∑ col : Fin N, z col • Pi.single col (1 : k) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    ext row
    have hmul : ((M.map π).mulVec (Pi.single col 1)) row = π (M row col) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change ((M.map π).mulVec (Pi.single col 1)) row = eAll (Pi.single col 1) row
    rw [hmul]
    cases hcol : eIdx.symm col with
    | inl i =>
      have hcol' : col = eIdx (Sum.inl i) := by rw [← hcol, eIdx.apply_symm_apply]
      have h1 : (Pi.single col (1 : k)) ∘ eIdx = Pi.single (Sum.inl i) (1 : k) := by
        ext x; by_cases hx : x = Sum.inl i <;> simp [hcol', hx]
      have h2l : (Pi.single (Sum.inl i) (1 : k) : Fin a ⊕ Fin d → k) ∘ Sum.inl =
          Pi.single i 1 := by
        ext x; by_cases hx : x = i <;> simp [hx]
      have h2r : (Pi.single (Sum.inl i) (1 : k) : Fin a ⊕ Fin d → k) ∘ Sum.inr = 0 := by
        ext x; simp
      have h3 : bW.equivFun.symm (Pi.single i (1 : k)) = bW i := by
        apply bW.equivFun.injective; ext x; simp [Pi.single_apply]
      have h4 : eAll (Pi.single col 1) = (bW i : Fin N → k) := by
        change eCompl (bW.equivFun.symm ((Pi.single col (1 : k) ∘ eIdx) ∘ Sum.inl),
          bW'.equivFun.symm ((Pi.single col (1 : k) ∘ eIdx) ∘ Sum.inr)) = (bW i : Fin N → k)
        rw [h1, h2l, h2r, h3, map_zero]
        simp [eCompl]
      rw [h4, ← hured i]
      simp [M, hcol, red]
    | inr j =>
      have hcol' : col = eIdx (Sum.inr j) := by rw [← hcol, eIdx.apply_symm_apply]
      have h1 : (Pi.single col (1 : k)) ∘ eIdx = Pi.single (Sum.inr j) (1 : k) := by
        ext x; by_cases hx : x = Sum.inr j <;> simp [hcol', hx]
      have h2l : (Pi.single (Sum.inr j) (1 : k) : Fin a ⊕ Fin d → k) ∘ Sum.inl = 0 := by
        ext x; simp
      have h2r : (Pi.single (Sum.inr j) (1 : k) : Fin a ⊕ Fin d → k) ∘ Sum.inr =
          Pi.single j 1 := by
        ext x; by_cases hx : x = j <;> simp [hx]
      have h3 : bW'.equivFun.symm (Pi.single j (1 : k)) = bW' j := by
        apply bW'.equivFun.injective; ext x; simp [Pi.single_apply]
      have h4 : eAll (Pi.single col 1) = (bW' j : Fin N → k) := by
        change eCompl (bW.equivFun.symm ((Pi.single col (1 : k) ∘ eIdx) ∘ Sum.inl),
          bW'.equivFun.symm ((Pi.single col (1 : k) ∘ eIdx) ∘ Sum.inr)) = (bW' j : Fin N → k)
        rw [h1, h2l, h2r, h3, map_zero]
        simp [eCompl]
      rw [h4, ← hvred j]
      simp [M, hcol, red]
  have hMπ_unit : IsUnit (M.map π) := by
    let Minv : Matrix (Fin N) (Fin N) k := LinearMap.toMatrix' eAll.symm.toLinearMap
    refine ⟨⟨M.map π, Minv, ?_, ?_⟩, rfl⟩
    · rw [← toMatrix'_mulVecLin_eq (M.map π), hMπ_eq, ← LinearMap.toMatrix'_comp,
        LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
        LinearMap.toMatrix'_id]
    · rw [← toMatrix'_mulVecLin_eq (M.map π), hMπ_eq, ← LinearMap.toMatrix'_comp,
        LinearEquiv.comp_coe, LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
        LinearMap.toMatrix'_id]
  have hdet_unit : IsUnit M.det := by
    have hdetπ : IsUnit (M.map π).det := (Matrix.isUnit_iff_isUnit_det _).mp hMπ_unit
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdetπ
    exact (IsLocalRing.residue_ne_zero_iff_isUnit M.det).mp hdetπ.ne_zero
  obtain ⟨Munit, hMunit⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hdet_unit
  let eM : (Fin N → A) ≃ₗ[A] (Fin N → A) :=
    LinearEquiv.ofLinearMap Munit.1.mulVecLin (Munit⁻¹).1.mulVecLin
      (LinearMap.ext fun x ↦ by simp [Matrix.mulVec_mulVec])
      (LinearMap.ext fun x ↦ by simp [Matrix.mulVec_mulVec])
  let Φ : ((Fin a → A) × (Fin d → A)) ≃ₗ[A] (Fin N → A) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin d) A A).symm.trans
      ((LinearEquiv.funCongrLeft A A eIdx.symm).trans eM)
  have hΦ_apply : ∀ (c : Fin a → A) (c' : Fin d → A),
      Φ (c, c') = ∑ i : Fin a, c i • u i + ∑ j : Fin d, c' j • v j := fun c c' ↦ by
    ext row
    change (Munit.1.mulVec (fun col ↦ Sum.elim c c' (eIdx.symm col))) row = _
    rw [hMunit, Matrix.mulVec, dotProduct, ← eIdx.sum_comp, Fintype.sum_sum_type]
    simp only [M, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let L₀ : Submodule A (Fin N → A) := Submodule.span A (Set.range u)
  have hL₀_le : L₀ ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr huL)
  have hL_le : L ≤ L₀ := by
    have hL_sup : L ≤ L₀ ⊔ 𝔪 • L := by
      intro x hx
      have hrxW : red x ∈ W := ⟨x, hx, rfl⟩
      let w : W := ⟨red x, hrxW⟩
      have hw_eq : w = ∑ i : Fin a, (bW.repr w i) • bW i := (bW.sum_repr w).symm
      choose c hc using fun i : Fin a ↦ IsLocalRing.residue_surjective (bW.repr w i)
      let y : Fin N → A := ∑ i : Fin a, c i • u i
      have hyL₀ : y ∈ L₀ := Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hred_xy : red (x - y) = 0 := by
        rw [map_sub, map_sum]
        have hsum : (∑ i : Fin a, red (c i • u i)) = red x := by
          have hval := congrArg Subtype.val hw_eq
          simp only [w, Submodule.coe_sum, SetLike.val_smul] at hval
          rw [hval]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, hured i]
          ext r; change π (c i) * (bW i : Fin N → k) r = bW.repr w i * (bW i : Fin N → k) r
          rw [hc i]
        rw [hsum, sub_self]
      have hxy_mem : x - y ∈ 𝔪 • L := by
        refine hpure ⟨L.sub_mem hx (hL₀_le hyL₀), ?_⟩
        rw [← hker_red]; exact hred_xy
      have hx_eq : x = y + (x - y) := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hyL₀ hxy_mem
    have hL_fg : L.FG := Module.Finite.iff_fg.mp ‹Module.Finite A L›
    exact Submodule.le_of_le_smul_of_le_jacobson hL_fg
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hL_sup
  have hL_eq : L = L₀ := le_antisymm hL_le hL₀_le
  let ψ : (Fin N → A) →ₗ[A] (Fin d → A) :=
    (LinearMap.snd A (Fin a → A) (Fin d → A)).comp Φ.symm.toLinearMap
  have hψ_surj : Function.Surjective ψ := fun c' ↦
    ⟨Φ (0, c'), by simp [ψ]⟩
  have hker_ψ : LinearMap.ker ψ = L := by
    rw [hL_eq]
    ext x
    constructor
    · intro hx
      have hsnd : (Φ.symm x).2 = 0 := hx
      have hx_eq : x = Φ ((Φ.symm x).1, 0) := by
        have h := Φ.apply_symm_apply x
        conv_lhs => rw [← h]
        congr 1; exact Prod.ext rfl hsnd
      rw [hx_eq, hΦ_apply]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx
      have hspan : x ∈ Submodule.span A (Set.range u) := hx
      refine Submodule.span_induction (fun y hy ↦ ?_) (LinearMap.ker ψ).zero_mem
        (fun _ _ _ _ h1 h2 ↦ (LinearMap.ker ψ).add_mem h1 h2)
        (fun r _ _ hy ↦ (LinearMap.ker ψ).smul_mem r hy) hspan
      rcases hy with ⟨i, rfl⟩
      have hu_eq : u i = Φ (Pi.single i 1, 0) := by
        rw [hΦ_apply]; simp [Pi.single_apply]
      rw [LinearMap.mem_ker, hu_eq]; simp [ψ]
  exact ⟨d, ⟨(Submodule.quotEquivOfEq L (LinearMap.ker ψ) hker_ψ.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)⟩⟩

private theorem vec_eq_sum_support_smul_single {A : Type u} [CommRing A] {d : ℕ}
    (v : Fin d → Polynomial A) :
    v = ∑ j : Fin d, ∑ k ∈ (v j).support,
      ((v j).coeff k) • (Pi.single j (Polynomial.X ^ k) : Fin d → Polynomial A) := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, Polynomial.smul_eq_C_mul, Pi.single_apply,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    exact Polynomial.as_sum_support_C_mul_X_pow (v r)
  · intro j _ hjr; simp [hjr.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem charmatrix_div_rem {A : Type u} [CommRing A] {d : ℕ}
    (T : Matrix (Fin d) (Fin d) A) (v : Fin d → Polynomial A) :
    ∃ (q : Fin d → Polynomial A) (c : Fin d → A),
      v = (Matrix.charmatrix T).mulVec q + fun i ↦ Polynomial.C (c i) := by
  let S : Submodule A (Fin d → Polynomial A) :=
    { carrier := {w | ∃ (q : Fin d → Polynomial A) (c : Fin d → A),
        w = (Matrix.charmatrix T).mulVec q + fun i ↦ Polynomial.C (c i)}
      zero_mem' := ⟨0, 0, by funext i; simp⟩
      add_mem' := by
        rintro _ _ ⟨q₁, c₁, rfl⟩ ⟨q₂, c₂, rfl⟩
        refine ⟨q₁ + q₂, c₁ + c₂, ?_⟩
        funext i; simp [Matrix.mulVec_add]; ring
      smul_mem' := by
        rintro a _ ⟨q, c, rfl⟩
        refine ⟨Polynomial.C a • q, a • c, ?_⟩
        funext i
        simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec_smul, Polynomial.smul_eq_C_mul,
          smul_eq_mul, map_mul, mul_add] }
  have hmono : ∀ (k : ℕ) (j : Fin d),
      (Pi.single j (Polynomial.X ^ k) : Fin d → Polynomial A) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro j
      refine ⟨0, Pi.single j 1, ?_⟩
      funext i; by_cases hij : i = j <;> simp [Pi.single_apply, hij]
    | succ k ih =>
      intro j
      have hstep : (Pi.single j (Polynomial.X ^ (k + 1)) : Fin d → Polynomial A) =
          (Matrix.charmatrix T).mulVec (Pi.single j (Polynomial.X ^ k)) +
            ∑ i : Fin d, (T i j) • (Pi.single i (Polynomial.X ^ k) : Fin d → Polynomial A) := by
        funext r
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
          Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Polynomial.smul_eq_C_mul]
        by_cases hrj : r = j
        · subst hrj
          simp only [Matrix.charmatrix_apply_eq, ↓reduceIte]
          ring
        · simp only [Matrix.charmatrix_apply_ne _ _ _ hrj, hrj, ↓reduceIte]
          ring
      rw [hstep]
      exact S.add_mem ⟨Pi.single j (Polynomial.X ^ k), 0, by funext i; simp⟩
        (S.sum_mem fun i _ ↦ S.smul_mem (T i j) (ih i))
  rw [vec_eq_sum_support_smul_single v]
  exact S.sum_mem fun j _ ↦ S.sum_mem fun k _ ↦ S.smul_mem _ (hmono k j)

private theorem charmatrix_right_div_matrix {A : Type u} [CommRing A] {r d : ℕ}
    (T : Matrix (Fin d) (Fin d) A) (B : Matrix (Fin r) (Fin d) (Polynomial A)) :
    ∃ (Q : Matrix (Fin r) (Fin d) (Polynomial A)) (B₀ : Matrix (Fin r) (Fin d) A),
      B = Q * Matrix.charmatrix T + B₀.map Polynomial.C := by
  have hrow : ∀ i : Fin r, ∃ (q : Fin d → Polynomial A) (c : Fin d → A),
      (fun j ↦ B i j) = (Matrix.charmatrix Tᵀ).mulVec q + fun j ↦ Polynomial.C (c j) :=
    fun i ↦ charmatrix_div_rem Tᵀ (fun j ↦ B i j)
  choose q c hqc using hrow
  refine ⟨Matrix.of q, Matrix.of c, Matrix.ext fun i j ↦ ?_⟩
  have hij := congrFun (hqc i) j
  rw [Matrix.charmatrix_transpose] at hij
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hij

private theorem charmatrix_mulVec_injective {A : Type u} [CommRing A] {d : ℕ}
    (T : Matrix (Fin d) (Fin d) A) :
    Function.Injective (Matrix.charmatrix T).mulVecLin := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  by_contra hw0
  let s : Finset (Fin d) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hs_ne : s.Nonempty := by
    have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := s.exists_max_image (fun i ↦ (w i).natDegree) hs_ne
  have hi₀_ne : w i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  set N := (w i₀).natDegree
  have hle : ∀ j : Fin d, (w j).natDegree ≤ N := fun j ↦ by
    by_cases hj : w j = 0
    · simp [hj]
    · exact hi₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have heq0 : ((Matrix.charmatrix T).mulVec w) i₀ = 0 := congrFun hw i₀
  have hcoeff := congrArg (fun p : Polynomial A ↦ p.coeff (N + 1)) heq0
  have hrow : ((Matrix.charmatrix T).mulVec w) i₀ =
      Polynomial.X * w i₀ - ∑ j : Fin d, Polynomial.C (T i₀ j) * w j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, sub_mul, Finset.sum_sub_distrib,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrow, Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_X_mul] at hcoeff
  have hsum0 : (∑ j : Fin d, Polynomial.C (T i₀ j) * w j).coeff (N + 1) = 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hle j)), mul_zero]
  rw [hsum0, sub_zero] at hcoeff
  exact Polynomial.leadingCoeff_ne_zero.mpr hi₀_ne hcoeff

private theorem monic_smul_cancel_matrix {A : Type u} [CommRing A] {m n : ℕ}
    {g : Polynomial A} (hg : g.Monic) {M N : Matrix (Fin m) (Fin n) (Polynomial A)}
    (h : g • M = g • N) : M = N := by
  refine Matrix.ext fun i j ↦ ?_
  have hij : g * M i j = g * N i j := congrFun (congrFun h i) j
  have hsub : g * (M i j - N i j) = 0 := by rw [mul_sub, hij, sub_self]
  exact sub_eq_zero.mp ((hg.isRegular.left) (hsub.trans (mul_zero g).symm))

private theorem lift_sub_mem_smul {R : Type u} [CommRing R] {g : R} {n : ℕ}
    (u v : Fin n → R)
    (h : ∀ i, Ideal.Quotient.mk (Ideal.span ({g} : Set R)) (u i) =
      Ideal.Quotient.mk (Ideal.span ({g} : Set R)) (v i)) :
    ∃ w : Fin n → R, u - v = g • w := by
  have hsub : ∀ i, ∃ w : R, u i - v i = g * w := fun i ↦
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, h i, sub_self]))
  choose w hw using hsub
  exact ⟨w, funext hw⟩

private theorem exists_free_quotient_of_monic_retract {A : Type u} [CommRing A] [IsLocalRing A]
    {m r : ℕ} (g : Polynomial A) (hg : g.Monic)
    (P : Type u) [AddCommGroup P] [Module (Polynomial A) P]
    [Module A P] [IsScalarTower A (Polynomial A) P]
    (inclP : P →ₗ[Polynomial A] (Fin m → Polynomial A))
    (projP : (Fin m → Polynomial A) →ₗ[Polynomial A] P)
    (hproj_incl : projP.comp inclP = LinearMap.id)
    (α : (Fin r → Polynomial A) →ₗ[Polynomial A] P)
    (β : P →ₗ[Polynomial A] (Fin r → Polynomial A))
    (hαβ : ∀ p : P, α (β p) = g • p)
    (hβα : ∀ v : Fin r → Polynomial A, β (α v) = g • v) :
    ∃ d : ℕ, Nonempty ((P ⧸ LinearMap.range α) ≃ₗ[A] (Fin d → A)) := by
  let R := Polynomial A
  let I : Ideal R := Ideal.span ({g} : Set R)
  let gP : Submodule R P := I • (⊤ : Submodule R P)
  have hgP_mem : ∀ p : P, g • p ∈ gP := fun p ↦
    Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton g)) Submodule.mem_top
  have hgP_le : gP ≤ LinearMap.range α := by
    rw [Submodule.smul_le]
    rintro p hp x _
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    refine ⟨q • β x, ?_⟩
    rw [map_smul, hαβ, smul_smul, mul_comm]
  let F₀ := P ⧸ gP
  let qAll : (Fin m → R) →ₗ[R] (Fin m → R ⧸ I) :=
    { toFun v i := Ideal.Quotient.mk I (v i)
      map_add' v w := by funext i; exact map_add (Ideal.Quotient.mk I) _ _
      map_smul' q v := by funext i; exact map_mul (Ideal.Quotient.mk I) q (v i) }
  have hker_qAll : ∀ v : Fin m → R, qAll v = 0 → projP v ∈ gP := fun v hv ↦ by
    obtain ⟨w, hw⟩ := lift_sub_mem_smul (g := g) v 0 fun i ↦ by
      rw [Pi.zero_apply, map_zero]; exact congrFun hv i
    rw [sub_zero] at hw
    rw [hw, map_smul]
    exact hgP_mem (projP w)
  let inclF₀ : F₀ →ₗ[R] (Fin m → R ⧸ I) :=
    Submodule.liftQ gP (qAll.comp inclP) (by
      rw [Submodule.smul_le]
      rintro q hq x _
      rcases Ideal.mem_span_singleton.mp hq with ⟨t, rfl⟩
      funext i
      simp only [LinearMap.comp_apply, map_smul, Pi.smul_apply, qAll,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk I (g * t) * Ideal.Quotient.mk I (inclP x i) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨t * inclP x i, by ring⟩)
  let projF₀ : (Fin m → R ⧸ I) →ₗ[R] F₀ :=
    { toFun y := gP.mkQ (projP fun i ↦ Quotient.out (y i))
      map_add' y₁ y₂ := by
        rw [← map_add, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
          ← map_sub]
        apply hker_qAll
        funext i
        change Ideal.Quotient.mk I (Quotient.out (y₁ i + y₂ i) -
          (Quotient.out (y₁ i) + Quotient.out (y₂ i))) = 0
        rw [map_sub, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out,
          sub_self]
      map_smul' q y := by
        rw [RingHom.id_apply, ← map_smul, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq, ← map_sub]
        apply hker_qAll
        funext i
        change Ideal.Quotient.mk I (Quotient.out (q • y i) - q * Quotient.out (y i)) = 0
        rw [map_sub, map_mul, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out]
        change Ideal.Quotient.mk I q * y i - Ideal.Quotient.mk I q * y i = 0
        exact sub_self _ }
  have hprojF₀_qAll : ∀ v : Fin m → R, projF₀ (qAll v) = gP.mkQ (projP v) := fun v ↦ by
    dsimp only [projF₀, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    apply hker_qAll
    funext i
    change Ideal.Quotient.mk I (Quotient.out (Ideal.Quotient.mk I (v i)) - v i) = 0
    rw [map_sub, Ideal.Quotient.mk_out, sub_self]
  have hprojF₀_incl : projF₀.comp inclF₀ = LinearMap.id := by
    apply LinearMap.ext; intro x
    refine Quotient.inductionOn' x fun p ↦ ?_
    change projF₀ (qAll (inclP p)) = gP.mkQ p
    rw [hprojF₀_qAll, show projP (inclP p) = p from LinearMap.congr_fun hproj_incl p]
  let eModA : (Fin m → R ⧸ I) ≃ₗ[A] (Fin (m * g.natDegree) → A) :=
    (LinearEquiv.piCongrRight fun _ : Fin m ↦ modMonicEquiv g hg).trans
      ((LinearEquiv.curry A A (Fin m) (Fin g.natDegree)).symm.trans
        (LinearEquiv.funCongrLeft A A finProdFinEquiv.symm))
  have _ : Module.Finite A F₀ :=
    Module.Finite.of_surjective ((projF₀.restrictScalars A).comp eModA.symm.toLinearMap)
      fun x ↦ ⟨eModA (inclF₀ x), by
        change projF₀ (eModA.symm (eModA (inclF₀ x))) = x
        rw [eModA.symm_apply_apply]
        exact LinearMap.congr_fun hprojF₀_incl x⟩
  have _ : Module.Projective A F₀ :=
    Module.Projective.of_split (eModA.toLinearMap.comp (inclF₀.restrictScalars A))
      ((projF₀.restrictScalars A).comp eModA.symm.toLinearMap) (by
        apply LinearMap.ext; intro x
        change projF₀ (eModA.symm (eModA (inclF₀ x))) = x
        rw [eModA.symm_apply_apply]
        exact LinearMap.congr_fun hprojF₀_incl x)
  have _ : Module.Free A F₀ := Module.free_of_flat_of_isLocalRing
  let bF₀ := Module.Free.chooseBasis A F₀
  let ιF₀ := Module.Free.ChooseBasisIndex A F₀
  have _ : Fintype ιF₀ := Module.Free.ChooseBasisIndex.fintype A F₀
  let N := Fintype.card ιF₀
  let eF₀ : F₀ ≃ₗ[A] (Fin N → A) :=
    bF₀.equivFun.trans (LinearEquiv.funCongrLeft A A (Fintype.equivFin ιF₀).symm)
  let L_R : Submodule R F₀ := (LinearMap.range α).map gP.mkQ
  let L_A : Submodule A F₀ := L_R.restrictScalars A
  have hL_A_fg : Module.Finite A L_A := by
    let surjMap : (Fin r → R ⧸ I) →ₗ[A] L_A :=
      { toFun y := ⟨gP.mkQ (α fun i ↦ Quotient.out (y i)), ⟨α _, ⟨_, rfl⟩, rfl⟩⟩
        map_add' y₁ y₂ := by
          apply Subtype.ext
          change gP.mkQ (α _) = gP.mkQ (α _) + gP.mkQ (α _)
          rw [← map_add, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
            Submodule.Quotient.eq, ← map_sub]
          obtain ⟨w, hw⟩ := lift_sub_mem_smul (g := g) (fun i ↦ Quotient.out ((y₁ + y₂) i))
            ((fun i ↦ Quotient.out (y₁ i)) + fun i ↦ Quotient.out (y₂ i)) fun i ↦ by
              rw [Pi.add_apply, Pi.add_apply, map_add, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out,
                Ideal.Quotient.mk_out]
          rw [hw, map_smul]; exact hgP_mem _
        map_smul' a y := by
          apply Subtype.ext
          change gP.mkQ (α fun i ↦ Quotient.out ((a • y) i)) =
            a • gP.mkQ (α fun i ↦ Quotient.out (y i))
          rw [← algebraMap_smul R a (gP.mkQ _), ← map_smul, ← map_smul, Submodule.mkQ_apply,
            Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
          obtain ⟨w, hw⟩ := lift_sub_mem_smul (g := g) (fun i ↦ Quotient.out ((a • y) i))
            ((algebraMap A R a) • fun i ↦ Quotient.out (y i)) fun i ↦ by
              rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Ideal.Quotient.mk_out,
                Ideal.Quotient.mk_out, Algebra.smul_def,
                IsScalarTower.algebraMap_apply A R (R ⧸ I) a]
              rfl
          rw [hw, map_smul]; exact hgP_mem _ }
    let eModR : (Fin r → R ⧸ I) ≃ₗ[A] (Fin (r * g.natDegree) → A) :=
      (LinearEquiv.piCongrRight fun _ : Fin r ↦ modMonicEquiv g hg).trans
        ((LinearEquiv.curry A A (Fin r) (Fin g.natDegree)).symm.trans
          (LinearEquiv.funCongrLeft A A finProdFinEquiv.symm))
    refine Module.Finite.of_surjective (surjMap.comp eModR.symm.toLinearMap) ?_
    rintro ⟨_, _, ⟨v, rfl⟩, rfl⟩
    refine ⟨eModR (fun i ↦ Ideal.Quotient.mk I (v i)), ?_⟩
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      surjMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
    obtain ⟨w, hw⟩ := lift_sub_mem_smul (g := g)
      (fun i ↦ Quotient.out (Ideal.Quotient.mk I (v i))) v fun i ↦ Ideal.Quotient.mk_out _
    rw [hw, map_smul]; exact hgP_mem _
  let 𝔪 := IsLocalRing.maximalIdeal A
  have hpure_F₀ : L_A ⊓ (𝔪 • (⊤ : Submodule A F₀)) ≤ 𝔪 • L_A := by
    rintro x ⟨hxL, hxm⟩
    rcases hxL with ⟨_, ⟨w, rfl⟩, rfl⟩
    have hu_ex : ∃ u : P, u ∈ 𝔪 • (⊤ : Submodule A P) ∧ gP.mkQ (α w) = gP.mkQ u := by
      have hmap : 𝔪 • (⊤ : Submodule A F₀) =
          (𝔪 • (⊤ : Submodule A P)).map (gP.mkQ.restrictScalars A) := by
        rw [Submodule.map_smul'', Submodule.map_top,
          (LinearMap.range_eq_top (f := gP.mkQ.restrictScalars A)).mpr gP.mkQ_surjective]
      rw [hmap] at hxm
      rcases hxm with ⟨u, hu, heq⟩
      exact ⟨u, hu, heq.symm⟩
    obtain ⟨u, hum, heq⟩ := hu_ex
    have hdiff : α w - u ∈ gP := (Submodule.Quotient.eq gP).mp heq
    have hdiff_ex : ∃ p : P, α w - u = g • p := by
      refine Submodule.smul_induction_on hdiff ?_ ?_
      · intro q hq y _
        rcases Ideal.mem_span_singleton.mp hq with ⟨t, rfl⟩
        exact ⟨t • y, by rw [smul_smul]⟩
      · rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩; exact ⟨p₁ + p₂, (smul_add g p₁ p₂).symm⟩
    obtain ⟨p, hp⟩ := hdiff_ex
    let z : Fin r → R := w - β p
    have hαz : α z = u := by
      rw [map_sub, hαβ]
      exact sub_eq_of_eq_add' (eq_add_of_sub_eq hp)
    have hgz : g • z ∈ 𝔪 • (⊤ : Submodule A (Fin r → R)) := by
      rw [← hβα z, hαz]
      have hmap : β u ∈ (𝔪 • (⊤ : Submodule A P)).map (β.restrictScalars A) := ⟨u, hum, rfl⟩
      rw [Submodule.map_smul''] at hmap
      exact Submodule.smul_mono le_rfl le_top hmap
    let k := IsLocalRing.ResidueField A
    let π : A →+* k := IsLocalRing.residue A
    have hmap_zero : ∀ q : R, q ∈ 𝔪 • (⊤ : Submodule A R) → q.map π = 0 := fun q hq ↦ by
      refine Submodule.smul_induction_on hq ?_ ?_
      · intro a ha f _
        rw [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
          (IsLocalRing.residue_eq_zero_iff a).mpr ha, Polynomial.C_0, zero_mul]
      · intro q₁ q₂ h1 h2; rw [Polynomial.map_add, h1, h2, add_zero]
    have hz_mem : z ∈ 𝔪 • (⊤ : Submodule A (Fin r → R)) := by
      have hzi : ∀ i : Fin r, (z i).map π = 0 := fun i ↦ by
        have hproj : g * z i ∈ 𝔪 • (⊤ : Submodule A R) := by
          let ev_i : (Fin r → R) →ₗ[A] R := LinearMap.proj i
          have hm : ev_i (g • z) ∈ (𝔪 • (⊤ : Submodule A (Fin r → R))).map ev_i :=
            ⟨g • z, hgz, rfl⟩
          rw [Submodule.map_smul''] at hm
          exact Submodule.smul_mono le_rfl le_top hm
        have h0 := hmap_zero (g * z i) hproj
        rw [Polynomial.map_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left (hg.map π).ne_zero
      rw [vec_eq_sum_support_smul_single z]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun n _ ↦ ?_
      have hcoeff : (z i).coeff n ∈ 𝔪 := by
        rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map, hzi i, Polynomial.coeff_zero]
      exact Submodule.smul_mem_smul hcoeff Submodule.mem_top
    have hq_eq : gP.mkQ (α w) = gP.mkQ (α z) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub]
      simp only [z, sub_sub_cancel, hαβ]
      exact hgP_mem p
    rw [hq_eq]
    have hmap : gP.mkQ (α z) ∈
        (𝔪 • (⊤ : Submodule A (Fin r → R))).map ((gP.mkQ.comp α).restrictScalars A) :=
      ⟨z, hz_mem, rfl⟩
    rw [Submodule.map_smul''] at hmap
    refine Submodule.smul_mono le_rfl ?_ hmap
    rintro _ ⟨v, _, rfl⟩
    exact ⟨α v, ⟨v, rfl⟩, rfl⟩
  let L_N : Submodule A (Fin N → A) := L_A.map eF₀.toLinearMap
  have _ : Module.Finite A L_N := Module.Finite.equiv (eF₀.submoduleMap L_A)
  have hpure_N : L_N ⊓ (𝔪 • (⊤ : Submodule A (Fin N → A))) ≤ 𝔪 • L_N := by
    rintro y ⟨hyL, hym⟩
    rcases hyL with ⟨x, hxL, rfl⟩
    have hxm : x ∈ 𝔪 • (⊤ : Submodule A F₀) := by
      have hm : eF₀.symm (eF₀ x) ∈ (𝔪 • (⊤ : Submodule A (Fin N → A))).map eF₀.symm.toLinearMap :=
        ⟨eF₀ x, hym, rfl⟩
      rw [eF₀.symm_apply_apply, Submodule.map_smul''] at hm
      exact Submodule.smul_mono le_rfl le_top hm
    have hxmL : x ∈ 𝔪 • L_A := hpure_F₀ ⟨hxL, hxm⟩
    have hmap : eF₀ x ∈ (𝔪 • L_A).map eF₀.toLinearMap := ⟨x, hxmL, rfl⟩
    rwa [Submodule.map_smul''] at hmap
  obtain ⟨d, ⟨eQuotN⟩⟩ := free_quotient_of_local_pure L_N hpure_N
  let eF₀_quot : (F₀ ⧸ L_A) ≃ₗ[A] ((Fin N → A) ⧸ L_N) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ L_A L_N eF₀.toLinearMap fun x hx ↦ ⟨x, hx, rfl⟩)
      (Submodule.mapQ L_N L_A eF₀.symm.toLinearMap (by
        rintro _ ⟨x, hx, rfl⟩; simpa using hx))
      (LinearMap.ext fun y ↦ Quotient.inductionOn' y fun v ↦ by
        change Submodule.Quotient.mk (eF₀ (eF₀.symm v)) = Submodule.Quotient.mk v
        rw [eF₀.apply_symm_apply])
      (LinearMap.ext fun y ↦ Quotient.inductionOn' y fun x ↦ by
        change Submodule.Quotient.mk (eF₀.symm (eF₀ x)) = Submodule.Quotient.mk x
        rw [eF₀.symm_apply_apply])
  let eF₀L_M : (F₀ ⧸ L_A) ≃ₗ[A] (P ⧸ LinearMap.range α) :=
    (Submodule.quotientQuotientEquivQuotient gP (LinearMap.range α) hgP_le).restrictScalars A
  exact ⟨d, ⟨eF₀L_M.symm.trans (eF₀_quot.trans eQuotN)⟩⟩

private theorem exists_free_equiv_of_free_quotient {A : Type u} [CommRing A] [IsLocalRing A]
    {r d : ℕ} (P : Type u) [AddCommGroup P] [Module (Polynomial A) P]
    [Module A P] [IsScalarTower A (Polynomial A) P] [Module.Projective (Polynomial A) P]
    (α : (Fin r → Polynomial A) →ₗ[Polynomial A] P) (hα_inj : Function.Injective α)
    (eM : (P ⧸ LinearMap.range α) ≃ₗ[A] (Fin d → A)) :
    Nonempty ((Fin r → Polynomial A) ≃ₗ[Polynomial A] P) := by
  let R := Polynomial A
  let M := P ⧸ LinearMap.range α
  let bM : Fin d → M := fun j ↦ eM.symm (Pi.single j 1)
  have hbM_repr : ∀ x : M, x = ∑ j : Fin d, (eM x j) • bM j := fun x ↦ by
    apply eM.injective
    rw [map_sum]
    ext i
    simp [bM, Finset.sum_apply, Pi.single_apply]
  let T : Matrix (Fin d) (Fin d) A := Matrix.of fun i j ↦ eM ((Polynomial.X : R) • bM j) i
  have hX_bM : ∀ j : Fin d, (Polynomial.X : R) • bM j = ∑ i : Fin d, (T i j) • bM i :=
    fun j ↦ hbM_repr ((Polynomial.X : R) • bM j)
  let ψ : (Fin d → R) →ₗ[R] M :=
    { toFun w := ∑ j : Fin d, w j • bM j
      map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' q w := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hψ_surj : Function.Surjective ψ := fun x ↦
    ⟨fun j ↦ Polynomial.C (eM x j), by
      change ∑ j : Fin d, Polynomial.C (eM x j) • bM j = x
      conv_rhs => rw [hbM_repr x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact algebraMap_smul R (eM x j) (bM j)⟩
  have hψ_char : ∀ w : Fin d → R, ψ ((Matrix.charmatrix T).mulVec w) = 0 := fun w ↦ by
    change ∑ i : Fin d, ((Matrix.charmatrix T).mulVec w i) • bM i = 0
    have h1 : ∀ i : Fin d, ((Matrix.charmatrix T).mulVec w i) • bM i =
        w i • ((Polynomial.X : R) • bM i) - ∑ j : Fin d, (Polynomial.C (T i j) * w j) • bM i := by
      intro i
      have hrow : (Matrix.charmatrix T).mulVec w i =
          Polynomial.X * w i - ∑ j : Fin d, Polynomial.C (T i j) * w j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.charmatrix, Matrix.sub_apply,
          Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply, sub_mul,
          Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hrow, sub_smul, Finset.sum_smul, mul_comm, mul_smul]
    simp_rw [h1, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hX_bM j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, mul_smul, Polynomial.C_eq_algebraMap, algebraMap_smul]
  have hker_ψ : LinearMap.ker ψ = LinearMap.range (Matrix.charmatrix T).mulVecLin := by
    refine le_antisymm ?_ ?_
    · intro w hw
      obtain ⟨q, c, hqc⟩ := charmatrix_div_rem T w
      have hc0 : c = 0 := by
        have h0 : ψ w = 0 := hw
        rw [hqc, map_add, hψ_char q, zero_add] at h0
        have hsum : ∑ j : Fin d, (c j) • bM j = 0 := by
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.C_eq_algebraMap,
            algebraMap_smul (Polynomial A)] at h0
          exact h0
        have he := congrArg eM hsum
        rw [map_sum, map_zero] at he
        ext i
        have hi := congrFun he i
        simpa [bM, Finset.sum_apply, Pi.single_apply] using hi
      refine ⟨q, ?_⟩
      rw [hqc, hc0]; funext i; simp
    · rintro _ ⟨w, rfl⟩; exact hψ_char w
  choose p hp using fun j : Fin d ↦ Submodule.mkQ_surjective (LinearMap.range α) (bM j)
  let s : (Fin d → R) →ₗ[R] P :=
    { toFun w := ∑ j : Fin d, w j • p j
      map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' q w := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hmk_s : ∀ w : Fin d → R, (LinearMap.range α).mkQ (s w) = ψ w := fun w ↦ by
    simp [s, ψ, map_sum, map_smul, hp]
  have hcol_ex : ∀ j : Fin d, ∃ col : Fin r → R,
      α col = s ((Matrix.charmatrix T).mulVec (Pi.single j 1)) := fun j ↦ by
    have hmem : s ((Matrix.charmatrix T).mulVec (Pi.single j 1)) ∈ LinearMap.range α := by
      rw [← Submodule.ker_mkQ (LinearMap.range α), LinearMap.mem_ker, hmk_s, hψ_char]
    exact hmem
  choose col hcol using hcol_ex
  let B : Matrix (Fin r) (Fin d) R := Matrix.of fun i j ↦ col j i
  have hαB : ∀ w : Fin d → R, α (B.mulVec w) = s ((Matrix.charmatrix T).mulVec w) := fun w ↦ by
    have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : R) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw, Matrix.mulVec_sum]
    conv_rhs => rw [hw, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hBj : B.mulVec (Pi.single j 1) = col j := by
      funext i; simp [B, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hBj, hcol j]
  obtain ⟨Q, B₀, hB_eq⟩ := charmatrix_right_div_matrix T B
  let s' : (Fin d → R) →ₗ[R] P := s - α.comp Q.mulVecLin
  have hmk_α : ∀ u : Fin r → R, (LinearMap.range α).mkQ (α u) = 0 := fun u ↦
    LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact ⟨u, rfl⟩)
  have hmk_s' : ∀ w : Fin d → R, (LinearMap.range α).mkQ (s' w) = ψ w := fun w ↦ by
    simp only [s', LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hmk_s, hmk_α, sub_zero]
  have hs'_char : ∀ w : Fin d → R,
      s' ((Matrix.charmatrix T).mulVec w) = α ((B₀.map Polynomial.C).mulVec w) := fun w ↦ by
    simp only [s', LinearMap.sub_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hαB w,
      ← map_sub, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
    congr 2
    rw [hB_eq, add_sub_cancel_left]
  let Φ : (Fin r ⊕ Fin d → R) →ₗ[R] P :=
    { toFun v := α (v ∘ Sum.inl) + s' (v ∘ Sum.inr)
      map_add' v₁ v₂ := by
        change α ((v₁ ∘ Sum.inl) + (v₂ ∘ Sum.inl)) + s' ((v₁ ∘ Sum.inr) + (v₂ ∘ Sum.inr)) = _
        rw [map_add, map_add]; abel
      map_smul' q v := by
        change α (q • (v ∘ Sum.inl)) + s' (q • (v ∘ Sum.inr)) = _
        simp only [RingHom.id_apply, map_smul, smul_add] }
  have hΦ_surj : Function.Surjective Φ := fun x ↦ by
    obtain ⟨w, hw⟩ := hψ_surj ((LinearMap.range α).mkQ x)
    have hmem : x - s' w ∈ LinearMap.range α := by
      rw [← Submodule.ker_mkQ (LinearMap.range α), LinearMap.mem_ker, map_sub, hmk_s', hw, sub_self]
    obtain ⟨u, hu⟩ := hmem
    refine ⟨Sum.elim u w, ?_⟩
    change α u + s' w = x
    rw [hu, sub_add_cancel]
  have hlin_inl : ∀ w : Fin d → R,
      ((linMat B₀ T).mulVec w) ∘ Sum.inl = -(B₀.map Polynomial.C).mulVec w := fun w ↦ by
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, linMat_inl, neg_mul,
      Finset.sum_neg_distrib, Pi.neg_apply, Matrix.map_apply]
  have hlin_inr : ∀ w : Fin d → R,
      ((linMat B₀ T).mulVec w) ∘ Sum.inr = (Matrix.charmatrix T).mulVec w := fun w ↦ by
    funext i
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, linMat_inr]
  have hΦ_lin : ∀ w : Fin d → R, Φ ((linMat B₀ T).mulVec w) = 0 := fun w ↦ by
    change α (((linMat B₀ T).mulVec w) ∘ Sum.inl) + s' (((linMat B₀ T).mulVec w) ∘ Sum.inr) = 0
    rw [hlin_inl w, hlin_inr w, map_neg, hs'_char w, neg_add_cancel]
  have hker_Φ : LinearMap.ker Φ = LinearMap.range (linMat B₀ T).mulVecLin := by
    refine le_antisymm ?_ ?_
    · intro v hv
      have h0 : α (v ∘ Sum.inl) + s' (v ∘ Sum.inr) = 0 := hv
      have hψ0 : ψ (v ∘ Sum.inr) = 0 := by
        have hmk := congrArg (LinearMap.range α).mkQ h0
        rw [map_add, map_zero, hmk_s', hmk_α, zero_add] at hmk
        exact hmk
      have hinr : v ∘ Sum.inr ∈ LinearMap.range (Matrix.charmatrix T).mulVecLin := by
        rw [← hker_ψ]; exact hψ0
      obtain ⟨w, hw⟩ := hinr
      rw [Matrix.mulVecLin_apply] at hw
      have hinl : v ∘ Sum.inl = -(B₀.map Polynomial.C).mulVec w := by
        apply hα_inj
        rw [map_neg, ← hs'_char w, hw]
        exact eq_neg_of_add_eq_zero_left h0
      refine ⟨w, ?_⟩
      funext x
      cases x with
      | inl i => exact (congrFun (hlin_inl w) i).trans (congrFun hinl i).symm
      | inr i => exact (congrFun (hlin_inr w) i).trans (congrFun hw i)
    · rintro _ ⟨w, rfl⟩; exact hΦ_lin w
  have hlin_inj : Function.Injective (linMat B₀ T).mulVecLin := fun w₁ w₂ h ↦ by
    apply charmatrix_mulVec_injective T
    have h' := congrArg (· ∘ Sum.inr) h
    simpa [hlin_inr] using h'
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Φ LinearMap.id hΦ_surj
  have hΦσ : ∀ x : P, Φ (σ x) = x := fun x ↦ LinearMap.congr_fun hσ x
  have hretract_ex : ∀ v : Fin r ⊕ Fin d → R,
      ∃ w : Fin d → R, (linMat B₀ T).mulVec w = v - σ (Φ v) := fun v ↦ by
    have hmem : v - σ (Φ v) ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, map_sub, hΦσ, sub_self]
    rw [hker_Φ] at hmem
    exact hmem
  choose ρFun hρFun using hretract_ex
  let ρLin : (Fin r ⊕ Fin d → R) →ₗ[R] (Fin d → R) :=
    { toFun := ρFun
      map_add' v₁ v₂ := hlin_inj (by
        change (linMat B₀ T).mulVec (ρFun (v₁ + v₂)) = (linMat B₀ T).mulVec (ρFun v₁ + ρFun v₂)
        rw [hρFun, Matrix.mulVec_add, hρFun, hρFun, map_add, map_add]; abel)
      map_smul' q v := hlin_inj (by
        change (linMat B₀ T).mulVec (ρFun (q • v)) = (linMat B₀ T).mulVec (q • ρFun v)
        rw [hρFun, Matrix.mulVec_smul, hρFun, map_smul, map_smul, smul_sub]) }
  have hρ_left : ρLin.comp (linMat B₀ T).mulVecLin = LinearMap.id := by
    apply LinearMap.ext; intro w; apply hlin_inj
    change (linMat B₀ T).mulVec (ρFun ((linMat B₀ T).mulVec w)) = (linMat B₀ T).mulVec w
    rw [hρFun, hΦ_lin w, map_zero, sub_zero]
  let ρ : Matrix (Fin d) (Fin r ⊕ Fin d) R := LinearMap.toMatrix' ρLin
  have hρ : ρ * linMat B₀ T = 1 := by
    rw [← toMatrix'_mulVecLin_eq (linMat B₀ T), ← LinearMap.toMatrix'_comp, hρ_left,
      LinearMap.toMatrix'_id]
  obtain ⟨W, hW⟩ := exists_gl_mul_linMat_eq_stdCol d r B₀ T ⟨ρ, hρ⟩
  let fP : (Fin r → R) →ₗ[R] P :=
    { toFun u := Φ ((W⁻¹).1.mulVec (Sum.elim u 0))
      map_add' u₁ u₂ := by
        have h : Sum.elim (u₁ + u₂) (0 : Fin d → R) = Sum.elim u₁ 0 + Sum.elim u₂ 0 := by
          funext x; cases x <;> simp
        rw [h, Matrix.mulVec_add, map_add]
      map_smul' q u := by
        have h : Sum.elim (q • u) (0 : Fin d → R) = q • Sum.elim u 0 := by
          funext x; cases x <;> simp
        rw [h, Matrix.mulVec_smul, map_smul]; rfl }
  let gP_map : P →ₗ[R] (Fin r → R) :=
    { toFun x i := (W.1.mulVec (σ x)) (Sum.inl i)
      map_add' x₁ x₂ := by funext i; simp [map_add, Matrix.mulVec_add]
      map_smul' q x := by funext i; simp [map_smul, Matrix.mulVec_smul] }
  have hstd_apply : ∀ w : Fin d → R,
      (stdCol A r d).mulVec w = Sum.elim (0 : Fin r → R) w := fun w ↦ by
    funext x; cases x with
    | inl i =>
      simp only [Matrix.mulVec, dotProduct, stdCol_inl, zero_mul, Finset.sum_const_zero,
        Sum.elim_inl, Pi.zero_apply]
    | inr i =>
      simp only [Matrix.mulVec, dotProduct, stdCol_inr, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Sum.elim_inr]
  have hfg : fP.comp gP_map = LinearMap.id := by
    apply LinearMap.ext; intro x
    let z := W.1.mulVec (σ x)
    have hz_split : z = Sum.elim (gP_map x) (0 : Fin d → R) +
        (stdCol A r d).mulVec (z ∘ Sum.inr) := by
      rw [hstd_apply]; funext y; cases y <;> simp [gP_map, z]
    have hσx : σ x = (W⁻¹).1.mulVec (Sum.elim (gP_map x) 0) +
        (linMat B₀ T).mulVec (z ∘ Sum.inr) := by
      calc σ x = (W⁻¹).1.mulVec z := by simp [z, Matrix.mulVec_mulVec]
        _ = (W⁻¹).1.mulVec (Sum.elim (gP_map x) 0 + (stdCol A r d).mulVec (z ∘ Sum.inr)) := by
              conv_lhs => rw [hz_split]
        _ = (W⁻¹).1.mulVec (Sum.elim (gP_map x) 0) +
              (W⁻¹).1.mulVec ((W.1 * linMat B₀ T).mulVec (z ∘ Sum.inr)) := by
              rw [Matrix.mulVec_add, hW]
        _ = (W⁻¹).1.mulVec (Sum.elim (gP_map x) 0) + (linMat B₀ T).mulVec (z ∘ Sum.inr) := by
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    calc fP (gP_map x)
        = Φ ((W⁻¹).1.mulVec (Sum.elim (gP_map x) 0)) + Φ ((linMat B₀ T).mulVec (z ∘ Sum.inr)) := by
            rw [hΦ_lin, add_zero]; rfl
      _ = Φ (σ x) := by rw [← map_add, ← hσx]
      _ = x := hΦσ x
  have hgf : gP_map.comp fP = LinearMap.id := by
    apply LinearMap.ext; intro u
    let v₀ := (W⁻¹).1.mulVec (Sum.elim u 0)
    have hmem : σ (fP u) - v₀ ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, map_sub, hΦσ]; exact sub_self _
    rw [hker_Φ] at hmem
    obtain ⟨w, hw⟩ := hmem
    have hWσ : W.1.mulVec (σ (fP u)) = Sum.elim u w := by
      have h1 : σ (fP u) = v₀ + (linMat B₀ T).mulVec w := eq_add_of_sub_eq' hw.symm
      rw [h1, Matrix.mulVec_add]
      have h2 : W.1.mulVec v₀ = Sum.elim u (0 : Fin d → R) := by simp [v₀, Matrix.mulVec_mulVec]
      have h3 : W.1.mulVec ((linMat B₀ T).mulVec w) = Sum.elim (0 : Fin r → R) w := by
        rw [Matrix.mulVec_mulVec, hW, hstd_apply]
      rw [h2, h3]; funext y; cases y <;> simp
    funext i
    change (W.1.mulVec (σ (fP u))) (Sum.inl i) = u i
    rw [hWσ]; rfl
  exact ⟨LinearEquiv.ofLinearMap fP gP_map hfg hgf⟩

end HorrocksTheoremHelpers

/-- **Affine Horrocks Theorem (idempotent-matrix form)**: over a local commutative ring `A`, if an
idempotent matrix `E ∈ M_m(A[X])` factors over `A[X]_g` for a monic polynomial `g ∈ A[X]`
(witnessed by `U₀ * V₀ = g • E` and `V₀ * U₀ = g • 1`), then `E` factors over `A[X]` as
`U * V = E` and `V * U = 1`. -/
theorem exists_idempotent_factor_of_monic_factor {A : Type u} [CommRing A] [IsLocalRing A]
    {m r : ℕ} (E : Matrix (Fin m) (Fin m) (Polynomial A)) (hE : E * E = E)
    (g : Polynomial A) (hg : g.Monic)
    (U₀ : Matrix (Fin m) (Fin r) (Polynomial A)) (V₀ : Matrix (Fin r) (Fin m) (Polynomial A))
    (hUV : U₀ * V₀ = g • E) (hVU : V₀ * U₀ = g • (1 : Matrix (Fin r) (Fin r) (Polynomial A))) :
    ∃ (U : Matrix (Fin m) (Fin r) (Polynomial A)) (V : Matrix (Fin r) (Fin m) (Polynomial A)),
      U * V = E ∧ V * U = 1 := by
  let R := Polynomial A
  have hEU₀ : E * U₀ = U₀ := by
    apply monic_smul_cancel_matrix hg
    calc g • (E * U₀) = (g • E) * U₀ := (Matrix.smul_mul g E U₀).symm
      _ = (U₀ * V₀) * U₀ := by rw [hUV]
      _ = U₀ * (V₀ * U₀) := Matrix.mul_assoc U₀ V₀ U₀
      _ = U₀ * (g • (1 : Matrix (Fin r) (Fin r) R)) := by rw [hVU]
      _ = g • U₀ := by rw [Matrix.mul_smul, Matrix.mul_one]
  let P := LinearMap.range E.mulVecLin
  let inclP : P →ₗ[R] (Fin m → R) := Submodule.subtype P
  let projP : (Fin m → R) →ₗ[R] P := E.mulVecLin.rangeRestrict
  have hproj_incl : projP.comp inclP = LinearMap.id := by
    apply LinearMap.ext; rintro ⟨x, v, rfl⟩; apply Subtype.ext
    change E.mulVec (E.mulVec v) = E.mulVec v
    rw [Matrix.mulVec_mulVec, hE]
  have _ : Module.Projective R P := Module.Projective.of_split inclP projP hproj_incl
  let α : (Fin r → R) →ₗ[R] P :=
    U₀.mulVecLin.codRestrict P fun v ↦
      ⟨U₀.mulVec v, by change E.mulVec (U₀.mulVec v) = U₀.mulVec v; rw [Matrix.mulVec_mulVec, hEU₀]⟩
  let β : P →ₗ[R] (Fin r → R) := V₀.mulVecLin.comp inclP
  have hαβ : ∀ p : P, α (β p) = g • p := fun ⟨x, v, hv⟩ ↦ by
    apply Subtype.ext
    change U₀.mulVec (V₀.mulVec x) = g • x
    rw [Matrix.mulVec_mulVec, hUV, Matrix.smul_mulVec, ← hv, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hE]
  have hβα : ∀ v : Fin r → R, β (α v) = g • v := fun v ↦ by
    change V₀.mulVec (U₀.mulVec v) = g • v
    rw [Matrix.mulVec_mulVec, hVU, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hα_inj : Function.Injective α := fun v₁ v₂ h ↦ by
    have hg_eq : g • v₁ = g • v₂ := by rw [← hβα v₁, ← hβα v₂, h]
    funext i
    exact hg.isRegular.left (congrFun hg_eq i)
  obtain ⟨d, ⟨eM⟩⟩ :=
    exists_free_quotient_of_monic_retract g hg P inclP projP hproj_incl α β hαβ hβα
  obtain ⟨eP⟩ := exists_free_equiv_of_free_quotient P α hα_inj eM
  let U : Matrix (Fin m) (Fin r) R := LinearMap.toMatrix' (inclP.comp eP.toLinearMap)
  let V : Matrix (Fin r) (Fin m) R := LinearMap.toMatrix' (eP.symm.toLinearMap.comp projP)
  refine ⟨U, V, ?_, ?_⟩
  · have hcomp :
        (inclP.comp eP.toLinearMap).comp (eP.symm.toLinearMap.comp projP) = E.mulVecLin := by
      apply LinearMap.ext; intro v
      change (eP (eP.symm (projP v))).1 = E.mulVec v
      rw [eP.apply_symm_apply]; rfl
    rw [← LinearMap.toMatrix'_comp, hcomp, toMatrix'_mulVecLin_eq]
  · have hcomp :
        (eP.symm.toLinearMap.comp projP).comp (inclP.comp eP.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext; intro u
      change eP.symm (projP (inclP (eP u))) = u
      rw [show projP (inclP (eP u)) = eP u from LinearMap.congr_fun hproj_incl _,
        eP.symm_apply_apply]
    rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]

/-- Active-hypothesis witness for `exists_idempotent_factor_of_monic_factor`: over any local
commutative ring `A`, the nontrivial rank-`1` idempotent `diag(1, 0) ∈ M₂(A[X])` admits a
`Polynomial.X`-scaled factorization and therefore factors as `U * V = E`, `V * U = 1` over
`A[X]`. -/
theorem exists_idempotent_factor_diagOneZero (A : Type u) [CommRing A] [IsLocalRing A] :
    let E : Matrix (Fin 2) (Fin 2) (Polynomial A) :=
      Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
    E * E = E ∧ E ≠ 0 ∧ E ≠ 1 ∧
      (Polynomial.X : Polynomial A).Monic ∧
      (∃ (U₀ : Matrix (Fin 2) (Fin 1) (Polynomial A))
          (V₀ : Matrix (Fin 1) (Fin 2) (Polynomial A)),
        U₀ * V₀ = (Polynomial.X : Polynomial A) • E ∧
        V₀ * U₀ = (Polynomial.X : Polynomial A) • (1 : Matrix (Fin 1) (Fin 1) (Polynomial A))) ∧
      (∃ (U : Matrix (Fin 2) (Fin 1) (Polynomial A))
          (V : Matrix (Fin 1) (Fin 2) (Polynomial A)),
        U * V = E ∧ V * U = 1) := by
  dsimp only
  let E : Matrix (Fin 2) (Fin 2) (Polynomial A) :=
    Matrix.diagonal fun i ↦ if i = 0 then 1 else 0
  have hE : E * E = E := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  have hE_ne_zero : E ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [E] at h00
  have hE_ne_one : E ≠ 1 := by
    intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [E] at h11
  let U₀ : Matrix (Fin 2) (Fin 1) (Polynomial A) :=
    Matrix.of fun i _ ↦ if i = 0 then Polynomial.X else 0
  let V₀ : Matrix (Fin 1) (Fin 2) (Polynomial A) :=
    Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hUV : U₀ * V₀ = (Polynomial.X : Polynomial A) • E := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [U₀, V₀, E, Matrix.mul_apply]
  have hVU :
      V₀ * U₀ = (Polynomial.X : Polynomial A) • (1 : Matrix (Fin 1) (Fin 1) (Polynomial A)) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [U₀, V₀, Matrix.mul_apply]
  exact ⟨hE, hE_ne_zero, hE_ne_one, Polynomial.monic_X, ⟨U₀, V₀, hUV, hVU⟩,
    exists_idempotent_factor_of_monic_factor E hE Polynomial.X Polynomial.monic_X U₀ V₀ hUV hVU⟩

end Matrix

end
