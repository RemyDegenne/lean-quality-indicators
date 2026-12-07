module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic

import PaperLib.Algebra.Bialgebra.LocallyFinite
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import TauCeti.Algebra.Coalgebra.Subcoalgebra.RegularSubcomodule
import TauCeti.Algebra.HopfAlgebra.Star
import TauCeti.Analysis.StarAlgebra.GNS.Hopf

/-!
# Kac-Type Antipode Involutivity and Traciality of Woronowicz Haar States

Following Dijkhuizen--Koornwinder, Van Daele, and Woronowicz, this module establishes the exact
three-way equivalence (`List.TFAE` and pairwise `↔`) between traciality $\varphi(ab) = \varphi(ba)$
of a Haar state $\varphi$ on a complex Hopf $*$-algebra $A$, Kac-type antipode involutivity
$S^2 = \mathrm{id}_A$, and $*$-commutation $S(a^*) = S(a)^*$.

## Main declarations

* `HopfAlgebra.isKacAntipode_iff_antipode_star`.
* `TauCeti.StarPositiveFunctional.IsHaarState.isKacAntipode_of_forall_map_mul_comm`,
  `TauCeti.StarPositiveFunctional.IsHaarState.map_mul_comm_of_isKacAntipode`,
  `TauCeti.StarPositiveFunctional.IsHaarState.forall_map_mul_comm_iff_isKacAntipode`,
  `TauCeti.StarPositiveFunctional.IsHaarState.tracial_tfae`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix TensorProduct
open Coalgebra HopfAlgebra

namespace HopfAlgebra

section StarAntipode

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
  [HopfAlgebra R A] [StarModule R A] [TauCeti.StarCoalgebra R A]

/-- On any Hopf `⋆`-algebra, the antipode is involutive (`IsKacAntipode R A`) if and only if it
commutes with `star` (`S(a*) = (S a)*` for all `a : A`). -/
theorem isKacAntipode_iff_antipode_star :
    IsKacAntipode R A ↔ ∀ a : A, antipode R (star a) = star (antipode R a) := by
  constructor
  · intro hK a
    have h := hK (star (antipode R (star a)))
    rw [TauCeti.HopfAlgebra.antipode_star_antipode_star] at h
    exact (by simpa using congrArg star h : star (antipode R a) = antipode R (star a)).symm
  · intro hS a
    calc antipode R (antipode R a)
        = antipode R (antipode R (star (star a))) := by rw [star_star]
      _ = antipode R (star (antipode R (star a))) := by rw [hS (star a)]
      _ = a := TauCeti.HopfAlgebra.antipode_star_antipode_star a

end StarAntipode

end HopfAlgebra

namespace TauCeti.StarPositiveFunctional

section PolarizationAndSubcoalgebra

private lemma tracial_of_star_mul_self_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (φ : StarPositiveFunctional A)
    (hsq : ∀ x : A, φ (star x * x) = φ (x * star x)) (a b : A) : φ (a * b) = φ (b * a) := by
  have hpol (x y : A) : φ (star x * y) = φ (y * star x) := by
    have h1' : φ (star x * y) + φ (star y * x) = φ (x * star y) + φ (y * star x) := by
      have := congrArg (fun z ↦ z - φ (star x * x) - φ (star y * y)) (hsq (x + y))
      simp only [star_add, add_mul, mul_add, map_add, hsq x, hsq y] at this
      linear_combination this
    have h2 := hsq (x + Complex.I • y)
    have h2' : φ (star x * y) - φ (star y * x) = -φ (x * star y) + φ (y * star x) := by
      have hlhs : φ (star (x + Complex.I • y) * (x + Complex.I • y)) =
          φ (star x * x) - Complex.I * φ (star y * x) + Complex.I * φ (star x * y) +
            φ (star y * y) := by
        simp only [star_add, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
          add_mul, mul_add, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, map_add, map_neg,
          map_smul, smul_eq_mul]
        linear_combination -φ (star y * y) * Complex.I_mul_I
      have hrhs : φ ((x + Complex.I • y) * star (x + Complex.I • y)) =
          φ (x * star x) - Complex.I * φ (x * star y) + Complex.I * φ (y * star x) +
            φ (y * star y) := by
        simp only [star_add, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
          add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, map_add, map_neg,
          map_smul, smul_eq_mul]
        linear_combination -φ (y * star y) * Complex.I_mul_I
      rw [hlhs, hrhs, hsq x, hsq y] at h2
      linear_combination -(congrArg (Complex.I * ·) h2) +
        (φ (star x * y) - φ (star y * x) + φ (x * star y) - φ (y * star x)) * Complex.I_mul_I
    linear_combination (h1' + h2') / 2
  simpa using hpol (star a) b

private lemma exists_diagonal_subcoalgebra_basis
    {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
    (φ : StarPositiveFunctional A) (hnull : φ.nullSubmodule = ⊥) (x : A) :
    ∃ (n : ℕ) (e : Fin n → A) (lam : Fin n → ℝ) (u : Fin n → Fin n → A) (c : Fin n → ℂ),
      (∀ i j : Fin n, φ (star (e i) * e j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin n, φ (e j * star (e i)) = if i = j then (lam i : ℂ) else 0) ∧
      (∀ j : Fin n, Coalgebra.comul (R := ℂ) (e j) = ∑ i : Fin n, e i ⊗ₜ[ℂ] u i j) ∧
      (∀ i j : Fin n, Coalgebra.comul (R := ℂ) (u i j) = ∑ k : Fin n, u i k ⊗ₜ[ℂ] u k j) ∧
      (∀ i j : Fin n, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0) ∧
      Matrix.of u * (Matrix.of u).map (antipode ℂ) = 1 ∧ x = ∑ i : Fin n, c i • e i := by
  classical
  let D : TauCeti.Subcoalgebra ℂ A := TauCeti.Subcoalgebra.closureFinset ℂ ({x} : Finset A)
  let N : TauCeti.Subcomodule ℂ A A := D.toRegularSubcomodule
  let eND : D.toSubmodule ≃ₗ[ℂ] N :=
    { toFun := fun y ↦ ⟨y.1, y.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let _ : FiniteDimensional ℂ N := Module.Finite.equiv eND
  let coreN : InnerProductSpace.Core ℂ N :=
    { inner := fun y z ↦ φ (star (y : A) * (z : A))
      conj_inner_symm := fun y z ↦ φ.star_apply_star_mul _ _
      re_inner_nonneg := fun y ↦ (φ.square_nonneg _).1
      add_left := fun _ _ _ ↦ by simp [add_mul]
      smul_left := fun _ _ _ ↦ by simp
      definite := fun y hy ↦ Subtype.ext <|
        (φ.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot hnull (y : A)).mp hy }
  let _ : NormedAddCommGroup N := coreN.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ N := InnerProductSpace.ofCore coreN.toCore
  have hinnerN (y z : N) : ⟪y, z⟫_ℂ = φ (star (y : A) * (z : A)) := rfl
  let bStd := stdOrthonormalBasis ℂ N
  let n := Module.finrank ℂ N
  let Pop : N →ₗ[ℂ] N :=
    { toFun := fun z ↦ ∑ i : Fin n, φ ((z : A) * star (bStd i : A)) • bStd i
      map_add' := fun _ _ ↦ by simp [add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hinner_Pop (y z : N) : ⟪y, Pop z⟫_ℂ = φ ((z : A) * star (y : A)) := by
    simp only [Pop, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right]
    have hy_eq : (y : A) = ∑ i : Fin n, ⟪bStd i, y⟫_ℂ • (bStd i : A) := by
      simpa only [map_sum, map_smul, SMulMemClass.subtype_apply, bStd.repr_apply_apply] using
        congrArg (SMulMemClass.subtype N) (bStd.sum_repr y).symm
    conv_rhs => rw [hy_eq]
    simp only [star_sum, star_smul, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, inner_conj_symm, mul_comm]
  have hPop_symm : Pop.IsSymmetric := fun y z ↦ by
    rw [← inner_conj_symm, hinner_Pop z y, hinner_Pop y z, ← Complex.star_def, ← φ.map_star]; simp
  have hn : Module.finrank ℂ N = n := rfl
  let eBasis : OrthonormalBasis (Fin n) ℂ N := hPop_symm.eigenvectorBasis hn
  let lam : Fin n → ℝ := hPop_symm.eigenvalues hn
  let e : Fin n → A := fun i ↦ (eBasis i : A)
  let uM : Matrix (Fin n) (Fin n) A := TauCeti.Comodule.coefficientMatrix (C := A) eBasis.toBasis
  let xN : N := ⟨x, TauCeti.Subcoalgebra.subset_closureFinset ℂ ({x} : Finset A)
    (Finset.mem_singleton_self x)⟩
  refine ⟨n, e, lam, fun i j ↦ uM i j, fun i ↦ eBasis.repr xN i,
    fun i j ↦ by rw [← hinnerN, eBasis.inner_eq_ite], ?_, ?_,
    TauCeti.Comodule.comul_coefficientMatrix_eq_sum (C := A) eBasis.toBasis,
    TauCeti.Comodule.counit_coefficientMatrix (C := A) eBasis.toBasis,
    TauCeti.Comodule.coefficientMatrix_mul_map_antipode (C := A) eBasis.toBasis, ?_⟩
  · intro i j
    change φ ((eBasis j : A) * star (eBasis i : A)) = _
    rw [← hinner_Pop, hPop_symm.apply_eigenvectorBasis hn j, inner_smul_right, eBasis.inner_eq_ite]
    split_ifs with hij <;> simp [hij, lam]
  · intro j
    have hcoact := TauCeti.Comodule.coact_basis_eq_sum_coefficientMatrix (C := A) eBasis.toBasis j
    rw [eBasis.coe_toBasis] at hcoact
    have hinc := N.subtype_rTensor_coact (eBasis j)
    rw [TauCeti.Comodule.instSelf_coact] at hinc
    rw [← hinc, hcoact, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [e, uM]
  · simpa only [map_sum, map_smul, SMulMemClass.subtype_apply, xN, e] using
      congrArg (SMulMemClass.subtype N) (eBasis.sum_repr xN).symm

end PolarizationAndSubcoalgebra

section SumFilterHelper

variable {A : Type*} [Ring A] [StarRing A] [Bialgebra ℂ A]

private lemma sum_leftInvariant_filter (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (hL : φ.toLinearMap.IsLeftInvariantIntegral) {n : ℕ} (Iμ : Finset (Fin n))
    (a b : Fin n → A) (v w : Fin n → Fin n → A)
    (hra : ∀ j : Fin n, Coalgebra.Repr ℂ (a j) (Fin n))
    (hrb : ∀ j : Fin n, Coalgebra.Repr ℂ (b j) (Fin n))
    (hra_idx : ∀ j, (hra j).index = Finset.univ) (hrb_idx : ∀ j, (hrb j).index = Finset.univ)
    (hra_l : ∀ j k, (hra j).left k = a k) (hra_r : ∀ j k, (hra j).right k = v k j)
    (hrb_l : ∀ j l, (hrb j).left l = b l) (hrb_r : ∀ j l, (hrb j).right l = w l j)
    (hdiag : ℂ) (h_ab : ∀ j ∈ Iμ, φ (a j * b j) = hdiag)
    (hv_zero_out : ∀ k ∉ Iμ, ∀ j ∈ Iμ, v k j = 0)
    (hvw_sum : ∀ k ∈ Iμ, ∀ l : Fin n, ∑ j ∈ Iμ, v k j * w l j = if k = l then 1 else 0) :
    ((Iμ.card : ℂ) * hdiag) • (1 : A) = ∑ k ∈ Iμ, a k * b k := by
  classical
  have hLHS : ∑ j ∈ Iμ, ∑ k : Fin n, ∑ l : Fin n,
      φ (v k j * w l j) • (a k * b l) = ((Iμ.card : ℂ) * hdiag) • (1 : A) := by
    calc ∑ j ∈ Iμ, ∑ k : Fin n, ∑ l : Fin n, φ (v k j * w l j) • (a k * b l)
        = ∑ j ∈ Iμ, φ (a j * b j) • (1 : A) := Finset.sum_congr rfl fun j _ ↦ by
            simpa only [hra_idx, hrb_idx, hra_l, hra_r, hrb_l, hrb_r, toLinearMap_apply] using
              hL.sum_sum_mul (hra j) (hrb j)
      _ = ∑ _j ∈ Iμ, hdiag • (1 : A) := Finset.sum_congr rfl fun j hj ↦ by rw [h_ab j hj]
      _ = ((Iμ.card : ℂ) * hdiag) • (1 : A) := by simp [mul_smul, Nat.cast_smul_eq_nsmul]
  rw [← hLHS]
  calc ∑ j ∈ Iμ, ∑ k : Fin n, ∑ l : Fin n, φ (v k j * w l j) • (a k * b l)
      = ∑ k : Fin n, ∑ l : Fin n, φ (∑ j ∈ Iμ, v k j * w l j) • (a k * b l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_smul, map_sum]
    _ = ∑ k ∈ Iμ, ∑ l : Fin n, φ (∑ j ∈ Iμ, v k j * w l j) • (a k * b l) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
            Finset.sum_eq_zero fun l _ ↦ ?_
          have hzero : ∑ j ∈ Iμ, v k j * w l j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [hv_zero_out k hk j hj]
          simp [hzero]
    _ = ∑ k ∈ Iμ, a k * b k := Finset.sum_congr rfl fun k hk ↦ by
          simp_rw [hvw_sum k hk, apply_ite φ, h1, map_zero, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end SumFilterHelper

section KacTraciality

variable {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [TauCeti.StarCoalgebra ℂ A]

private lemma kac_eigenvalue_eq_one (φ : StarPositiveFunctional A) (h1 : φ 1 = 1)
    (hL : φ.toLinearMap.IsLeftInvariantIntegral) (hR : φ.toLinearMap.IsRightInvariantIntegral)
    (hSstar : ∀ a : A, antipode ℂ (star a) = star (antipode ℂ a))
    {n : ℕ} (e : Fin n → A) (lam : Fin n → ℝ) (u : Fin n → Fin n → A)
    (he_inner : ∀ i j : Fin n, φ (star (e i) * e j) = if i = j then 1 else 0)
    (he_op : ∀ i j : Fin n, φ (e j * star (e i)) = if i = j then (lam i : ℂ) else 0)
    (hcomul_e : ∀ j : Fin n, Coalgebra.comul (R := ℂ) (e j) = ∑ i : Fin n, e i ⊗ₜ[ℂ] u i j)
    (hcomul_u : ∀ i j : Fin n, Coalgebra.comul (R := ℂ) (u i j) = ∑ k : Fin n, u i k ⊗ₜ[ℂ] u k j)
    (hcounit_u : ∀ i j : Fin n, Coalgebra.counit (R := ℂ) (u i j) = if i = j then 1 else 0)
    (hu_anti_right : Matrix.of u * (Matrix.of u).map (antipode ℂ) = 1) (i₀ : Fin n) :
    lam i₀ = 1 := by
  classical
  let uM : Matrix (Fin n) (Fin n) A := Matrix.of u
  let re (j : Fin n) : Coalgebra.Repr ℂ (e j) (Fin n) :=
    ⟨Finset.univ, e, fun i ↦ u i j, (hcomul_e j).symm⟩
  have hu_left : uMᴴ * uM = 1 := by
    ext j₁ j₂
    have hslice := hR.sum_sum_mul (re j₁).star (re j₂)
    simp only [re, Coalgebra.Repr.star_index, Coalgebra.Repr.star_left, Coalgebra.Repr.star_right,
      toLinearMap_apply, he_inner, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hslice
    simpa [uM, Matrix.mul_apply, Matrix.one_apply] using hslice
  have huS : uMᴴ = uM.map (antipode ℂ) := left_inv_eq_right_inv hu_left hu_anti_right
  have hu_right : uM * uMᴴ = 1 := huS.symm ▸ hu_anti_right
  have hS_u (i j : Fin n) : antipode ℂ (u i j) = star (u j i) := by
    simpa [uM] using (congrFun (congrFun huS i) j).symm
  have hbar_u_right (i j : Fin n) : ∑ k : Fin n, star (u i k) * u j k = if i = j then 1 else 0 := by
    let ru_ij : Coalgebra.Repr ℂ (u i j) (Fin n) :=
      ⟨Finset.univ, fun k ↦ u i k, fun k ↦ u k j, (hcomul_u i j).symm⟩
    have hanti := HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit ru_ij.star
    simp only [ru_ij, Coalgebra.Repr.star_index, Coalgebra.Repr.star_left,
      Coalgebra.Repr.star_right, TauCeti.StarCoalgebra.counit_star, hcounit_u] at hanti
    have hterm (k : Fin n) : antipode ℂ (star (u k j)) = u j k := by rw [hSstar, hS_u, star_star]
    simp_rw [hterm] at hanti
    split_ifs at hanti with hij <;> simp only [star_one, star_zero, map_one, map_zero] at hanti <;>
      simpa [hij] using hanti
  have hP_conj (i j : Fin n) :
      ∑ k : Fin n, (lam k : ℂ) • (u k i * star (u k j)) =
        (if i = j then (lam i : ℂ) else 0) • (1 : A) := by
    have hslice := hR.sum_sum_mul (re i) (re j).star
    simp only [re, Coalgebra.Repr.star_index, Coalgebra.Repr.star_left, Coalgebra.Repr.star_right,
      toLinearMap_apply, he_op, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hslice
    rw [hslice]; by_cases hij : i = j <;> simp [hij, Ne.symm]
  have hu_comm_lam (r j : Fin n) : (lam r : ℂ) • star (u r j) = (lam j : ℂ) • star (u r j) := by
    have hstep1 : (lam r : ℂ) • star (u r j) =
        ∑ k : Fin n, (lam k : ℂ) • ((if r = k then (1 : A) else 0) * star (u k j)) := by
      have hterm (k : Fin n) : (lam k : ℂ) • ((if r = k then (1 : A) else 0) * star (u k j)) =
          if r = k then (lam k : ℂ) • star (u k j) else 0 := by by_cases hrk : r = k <;> simp [hrk]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hstep2 : ∑ i : Fin n, star (u r i) * ((if i = j then (lam i : ℂ) else 0) • (1 : A)) =
        (lam j : ℂ) • star (u r j) := by
      have hterm (i : Fin n) : star (u r i) * ((if i = j then (lam i : ℂ) else 0) • (1 : A)) =
          if i = j then (lam i : ℂ) • star (u r i) else 0 := by
        by_cases hij : i = j
        · subst hij; simp [Algebra.mul_smul_comm]
        · simp [hij]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc (lam r : ℂ) • star (u r j)
        = ∑ k : Fin n, (lam k : ℂ) • ((if r = k then (1 : A) else 0) * star (u k j)) := hstep1
      _ = ∑ k : Fin n, (lam k : ℂ) • ((∑ i : Fin n, star (u r i) * u k i) * star (u k j)) := by
            simp_rw [hbar_u_right]
      _ = ∑ i : Fin n, star (u r i) * ∑ k : Fin n, (lam k : ℂ) • (u k i * star (u k j)) := by
            conv_lhs => arg 2; ext k; rw [Finset.sum_mul, Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.mul_smul_comm, mul_assoc]
      _ = ∑ i : Fin n, star (u r i) * ((if i = j then (lam i : ℂ) else 0) • (1 : A)) := by
            simp_rw [hP_conj]
      _ = (lam j : ℂ) • star (u r j) := hstep2
  have hu_zero_of_ne (r j : Fin n) (hne : lam r ≠ lam j) : u r j = 0 := by
    have hsub : ((lam r : ℂ) - (lam j : ℂ)) • star (u r j) = 0 := by
      rw [sub_smul, sub_eq_zero]; exact hu_comm_lam r j
    have hneC : (lam r : ℂ) - (lam j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hne (Complex.ofReal_inj.mp h)
    simpa using congrArg star ((smul_eq_zero.mp hsub).resolve_left hneC)
  let μ := lam i₀
  let Iμ : Finset (Fin n) := Finset.univ.filter (fun j ↦ lam j = μ)
  have hcard_pos : 0 < Iμ.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hu_out_right {k j : Fin n} (hk : k ∈ Iμ) (hj : j ∉ Iμ) : u k j = 0 :=
    hu_zero_of_ne k j <| (Finset.mem_filter.mp hk).2.trans_ne fun h ↦
      hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.symm⟩)
  have hu_out_left (k : Fin n) (hk : k ∉ Iμ) (j : Fin n) (hj : j ∈ Iμ) : u k j = 0 :=
    hu_zero_of_ne k j fun heq ↦
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.trans (Finset.mem_filter.mp hj).2⟩)
  have hsum1 : ((Iμ.card : ℂ) * 1) • (1 : A) = ∑ k ∈ Iμ, star (e k) * e k :=
    sum_leftInvariant_filter φ h1 hL Iμ (fun k ↦ star (e k)) e
      (fun k j ↦ star (u k j)) u (fun j ↦ (re j).star) re
      (fun j ↦ (re j).star_index) (fun _ ↦ rfl)
      (fun j k ↦ (re j).star_left k) (fun j k ↦ (re j).star_right k) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      1 (fun j _ ↦ by simp [he_inner]) (fun k hk j hj ↦ by simp [hu_out_left k hk j hj])
      (fun k hk l ↦ hbar_u_right k l ▸
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hu_out_right hk hj])
  have hsum2 : ((Iμ.card : ℂ) * (μ : ℂ)) • (1 : A) = ∑ k ∈ Iμ, e k * star (e k) :=
    sum_leftInvariant_filter φ h1 hL Iμ e (fun k ↦ star (e k))
      u (fun l j ↦ star (u l j)) re (fun j ↦ (re j).star)
      (fun _ ↦ rfl) (fun j ↦ (re j).star_index) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun j l ↦ (re j).star_left l) (fun j l ↦ (re j).star_right l)
      (μ : ℂ) (fun j hj ↦ by simp [he_op j j, (Finset.mem_filter.mp hj).2]) hu_out_left
      (fun k hk l ↦ by
        have huu := congrFun (congrFun hu_right k) l
        simp only [uM, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.one_apply] at huu
        exact huu ▸ Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          simp [hu_out_right hk hj])
  let ε := Bialgebra.counitAlgHom ℂ A
  have hε1 := congrArg ε hsum1
  have hε2 := congrArg ε hsum2
  simp only [mul_one, map_smul, map_one, smul_eq_mul, map_sum, map_mul] at hε1 hε2
  have hε_eq : (Iμ.card : ℂ) = (Iμ.card : ℂ) * (μ : ℂ) :=
    hε1.trans <| (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans hε2.symm
  have hμC : (μ : ℂ) = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne') (by simpa using hε_eq.symm)
  exact Complex.ofReal_inj.mp (by simpa using hμC)

/-- If a Haar state `φ` on a complex Hopf `⋆`-algebra `A` is tracial (`φ (a * b) = φ (b * a)` for
all `a b : A`), then `A` is of Kac type (`S² = id`). -/
theorem IsHaarState.isKacAntipode_of_forall_map_mul_comm
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState)
    (htr : ∀ a b : A, φ (a * b) = φ (b * a)) : HopfAlgebra.IsKacAntipode ℂ A := by
  rw [HopfAlgebra.isKacAntipode_iff]; intro b
  classical
  have hnull : φ.nullSubmodule = ⊥ :=
    φ.nullSubmodule_eq_bot_of_isRightInvariantIntegral hφ.isRightInvariantIntegral
      hφ.toLinearMap_ne_zero
  let Sinv : A →ₗ[ℂ] A :=
    { toFun := fun x ↦ star (antipode ℂ (star x))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let T : A →ₗ[ℂ] A := HopfAlgebra.antipode ℂ - Sinv
  have hdiff (c : A) : TensorProduct.lid ℂ A
      ((φ.toLinearMap.comp (LinearMap.mulLeft ℂ c)).rTensor A
        (T.lTensor A (Coalgebra.comul (R := ℂ) b))) = 0 := by
    let rc := ℛ ℂ c
    let rb := ℛ ℂ b
    have hs1 : ∑ i ∈ rc.index, φ (b * rc.left i) • rc.right i =
        ∑ j ∈ rb.index, φ (rb.left j * c) • antipode ℂ (rb.right j) := by
      simp_rw [htr b _, htr _ c]; exact hφ.isRightInvariantIntegral.strong_invariance rc rb
    have hs2 : ∑ i ∈ rc.index, φ (b * rc.left i) • rc.right i =
        ∑ j ∈ rb.index, φ (rb.left j * c) • Sinv (rb.right j) := by
      have raw := congrArg star (hφ.isRightInvariantIntegral.strong_invariance rc.star rb.star)
      simp only [Coalgebra.Repr.star_index, Coalgebra.Repr.star_left, Coalgebra.Repr.star_right,
        toLinearMap_apply, star_sum, star_smul, star_star, ← φ.map_star, star_mul, Sinv,
        LinearMap.coe_mk, AddHom.coe_mk] at raw ⊢
      exact raw
    have hsub : ∑ j ∈ rb.index, φ (c * rb.left j) • T (rb.right j) = 0 := by
      simp_rw [htr c _, T, LinearMap.sub_apply, smul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hs1.symm.trans hs2)
    simpa only [← rb.eq, map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, toLinearMap_apply,
      TensorProduct.lid_tmul] using hsub
  let B := Module.Free.chooseBasis ℂ A
  set t : A ⊗[ℂ] A := T.lTensor A (Coalgebra.comul (R := ℂ) b)
  obtain ⟨coeff, hcoeff⟩ := TensorProduct.eq_repr_basis_right B t
  have hzero_t : t = 0 := by
    rw [← hcoeff, Finsupp.sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hci_zero : coeff i = 0 :=
      (φ.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot hnull (coeff i)).mp <| by
        have hd := congrArg (B.coord i) (hdiff (star (coeff i)))
        rw [← hcoeff] at hd
        simpa [Finsupp.sum, map_sum, Module.Basis.coord_apply, Finsupp.single_apply, hi,
          eq_comm] using hd
    simp [hci_zero]
  have hcounit := congrArg
    (fun u : A ⊗[ℂ] A ↦ TensorProduct.lid ℂ A ((Coalgebra.counit (R := ℂ)).rTensor A u)) hzero_t
  have hcalc : TensorProduct.lid ℂ A ((Coalgebra.counit (R := ℂ)).rTensor A t) = T b := by
    rw [show t = T.lTensor A (Coalgebra.comul (R := ℂ) b) from rfl, ← (ℛ ℂ b).eq,
      map_sum, map_sum, map_sum]
    simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      ← map_smul, ← map_sum, Coalgebra.sum_counit_smul]
  rw [hcalc, map_zero, map_zero] at hcounit
  simpa [Sinv, TauCeti.HopfAlgebra.antipode_star_antipode_star] using
    congrArg (antipode ℂ) (sub_eq_zero.mp hcounit)

/-- If a complex Hopf `⋆`-algebra `A` is of Kac type (`S² = id`), then every Haar state `φ` on `A`
is tracial (`φ (a * b) = φ (b * a)`). -/
theorem IsHaarState.map_mul_comm_of_isKacAntipode
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState)
    (hK : HopfAlgebra.IsKacAntipode ℂ A) (a b : A) : φ (a * b) = φ (b * a) := by
  refine tracial_of_star_mul_self_eq φ (fun x ↦ ?_) a b
  have hnull : φ.nullSubmodule = ⊥ :=
    φ.nullSubmodule_eq_bot_of_isRightInvariantIntegral hφ.isRightInvariantIntegral
      hφ.toLinearMap_ne_zero
  obtain ⟨n, e, lam, u, c, he_inner, he_op, hcomul_e, hcomul_u, hcounit_u, hu_anti, hx_eq⟩ :=
    exists_diagonal_subcoalgebra_basis φ hnull x
  have hlam_one (i : Fin n) : lam i = 1 :=
    kac_eigenvalue_eq_one φ hφ.map_one hφ.isLeftInvariantIntegral hφ.isRightInvariantIntegral
      (HopfAlgebra.isKacAntipode_iff_antipode_star.mp hK) e lam u he_inner he_op hcomul_e
      hcomul_u hcounit_u hu_anti i
  have he_op_one (i j : Fin n) : φ (e j * star (e i)) = if i = j then 1 else 0 := by
    rw [he_op, hlam_one i, Complex.ofReal_one]
  calc φ (star x * x)
      = ∑ j : Fin n, ∑ i : Fin n, c j * (star (c i) * φ (star (e i) * e j)) := by
          conv_lhs => rw [hx_eq]
          simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
            mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    _ = ∑ j : Fin n, c j * star (c j) := by simp [he_inner]
    _ = ∑ j : Fin n, star (c j) * c j := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, star (c j) * (c i * φ (e i * star (e j))) := by simp [he_op_one]
    _ = φ (x * star x) := by
          conv_rhs => rw [hx_eq]
          simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
            mul_smul_comm, map_sum, map_smul, smul_eq_mul]

/-- **Woronowicz Kac-type traciality criterion**: a Haar state `φ` on a complex Hopf `⋆`-algebra
`A` is tracial if and only if `S² = id` (`HopfAlgebra.IsKacAntipode ℂ A`). -/
theorem IsHaarState.forall_map_mul_comm_iff_isKacAntipode
    {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    (∀ a b : A, φ (a * b) = φ (b * a)) ↔ HopfAlgebra.IsKacAntipode ℂ A :=
  ⟨hφ.isKacAntipode_of_forall_map_mul_comm, fun hK a b ↦ hφ.map_mul_comm_of_isKacAntipode hK a b⟩

/-- **Three-way Kac traciality equivalence (`List.TFAE`)**: for any Haar state `φ` on a complex
Hopf `⋆`-algebra `A`, the following are equivalent:
1. `φ` is tracial (`∀ a b : A, φ (a * b) = φ (b * a)`);
2. `A` is of Kac type (`HopfAlgebra.IsKacAntipode ℂ A`, i.e., `S² = id`);
3. `S` commutes with involution (`∀ a : A, antipode ℂ (star a) = star (antipode ℂ a)`). -/
theorem IsHaarState.tracial_tfae {φ : StarPositiveFunctional A} (hφ : φ.IsHaarState) :
    List.TFAE [∀ a b : A, φ (a * b) = φ (b * a), HopfAlgebra.IsKacAntipode ℂ A,
      ∀ a : A, antipode ℂ (star a) = star (antipode ℂ a)] := by
  tfae_have 1 ↔ 2 := hφ.forall_map_mul_comm_iff_isKacAntipode
  tfae_have 2 ↔ 3 := HopfAlgebra.isKacAntipode_iff_antipode_star
  tfae_finish

end KacTraciality

end TauCeti.StarPositiveFunctional

end
