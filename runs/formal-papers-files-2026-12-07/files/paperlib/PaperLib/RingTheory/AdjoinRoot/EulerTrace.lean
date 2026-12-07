module

public import PaperLib.RingTheory.Etale.Separable
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot
public import TauCeti.RingTheory.Etale.AdjoinRoot

import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.DivX

/-!
# Horner Frobenius Duality, Bivariate Casimir Tensors, and Euler's Trace Formula

For a polynomial `f` over a commutative ring `R` and its monogenic quotient algebra
`AdjoinRoot f = R[X] / (f)`, we develop iterated Horner shifts, their identification with monic
monomial quotients `f /ₘ X ^ (j + 1)`, the Horner root quotient in `(AdjoinRoot f)[X]`, the
bivariate difference quotient in `R[X][X]`, the symmetric monogenic Casimir tensor in
`AdjoinRoot f ⊗[R] AdjoinRoot f`, non-monic separability idempotents, Horner Frobenius
biorthogonality against `AdjoinRoot.lastCoeff`, the characteristic-free Euler trace formula,
Newton's power-sum trace identities, and concrete separation witnesses over `ℤ` and `ZMod 2`.

## Main declarations

* `Polynomial.hornerShift`, `Polynomial.divByMonic_X_pow_eq_iterate_divX`,
  `Polynomial.divByMonic_X_pow_succ_eq_hornerShift`, `AdjoinRoot.hornerClass`,
  `AdjoinRoot.hornerQuotient`, `Polynomial.bivarDiffQuot`: iterated Horner shifts and their bridge
  to `f /ₘ X ^ k`, residue classes in `AdjoinRoot f`, `f.map (of f) /ₘ (X - C (root f))`, and
  `(f.map C - C f) /ₘ (X - C X)`.
* `AdjoinRoot.bivarToTensorAlgHom`, `AdjoinRoot.casimirElem`: evaluation homomorphism
  `R[X][X] →ₐ[R] AdjoinRoot f ⊗[R] AdjoinRoot f` and the symmetric Casimir invariant, together
  with `AdjoinRoot.isSeparableAlgebra_iff_separable` and explicit separability idempotents.
* `AdjoinRoot.lastCoeff_root_pow_mul_hornerClass`, `AdjoinRoot.hornerBasis`,
  `AdjoinRoot.frobeniusDualEquiv`: Horner biorthogonality, the dual `R`-basis, and Frobenius
  self-duality of `AdjoinRoot g` for monic `g`.
* `AdjoinRoot.trace_eq_lastCoeff_derivative_mul`, `AdjoinRoot.trace_hornerClass`,
  `AdjoinRoot.newton_trace_root_pow`, `AdjoinRoot.trace_root_pow_recurrence`: characteristic-free
  Euler trace formula, Horner traces, and Newton's power-sum recurrences.
* `AdjoinRoot.monic_int_X_sq_add_one`,
  `AdjoinRoot.mem_nonZeroDivisors_mk_derivative_int_X_sq_add_one`,
  `AdjoinRoot.int_X_sq_add_one_separation`, `AdjoinRoot.zmod2_X_sq_sub_one_separation`: concrete
  `[Nontrivial]` witnesses contrasting Frobenius duality, trace nondegeneracy, and étaleness.
-/

public section

open Polynomial
open scoped TensorProduct

/-! ### 1. Iterated Horner shifts, Horner quotients, and bivariate difference quotients -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The `j`-th iterated Horner shift `(Polynomial.divX^[j + 1] f)` of `f : R[X]`, whose `k`-th
coefficient is `f.coeff (k + j + 1)`. -/
noncomputable def hornerShift (f : R[X]) (j : ℕ) : R[X] := Polynomial.divX^[j + 1] f

/-- Unfolding lemma for `Polynomial.hornerShift`. -/
theorem hornerShift_def (f : R[X]) (j : ℕ) : f.hornerShift j = Polynomial.divX^[j + 1] f := by rfl

/-- The `k`-th coefficient of `f.hornerShift j` equals `f.coeff (k + j + 1)`. -/
@[simp, grind =]
theorem coeff_hornerShift (f : R[X]) (j k : ℕ) :
    (f.hornerShift j).coeff k = f.coeff (k + j + 1) := by
  rw [hornerShift_def, coeff_iterate_divX, Nat.add_assoc]

/-- Every Horner shift of the zero polynomial is `0`. -/
@[simp]
theorem hornerShift_zero_left (j : ℕ) : (0 : R[X]).hornerShift j = 0 := by ext k; simp

/-- Initial Horner polynomial recurrence `X * f.hornerShift 0 + C (f.coeff 0) = f`. -/
theorem X_mul_hornerShift_zero_add (f : R[X]) : X * f.hornerShift 0 + C (f.coeff 0) = f :=
  X_mul_divX_add f

/-- Step Horner polynomial recurrence
`X * f.hornerShift (j + 1) + C (f.coeff (j + 1)) = f.hornerShift j`. -/
theorem X_mul_hornerShift_succ_add (f : R[X]) (j : ℕ) :
    X * f.hornerShift (j + 1) + C (f.coeff (j + 1)) = f.hornerShift j := by
  rw [hornerShift_def, hornerShift_def, (commute_X _).eq, iterate_divX_succ_mul_X_add_C]

/-- For `j ≥ f.natDegree`, the `j`-th Horner shift vanishes. -/
theorem hornerShift_eq_zero_of_le {f : R[X]} {j : ℕ} (hj : f.natDegree ≤ j) :
    f.hornerShift j = 0 := by
  rw [hornerShift_def]
  exact iterate_divX_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hj)

/-- Upper bound `(f.hornerShift j).natDegree ≤ f.natDegree - 1 - j`. -/
theorem natDegree_hornerShift_le (f : R[X]) (j : ℕ) :
    (f.hornerShift j).natDegree ≤ f.natDegree - 1 - j :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_hornerShift]; exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Explicit expansion of `f.hornerShift j` over `Finset.Icc (j + 1) f.natDegree`. -/
theorem hornerShift_eq_sum_Icc (f : R[X]) (j : ℕ) :
    f.hornerShift j = ∑ s ∈ Finset.Icc (j + 1) f.natDegree, C (f.coeff s) * X ^ (s - (j + 1)) := by
  ext k; rw [coeff_hornerShift, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k + j + 1 ≤ f.natDegree
  · rw [Finset.sum_eq_single (k + j + 1)]
    · exact (ite_eq_left (by omega)).symm
    · intro s hs hne; exact ite_eq_right (by have := (Finset.mem_Icc.mp hs).1; omega)
    · intro hnotmem; exact False.elim (hnotmem (Finset.mem_Icc.mpr ⟨by omega, hk⟩))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    refine (Finset.sum_eq_zero fun s hs ↦ ite_eq_right ?_).symm
    have h1 := (Finset.mem_Icc.mp hs).1; have h2 := (Finset.mem_Icc.mp hs).2; omega

/-- For monic `g` and `j < g.natDegree`, `g.hornerShift j` has natural degree
`g.natDegree - 1 - j`. -/
theorem Monic.natDegree_hornerShift {g : R[X]} (hg : g.Monic) {j : ℕ}
    (hj : j < g.natDegree) : (g.hornerShift j).natDegree = g.natDegree - 1 - j := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact absurd (Subsingleton.elim g 0 ▸ hj) (by simp)
  · refine le_antisymm (natDegree_hornerShift_le g j) (le_natDegree_of_ne_zero ?_)
    rw [coeff_hornerShift, show g.natDegree - 1 - j + j + 1 = g.natDegree by omega,
      hg.coeff_natDegree]
    exact one_ne_zero

/-- For monic `g` and `j < g.natDegree`, `g.hornerShift j` is monic. -/
theorem Monic.hornerShift {g : R[X]} (hg : g.Monic) {j : ℕ} (hj : j < g.natDegree) :
    (g.hornerShift j).Monic := by
  change (g.hornerShift j).coeff (g.hornerShift j).natDegree = 1
  rw [hg.natDegree_hornerShift hj, coeff_hornerShift,
    show g.natDegree - 1 - j + j + 1 = g.natDegree by omega]
  exact hg.coeff_natDegree

/-- For monic `g` of positive natural degree, `g.hornerShift (g.natDegree - 1) = 1`. -/
theorem Monic.hornerShift_pred {g : R[X]} (hg : g.Monic) (hd : 0 < g.natDegree) :
    g.hornerShift (g.natDegree - 1) = 1 := by
  rw [hornerShift_def, Nat.sub_add_cancel hd, iterate_divX_eq_C_of_natDegree_le le_rfl,
    hg.coeff_natDegree, map_one]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Dividing a polynomial `f : R[X]` by the monic monomial `X ^ k` agrees with the `k`-th iterate
of `Polynomial.divX`. -/
theorem divByMonic_X_pow_eq_iterate_divX (f : R[X]) (k : ℕ) :
    f /ₘ X ^ k = Polynomial.divX^[k] f := by
  nontriviality R
  ext m
  conv_rhs => rw [coeff_iterate_divX, ← f.modByMonic_add_div (X ^ k)]
  have hlt : (f %ₘ X ^ k).degree < ((m + k : ℕ) : WithBot ℕ) :=
    (f.degree_modByMonic_lt (monic_X_pow k)).trans_le <| by
      rw [degree_X_pow]
      exact WithBot.coe_le_coe.mpr (Nat.le_add_left k m)
  rw [coeff_add, coeff_eq_zero_of_degree_lt hlt, zero_add, coeff_X_pow_mul']
  simp

/-- Dividing a polynomial `f : R[X]` by `X ^ (j + 1)` agrees with the `j`-th Horner shift
`f.hornerShift j`. -/
theorem divByMonic_X_pow_succ_eq_hornerShift (f : R[X]) (j : ℕ) :
    f /ₘ X ^ (j + 1) = f.hornerShift j :=
  divByMonic_X_pow_eq_iterate_divX f (j + 1)

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- The bivariate difference quotient `(f.map C - C f) /ₘ (X - C X)` in `R[X][X]`. -/
noncomputable def bivarDiffQuot (f : R[X]) : R[X][X] := (f.map C - C f) /ₘ (X - C X)

/-- Unfolding lemma for `Polynomial.bivarDiffQuot`. -/
theorem bivarDiffQuot_def (f : R[X]) : f.bivarDiffQuot = (f.map C - C f) /ₘ (X - C X) := by rfl

/-- Exact division identity `(X - C X) * f.bivarDiffQuot = f.map C - C f` in `R[X][X]`. -/
theorem mul_bivarDiffQuot (f : R[X]) : (X - C X) * f.bivarDiffQuot = f.map C - C f := by
  have hdvd : X - C X ∣ f.map C - C f := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_map, eval_C, eval₂_C_X, sub_self]
  have hmod : (f.map C - C f) %ₘ (X - C X) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_sub_C X)).mpr hdvd
  have h := modByMonic_add_div (f.map C - C f) (X - C X)
  rwa [hmod, zero_add] at h

private theorem eq_bivarDiffQuot_of_mul_eq {f : R[X]} {Q : R[X][X]}
    (h : (X - C X) * Q = f.map C - C f) : Q = f.bivarDiffQuot := by
  rw [← mul_divByMonic_cancel_left Q (monic_X_sub_C X), h, bivarDiffQuot_def]

/-- The bivariate difference quotient of `0` is `0`. -/
@[simp]
theorem bivarDiffQuot_zero : (0 : R[X]).bivarDiffQuot = 0 := by
  symm; apply eq_bivarDiffQuot_of_mul_eq; simp

/-- Additivity of the bivariate difference quotient `Polynomial.bivarDiffQuot`. -/
theorem bivarDiffQuot_add (f g : R[X]) :
    (f + g).bivarDiffQuot = f.bivarDiffQuot + g.bivarDiffQuot := by
  symm; apply eq_bivarDiffQuot_of_mul_eq
  rw [mul_add, mul_bivarDiffQuot, mul_bivarDiffQuot, Polynomial.map_add, map_add]; ring

/-- `R`-scalar linearity of the bivariate difference quotient `Polynomial.bivarDiffQuot`. -/
theorem bivarDiffQuot_smul (r : R) (f : R[X]) :
    (r • f).bivarDiffQuot = r • f.bivarDiffQuot := by
  symm; apply eq_bivarDiffQuot_of_mul_eq
  have hr : r • f = C r * f := smul_eq_C_mul r
  have hrQ : r • f.bivarDiffQuot = C (C r) * f.bivarDiffQuot := by ext j k; simp
  rw [hr, hrQ, ← mul_assoc, mul_comm (X - C X) (C (C r)), mul_assoc, mul_bivarDiffQuot,
    Polynomial.map_mul, Polynomial.map_C, map_mul, mul_sub]

/-- Leibniz product rule `(p * q).bivarDiffQuot = p.map C * q.bivarDiffQuot + p.bivarDiffQuot * C q`
in `R[X][X]`. -/
theorem bivarDiffQuot_mul (p q : R[X]) :
    (p * q).bivarDiffQuot = p.map C * q.bivarDiffQuot + p.bivarDiffQuot * C q := by
  symm; apply eq_bivarDiffQuot_of_mul_eq
  calc (X - C X) * (p.map C * q.bivarDiffQuot + p.bivarDiffQuot * C q)
      = p.map C * ((X - C X) * q.bivarDiffQuot) + ((X - C X) * p.bivarDiffQuot) * C q := by ring
    _ = p.map C * (q.map C - C q) + (p.map C - C p) * C q := by
          rw [mul_bivarDiffQuot, mul_bivarDiffQuot]
    _ = (p * q).map C - C (p * q) := by rw [Polynomial.map_mul, map_mul]; ring

/-- Expansion `f.bivarDiffQuot = ∑ j ∈ Finset.range f.natDegree, C (f.hornerShift j) * X ^ j`. -/
theorem bivarDiffQuot_eq_sum (f : R[X]) :
    f.bivarDiffQuot = ∑ j ∈ Finset.range f.natDegree, C (f.hornerShift j) * X ^ j := by
  symm; apply eq_bivarDiffQuot_of_mul_eq
  refine AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun n ↦ ?_
  rw [sub_mul, coeff_sub, coeff_sub, coeff_map, coeff_C, Finset.mul_sum, Finset.mul_sum,
    finsetSum_coeff, finsetSum_coeff]
  have h1 : ∀ j, (X * (C (f.hornerShift j) * X ^ j)).coeff n =
      if n = j + 1 then f.hornerShift j else 0 := fun j ↦ by
    rw [← mul_assoc, mul_comm X (C _), mul_assoc, ← pow_succ', coeff_C_mul_X_pow]
  have h2 : ∀ j, (C X * (C (f.hornerShift j) * X ^ j)).coeff n =
      if n = j then X * f.hornerShift j else 0 := fun j ↦ by
    rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  simp_rw [h1, h2]
  cases n with
  | zero =>
    have hs1 : (∑ x ∈ Finset.range f.natDegree,
        if 0 = x + 1 then f.hornerShift x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ ite_eq_right (Nat.succ_ne_zero x).symm
    rw [hs1, zero_sub, ite_eq_left rfl, Finset.sum_ite_eq]
    by_cases hd : 0 < f.natDegree
    · rw [ite_eq_left (Finset.mem_range.mpr hd)]; linear_combination -(X_mul_hornerShift_zero_add f)
    · have hf0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos hd
      rw [ite_eq_right (Finset.mem_range.not.mpr hd), ← eq_C_of_natDegree_eq_zero hf0,
        sub_self, neg_zero]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), sub_zero]; simp_rw [Nat.succ_inj]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases hm : m < f.natDegree
    · rw [ite_eq_left (Finset.mem_range.mpr hm)]
      by_cases hm1 : m + 1 < f.natDegree
      · rw [ite_eq_left (Finset.mem_range.mpr hm1)]
        linear_combination -(X_mul_hornerShift_succ_add f m)
      · rw [ite_eq_right (Finset.mem_range.not.mpr hm1)]
        have hrec := X_mul_hornerShift_succ_add f m
        rw [hornerShift_eq_zero_of_le (not_lt.mp hm1), mul_zero, zero_add] at hrec
        linear_combination -hrec
    · rw [ite_eq_right (Finset.mem_range.not.mpr hm),
        ite_eq_right (Finset.mem_range.not.mpr (by omega)), sub_self,
        coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- The `j`-th coefficient of `f.bivarDiffQuot` equals the `j`-th Horner shift `f.hornerShift j`. -/
@[simp, grind =]
theorem coeff_bivarDiffQuot (f : R[X]) (j : ℕ) : f.bivarDiffQuot.coeff j = f.hornerShift j := by
  rw [bivarDiffQuot_eq_sum, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]
  by_cases hj : j < f.natDegree
  · exact ite_eq_left (Finset.mem_range.mpr hj)
  · rw [ite_eq_right (Finset.mem_range.not.mpr hj), hornerShift_eq_zero_of_le (not_lt.mp hj)]

/-- Diagonal specialization `f.bivarDiffQuot.eval X = f.derivative`. -/
theorem eval_bivarDiffQuot_X (f : R[X]) : f.bivarDiffQuot.eval X = f.derivative := by
  rw [bivarDiffQuot_def, eval_divByMonic_X_sub_C_self, derivative_sub, derivative_C, sub_zero,
    derivative_map, eval_map, eval₂_C_X]

end CommRing

end Polynomial

namespace AdjoinRoot

section HornerAndCasimir

variable {R : Type*} [CommRing R]

/-- The `j`-th Horner residue class `mk f (f.hornerShift j)` in `AdjoinRoot f`. -/
noncomputable def hornerClass (f : R[X]) (j : ℕ) : AdjoinRoot f := mk f (f.hornerShift j)

/-- Unfolding lemma for `AdjoinRoot.hornerClass`. -/
theorem hornerClass_def (f : R[X]) (j : ℕ) : hornerClass f j = mk f (f.hornerShift j) := by rfl

/-- Initial Horner quotient recurrence `root f * hornerClass f 0 = -of f (f.coeff 0)`. -/
theorem root_mul_hornerClass_zero (f : R[X]) :
    root f * hornerClass f 0 = -of f (f.coeff 0) := by
  have h := congrArg (mk f) f.X_mul_hornerShift_zero_add
  rw [map_add, map_mul, mk_X, mk_self, ← hornerClass_def] at h
  exact eq_neg_of_add_eq_zero_left (h : root f * hornerClass f 0 + of f (f.coeff 0) = 0)

/-- Step Horner quotient recurrence
`root f * hornerClass f (j + 1) = hornerClass f j - of f (f.coeff (j + 1))`. -/
theorem root_mul_hornerClass_succ (f : R[X]) (j : ℕ) :
    root f * hornerClass f (j + 1) = hornerClass f j - of f (f.coeff (j + 1)) := by
  have h := congrArg (mk f) (f.X_mul_hornerShift_succ_add j)
  rw [map_add, map_mul, mk_X, ← hornerClass_def, ← hornerClass_def] at h
  exact eq_sub_of_add_eq (h : root f * hornerClass f (j + 1) + of f (f.coeff (j + 1)) = _)

/-- For `j ≥ f.natDegree`, `hornerClass f j = 0`. -/
theorem hornerClass_eq_zero_of_le {f : R[X]} {j : ℕ} (hj : f.natDegree ≤ j) :
    hornerClass f j = 0 := by
  rw [hornerClass_def, Polynomial.hornerShift_eq_zero_of_le hj, map_zero]

/-- For monic `g` of positive natural degree, `hornerClass g (g.natDegree - 1) = 1`. -/
theorem _root_.Polynomial.Monic.hornerClass_pred {g : R[X]} (hg : g.Monic) (hd : 0 < g.natDegree) :
    hornerClass g (g.natDegree - 1) = 1 := by
  rw [hornerClass_def, hg.hornerShift_pred hd, map_one]

/-- The Horner root quotient `f.map (of f) /ₘ (X - C (root f))` in `(AdjoinRoot f)[X]`. -/
noncomputable def hornerQuotient (f : R[X]) : (AdjoinRoot f)[X] :=
  f.map (of f) /ₘ (X - C (root f))

/-- Unfolding lemma for `AdjoinRoot.hornerQuotient`. -/
theorem hornerQuotient_def (f : R[X]) :
    hornerQuotient f = f.map (of f) /ₘ (X - C (root f)) := by rfl

private theorem map_mk_bivarDiffQuot (f : R[X]) :
    f.bivarDiffQuot.map (mk f) = hornerQuotient f := by
  rw [Polynomial.bivarDiffQuot_def, map_divByMonic (mk f) (monic_X_sub_C X),
    Polynomial.map_sub, Polynomial.map_map, map_C, mk_self, map_zero, sub_zero,
    Polynomial.map_sub, map_X, map_C, mk_X, hornerQuotient_def]
  rfl

/-- Exact Horner factorization `(X - C (root f)) * hornerQuotient f = f.map (of f)`. -/
theorem mul_hornerQuotient (f : R[X]) :
    (X - C (root f)) * hornerQuotient f = f.map (of f) := by
  simpa [← map_mk_bivarDiffQuot, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_map, AdjoinRoot.of] using congrArg (Polynomial.map (mk f)) f.mul_bivarDiffQuot

/-- The `j`-th coefficient of `hornerQuotient f` equals `hornerClass f j`. -/
@[simp, grind =]
theorem coeff_hornerQuotient (f : R[X]) (j : ℕ) :
    (hornerQuotient f).coeff j = hornerClass f j := by
  rw [← map_mk_bivarDiffQuot, coeff_map, coeff_bivarDiffQuot, hornerClass_def]

/-- Contraction identity
`∑ j ∈ Finset.range f.natDegree, root f ^ j * hornerClass f j = mk f f.derivative`. -/
theorem sum_root_pow_mul_hornerClass (f : R[X]) :
    ∑ j ∈ Finset.range f.natDegree, root f ^ j * hornerClass f j = mk f f.derivative := by
  have hev : (evalRingHom (X : R[X])) f.bivarDiffQuot = f.derivative := f.eval_bivarDiffQuot_X
  rw [← hev, f.bivarDiffQuot_eq_sum, map_sum, map_sum]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, mk_X,
    mul_comm, hornerClass_def]

/-- Evaluating `hornerQuotient f` at `root f` yields `mk f f.derivative`. -/
theorem eval_hornerQuotient_root (f : R[X]) :
    (hornerQuotient f).eval (root f) = mk f f.derivative := by
  rw [hornerQuotient_def, eval_divByMonic_X_sub_C_self, derivative_map, eval_map]
  exact aeval_eq f.derivative

/-! ### 2. Monogenic Casimir element and non-monic separability idempotents -/

/-- Canonical `R`-algebra homomorphism `R[X][X] →ₐ[R] AdjoinRoot f ⊗[R] AdjoinRoot f` sending
coefficient polynomials `C p` to `mk f p ⊗ₜ 1` and the outer indeterminate `X` to `1 ⊗ₜ root f`. -/
noncomputable def bivarToTensorAlgHom (f : R[X]) :
    R[X][X] →ₐ[R] AdjoinRoot f ⊗[R] AdjoinRoot f :=
  Polynomial.eval₂AlgHom (Algebra.TensorProduct.includeLeft.comp (mkₐ f))
    (1 ⊗ₜ[R] root f) fun _ ↦ Commute.all _ _

/-- Unfolding lemma for `AdjoinRoot.bivarToTensorAlgHom`. -/
theorem bivarToTensorAlgHom_def (f : R[X]) :
    bivarToTensorAlgHom f =
      Polynomial.eval₂AlgHom (Algebra.TensorProduct.includeLeft.comp (mkₐ f))
        (1 ⊗ₜ[R] root f) fun _ ↦ Commute.all _ _ := by rfl

/-- `bivarToTensorAlgHom f` sends a coefficient polynomial `C p` to `mk f p ⊗ₜ 1`. -/
@[simp, grind =]
theorem bivarToTensorAlgHom_C (f p : R[X]) :
    bivarToTensorAlgHom f (C p) = mk f p ⊗ₜ[R] 1 := by simp [bivarToTensorAlgHom_def]

/-- `bivarToTensorAlgHom f` sends the outer indeterminate `X` to `1 ⊗ₜ root f`. -/
@[simp, grind =]
theorem bivarToTensorAlgHom_X (f : R[X]) :
    bivarToTensorAlgHom f X = 1 ⊗ₜ[R] root f := by simp [bivarToTensorAlgHom_def]

/-- The monogenic Casimir element `bivarToTensorAlgHom f f.bivarDiffQuot` in
`AdjoinRoot f ⊗[R] AdjoinRoot f`. -/
noncomputable def casimirElem (f : R[X]) : AdjoinRoot f ⊗[R] AdjoinRoot f :=
  bivarToTensorAlgHom f f.bivarDiffQuot

/-- Unfolding lemma for `AdjoinRoot.casimirElem`. -/
theorem casimirElem_def (f : R[X]) : casimirElem f = bivarToTensorAlgHom f f.bivarDiffQuot := by rfl

/-- Left Horner expansion `casimirElem f = ∑ j < deg f, hornerClass f j ⊗ₜ root f ^ j`. -/
theorem casimirElem_eq_sum_hornerClass_tmul_root_pow (f : R[X]) :
    casimirElem f = ∑ j ∈ Finset.range f.natDegree, hornerClass f j ⊗ₜ[R] (root f ^ j) := by
  rw [casimirElem_def, f.bivarDiffQuot_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, bivarToTensorAlgHom_C, bivarToTensorAlgHom_X,
    Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, hornerClass_def]

/-- Tensor-flip symmetry `Algebra.TensorProduct.comm R _ _ (casimirElem f) = casimirElem f`. -/
@[simp, grind =]
theorem comm_casimirElem (f : R[X]) :
    Algebra.TensorProduct.comm R (AdjoinRoot f) (AdjoinRoot f) (casimirElem f) = casimirElem f := by
  let σ : R[X][X] →ₐ[R] R[X][X] :=
    Polynomial.eval₂AlgHom (Polynomial.aeval (X : R[X][X])) (C X) fun _ ↦ Commute.all _ _
  have hσ_C (p : R[X]) : σ (C p) = p.map C := by
    have hev (q : R[X]) : σ (C q) = Polynomial.aeval (X : R[X][X]) q := by simp [σ]
    rw [hev]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      rfl
  have hσ_X : σ X = C X := by simp [σ]
  have hσ_map (p : R[X]) : σ (p.map C) = C p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, map_mul, map_pow, hσ_C, Polynomial.map_C, hσ_X, ← map_pow, ← map_mul]
  have hσ_diff : σ f.bivarDiffQuot = f.bivarDiffQuot := by
    apply Polynomial.eq_bivarDiffQuot_of_mul_eq
    have hmul := congrArg σ f.mul_bivarDiffQuot
    rw [map_mul, map_sub, hσ_X, hσ_C X, Polynomial.map_X, map_sub, hσ_map f, hσ_C f] at hmul
    linear_combination -hmul
  have hcomm : (Algebra.TensorProduct.comm R (AdjoinRoot f) (AdjoinRoot f)).toAlgHom.comp
      (bivarToTensorAlgHom f) = (bivarToTensorAlgHom f).comp σ := by
    apply Polynomial.algHom_ext'
    · exact Polynomial.algHom_ext (by simp [σ, hσ_C])
    · simp [σ, hσ_X]
  rw [casimirElem_def]
  exact (DFunLike.congr_fun hcomm f.bivarDiffQuot).trans (by rw [AlgHom.comp_apply, hσ_diff])

/-- Right Horner expansion `casimirElem f = ∑ j < deg f, root f ^ j ⊗ₜ hornerClass f j`. -/
theorem casimirElem_eq_sum_root_pow_tmul_hornerClass (f : R[X]) :
    casimirElem f = ∑ j ∈ Finset.range f.natDegree, (root f ^ j) ⊗ₜ[R] hornerClass f j := by
  rw [← comm_casimirElem f, casimirElem_eq_sum_hornerClass_tmul_root_pow, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Algebra.TensorProduct.comm_tmul _ _ _

/-- Casimir bimodule intertwining `(s ⊗ₜ 1) * casimirElem f = (1 ⊗ₜ s) * casimirElem f`. -/
theorem tmul_one_mul_casimirElem (f : R[X]) (s : AdjoinRoot f) :
    (s ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f =
      ((1 : AdjoinRoot f) ⊗ₜ[R] s) * casimirElem f := by
  have hmap (p : R[X]) : bivarToTensorAlgHom f (p.map C) = 1 ⊗ₜ[R] mk f p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add, TensorProduct.tmul_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, map_mul, map_pow, bivarToTensorAlgHom_C, bivarToTensorAlgHom_X, mk_C,
        Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← algebraMap_eq, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        map_mul, map_pow, mk_C, mk_X, ← algebraMap_eq, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
  have hroot : (root f ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f =
      ((1 : AdjoinRoot f) ⊗ₜ[R] root f) * casimirElem f := by
    have h := congrArg (bivarToTensorAlgHom f) f.mul_bivarDiffQuot
    rw [map_mul, map_sub, bivarToTensorAlgHom_X, bivarToTensorAlgHom_C, mk_X,
      map_sub, hmap f, bivarToTensorAlgHom_C, mk_self, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, sub_zero, ← casimirElem_def, sub_mul, sub_eq_zero] at h
    exact h.symm
  have hpow (n : ℕ) : ((root f ^ n) ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f =
      ((1 : AdjoinRoot f) ⊗ₜ[R] (root f ^ n)) * casimirElem f := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc ((root f ^ (n + 1)) ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f
          = (root f ⊗ₜ[R] (1 : AdjoinRoot f)) * (((root f ^ n) ⊗ₜ[R] 1) * casimirElem f) := by
              rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_succ']
        _ = ((1 : AdjoinRoot f) ⊗ₜ[R] (root f ^ n)) *
              ((root f ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f) := by
              rw [ih, ← mul_assoc, mul_comm (root f ⊗ₜ[R] (1 : AdjoinRoot f)), mul_assoc]
        _ = ((1 : AdjoinRoot f) ⊗ₜ[R] (root f ^ (n + 1))) * casimirElem f := by
              rw [hroot, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
  obtain ⟨p, rfl⟩ := mk_surjective s
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, TensorProduct.add_tmul, add_mul, TensorProduct.tmul_add, add_mul, hp, hq]
  | monomial n a =>
    have hl : (mk f (monomial n a) ⊗ₜ[R] (1 : AdjoinRoot f)) =
        a • ((root f ^ n) ⊗ₜ[R] (1 : AdjoinRoot f)) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mk_C, mk_X, ← algebraMap_eq,
        ← Algebra.smul_def, TensorProduct.smul_tmul']
    have hr : ((1 : AdjoinRoot f) ⊗ₜ[R] mk f (monomial n a)) =
        a • ((1 : AdjoinRoot f) ⊗ₜ[R] (root f ^ n)) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mk_C, mk_X, ← algebraMap_eq,
        ← Algebra.smul_def, TensorProduct.tmul_smul]
    rw [hl, hr, smul_mul_assoc, smul_mul_assoc, hpow n]

/-- Diagonal contraction `Algebra.TensorProduct.lmul' R (casimirElem f) = mk f f.derivative`. -/
@[simp, grind =]
theorem lmul'_casimirElem (f : R[X]) :
    Algebra.TensorProduct.lmul' R (casimirElem f) = mk f f.derivative := by
  rw [casimirElem_eq_sum_root_pow_tmul_hornerClass, map_sum, ← sum_root_pow_mul_hornerClass]
  exact Finset.sum_congr rfl fun j _ ↦ Algebra.TensorProduct.lmul'_apply_tmul _ _

/-- When `u : (AdjoinRoot f)ˣ` represents `mk f f.derivative`, `((↑u⁻¹) ⊗ₜ 1) * casimirElem f`
is a separability idempotent of `AdjoinRoot f` over `R`. -/
theorem isSeparabilityIdempotent_inv_derivative_mul_casimirElem {f : R[X]} (u : (AdjoinRoot f)ˣ)
    (hu : (u : AdjoinRoot f) = mk f f.derivative) :
    Algebra.IsSeparabilityIdempotent R
      (((↑u⁻¹ : AdjoinRoot f) ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f) := by
  rw [Algebra.isSeparabilityIdempotent_iff]
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [map_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, lmul'_casimirElem, ← hu,
      Units.inv_mul]
  · calc (s ⊗ₜ[R] (1 : AdjoinRoot f)) *
          (((↑u⁻¹ : AdjoinRoot f) ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f)
        = ((↑u⁻¹ : AdjoinRoot f) ⊗ₜ[R] (1 : AdjoinRoot f)) *
            ((s ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f) := by
            rw [← mul_assoc, mul_comm (s ⊗ₜ[R] (1 : AdjoinRoot f)), mul_assoc]
      _ = ((1 : AdjoinRoot f) ⊗ₜ[R] s) *
            (((↑u⁻¹ : AdjoinRoot f) ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f) := by
            rw [tmul_one_mul_casimirElem, ← mul_assoc,
              mul_comm ((↑u⁻¹ : AdjoinRoot f) ⊗ₜ[R] (1 : AdjoinRoot f)), mul_assoc]

/-- **Non-monic separability characterization**: for any polynomial `f : R[X]` over a commutative
ring `R`, `AdjoinRoot f` is a separable `R`-algebra if and only if `f` is separable in `R[X]`. -/
@[simp]
theorem isSeparableAlgebra_iff_separable {f : R[X]} :
    Algebra.IsSeparableAlgebra R (AdjoinRoot f) ↔ f.Separable := by
  refine ⟨fun _ ↦ Polynomial.separable_iff_isUnit_mk_derivative.mpr
    f.isUnit_mk_derivative_of_formallyUnramified_adjoinRoot, fun hs ↦ ?_⟩
  obtain ⟨u, hu⟩ := Polynomial.separable_iff_isUnit_mk_derivative.mp hs
  exact (Algebra.isSeparableAlgebra_iff R (AdjoinRoot f)).mpr
    ⟨_, isSeparabilityIdempotent_inv_derivative_mul_casimirElem u hu⟩

/-- When `f : R[X]` is separable with `u : (AdjoinRoot f)ˣ` equal to `mk f f.derivative`, the
unique separability idempotent of `AdjoinRoot f` over `R` equals `((↑u⁻¹) ⊗ₜ 1) * casimirElem f`. -/
theorem separabilityIdempotent_eq_inv_derivative_mul_casimirElem {f : R[X]} (hs : f.Separable)
    (u : (AdjoinRoot f)ˣ) (hu : (u : AdjoinRoot f) = mk f f.derivative) :
    have := isSeparableAlgebra_iff_separable.mpr hs
    Algebra.separabilityIdempotent R (AdjoinRoot f) =
      ((↑u⁻¹ : AdjoinRoot f) ⊗ₜ[R] (1 : AdjoinRoot f)) * casimirElem f := by
  let _ := isSeparableAlgebra_iff_separable.mpr hs
  exact (isSeparabilityIdempotent_inv_derivative_mul_casimirElem u
    hu).eq_separabilityIdempotent.symm

end HornerAndCasimir

/-! ### 3. Horner Frobenius dual basis, Euler's trace formula, and Newton's identities -/

section MonicFrobeniusAndEuler

variable {R : Type*} [CommRing R] {g : R[X]}

/-- **Horner Frobenius biorthogonality**: for monic `g : R[X]` and `i, j < g.natDegree`,
`lastCoeff hg (root g ^ i * hornerClass g j)` equals `1` if `i = j` and `0` otherwise. -/
@[simp]
theorem lastCoeff_root_pow_mul_hornerClass (hg : g.Monic) {i j : ℕ}
    (hi : i < g.natDegree) (hj : j < g.natDegree) :
    lastCoeff hg (root g ^ i * hornerClass g j) = if i = j then (1 : R) else 0 := by
  nontriviality R
  rcases le_or_gt i j with hij | hij
  · have hm : (X ^ i * g.hornerShift j).Monic := (monic_X_pow i).mul (hg.hornerShift hj)
    have hdeg : (X ^ i * g.hornerShift j).natDegree = i + (g.natDegree - 1 - j) := by
      rw [(monic_X_pow i).natDegree_mul (hg.hornerShift hj), natDegree_X_pow,
        hg.natDegree_hornerShift hj]
    have hlt : (X ^ i * g.hornerShift j).degree < g.degree := by
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hg.ne_zero]
      exact_mod_cast (by omega : (X ^ i * g.hornerShift j).natDegree < g.natDegree)
    rw [hornerClass_def, ← mk_X, ← map_pow, ← map_mul, lastCoeff_mk,
      (modByMonic_eq_self_iff hg).mpr hlt, coeff_X_pow_mul', ite_eq_left (by omega)]
    by_cases heq : i = j
    · subst heq
      rw [ite_eq_left rfl, ← hg.natDegree_hornerShift hj, (hg.hornerShift hj).coeff_natDegree]
    · rw [ite_eq_right heq]
      exact coeff_eq_zero_of_natDegree_lt (by rw [hg.natDegree_hornerShift hj]; omega)
  · rw [ite_eq_right (ne_of_gt hij)]
    induction j generalizing i with
    | zero =>
      cases i with
      | zero => omega
      | succ m =>
        rw [pow_succ, mul_assoc, root_mul_hornerClass_zero, mul_neg, map_neg,
          ← algebraMap_eq, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
          lastCoeff_root_pow hg (by omega), ite_eq_right (by omega), smul_zero, neg_zero]
    | succ j ih =>
      cases i with
      | zero => omega
      | succ m =>
        rw [pow_succ, mul_assoc, root_mul_hornerClass_succ, mul_sub, map_sub,
          ih (by omega) (by omega) (by omega), ← algebraMap_eq, ← Algebra.commutes,
          ← Algebra.smul_def, map_smul, lastCoeff_root_pow hg (by omega), ite_eq_right (by omega),
          smul_zero, sub_zero]

/-- Power-basis coordinate extraction via Horner pairing:
`(powerBasis' hg).basis.repr x j = lastCoeff hg (x * hornerClass g j)`. -/
theorem powerBasis'_repr_eq_lastCoeff_mul_hornerClass (hg : g.Monic)
    (x : AdjoinRoot g) (j : Fin (powerBasis' hg).dim) :
    (powerBasis' hg).basis.repr x j = lastCoeff hg (x * hornerClass g j) := by
  have hlt (k : Fin (powerBasis' hg).dim) : (k : ℕ) < g.natDegree := by
    simpa [powerBasis'_dim] using k.is_lt
  conv_rhs => rw [← (powerBasis' hg).basis.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  have hterm (i : Fin (powerBasis' hg).dim) :
      lastCoeff hg
        (((powerBasis' hg).basis.repr x i • (powerBasis' hg).basis i) * hornerClass g j) =
        if i = j then (powerBasis' hg).basis.repr x i else 0 := by
    rw [smul_mul_assoc, map_smul, PowerBasis.basis_eq_pow, powerBasis'_gen,
      lastCoeff_root_pow_mul_hornerClass hg (hlt i) (hlt j), smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hij (Fin.ext h)]
  simp_rw [hterm]; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]

/-- Dual basis expansion
`∑ j : Fin g.natDegree, lastCoeff hg (x * root g ^ j) • hornerClass g j = x`. -/
theorem sum_lastCoeff_mul_root_pow_smul_hornerClass (hg : g.Monic) (x : AdjoinRoot g) :
    ∑ j : Fin g.natDegree, lastCoeff hg (x * root g ^ (j : ℕ)) • hornerClass g j = x := by
  refine (isSymmetricFrobeniusFunctional_lastCoeff
    hg).isFrobeniusFunctional.eq_of_forall_apply_mul_eq fun b ↦ ?_
  conv_lhs => rw [← (powerBasis' hg).basis.sum_repr b]
  conv_rhs => rw [← (powerBasis' hg).basis.sum_repr b]
  rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < g.natDegree := by simpa [powerBasis'_dim] using i.is_lt
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, PowerBasis.basis_eq_pow, powerBasis'_gen,
    Finset.mul_sum, map_sum]
  congr 1; let i' : Fin g.natDegree := ⟨i, hi⟩
  have hterm (j : Fin g.natDegree) :
      lastCoeff hg (root g ^ (i : ℕ) * (lastCoeff hg (x * root g ^ (j : ℕ)) • hornerClass g j)) =
        if i' = j then lastCoeff hg (x * root g ^ (j : ℕ)) else 0 := by
    rw [mul_smul_comm, map_smul, lastCoeff_root_pow_mul_hornerClass hg hi j.is_lt,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hij : i' = j
    · subst hij; simp [i']
    · simp [hij, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hij (Fin.ext h)]
  simp_rw [hterm]; rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i'), mul_comm]

/-- The Horner `R`-basis `(hornerClass g j)_{j < g.natDegree}` of `AdjoinRoot g`, dual to the
power basis under `AdjoinRoot.lastCoeff hg`. -/
noncomputable def hornerBasis (hg : g.Monic) :
    Module.Basis (Fin g.natDegree) R (AdjoinRoot g) :=
  Module.Basis.ofEquivFun
    { toFun := fun x j ↦ lastCoeff hg (x * root g ^ (j : ℕ))
      invFun := fun c ↦ ∑ j : Fin g.natDegree, c j • hornerClass g j
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_mul_assoc]
      left_inv := sum_lastCoeff_mul_root_pow_smul_hornerClass hg
      right_inv := fun c ↦ funext fun i ↦ by
        simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, mul_comm (hornerClass g _),
          lastCoeff_root_pow_mul_hornerClass hg i.is_lt (Fin.is_lt _), smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        have hite (j : Fin g.natDegree) :
            (if (i : ℕ) = (j : ℕ) then c j else 0) = if j = i then c j else 0 := by
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hij (Fin.ext h.symm)]
        simp_rw [hite]; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)] }

/-- The `j`-th element of `hornerBasis hg` is `hornerClass g j`. -/
@[simp, grind =]
theorem hornerBasis_apply (hg : g.Monic) (j : Fin g.natDegree) :
    hornerBasis hg j = hornerClass g j := by
  simp only [hornerBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro _ _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- The `j`-th coordinate of `x` in `hornerBasis hg` is `lastCoeff hg (x * root g ^ (j : ℕ))`. -/
@[simp, grind =]
theorem hornerBasis_repr_apply (hg : g.Monic) (x : AdjoinRoot g) (j : Fin g.natDegree) :
    (hornerBasis hg).repr x j = lastCoeff hg (x * root g ^ (j : ℕ)) := by rfl

/-- Canonical `R`-linear Frobenius self-duality isomorphism
`AdjoinRoot g ≃ₗ[R] Module.Dual R (AdjoinRoot g)` sending `x` to `y ↦ lastCoeff hg (x * y)`. -/
noncomputable def frobeniusDualEquiv (hg : g.Monic) :
    AdjoinRoot g ≃ₗ[R] Module.Dual R (AdjoinRoot g) where
  toFun x := (LinearMap.mul R (AdjoinRoot g)).compr₂ (lastCoeff hg) x
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  invFun φ := ∑ j : Fin g.natDegree, φ (root g ^ (j : ℕ)) • hornerClass g j
  left_inv := sum_lastCoeff_mul_root_pow_smul_hornerClass hg
  right_inv φ := LinearMap.ext fun y ↦ by
    conv_rhs => rw [← (powerBasis' hg).basis.sum_repr y]
    rw [LinearMap.compr₂_apply, LinearMap.mul_apply', Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_nbij (fun j ↦ finCongr (powerBasis'_dim hg).symm j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ (finCongr _).injective h)
      (fun i _ ↦ ⟨finCongr (powerBasis'_dim hg) i, Finset.mem_coe.mpr (Finset.mem_univ _),
        by simp⟩) fun j _ ↦ ?_
    rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      PowerBasis.basis_eq_pow, powerBasis'_gen, mul_comm (hornerClass g _) y,
      powerBasis'_repr_eq_lastCoeff_mul_hornerClass hg y (finCongr (powerBasis'_dim hg).symm j),
      finCongr_apply, Fin.val_cast, mul_comm]

/-- Unfolding lemma for `AdjoinRoot.frobeniusDualEquiv`. -/
theorem frobeniusDualEquiv_def (hg : g.Monic) (x : AdjoinRoot g) :
    frobeniusDualEquiv hg x = (LinearMap.mul R (AdjoinRoot g)).compr₂ (lastCoeff hg) x := by rfl

/-- Evaluation formula `frobeniusDualEquiv hg x y = lastCoeff hg (x * y)`. -/
@[simp, grind =]
theorem frobeniusDualEquiv_apply (hg : g.Monic) (x y : AdjoinRoot g) :
    frobeniusDualEquiv hg x y = lastCoeff hg (x * y) := by rfl

/-- Explicit inverse formula for `(frobeniusDualEquiv hg).symm` in terms of `hornerClass g`. -/
@[simp, grind =]
theorem frobeniusDualEquiv_symm_apply (hg : g.Monic) (φ : Module.Dual R (AdjoinRoot g)) :
    (frobeniusDualEquiv hg).symm φ =
      ∑ j : Fin g.natDegree, φ (root g ^ (j : ℕ)) • hornerClass g j := by rfl

/-- `frobeniusDualEquiv hg` sends `hornerClass g j` to `(powerBasis' hg).basis.coord j`. -/
@[simp]
theorem frobeniusDualEquiv_hornerClass (hg : g.Monic) (j : Fin (powerBasis' hg).dim) :
    frobeniusDualEquiv hg (hornerClass g j) = (powerBasis' hg).basis.coord j := by
  ext x
  rw [frobeniusDualEquiv_apply, mul_comm, Module.Basis.coord_apply,
    powerBasis'_repr_eq_lastCoeff_mul_hornerClass]

/-- **Characteristic-free Euler trace identity**: for any monic polynomial `g : R[X]` over a
commutative ring `R` and any `x : AdjoinRoot g`,
`Algebra.trace R (AdjoinRoot g) x = lastCoeff hg (mk g g.derivative * x)`. -/
theorem trace_eq_lastCoeff_derivative_mul (hg : g.Monic) (x : AdjoinRoot g) :
    Algebra.trace R (AdjoinRoot g) x = lastCoeff hg (mk g g.derivative * x) := by
  rw [Algebra.trace_eq_matrix_trace (powerBasis' hg).basis, Matrix.trace]
  simp_rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    powerBasis'_repr_eq_lastCoeff_mul_hornerClass hg, PowerBasis.basis_eq_pow, powerBasis'_gen,
    mul_assoc]
  rw [← map_sum, ← Finset.mul_sum, mul_comm (mk g g.derivative) x, ← sum_root_pow_mul_hornerClass g]
  congr 2; rw [← Fin.sum_univ_eq_sum_range (fun j ↦ root g ^ j * hornerClass g j) g.natDegree]
  exact Finset.sum_nbij (fun i ↦ finCongr (powerBasis'_dim hg) i)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ (finCongr _).injective h)
    (fun j _ ↦ ⟨finCongr (powerBasis'_dim hg).symm j, Finset.mem_coe.mpr (Finset.mem_univ _),
      by simp⟩) fun _ _ ↦ by simp

/-- The trace bilinear form on `AdjoinRoot g` is obtained from the Frobenius pairing of
`lastCoeff hg` via multiplication by `mk g g.derivative`. -/
theorem traceForm_apply_eq_lastCoeff_derivative_mul (hg : g.Monic) (x y : AdjoinRoot g) :
    Algebra.traceForm R (AdjoinRoot g) x y = lastCoeff hg (mk g g.derivative * x * y) := by
  rw [Algebra.traceForm_apply, trace_eq_lastCoeff_derivative_mul hg, mul_assoc]

/-- When `g : R[X]` is monic and separable with `u : (AdjoinRoot g)ˣ` representing
`mk g g.derivative`, the étale trace-dual basis to `(powerBasis' hg).basis` is explicitly
`j ↦ ↑u⁻¹ * hornerClass g j`. -/
theorem etaleTraceDualBasis_powerBasis'_apply (hg : g.Monic) (hs : g.Separable)
    (u : (AdjoinRoot g)ˣ) (hu : (u : AdjoinRoot g) = mk g g.derivative)
    (j : Fin (powerBasis' hg).dim) :
    have := hg.isStandardEtale_adjoinRoot hs
    (powerBasis' hg).basis.etaleTraceDualBasis j = (↑u⁻¹ : AdjoinRoot g) * hornerClass g j := by
  let _ := hg.isStandardEtale_adjoinRoot hs
  have hlt (k : Fin (powerBasis' hg).dim) : (k : ℕ) < g.natDegree := by
    simpa [powerBasis'_dim] using k.is_lt
  apply (powerBasis' hg).basis.etaleTraceDualBasis.repr.injective; ext i
  rw [Module.Basis.repr_self, Finsupp.single_apply, Module.Basis.etaleTraceDualBasis_repr_apply,
    PowerBasis.basis_eq_pow, powerBasis'_gen, trace_eq_lastCoeff_derivative_mul hg, ← hu]
  have hmul : (u : AdjoinRoot g) * (((↑u⁻¹ : AdjoinRoot g) * hornerClass g j) * root g ^ (i : ℕ)) =
      root g ^ (i : ℕ) * hornerClass g j := by
    calc (u : AdjoinRoot g) * (((↑u⁻¹ : AdjoinRoot g) * hornerClass g j) * root g ^ (i : ℕ))
        = ((u : AdjoinRoot g) * (↑u⁻¹ : AdjoinRoot g)) * (root g ^ (i : ℕ) * hornerClass g j) := by
            ring
      _ = root g ^ (i : ℕ) * hornerClass g j := by rw [Units.mul_inv, one_mul]
  rw [hmul, lastCoeff_root_pow_mul_hornerClass hg (hlt i) (hlt j)]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hij (Fin.ext h.symm)]

/-- For monic `g : R[X]`, `Algebra.trace R (AdjoinRoot g) 1 = (g.natDegree : R)`. -/
@[simp]
theorem trace_one (hg : g.Monic) : Algebra.trace R (AdjoinRoot g) 1 = (g.natDegree : R) := by
  simpa [powerBasis'_dim] using Algebra.trace_algebraMap_of_basis (powerBasis' hg).basis 1

/-- Trace of the `j`-th Horner class (`j < g.natDegree`) in `AdjoinRoot g`:
`Algebra.trace R (AdjoinRoot g) (hornerClass g j) = (j + 1) * g.coeff (j + 1)`. -/
theorem trace_hornerClass (hg : g.Monic) {j : ℕ} (hj : j < g.natDegree) :
    Algebra.trace R (AdjoinRoot g) (hornerClass g j) = ((j + 1 : ℕ) : R) * g.coeff (j + 1) := by
  nontriviality R
  let j' : Fin (powerBasis' hg).dim := ⟨j, by simpa [powerBasis'_dim] using hj⟩
  rw [trace_eq_lastCoeff_derivative_mul hg,
    ← powerBasis'_repr_eq_lastCoeff_mul_hornerClass hg (mk g g.derivative) j']
  change (modByMonicHom hg (mk g g.derivative)).coeff j = _
  rw [modByMonicHom_mk, (modByMonic_eq_self_iff hg).mpr (degree_derivative_lt hg.ne_zero),
    coeff_derivative, mul_comm, Nat.cast_add, Nat.cast_one]

/-- Linear recurrence for power-sum traces `Algebra.trace R (AdjoinRoot g) (root g ^ n)` at
`n ≥ g.natDegree`. -/
theorem trace_root_pow_recurrence (hg : g.Monic) {n : ℕ} (hn : g.natDegree ≤ n) :
    Algebra.trace R (AdjoinRoot g) (root g ^ n) +
      ∑ s ∈ Finset.range g.natDegree,
        g.coeff s * Algebra.trace R (AdjoinRoot g) (root g ^ (n - g.natDegree + s)) = 0 := by
  have hg_sum : g = X ^ g.natDegree + ∑ s ∈ Finset.range g.natDegree, C (g.coeff s) * X ^ s := by
    conv_lhs => rw [g.as_sum_range' (g.natDegree + 1) (Nat.lt_succ_self _)]
    rw [Finset.sum_range_succ, add_comm]; simp_rw [← C_mul_X_pow_eq_monomial]
    rw [hg.coeff_natDegree, map_one, one_mul]
  have hroot0 : root g ^ g.natDegree +
      ∑ s ∈ Finset.range g.natDegree, g.coeff s • root g ^ s = 0 := by
    have h0 : mk g (X ^ g.natDegree + ∑ s ∈ Finset.range g.natDegree, C (g.coeff s) * X ^ s) = 0 :=
      hg_sum ▸ mk_self
    rw [map_add, map_pow, mk_X, map_sum] at h0; convert h0 using 2
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, map_pow, mk_C, mk_X, ← algebraMap_eq, Algebra.smul_def]
  have hmul := congrArg (fun z ↦ root g ^ (n - g.natDegree) * z) hroot0
  rw [mul_zero, mul_add, ← pow_add, Nat.sub_add_cancel hn, Finset.mul_sum] at hmul
  have htr := congrArg (Algebra.trace R (AdjoinRoot g)) hmul
  rw [map_zero, map_add, map_sum] at htr; convert htr using 2
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [mul_smul_comm, ← pow_add, map_smul, smul_eq_mul]

/-- **Newton's power-sum trace identity**: for monic `g : R[X]` and `1 ≤ k ≤ g.natDegree`,
`Tr(θ^k) + ∑_{1 ≤ m < k} g_{d - m} Tr(θ^{k - m}) + k g_{d - k} = 0`. -/
theorem newton_trace_root_pow (hg : g.Monic) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ g.natDegree) :
    Algebra.trace R (AdjoinRoot g) (root g ^ k) +
      (∑ m ∈ Finset.Ico 1 k,
        g.coeff (g.natDegree - m) * Algebra.trace R (AdjoinRoot g) (root g ^ (k - m))) +
      (k : R) * g.coeff (g.natDegree - k) = 0 := by
  rcases eq_or_lt_of_le hkd with hkeq | hklt
  · subst hkeq
    have hrec := trace_root_pow_recurrence hg le_rfl
    simp only [Nat.sub_self, zero_add] at hrec
    rw [Finset.sum_range_eq_add_Ico _ hk1, pow_zero, trace_one hg, mul_comm (g.coeff 0)] at hrec
    rw [Nat.sub_self]
    have hbij : ∑ m ∈ Finset.Ico 1 g.natDegree,
        g.coeff (g.natDegree - m) * Algebra.trace R (AdjoinRoot g) (root g ^ (g.natDegree - m)) =
      ∑ s ∈ Finset.Ico 1 g.natDegree,
        g.coeff s * Algebra.trace R (AdjoinRoot g) (root g ^ s) :=
      Finset.sum_nbij (fun m ↦ g.natDegree - m)
        (fun m hm ↦ by simp only [Finset.mem_Ico] at hm ⊢; omega)
        (fun m₁ hm₁ m₂ hm₂ heq ↦ by
          dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂; omega)
        (fun s hs ↦ by
          simp only [Finset.mem_coe, Finset.mem_Ico] at hs
          exact ⟨g.natDegree - s, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
            by dsimp only; omega⟩)
        fun _ _ ↦ rfl
    rw [hbij]; linear_combination hrec
  · have hj : g.natDegree - 1 - k < g.natDegree := by omega
    have hhs := congrArg (Algebra.trace R (AdjoinRoot g) ∘ mk g)
      (g.hornerShift_eq_sum_Icc (g.natDegree - 1 - k))
    rw [Function.comp_apply, ← hornerClass_def, trace_hornerClass hg hj,
      show g.natDegree - 1 - k + 1 = g.natDegree - k by omega,
      Function.comp_apply, map_sum, map_sum] at hhs
    have hrhs : (∑ x ∈ Finset.Icc (g.natDegree - k) g.natDegree,
        Algebra.trace R (AdjoinRoot g) (mk g (C (g.coeff x) * X ^ (x - (g.natDegree - k))))) =
      ∑ m ∈ Finset.Icc 0 k,
        g.coeff (g.natDegree - m) * Algebra.trace R (AdjoinRoot g) (root g ^ (k - m)) :=
      Finset.sum_nbij (fun x ↦ g.natDegree - x)
        (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂; omega)
        (fun m hm ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm
          exact ⟨g.natDegree - m,
            Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
        fun x hx ↦ by
          simp only [Finset.mem_Icc] at hx
          rw [show g.natDegree - (g.natDegree - x) = x by omega,
            show x - (g.natDegree - k) = k - (g.natDegree - x) by omega,
            map_mul, map_pow, mk_C, mk_X, ← algebraMap_eq, ← Algebra.smul_def, map_smul,
            smul_eq_mul]
    rw [hrhs] at hhs
    have hsplit0 : Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplitk : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit0, Finset.sum_insert (by simp), Nat.sub_zero, Nat.sub_zero, hg.coeff_natDegree,
      one_mul, hsplitk, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, trace_one hg,
      Nat.cast_sub hkd] at hhs
    linear_combination hhs.symm

/-- For monic `g : R[X]` of positive degree,
`Algebra.trace R (AdjoinRoot g) (root g) = -g.coeff (g.natDegree - 1)`. -/
theorem trace_root (hg : g.Monic) (hd : 0 < g.natDegree) :
    Algebra.trace R (AdjoinRoot g) (root g) = -g.coeff (g.natDegree - 1) := by
  have hn := newton_trace_root_pow hg le_rfl hd
  simp only [pow_one, Finset.Ico_self, Finset.sum_empty, add_zero, Nat.cast_one, one_mul] at hn
  exact eq_neg_of_add_eq_zero_left hn

end MonicFrobeniusAndEuler

/-! ### 4. Concrete separation witnesses over `ℤ` and `ZMod 2` -/

section SeparationWitnesses

/-- `X ^ 2 + 1 : ℤ[X]` is monic. -/
theorem monic_int_X_sq_add_one : (X ^ 2 + 1 : ℤ[X]).Monic :=
  monic_X_pow_add_C 1 (by decide)

private lemma natDegree_int_X_sq_add_one : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!

private lemma derivative_int_X_sq_add_one : (X ^ 2 + 1 : ℤ[X]).derivative = 2 * X := by
  simp only [derivative_add, derivative_X_pow, derivative_one, add_zero, Nat.cast_ofNat,
    map_ofNat]
  ring

/-- `AdjoinRoot (X ^ 2 + 1 : ℤ[X])` is a nontrivial commutative ring. -/
scoped instance instNontrivialIntXSqAddOne : Nontrivial (AdjoinRoot (X ^ 2 + 1 : ℤ[X])) := by
  rw [nontrivial_iff_of_monic monic_int_X_sq_add_one,
    degree_eq_natDegree monic_int_X_sq_add_one.ne_zero, natDegree_int_X_sq_add_one]
  decide

/-- In `AdjoinRoot (X ^ 2 + 1 : ℤ[X])`, the derivative class
`mk (X ^ 2 + 1) (X ^ 2 + 1).derivative` is a non-zero-divisor (equivalently
`2 * root (X ^ 2 + 1)` is regular). -/
theorem mem_nonZeroDivisors_mk_derivative_int_X_sq_add_one :
    mk (X ^ 2 + 1 : ℤ[X]) (X ^ 2 + 1 : ℤ[X]).derivative ∈
      nonZeroDivisors (AdjoinRoot (X ^ 2 + 1 : ℤ[X])) := by
  let g : ℤ[X] := X ^ 2 + 1
  have hg : g.Monic := monic_int_X_sq_add_one
  have hg' : mk g g.derivative = 2 * root g := by
    rw [derivative_int_X_sq_add_one, map_mul, map_ofNat, mk_X]
  have hr2 : root g ^ 2 = -1 := by
    have h0 := mk_self (f := g)
    rw [show g = X ^ 2 + 1 from rfl, map_add, map_pow, mk_X, map_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [mem_nonZeroDivisors_iff_left]
  intro x hdx
  have hmul : root g * (mk g g.derivative * x) = 0 := by rw [hdx, mul_zero]
  rw [hg'] at hmul
  have hcalc : root g * ((2 * root g) * x) = -((2 : ℤ) • x) := by
    rw [two_smul]
    calc root g * ((2 * root g) * x) = 2 * root g ^ 2 * x := by ring
      _ = -(x + x) := by rw [hr2]; ring
  rw [hcalc, neg_eq_zero] at hmul
  apply (powerBasis' hg).basis.repr.injective; ext i
  have hi := congrArg (fun z ↦ (powerBasis' hg).basis.repr z i) hmul
  simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hi ⊢
  omega

/-- Over `ℤ`, for `g = X ^ 2 + 1 : ℤ[X]`, `frobeniusDualEquiv` is bijective and `Algebra.traceForm`
is injective, whereas `mk g g.derivative` is not a unit, `Algebra.traceForm` is not surjective, and
`AdjoinRoot g` is neither separable nor étale over `ℤ`. -/
theorem int_X_sq_add_one_separation :
    ∃ hg : (X ^ 2 + 1 : ℤ[X]).Monic,
      Function.Bijective (frobeniusDualEquiv hg) ∧
      Function.Injective (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X]))) ∧
      ¬ IsUnit (mk (X ^ 2 + 1 : ℤ[X]) (derivative (X ^ 2 + 1))) ∧
      ¬ Function.Surjective (Algebra.traceForm ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X]))) ∧
      ¬ Algebra.IsSeparableAlgebra ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X])) ∧
      ¬ Algebra.Etale ℤ (AdjoinRoot (X ^ 2 + 1 : ℤ[X])) := by
  let g : ℤ[X] := X ^ 2 + 1
  have hg : g.Monic := monic_int_X_sq_add_one
  have hnotunit : ¬ IsUnit (mk g g.derivative) := fun hu ↦ by
    let φ : AdjoinRoot g →+* ZMod 2 := lift (Int.castRingHom (ZMod 2)) 1 (by simp [g]; rfl)
    have hφ : φ (mk g g.derivative) = 0 := by
      rw [lift_mk, derivative_int_X_sq_add_one]; simp; rfl
    exact not_isUnit_zero (hφ ▸ hu.map φ)
  have hinj : Function.Injective (Algebra.traceForm ℤ (AdjoinRoot g)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hfrob := (isSymmetricFrobeniusFunctional_lastCoeff hg).isFrobeniusFunctional
    have hdx : mk g g.derivative * x = 0 :=
      hfrob.eq_zero_of_forall_left fun y ↦ by
        rw [← traceForm_apply_eq_lastCoeff_derivative_mul hg,
          show Algebra.traceForm ℤ (AdjoinRoot g) x = 0 from hx, LinearMap.zero_apply]
    exact (mem_nonZeroDivisors_iff_left.mp mem_nonZeroDivisors_mk_derivative_int_X_sq_add_one) x hdx
  have hnotsurj : ¬ Function.Surjective (Algebra.traceForm ℤ (AdjoinRoot g)) := fun hsurj ↦ by
    obtain ⟨x, hx⟩ := hsurj (lastCoeff hg)
    have h1 : mk g g.derivative * x = 1 :=
      (isSymmetricFrobeniusFunctional_lastCoeff
        hg).isFrobeniusFunctional.eq_of_forall_apply_mul_eq fun y ↦ by
        rw [mul_one, mul_comm y, ← traceForm_apply_eq_lastCoeff_derivative_mul hg, hx]
    exact hnotunit (IsUnit.of_mul_eq_one x h1)
  have hnotsep : ¬ g.Separable := mt Polynomial.separable_iff_isUnit_mk_derivative.mp hnotunit
  exact ⟨hg, (frobeniusDualEquiv hg).bijective, hinj, hnotunit, hnotsurj,
    mt isSeparableAlgebra_iff_separable.mp hnotsep, mt hg.etale_adjoinRoot_iff.mp hnotsep⟩

private lemma monic_zmod2_X_sq_sub_one : (X ^ 2 - 1 : (ZMod 2)[X]).Monic := by
  rw [← C_1]; exact monic_X_pow_sub_C 1 (by decide)

private lemma natDegree_zmod2_X_sq_sub_one : (X ^ 2 - 1 : (ZMod 2)[X]).natDegree = 2 := by
  compute_degree!

/-- `AdjoinRoot (X ^ 2 - 1 : (ZMod 2)[X])` is a nontrivial commutative ring. -/
scoped instance instNontrivialZMod2XSqSubOne :
    Nontrivial (AdjoinRoot (X ^ 2 - 1 : (ZMod 2)[X])) := by
  rw [nontrivial_iff_of_monic monic_zmod2_X_sq_sub_one,
    degree_eq_natDegree monic_zmod2_X_sq_sub_one.ne_zero, natDegree_zmod2_X_sq_sub_one]
  decide

/-- Over `ZMod 2`, for `h = X ^ 2 - 1 : (ZMod 2)[X]`, `lastCoeff` is a symmetric Frobenius
functional (`frobeniusDualEquiv` is bijective), yet `mk h h.derivative = 0` and
`Algebra.trace (ZMod 2) (AdjoinRoot h) = 0`. -/
theorem zmod2_X_sq_sub_one_separation :
    ∃ hh : (X ^ 2 - 1 : (ZMod 2)[X]).Monic,
      (lastCoeff hh).IsSymmetricFrobeniusFunctional ∧
      Function.Bijective (frobeniusDualEquiv hh) ∧
      mk (X ^ 2 - 1 : (ZMod 2)[X]) (derivative (X ^ 2 - 1)) = 0 ∧
      Algebra.trace (ZMod 2) (AdjoinRoot (X ^ 2 - 1 : (ZMod 2)[X])) = 0 := by
  let h : (ZMod 2)[X] := X ^ 2 - 1
  have hh : h.Monic := monic_zmod2_X_sq_sub_one
  have hd0 : mk h h.derivative = 0 := by
    have h11 : (1 + 1 : (ZMod 2)[X]) = 0 := by
      rw [← C_1, ← map_add, show (1 + 1 : ZMod 2) = 0 from rfl, map_zero]
    have hd : h.derivative = 0 := by
      rw [show h = X * X - 1 by ring, derivative_sub, derivative_mul, derivative_X,
        derivative_one, sub_zero, one_mul, mul_one]
      linear_combination X * h11
    rw [hd, map_zero]
  have htr0 : Algebra.trace (ZMod 2) (AdjoinRoot h) = 0 := by
    ext x; rw [LinearMap.zero_apply, trace_eq_lastCoeff_derivative_mul hh, hd0, zero_mul, map_zero]
  exact ⟨hh, isSymmetricFrobeniusFunctional_lastCoeff hh, (frobeniusDualEquiv hh).bijective,
    hd0, htr0⟩

end SeparationWitnesses

end AdjoinRoot
