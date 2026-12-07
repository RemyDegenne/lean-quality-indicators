module

public import PaperLib.NumberTheory.Denumerant.ConstantTerm
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Underlined Constant Terms and Xin–Zhang Key Transformation

This module develops the underlined single-factor partial fraction extraction operator
`RatFunc.underlinedConstTerm` and proves Xin–Zhang's key transformation for rational functions
modulo `1 - z X^a` over an arbitrary field `K`.

## Main declarations

- `RatFunc.underlinedModPoly`, `RatFunc.underlinedConstTerm`: the canonical partial-fraction
  numerator polynomial `A(X)` of degree `< a` satisfying `A(X) ≡ F(X) (mod 1 - z X^a)` and its
  constant term `A(0)`.
- `RatFunc.underlinedModPoly_eq_of_dvd`, `RatFunc.underlinedConstTerm_eq_eval_zero_of_dvd`: modular
  uniqueness characterizations.
- `RatFunc.underlinedConstTerm_zero`, `RatFunc.underlinedConstTerm_neg`,
  `RatFunc.underlinedConstTerm_smul`, `RatFunc.underlinedConstTerm_add`,
  `RatFunc.underlinedConstTerm_sub`, `RatFunc.underlinedConstTerm_eq_of_sub_dvd`: algebraic laws
  and modular congruence.
- `LaurentSeries.constTerm_eq_sum_underlinedConstTerm`,
  `RatFunc.sum_underlinedConstTerm_eq_eval_zero_of_proper`,
  `RatFunc.underlinedConstTerm_eq_neg_sum_of_proper`: constant-term decomposition into underlined
  single-factor terms and cancellation for proper fractions.
- `RatFunc.substXPow`, `RatFunc.invXHom`, `RatFunc.substZPow`: algebra endomorphisms `λ ↦ λ^m`,
  `λ ↦ λ⁻¹`, and `λ ↦ λ^u` on `K⟮X⟯`.
- `RatFunc.underlinedConstTerm_substXPow`, `RatFunc.underlinedConstTerm_invX`,
  `RatFunc.underlinedConstTerm_keyTransform`: invariance of `underlinedConstTerm` under
  `λ ↦ λ^u`, `z ↦ z^{1/u}` whenever `gcd(u, a) = 1`.
-/

public section

open Polynomial
open scoped LaurentSeries PowerSeries RatFunc

namespace RatFunc

section UnderlinedConstTerm

private lemma natDegree_one_sub_C_mul_X_pow {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K}
    (hz : z ≠ 0) : (1 - Polynomial.C z * Polynomial.X ^ a).natDegree = a := by
  have h1 : (1 : K[X]).natDegree < (Polynomial.C z * Polynomial.X ^ a).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow a z hz]
    exact ha
  rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
    Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow a z hz]

private lemma isCoprime_denom_of_eq_div {K : Type*} [Field K] {F : K⟮X⟯} {U V D : K[X]}
    (hF : F = algebraMap K[X] K⟮X⟯ U / algebraMap K[X] K⟮X⟯ V)
    (hcop : IsCoprime V D) : IsCoprime F.denom D := by
  have hdvd : F.denom ∣ V := by
    rw [hF]
    exact RatFunc.denom_div_dvd U V
  rcases hcop with ⟨s, t, hst⟩
  rcases hdvd with ⟨w, hw⟩
  refine ⟨s * w, t, ?_⟩
  calc
    s * w * F.denom + t * D = s * (F.denom * w) + t * D := by ring
    _ = s * V + t * D := by rw [← hw]
    _ = 1 := hst

/-- The canonical polynomial representative `A(X)` of degree strictly less than `a` satisfying
`(1 - z X^a) ∣ F.num - A * F.denom` whenever `0 < a`, `z ≠ 0`, and `F.denom` is coprime to
`1 - z X^a`; returns `0` outside that domain. -/
noncomputable def underlinedModPoly {K : Type*} [Field K] (a : ℕ) (z : K) (F : K⟮X⟯) : K[X] := by
  classical
  exact if h : 0 < a ∧ z ≠ 0 ∧ IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a) then
    (F.num * h.2.2.choose) % (1 - Polynomial.C z * Polynomial.X ^ a)
  else
    0

/-- Uniqueness and degree bound for `RatFunc.underlinedModPoly`: its `natDegree` is strictly
less than `a` whenever `0 < a`. -/
theorem underlinedModPoly_natDegree_lt {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) (z : K)
    (F : K⟮X⟯) : (underlinedModPoly a z F).natDegree < a := by
  classical
  dsimp only [underlinedModPoly]
  split_ifs with h
  · have hdeg := natDegree_one_sub_C_mul_X_pow h.1 h.2.1
    have hpos : (1 - Polynomial.C z * Polynomial.X ^ a).natDegree ≠ 0 := by rw [hdeg]; exact h.1.ne'
    exact lt_of_lt_of_eq (Polynomial.natDegree_mod_lt _ hpos) hdeg
  · simpa using ha

/-- Defining congruence for `RatFunc.underlinedModPoly`: when `0 < a`, `z ≠ 0`, and `F.denom` is
coprime to `1 - z X^a`, `(1 - z X^a)` divides `F.num - underlinedModPoly a z F * F.denom`. -/
theorem dvd_num_sub_underlinedModPoly_mul_denom {K : Type*} [Field K] {a : ℕ} (ha : 0 < a)
    {z : K} (hz : z ≠ 0) {F : K⟮X⟯}
    (hcop : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a)) :
    (1 - Polynomial.C z * Polynomial.X ^ a) ∣ F.num - underlinedModPoly a z F * F.denom := by
  classical
  have h : 0 < a ∧ z ≠ 0 ∧ IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a) :=
    ⟨ha, hz, hcop⟩
  dsimp only [underlinedModPoly]
  rw [dite_eq_left h]
  let D : K[X] := 1 - Polynomial.C z * Polynomial.X ^ a
  let x : K[X] := h.2.2.choose
  let y : K[X] := h.2.2.choose_spec.choose
  have hxy : x * F.denom + y * D = 1 := h.2.2.choose_spec.choose_spec
  let q : K[X] := (F.num * x) / D
  let A : K[X] := (F.num * x) % D
  have hdiv : D * q + A = F.num * x := EuclideanDomain.div_add_mod (F.num * x) D
  refine ⟨q * F.denom + F.num * y, ?_⟩
  calc
    F.num - A * F.denom
        = F.num * (x * F.denom + y * D) - A * F.denom := by rw [hxy, mul_one]
    _ = (F.num * x) * F.denom + F.num * y * D - A * F.denom := by ring
    _ = (D * q + A) * F.denom + F.num * y * D - A * F.denom := by rw [hdiv]
    _ = D * (q * F.denom + F.num * y) := by ring

/-- Modular characterization of `RatFunc.underlinedModPoly`: if `F = U / V` (`V ≠ 0`) with
`IsCoprime V (1 - C z * X ^ a)` and `A` satisfies `A.natDegree < a` and
`(1 - C z * X ^ a) ∣ U - A * V`, then `underlinedModPoly a z F = A`. -/
theorem underlinedModPoly_eq_of_dvd {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K}
    (hz : z ≠ 0) {F : K⟮X⟯} {U V A : K[X]} (hV : V ≠ 0)
    (hF : F = algebraMap K[X] K⟮X⟯ U / algebraMap K[X] K⟮X⟯ V)
    (hcop : IsCoprime V (1 - Polynomial.C z * Polynomial.X ^ a))
    (hA_deg : A.natDegree < a)
    (hA_dvd : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U - A * V) :
    underlinedModPoly a z F = A := by
  have hcopF : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a) :=
    isCoprime_denom_of_eq_div hF hcop
  have hmodF := dvd_num_sub_underlinedModPoly_mul_denom ha hz hcopF
  have hmul : F.num * V = U * F.denom := (RatFunc.num_mul_eq_mul_denom_iff hV).mpr hF
  have hmodU : (1 - Polynomial.C z * Polynomial.X ^ a) ∣
      (U - underlinedModPoly a z F * V) * F.denom := by
    have hmulV := dvd_mul_of_dvd_left hmodF V
    rwa [show (F.num - underlinedModPoly a z F * F.denom) * V =
      (U - underlinedModPoly a z F * V) * F.denom by rw [sub_mul, mul_assoc, hmul]; ring] at hmulV
  have hmodU' : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U - underlinedModPoly a z F * V :=
    hcopF.symm.dvd_of_dvd_mul_right hmodU
  exact RatFunc.partialFraction_coeff_unique ha hz hcop
    (underlinedModPoly_natDegree_lt ha z F) hA_deg hmodU' hA_dvd

/-- The underlined constant term `CT_λ (1 / (1 - z λ^a))_underlined * F(λ)` evaluated as `A(0)`
where `A` is `RatFunc.underlinedModPoly a z F`, and `0` when `a = 0`. -/
noncomputable def underlinedConstTerm {K : Type*} [Field K] (a : ℕ) (z : K) (F : K⟮X⟯) : K :=
  if a = 0 then 0 else (underlinedModPoly a z F).eval 0

@[simp]
theorem underlinedConstTerm_zero_left {K : Type*} [Field K] (z : K) (F : K⟮X⟯) :
    underlinedConstTerm 0 z F = 0 :=
  ite_eq_left rfl

/-- When `0 < a`, `underlinedConstTerm a z F` equals `(underlinedModPoly a z F).eval 0`. -/
theorem underlinedConstTerm_eq_eval_zero {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) (z : K)
    (F : K⟮X⟯) : underlinedConstTerm a z F = (underlinedModPoly a z F).eval 0 :=
  ite_eq_right ha.ne'

/-- Characterization of `RatFunc.underlinedConstTerm`: if `F = U / V` (`V ≠ 0`),
`IsCoprime V (1 - C z * X ^ a)`, `A.natDegree < a`, and `(1 - C z * X ^ a) ∣ U - A * V`, then
`underlinedConstTerm a z F = A.eval 0`. -/
theorem underlinedConstTerm_eq_eval_zero_of_dvd {K : Type*} [Field K] {a : ℕ} (ha : 0 < a)
    {z : K} (hz : z ≠ 0) {F : K⟮X⟯} {U V A : K[X]} (hV : V ≠ 0)
    (hF : F = algebraMap K[X] K⟮X⟯ U / algebraMap K[X] K⟮X⟯ V)
    (hcop : IsCoprime V (1 - Polynomial.C z * Polynomial.X ^ a))
    (hA_deg : A.natDegree < a)
    (hA_dvd : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U - A * V) :
    underlinedConstTerm a z F = A.eval 0 := by
  rw [underlinedConstTerm_eq_eval_zero ha,
    underlinedModPoly_eq_of_dvd ha hz hV hF hcop hA_deg hA_dvd]

/-- Zero property for `RatFunc.underlinedConstTerm`. -/
@[simp]
theorem underlinedConstTerm_zero {K : Type*} [Field K] (a : ℕ) (z : K) :
    underlinedConstTerm a z (0 : K⟮X⟯) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    by_cases hz : z = 0
    · rw [underlinedConstTerm_eq_eval_zero ha_pos]
      dsimp only [underlinedModPoly]
      simp [hz]
    · have h0 : (0 : K⟮X⟯) = algebraMap K[X] K⟮X⟯ 0 / algebraMap K[X] K⟮X⟯ 1 := by simp
      rw [underlinedConstTerm_eq_eval_zero_of_dvd (A := (0 : K[X])) ha_pos hz one_ne_zero h0
        isCoprime_one_left (by simpa using ha_pos) (by simp)]
      simp

/-- Congruence modulo `1 - C z * X ^ a` for `RatFunc.underlinedConstTerm`: if `F = U₁ / V`,
`G = U₂ / V` with `IsCoprime V (1 - C z * X ^ a)` and `(1 - C z * X ^ a) ∣ U₁ - U₂`, then
`underlinedConstTerm a z F = underlinedConstTerm a z G`. -/
theorem underlinedConstTerm_eq_of_sub_dvd {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K}
    (hz : z ≠ 0) {F G : K⟮X⟯} {U₁ U₂ V : K[X]} (hV : V ≠ 0)
    (hF : F = algebraMap K[X] K⟮X⟯ U₁ / algebraMap K[X] K⟮X⟯ V)
    (hG : G = algebraMap K[X] K⟮X⟯ U₂ / algebraMap K[X] K⟮X⟯ V)
    (hcop : IsCoprime V (1 - Polynomial.C z * Polynomial.X ^ a))
    (hdvd : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U₁ - U₂) :
    underlinedConstTerm a z F = underlinedConstTerm a z G := by
  have hcopG := isCoprime_denom_of_eq_div hG hcop
  have hmodG := dvd_num_sub_underlinedModPoly_mul_denom ha hz hcopG
  have hmulG : G.num * V = U₂ * G.denom := (RatFunc.num_mul_eq_mul_denom_iff hV).mpr hG
  have hG_U₂ : (1 - Polynomial.C z * Polynomial.X ^ a) ∣
      (U₂ - underlinedModPoly a z G * V) * G.denom := by
    have := dvd_mul_of_dvd_left hmodG V
    rwa [show (G.num - underlinedModPoly a z G * G.denom) * V =
      (U₂ - underlinedModPoly a z G * V) * G.denom by rw [sub_mul, mul_assoc, hmulG]; ring] at this
  have hG_dvd_U₂ : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U₂ - underlinedModPoly a z G * V :=
    hcopG.symm.dvd_of_dvd_mul_right hG_U₂
  have hF_dvd : (1 - Polynomial.C z * Polynomial.X ^ a) ∣ U₁ - underlinedModPoly a z G * V := by
    have := dvd_add hdvd hG_dvd_U₂
    rwa [show (U₁ - U₂) + (U₂ - underlinedModPoly a z G * V) =
      U₁ - underlinedModPoly a z G * V by ring] at this
  rw [underlinedConstTerm_eq_eval_zero_of_dvd ha hz hV hF hcop
    (underlinedModPoly_natDegree_lt ha z G) hF_dvd, underlinedConstTerm_eq_eval_zero ha]

/-- Additivity of `RatFunc.underlinedConstTerm` when denominators are coprime to `1 - z X^a`. -/
theorem underlinedConstTerm_add {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K} (hz : z ≠ 0)
    {F G : K⟮X⟯} (hF : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a))
    (hG : IsCoprime G.denom (1 - Polynomial.C z * Polynomial.X ^ a)) :
    underlinedConstTerm a z (F + G) =
      underlinedConstTerm a z F + underlinedConstTerm a z G := by
  let D : K[X] := 1 - Polynomial.C z * Polynomial.X ^ a
  let U := F.num * G.denom + F.denom * G.num
  let V := F.denom * G.denom
  have hV : V ≠ 0 := mul_ne_zero (RatFunc.denom_ne_zero F) (RatFunc.denom_ne_zero G)
  have hadd_eq : F + G = algebraMap K[X] K⟮X⟯ U / algebraMap K[X] K⟮X⟯ V := by
    conv_lhs => rw [← RatFunc.num_div_denom F, ← RatFunc.num_div_denom G]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero F))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero G)), map_add, map_mul, map_mul, map_mul]
  have hcopV : IsCoprime V D := IsCoprime.mul_left hF hG
  let A₁ := underlinedModPoly a z F
  let A₂ := underlinedModPoly a z G
  have hdeg : (A₁ + A₂).natDegree < a :=
    (Polynomial.natDegree_add_le A₁ A₂).trans_lt
      (max_lt (underlinedModPoly_natDegree_lt ha z F) (underlinedModPoly_natDegree_lt ha z G))
  have hdvd : D ∣ U - (A₁ + A₂) * V := by
    have hd1 := dvd_mul_of_dvd_left (dvd_num_sub_underlinedModPoly_mul_denom ha hz hF) G.denom
    have hd2 := dvd_mul_of_dvd_right (dvd_num_sub_underlinedModPoly_mul_denom ha hz hG) F.denom
    have hsum := dvd_add hd1 hd2
    rwa [show (F.num - A₁ * F.denom) * G.denom + F.denom * (G.num - A₂ * G.denom) =
      U - (A₁ + A₂) * V by dsimp [U, V]; ring] at hsum
  rw [underlinedConstTerm_eq_eval_zero_of_dvd ha hz hV hadd_eq hcopV hdeg hdvd, Polynomial.eval_add,
    underlinedConstTerm_eq_eval_zero ha, underlinedConstTerm_eq_eval_zero ha]

/-- Negation property of `RatFunc.underlinedConstTerm`. -/
theorem underlinedConstTerm_neg {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K} (hz : z ≠ 0)
    {F : K⟮X⟯} (hF : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a)) :
    underlinedConstTerm a z (-F) = -underlinedConstTerm a z F := by
  have hneg_eq : -F = algebraMap K[X] K⟮X⟯ (-F.num) / algebraMap K[X] K⟮X⟯ F.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [map_neg, neg_div]
  have hdeg : (-underlinedModPoly a z F).natDegree < a := by
    rw [Polynomial.natDegree_neg]
    exact underlinedModPoly_natDegree_lt ha z F
  have hdvd : (1 - Polynomial.C z * Polynomial.X ^ a) ∣
      -F.num - (-underlinedModPoly a z F) * F.denom := by
    have h := dvd_neg.mpr (dvd_num_sub_underlinedModPoly_mul_denom ha hz hF)
    rwa [show -(F.num - underlinedModPoly a z F * F.denom) =
      -F.num - (-underlinedModPoly a z F) * F.denom by ring] at h
  rw [underlinedConstTerm_eq_eval_zero_of_dvd ha hz (RatFunc.denom_ne_zero F) hneg_eq hF hdeg hdvd,
    Polynomial.eval_neg, underlinedConstTerm_eq_eval_zero ha]

/-- Subtraction property of `RatFunc.underlinedConstTerm`. -/
theorem underlinedConstTerm_sub {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K} (hz : z ≠ 0)
    {F G : K⟮X⟯} (hF : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a))
    (hG : IsCoprime G.denom (1 - Polynomial.C z * Polynomial.X ^ a)) :
    underlinedConstTerm a z (F - G) =
      underlinedConstTerm a z F - underlinedConstTerm a z G := by
  have hGneg : IsCoprime (-G).denom (1 - Polynomial.C z * Polynomial.X ^ a) := by
    have h : -G = algebraMap K[X] K⟮X⟯ (-G.num) / algebraMap K[X] K⟮X⟯ G.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom G]
      rw [map_neg, neg_div]
    exact isCoprime_denom_of_eq_div h hG
  rw [sub_eq_add_neg, underlinedConstTerm_add ha hz hF hGneg, underlinedConstTerm_neg ha hz hG,
    sub_eq_add_neg]

/-- Scalar multiplication property of `RatFunc.underlinedConstTerm`. -/
theorem underlinedConstTerm_smul {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K} (hz : z ≠ 0)
    (c : K) {F : K⟮X⟯} (hF : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a)) :
    underlinedConstTerm a z (c • F) = c * underlinedConstTerm a z F := by
  have hsmul_eq : c • F =
      algebraMap K[X] K⟮X⟯ (Polynomial.C c * F.num) / algebraMap K[X] K⟮X⟯ F.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [RatFunc.smul_eq_C_mul, ← RatFunc.algebraMap_C, ← mul_div_assoc, ← map_mul]
  have hdeg : (Polynomial.C c * underlinedModPoly a z F).natDegree < a :=
    (Polynomial.natDegree_C_mul_le c _).trans_lt (underlinedModPoly_natDegree_lt ha z F)
  have hdvd : (1 - Polynomial.C z * Polynomial.X ^ a) ∣
      (Polynomial.C c * F.num) - (Polynomial.C c * underlinedModPoly a z F) * F.denom := by
    have h := dvd_mul_of_dvd_right (dvd_num_sub_underlinedModPoly_mul_denom ha hz hF)
      (Polynomial.C c)
    rwa [show Polynomial.C c * (F.num - underlinedModPoly a z F * F.denom) =
      Polynomial.C c * F.num - Polynomial.C c * underlinedModPoly a z F * F.denom by ring] at h
  rw [underlinedConstTerm_eq_eval_zero_of_dvd ha hz (RatFunc.denom_ne_zero F) hsmul_eq hF hdeg hdvd,
    Polynomial.eval_mul, Polynomial.eval_C, underlinedConstTerm_eq_eval_zero ha]

end UnderlinedConstTerm

end RatFunc

namespace LaurentSeries

section PartialFractionUnderlined

/-- Partial fraction constant-term decomposition in terms of `RatFunc.underlinedConstTerm`:
for pairwise coprime factors `1 - z_i X^{a_i}` (`0 < a_i`, `z_i ≠ 0`),
`constTerm (E : K⸨X⸩)` equals `P.eval 0` plus the sum of underlined constant terms
`RatFunc.underlinedConstTerm (a i) (z i) (E * (1 - z_i X^{a_i}))`. -/
theorem constTerm_eq_sum_underlinedConstTerm {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) (z : ι → K) (hz : ∀ i ∈ s, z i ≠ 0)
    (hcop : Set.Pairwise (s : Set ι)
      (fun i j ↦ IsCoprime (1 - Polynomial.C (z i) * Polynomial.X ^ (a i))
        (1 - Polynomial.C (z j) * Polynomial.X ^ (a j))))
    (m : ℕ) (N : K[X]) :
    let D : ι → K[X] := fun i ↦ 1 - Polynomial.C (z i) * Polynomial.X ^ (a i)
    let E : K⟮X⟯ := algebraMap K[X] K⟮X⟯ N /
      (algebraMap K[X] K⟮X⟯ (Polynomial.X ^ m) * ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i))
    let P : K[X] := N / (Polynomial.X ^ m * ∏ i ∈ s, D i)
    constTerm (E : K⸨X⸩) = P.eval 0 +
      ∑ i ∈ s, RatFunc.underlinedConstTerm (a i) (z i) (E * algebraMap K[X] K⟮X⟯ (D i)) := by
  classical
  intro D E P
  obtain ⟨p, A, hp_deg, hA_deg, _, heq, hdvd⟩ :=
    RatFunc.partialFraction_one_sub_C_mul_X_pow s a ha z hcop m N
  change E = _ at heq
  nth_rw 1 [heq]
  rw [constTerm_algebraMap_ratFunc_partialFraction s a ha z m P p A hp_deg]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  let V : K[X] := Polynomial.X ^ m * ∏ j ∈ s.erase i, D j
  have hD_ne : ∀ j ∈ s, D j ≠ 0 := fun j hj ↦ by
    have hdeg : (D j).natDegree = a j := by
      have h1 : (1 : K[X]).natDegree < (Polynomial.C (z j) * Polynomial.X ^ (a j)).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow _ _ (hz j hj)]
        exact ha j hj
      dsimp [D]
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
        Polynomial.natDegree_neg, Polynomial.natDegree_C_mul_X_pow _ _ (hz j hj)]
    exact Polynomial.ne_zero_of_natDegree_gt (by rw [hdeg]; exact ha j hj)
  have hV_ne : V ≠ 0 := mul_ne_zero (pow_ne_zero m Polynomial.X_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hD_ne j (Finset.mem_erase.mp hj).2)
  have hEi : E * algebraMap K[X] K⟮X⟯ (D i) =
      algebraMap K[X] K⟮X⟯ N / algebraMap K[X] K⟮X⟯ V := by
    have hDi_rf : algebraMap K[X] K⟮X⟯ (D i) ≠ 0 := RatFunc.algebraMap_ne_zero (hD_ne i hi)
    have hprod_split : (∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j)) =
        (∏ j ∈ s.erase i, algebraMap K[X] K⟮X⟯ (D j)) * algebraMap K[X] K⟮X⟯ (D i) := by
      rw [mul_comm, Finset.mul_prod_erase s (fun j ↦ algebraMap K[X] K⟮X⟯ (D j)) hi]
    dsimp [E, V]
    rw [hprod_split, ← mul_assoc, div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc,
      inv_mul_cancel₀ hDi_rf, mul_one, ← div_eq_mul_inv, map_mul, map_prod]
  have hcopV : IsCoprime V (D i) := by
    refine IsCoprime.mul_left ?_ (IsCoprime.prod_left fun j hj ↦ ?_)
    · exact Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow m (ha i hi) (z i)
    · exact hcop (Finset.mem_coe.mpr (Finset.mem_erase.mp hj).2) (Finset.mem_coe.mpr hi)
        (Finset.mem_erase.mp hj).1
  exact (RatFunc.underlinedConstTerm_eq_eval_zero_of_dvd (ha i hi) (hz i hi) hV_ne hEi hcopV
    (hA_deg i hi) (hdvd i hi)).symm

end PartialFractionUnderlined

end LaurentSeries

namespace RatFunc

section ProperPartialFraction

private lemma coe_prod_polynomial {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) :
    (((∏ i ∈ s, f i : K[X]) : K⟦X⟧) : K⸨X⸩) =
      ∏ i ∈ s, (((f i : K[X]) : K⟦X⟧) : K⸨X⸩) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, Polynomial.coe_mul, PowerSeries.coe_mul, ih]

private lemma constTerm_ratFunc_poly_div_prod_one_sub {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) (z : ι → K) (N : K[X]) :
    let D : ι → K[X] := fun i ↦ 1 - Polynomial.C (z i) * Polynomial.X ^ (a i)
    let E : K⟮X⟯ := algebraMap K[X] K⟮X⟯ N / ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)
    LaurentSeries.constTerm (E : K⸨X⸩) = N.eval 0 := by
  classical
  intro D E
  have hps : ∃ f : K⟦X⟧,
      (∏ i ∈ s, ((1 : K⸨X⸩) - z i • HahnSeries.single (a i : ℤ) (1 : K))⁻¹) = (f : K⸨X⸩) ∧
        PowerSeries.constantCoeff f = 1 := by
    clear D E
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, by simp, by simp⟩
    | insert i s his ih =>
      obtain ⟨f, hf_eq, hf_c⟩ := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      let g : K⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ if a i ∣ n then (z i) ^ (n / a i) else 0
      have hg_c : PowerSeries.constantCoeff g = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [g]
      refine ⟨g * f, ?_, by rw [map_mul, hg_c, hf_c, mul_one]⟩
      rw [Finset.prod_insert his, hf_eq,
        LaurentSeries.inv_one_sub_smul_single (ha i (Finset.mem_insert_self i s)) (z i),
        PowerSeries.coe_mul]
  have hE_ls : (E : K⸨X⸩) = (((N : K⟦X⟧) : K⸨X⸩)) *
      ∏ i ∈ s, ((1 : K⸨X⸩) - z i • HahnSeries.single (a i : ℤ) (1 : K))⁻¹ := by
    have hprod_rf : (∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)) =
        algebraMap K[X] K⟮X⟯ (∏ i ∈ s, D i) := (map_prod _ _ _).symm
    have hden_ls : ((algebraMap K[X] K⟮X⟯ (∏ i ∈ s, D i) : K⟮X⟯) : K⸨X⸩) =
        ∏ i ∈ s, ((1 : K⸨X⸩) - z i • HahnSeries.single (a i : ℤ) (1 : K)) := by
      rw [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, coe_prod_polynomial]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [D]
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_sub, PowerSeries.coe_one,
        PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow, PowerSeries.coe_X]
      congr 1
      ext k
      simp [HahnSeries.single_pow, HahnSeries.coeff_single, HahnSeries.C_apply]
    dsimp [E]
    rw [hprod_rf, map_div₀, ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe,
      div_eq_mul_inv]
    congr 1
    rw [hden_ls, Finset.prod_inv_distrib]
  rcases hps with ⟨f, hf_eq, hf_c⟩
  rw [hE_ls, hf_eq, ← PowerSeries.coe_mul, LaurentSeries.constTerm_ofPowerSeries, map_mul, hf_c,
    mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero]

private lemma poly_div_eq_zero_of_natDegree_lt {K : Type*} [Field K] {N Q : K[X]}
    (hQ : Q ≠ 0) (h : N = 0 ∨ N.natDegree < Q.natDegree) : N / Q = 0 := by
  rcases h with rfl | hlt
  · simp
  · by_contra hne
    have hdegN : N.degree < Q.degree := Polynomial.degree_lt_degree hlt
    have hRdeg : (N % Q).degree < Q.degree := Polynomial.degree_mod_lt N hQ
    have hQPdeg : Q.degree ≤ (Q * (N / Q)).degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hne]
      exact le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (Nat.zero_le _))
    have hsum := EuclideanDomain.div_add_mod N Q
    have hQPR : (Q * (N / Q) + N % Q).degree = (Q * (N / Q)).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt (hRdeg.trans_le hQPdeg)
    rw [hsum] at hQPR
    exact absurd (hQPR ▸ hdegN) (not_lt_of_ge hQPdeg)

/-- For a proper rational function `E = N / ∏_{i ∈ s} (1 - z_i X^{a_i})` (`m = 0`, `z_i ≠ 0`,
`N.natDegree < ∑ i ∈ s, a i` or `N = 0`), the sum of underlined constant terms equals `N.eval 0`. -/
theorem sum_underlinedConstTerm_eq_eval_zero_of_proper {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 0 < a i) (z : ι → K)
    (hz : ∀ i ∈ s, z i ≠ 0)
    (hcop : Set.Pairwise (s : Set ι)
      (fun i j ↦ IsCoprime (1 - Polynomial.C (z i) * Polynomial.X ^ (a i))
        (1 - Polynomial.C (z j) * Polynomial.X ^ (a j))))
    {N : K[X]} (hN_deg : N = 0 ∨ N.natDegree < ∑ i ∈ s, a i) :
    let D : ι → K[X] := fun i ↦ 1 - Polynomial.C (z i) * Polynomial.X ^ (a i)
    let E : K⟮X⟯ := algebraMap K[X] K⟮X⟯ N / ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)
    ∑ i ∈ s, underlinedConstTerm (a i) (z i) (E * algebraMap K[X] K⟮X⟯ (D i)) = N.eval 0 := by
  classical
  intro D E
  have hct := LaurentSeries.constTerm_eq_sum_underlinedConstTerm s a ha z hz hcop 0 N
  dsimp only at hct
  simp only [pow_zero, one_mul, map_one] at hct
  have hne : ∀ i ∈ s, D i ≠ 0 := fun i hi ↦
    Polynomial.ne_zero_of_natDegree_gt
      (by rw [natDegree_one_sub_C_mul_X_pow (ha i hi) (hz i hi)]; exact ha i hi)
  have hprod_ne : (∏ i ∈ s, D i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hdeg_prod : (∏ i ∈ s, D i).natDegree = ∑ i ∈ s, a i := by
    rw [Polynomial.natDegree_prod _ _ hne]
    exact Finset.sum_congr rfl fun i hi ↦ natDegree_one_sub_C_mul_X_pow (ha i hi) (hz i hi)
  have hP0 : N / ∏ i ∈ s, D i = 0 :=
    poly_div_eq_zero_of_natDegree_lt hprod_ne (by simpa [hdeg_prod] using hN_deg)
  rw [hP0, Polynomial.eval_zero, zero_add] at hct
  have hct_eval := constTerm_ratFunc_poly_div_prod_one_sub s a ha z N
  dsimp only at hct_eval
  exact hct.symm.trans hct_eval

/-- Corollary for proper fractions with `N(0) = 0`: isolating the underlined factor at `i₀ ∈ s`
gives the sum over `s.erase i₀` with negated numerator. -/
theorem underlinedConstTerm_eq_neg_sum_of_proper {K : Type*} [Field K] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) {i₀ : ι} (hi₀ : i₀ ∈ s) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (z : ι → K) (hz : ∀ i ∈ s, z i ≠ 0)
    (hcop : Set.Pairwise (s : Set ι)
      (fun i j ↦ IsCoprime (1 - Polynomial.C (z i) * Polynomial.X ^ (a i))
        (1 - Polynomial.C (z j) * Polynomial.X ^ (a j))))
    {N : K[X]} (hN0 : N.eval 0 = 0) (hN_deg : N = 0 ∨ N.natDegree < ∑ i ∈ s, a i) :
    let D : ι → K[X] := fun i ↦ 1 - Polynomial.C (z i) * Polynomial.X ^ (a i)
    let E : K⟮X⟯ := algebraMap K[X] K⟮X⟯ N / ∏ i ∈ s, algebraMap K[X] K⟮X⟯ (D i)
    underlinedConstTerm (a i₀) (z i₀) (E * algebraMap K[X] K⟮X⟯ (D i₀)) =
      ∑ i ∈ s.erase i₀, underlinedConstTerm (a i) (z i) ((-E) * algebraMap K[X] K⟮X⟯ (D i)) := by
  intro D E
  have hsum := sum_underlinedConstTerm_eq_eval_zero_of_proper s a ha z hz hcop hN_deg
  dsimp only at hsum
  rw [hN0, ← Finset.add_sum_erase s _ hi₀] at hsum
  have heq : underlinedConstTerm (a i₀) (z i₀) (E * algebraMap K[X] K⟮X⟯ (D i₀)) =
      -∑ i ∈ s.erase i₀,
        underlinedConstTerm (a i) (z i) (E * algebraMap K[X] K⟮X⟯ (D i)) :=
    eq_neg_of_add_eq_zero_left hsum
  rw [heq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i ∈ s := (Finset.mem_erase.mp hi).2
  have hD_ne : ∀ j ∈ s, D j ≠ 0 := fun j hj ↦
    Polynomial.ne_zero_of_natDegree_gt
      (by rw [natDegree_one_sub_C_mul_X_pow (ha j hj) (hz j hj)]; exact ha j hj)
  let V : K[X] := ∏ j ∈ s.erase i, D j
  have hEi : E * algebraMap K[X] K⟮X⟯ (D i) =
      algebraMap K[X] K⟮X⟯ N / algebraMap K[X] K⟮X⟯ V := by
    have hDi_rf : algebraMap K[X] K⟮X⟯ (D i) ≠ 0 := RatFunc.algebraMap_ne_zero (hD_ne i his)
    have hprod_split : (∏ j ∈ s, algebraMap K[X] K⟮X⟯ (D j)) =
        (∏ j ∈ s.erase i, algebraMap K[X] K⟮X⟯ (D j)) * algebraMap K[X] K⟮X⟯ (D i) := by
      rw [mul_comm, Finset.mul_prod_erase s (fun j ↦ algebraMap K[X] K⟮X⟯ (D j)) his]
    dsimp [E, V]
    rw [hprod_split, div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc,
      inv_mul_cancel₀ hDi_rf, mul_one, ← div_eq_mul_inv, map_prod]
  have hcopV : IsCoprime V (D i) := IsCoprime.prod_left fun j hj ↦
    hcop (Finset.mem_coe.mpr (Finset.mem_erase.mp hj).2) (Finset.mem_coe.mpr his)
      (Finset.mem_erase.mp hj).1
  have hcop_Ei := isCoprime_denom_of_eq_div hEi hcopV
  rw [← underlinedConstTerm_neg (ha i his) (hz i his) hcop_Ei, neg_mul]

end ProperPartialFraction

section KeyTransformation

/-- Substitution `λ ↦ λ^m` on `RatFunc K` for `0 < m`. -/
noncomputable def substXPow {K : Type*} [Field K] (m : ℕ) (hm : 0 < m) : K⟮X⟯ →ₐ[K] K⟮X⟯ :=
  RatFunc.mapAlgHom (Polynomial.expand K m)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.expand_injective hm))

@[simp]
theorem substXPow_algebraMap {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) (p : K[X]) :
    substXPow m hm (algebraMap K[X] K⟮X⟯ p) =
      algebraMap K[X] K⟮X⟯ (Polynomial.expand K m p) := by
  dsimp only [substXPow]
  nth_rw 1 [show algebraMap K[X] K⟮X⟯ p = algebraMap K[X] K⟮X⟯ p / algebraMap K[X] K⟮X⟯ 1 by simp]
  rw [RatFunc.coe_mapAlgHom_eq_coe_map, RatFunc.map_apply_div, map_one]
  simp

@[simp]
theorem substXPow_X {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) :
    substXPow m hm (RatFunc.X : K⟮X⟯) = RatFunc.X ^ m := by
  rw [← RatFunc.algebraMap_X, substXPow_algebraMap, Polynomial.expand_X, map_pow,
    RatFunc.algebraMap_X]

@[simp]
theorem substXPow_C {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) (c : K) :
    substXPow m hm (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, substXPow_algebraMap, Polynomial.expand_C, RatFunc.algebraMap_C]

private noncomputable def revPoly {K : Type*} [Field K] (d : ℕ) (P : K[X]) : K[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ (d - j)

private lemma revPoly_sub {K : Type*} [Field K] (d : ℕ) (P Q : K[X]) :
    revPoly d (P - Q) = revPoly d P - revPoly d Q := by
  dsimp [revPoly]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub, sub_mul]

private lemma revPoly_add {K : Type*} [Field K] (d : ℕ) (P Q : K[X]) :
    revPoly d (P + Q) = revPoly d P + revPoly d Q := by
  dsimp [revPoly]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, add_mul]

private lemma algebraMap_revPoly {K : Type*} [Field K] {d : ℕ} {P : K[X]} (hP : P.natDegree ≤ d) :
    algebraMap K[X] K⟮X⟯ (revPoly d P) =
      (RatFunc.X : K⟮X⟯) ^ d * Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯) P := by
  have hX : (RatFunc.X : K⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)]
  rw [map_sum, Finset.mul_sum]
  dsimp [revPoly]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, Polynomial.aeval_mul,
    Polynomial.aeval_C, Polynomial.aeval_X_pow, RatFunc.algebraMap_eq_C, ← mul_assoc,
    mul_comm ((RatFunc.X : K⟮X⟯) ^ d), mul_assoc, inv_pow, ← pow_sub₀ _ hX hjd]

private lemma revPoly_mul {K : Type*} [Field K] {d₁ d₂ : ℕ} {P Q : K[X]}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    revPoly (d₁ + d₂) (P * Q) = revPoly d₁ P * revPoly d₂ Q := by
  have hPQ : (P * Q).natDegree ≤ d₁ + d₂ :=
    (Polynomial.natDegree_mul_le (p := P) (q := Q)).trans (Nat.add_le_add hP hQ)
  apply RatFunc.algebraMap_injective K
  rw [map_mul, algebraMap_revPoly hP, algebraMap_revPoly hQ, algebraMap_revPoly hPQ,
    map_mul, pow_add]
  ring

private lemma revPoly_one {K : Type*} [Field K] (d : ℕ) :
    revPoly d (1 : K[X]) = Polynomial.X ^ d := by
  apply RatFunc.algebraMap_injective K
  rw [algebraMap_revPoly (by simp), map_one, mul_one, map_pow, RatFunc.algebraMap_X]

private lemma revPoly_one_sub_C_mul_X_pow {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K}
    (hz : z ≠ 0) :
    revPoly a (1 - Polynomial.C z * Polynomial.X ^ a) =
      -Polynomial.C z * (1 - Polynomial.C z⁻¹ * Polynomial.X ^ a) := by
  have hdeg : (1 - Polynomial.C z * Polynomial.X ^ a).natDegree ≤ a :=
    (natDegree_one_sub_C_mul_X_pow ha hz).le
  apply RatFunc.algebraMap_injective K
  rw [algebraMap_revPoly hdeg, map_sub, map_one, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X_pow, map_mul, map_neg, RatFunc.algebraMap_C, map_sub, map_one, map_mul,
    RatFunc.algebraMap_C, map_pow, RatFunc.algebraMap_X, inv_pow,
    mul_sub, mul_one, ← mul_assoc, mul_comm ((RatFunc.X : K⟮X⟯) ^ a), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero a RatFunc.X_ne_zero), mul_one, ← RatFunc.algebraMap_eq_C]
  have hzz : RatFunc.C z * RatFunc.C z⁻¹ = (1 : K⟮X⟯) := by
    rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  calc
    (RatFunc.X : K⟮X⟯) ^ a - RatFunc.C z
        = -RatFunc.C z + (RatFunc.C z * RatFunc.C z⁻¹) * (RatFunc.X : K⟮X⟯) ^ a := by
          rw [hzz, one_mul]; ring
    _ = -RatFunc.C z * (1 - RatFunc.C z⁻¹ * (RatFunc.X : K⟮X⟯) ^ a) := by ring

private lemma aeval_X_inv_ne_zero {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0) :
    Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯) p ≠ 0 := by
  intro hzero
  have hmul : (RatFunc.X : K⟮X⟯) ^ p.natDegree * Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯) p = 0 := by
    rw [hzero, mul_zero]
  rw [← algebraMap_revPoly le_rfl] at hmul
  have hrev0 : revPoly p.natDegree p = 0 :=
    (RatFunc.algebraMap_injective K) (by simpa using hmul)
  have hcoeff0 := congrArg (fun q : K[X] ↦ q.coeff 0) hrev0
  dsimp [revPoly] at hcoeff0
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff0
  have hsum : ∑ x ∈ Finset.range (p.natDegree + 1),
      Polynomial.lcoeff K 0 (Polynomial.C (p.coeff x) * Polynomial.X ^ (p.natDegree - x)) =
      p.leadingCoeff := by
    rw [Finset.sum_eq_single p.natDegree]
    · simp [Polynomial.lcoeff_apply]
    · intro b hb hne
      have hb_lt : b < p.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))
        hne
      have hne0 : (0 : ℕ) ≠ p.natDegree - b := by omega
      simp [Polynomial.lcoeff_apply, hne0]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  rw [hsum] at hcoeff0
  exact hp (Polynomial.leadingCoeff_eq_zero.mp hcoeff0)

/-- Inversion algebra endomorphism `λ ↦ λ⁻¹` on `K⟮X⟯`. -/
noncomputable def invXHom (K : Type*) [Field K] : K⟮X⟯ →ₐ[K] K⟮X⟯ :=
  RatFunc.liftAlgHom (Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (fun p q hpq ↦ by
      rw [← sub_eq_zero, ← map_sub] at hpq
      by_contra hne
      exact aeval_X_inv_ne_zero (sub_ne_zero.mpr hne) hpq))

@[simp]
theorem invXHom_algebraMap {K : Type*} [Field K] (p : K[X]) :
    invXHom K (algebraMap K[X] K⟮X⟯ p) = Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯) p := by
  dsimp only [invXHom]
  rw [← div_one (algebraMap K[X] K⟮X⟯ p), ← map_one (algebraMap K[X] K⟮X⟯),
    RatFunc.liftAlgHom_apply_div, map_one, div_one]

@[simp]
theorem invXHom_X {K : Type*} [Field K] :
    invXHom K (RatFunc.X : K⟮X⟯) = (RatFunc.X : K⟮X⟯)⁻¹ := by
  conv_lhs => rw [← RatFunc.algebraMap_X]
  rw [invXHom_algebraMap, Polynomial.aeval_X]

@[simp]
theorem invXHom_C {K : Type*} [Field K] (c : K) :
    invXHom K (RatFunc.C c) = RatFunc.C c := by
  conv_lhs => rw [← RatFunc.algebraMap_C]
  rw [invXHom_algebraMap, Polynomial.aeval_C, RatFunc.algebraMap_eq_C]

@[simp]
theorem invXHom_invXHom {K : Type*} [Field K] (f : K⟮X⟯) :
    invXHom K (invXHom K f) = f := by
  have hpoly : ∀ r : K[X],
      invXHom K (Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯) r) = algebraMap K[X] K⟮X⟯ r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ hr₁ hr₂ => simp only [map_add, hr₁, hr₂]
    | monomial n a => simp [RatFunc.algebraMap_eq_C]
  induction f using RatFunc.induction_on with
  | f p q hq =>
    simp only [map_div₀, invXHom_algebraMap, hpoly p, hpoly q]

/-- Integer-power substitution endomorphism `λ ↦ λ^u` on `K⟮X⟯` for nonzero `u : ℤ`. -/
noncomputable def substZPow {K : Type*} [Field K] (u : ℤ) (hu : u ≠ 0) : K⟮X⟯ →ₐ[K] K⟮X⟯ :=
  if 0 ≤ u then
    substXPow u.natAbs (Int.natAbs_pos.mpr hu)
  else
    (invXHom K).comp (substXPow u.natAbs (Int.natAbs_pos.mpr hu))

@[simp]
theorem substZPow_C {K : Type*} [Field K] {u : ℤ} (hu : u ≠ 0) (c : K) :
    substZPow u hu (RatFunc.C c) = RatFunc.C c := by
  dsimp only [substZPow]
  split_ifs <;> simp

@[simp]
theorem substZPow_X {K : Type*} [Field K] {u : ℤ} (hu : u ≠ 0) :
    substZPow u hu (RatFunc.X : K⟮X⟯) = (RatFunc.X : K⟮X⟯) ^ u := by
  dsimp only [substZPow]
  split_ifs with hpos
  · simp only [substXPow_X]
    rw [← zpow_natCast, Int.natAbs_of_nonneg hpos]
  · simp only [AlgHom.comp_apply, substXPow_X, map_pow, invXHom_X, inv_pow]
    have hu_eq : u = -(u.natAbs : ℤ) := by omega
    nth_rw 2 [hu_eq]
    rw [zpow_neg, zpow_natCast]

/-- Applying `RatFunc.substZPow u` to `X ^ k` gives `X ^ (k * u)`. -/
theorem substZPow_zpow_X {K : Type*} [Field K] {u : ℤ} (hu : u ≠ 0) (k : ℤ) :
    substZPow u hu ((RatFunc.X : K⟮X⟯) ^ k) = (RatFunc.X : K⟮X⟯) ^ (k * u) := by
  rw [map_zpow₀, substZPow_X, ← zpow_mul, mul_comm u k]

/-- Positive-integer key transformation preserves coprimality of denominators. -/
theorem isCoprime_denom_substXPow {K : Type*} [Field K] {a m : ℕ} (hm : 0 < m)
    {w : K} {F : K⟮X⟯}
    (hcop : IsCoprime F.denom (1 - Polynomial.C (w ^ m) * Polynomial.X ^ a)) :
    IsCoprime (substXPow m hm F).denom (1 - Polynomial.C w * Polynomial.X ^ a) := by
  rcases hcop with ⟨S, T, hST⟩
  have hsub_eq : substXPow m hm F =
      algebraMap K[X] K⟮X⟯ (Polynomial.expand K m F.num) /
        algebraMap K[X] K⟮X⟯ (Polynomial.expand K m F.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [map_div₀, substXPow_algebraMap, substXPow_algebraMap]
  have hdvd_pow : (1 - Polynomial.C w * Polynomial.X ^ a) ∣
      1 - Polynomial.C (w ^ m) * Polynomial.X ^ (a * m) := by
    refine ⟨∑ j ∈ Finset.range m, (Polynomial.C w * Polynomial.X ^ a) ^ j, ?_⟩
    have hgeom := mul_neg_geom_sum (Polynomial.C w * Polynomial.X ^ a) m
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul] at hgeom
    exact hgeom.symm
  rcases hdvd_pow with ⟨Q, hQ⟩
  have hcopV : IsCoprime (Polynomial.expand K m F.denom)
      (1 - Polynomial.C w * Polynomial.X ^ a) := by
    refine ⟨Polynomial.expand K m S, Polynomial.expand K m T * Q, ?_⟩
    have hex := congrArg (Polynomial.expand K m) hST
    simp only [map_add, map_mul, map_sub, map_one, Polynomial.expand_C] at hex
    rw [map_pow (Polynomial.expand K m), Polynomial.expand_X, ← pow_mul, mul_comm m a, hQ] at hex
    linear_combination hex
  exact isCoprime_denom_of_eq_div hsub_eq hcopV

/-- Positive-integer key transformation: if `gcd(m, a) = 1` (`0 < a`, `0 < m`) and `w ≠ 0`, then
`underlinedConstTerm a (w ^ m) F = underlinedConstTerm a w (substXPow m hm F)`. -/
theorem underlinedConstTerm_substXPow {K : Type*} [Field K] {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    {w : K} (hw : w ≠ 0) (hcop_ma : Nat.Coprime m a) {F : K⟮X⟯}
    (hcop : IsCoprime F.denom (1 - Polynomial.C (w ^ m) * Polynomial.X ^ a)) :
    underlinedConstTerm a (w ^ m) F = underlinedConstTerm a w (substXPow m hm F) := by
  classical
  have hwm : w ^ m ≠ 0 := pow_ne_zero m hw
  let D : K[X] := 1 - Polynomial.C (w ^ m) * Polynomial.X ^ a
  let D₁ : K[X] := 1 - Polynomial.C w * Polynomial.X ^ a
  let A : K[X] := underlinedModPoly a (w ^ m) F
  have hA_deg : A.natDegree < a := underlinedModPoly_natDegree_lt ha (w ^ m) F
  have hA_dvd : D ∣ F.num - A * F.denom := dvd_num_sub_underlinedModPoly_mul_denom ha hwm hcop
  let Ã : K[X] := ∑ j ∈ Finset.range a,
    Polynomial.C (A.coeff j * w⁻¹ ^ ((j * m) / a)) * Polynomial.X ^ ((j * m) % a)
  have hÃ_deg : Ã.natDegree < a := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_)
      (Nat.sub_lt ha zero_lt_one)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (Nat.mod_lt _ ha))
  have hmod_pow : ∀ k : ℕ, D₁ ∣ Polynomial.X ^ k -
      Polynomial.C (w⁻¹ ^ (k / a)) * Polynomial.X ^ (k % a) := by
    intro k
    let q := k / a
    let r := k % a
    have hqr : a * q + r = k := Nat.div_add_mod k a
    refine ⟨(∑ i ∈ Finset.range q, (Polynomial.C w * Polynomial.X ^ a) ^ i) *
      (-Polynomial.C (w⁻¹ ^ q) * Polynomial.X ^ r), ?_⟩
    have hgeom := mul_neg_geom_sum (Polynomial.C w * Polynomial.X ^ a) q
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul] at hgeom
    calc
      Polynomial.X ^ k - Polynomial.C (w⁻¹ ^ q) * Polynomial.X ^ r
          = Polynomial.X ^ (a * q) * Polynomial.X ^ r -
              Polynomial.C (w⁻¹ ^ q) * Polynomial.X ^ r := by rw [← pow_add, hqr]
      _ = (Polynomial.C (w ^ q) * Polynomial.C (w⁻¹ ^ q)) * Polynomial.X ^ (a * q) *
            Polynomial.X ^ r - Polynomial.C (w⁻¹ ^ q) * Polynomial.X ^ r := by
          rw [← map_mul, ← mul_pow, mul_inv_cancel₀ hw, one_pow, map_one, one_mul]
      _ = (1 - Polynomial.C (w ^ q) * Polynomial.X ^ (a * q)) *
            (-Polynomial.C (w⁻¹ ^ q) * Polynomial.X ^ r) := by ring
      _ = D₁ * ((∑ i ∈ Finset.range q, (Polynomial.C w * Polynomial.X ^ a) ^ i) *
            (-Polynomial.C (w⁻¹ ^ q) * Polynomial.X ^ r)) := by
          rw [← hgeom, mul_assoc]
  have hA_exp : D₁ ∣ Polynomial.expand K m A - Ã := by
    have hA_sum : A = ∑ j ∈ Finset.range a, Polynomial.C (A.coeff j) * Polynomial.X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow' A hA_deg
    have hA_exp_eq : Polynomial.expand K m A =
        ∑ j ∈ Finset.range a, Polynomial.C (A.coeff j) * Polynomial.X ^ (j * m) := by
      conv_lhs => rw [hA_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Polynomial.expand_C, map_pow, Polynomial.expand_X, ← pow_mul, mul_comm m j]
    rw [hA_exp_eq]
    dsimp only [Ã]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [map_mul, mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right (hmod_pow (j * m)) _
  have hdvd_pow : D₁ ∣ 1 - Polynomial.C (w ^ m) * Polynomial.X ^ (a * m) := by
    refine ⟨∑ j ∈ Finset.range m, (Polynomial.C w * Polynomial.X ^ a) ^ j, ?_⟩
    have hgeom := mul_neg_geom_sum (Polynomial.C w * Polynomial.X ^ a) m
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul] at hgeom
    exact hgeom.symm
  have hEx_dvd : D₁ ∣ Polynomial.expand K m F.num -
      Polynomial.expand K m A * Polynomial.expand K m F.denom := by
    rcases hA_dvd with ⟨Q, hQ⟩
    dsimp only [D] at hQ
    have hex := congrArg (Polynomial.expand K m) hQ
    simp only [map_sub, map_mul, map_one, Polynomial.expand_C] at hex
    rw [map_pow (Polynomial.expand K m), Polynomial.expand_X, ← pow_mul, mul_comm m a] at hex
    rw [hex]
    exact dvd_mul_of_dvd_left hdvd_pow _
  have hÃ_dvd : D₁ ∣ Polynomial.expand K m F.num - Ã * Polynomial.expand K m F.denom := by
    have h := dvd_add hEx_dvd (dvd_mul_of_dvd_left hA_exp (Polynomial.expand K m F.denom))
    rwa [show (Polynomial.expand K m F.num -
        Polynomial.expand K m A * Polynomial.expand K m F.denom) +
      (Polynomial.expand K m A - Ã) * Polynomial.expand K m F.denom =
      Polynomial.expand K m F.num - Ã * Polynomial.expand K m F.denom by ring] at h
  have hden_ne : Polynomial.expand K m F.denom ≠ 0 := by
    have h := (Polynomial.expand_injective hm).ne (RatFunc.denom_ne_zero F)
    rwa [map_zero] at h
  have hsub_eq : substXPow m hm F =
      algebraMap K[X] K⟮X⟯ (Polynomial.expand K m F.num) /
        algebraMap K[X] K⟮X⟯ (Polynomial.expand K m F.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [map_div₀, substXPow_algebraMap, substXPow_algebraMap]
  have hcopV : IsCoprime (Polynomial.expand K m F.denom) D₁ := by
    rcases hcop with ⟨S, T, hST⟩
    rcases hdvd_pow with ⟨Q, hQ⟩
    refine ⟨Polynomial.expand K m S, Polynomial.expand K m T * Q, ?_⟩
    have hex := congrArg (Polynomial.expand K m) hST
    simp only [map_add, map_mul, map_sub, map_one, Polynomial.expand_C] at hex
    rw [map_pow (Polynomial.expand K m), Polynomial.expand_X, ← pow_mul, mul_comm m a, hQ] at hex
    linear_combination hex
  rw [underlinedConstTerm_eq_eval_zero_of_dvd ha hw hden_ne hsub_eq hcopV hÃ_deg hÃ_dvd,
    underlinedConstTerm_eq_eval_zero ha]
  dsimp only [Ã]
  have hsum_eval :
      (∑ j ∈ Finset.range a,
        Polynomial.C (A.coeff j * w⁻¹ ^ ((j * m) / a)) * Polynomial.X ^ ((j * m) % a)).eval 0 =
        A.eval 0 := by
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
    · simp [A, Polynomial.coeff_zero_eq_eval_zero]
    · intro j hj hne0
      have hlt : j < a := Finset.mem_range.mp hj
      have hm_dvd : (j * m) % a ≠ 0 := by
        intro h0
        have hdvd_jm : a ∣ j * m := Nat.dvd_of_mod_eq_zero h0
        have hdvd_j : a ∣ j := hcop_ma.symm.dvd_of_dvd_mul_right hdvd_jm
        exact hne0 (Nat.eq_zero_of_dvd_of_lt hdvd_j hlt)
      simp [hm_dvd]
    · intro h0
      exact absurd (Finset.mem_range.mpr ha) h0
  rw [hsum_eval]

private lemma isCoprime_revPoly_denom {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K}
    (hz : z ≠ 0) (V : K[X]) (d : ℕ) (hV_le : V.natDegree ≤ d) (ha_le : a ≤ d)
    (hcop : IsCoprime V (1 - Polynomial.C z * Polynomial.X ^ a)) :
    IsCoprime (revPoly d V) (1 - Polynomial.C z⁻¹ * Polynomial.X ^ a) := by
  let D : K[X] := 1 - Polynomial.C z * Polynomial.X ^ a
  let D' : K[X] := 1 - Polynomial.C z⁻¹ * Polynomial.X ^ a
  rcases hcop with ⟨S, T, hST⟩
  let k₁ : ℕ := max S.natDegree T.natDegree
  have hS_le : S.natDegree ≤ k₁ := le_max_left _ _
  have hT_le : T.natDegree ≤ k₁ + (d - a) := (le_max_right _ _).trans (Nat.le_add_right _ _)
  have h1 := revPoly_mul hS_le hV_le
  have hD_deg : D.natDegree ≤ a := (natDegree_one_sub_C_mul_X_pow ha hz).le
  have h2 := revPoly_mul hT_le hD_deg
  have hk_eq : k₁ + (d - a) + a = k₁ + d := by omega
  rw [hk_eq, revPoly_one_sub_C_mul_X_pow ha hz] at h2
  have hadd := congrArg (revPoly (k₁ + d)) hST
  rw [revPoly_add, revPoly_one, h1, h2] at hadd
  rcases Polynomial.isCoprime_X_pow_one_sub_C_mul_X_pow (k₁ + d) ha z⁻¹ with ⟨U₁, U₂, hU12⟩
  refine ⟨U₁ * revPoly k₁ S, U₁ * (revPoly (k₁ + (d - a)) T * (-Polynomial.C z)) + U₂, ?_⟩
  calc
    U₁ * revPoly k₁ S * revPoly d V +
        (U₁ * (revPoly (k₁ + (d - a)) T * (-Polynomial.C z)) + U₂) * D'
        = U₁ * (revPoly k₁ S * revPoly d V +
            revPoly (k₁ + (d - a)) T * (-Polynomial.C z * D')) + U₂ * D' := by ring
    _ = U₁ * (Polynomial.X ^ (k₁ + d)) + U₂ * D' := by rw [hadd]
    _ = 1 := hU12

/-- Inversion preserves coprimality of denominators (sending `z` to `z⁻¹`). -/
theorem isCoprime_denom_invXHom {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K} (hz : z ≠ 0)
    {F : K⟮X⟯} (hcop : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a)) :
    IsCoprime (invXHom K F).denom (1 - Polynomial.C z⁻¹ * Polynomial.X ^ a) := by
  let d : ℕ := max F.num.natDegree (F.denom.natDegree + a)
  have hU_le : F.num.natDegree ≤ d := le_max_left _ _
  have hV_le : F.denom.natDegree ≤ d := (Nat.le_add_right _ a).trans (le_max_right _ _)
  have ha_le : a ≤ d := (Nat.le_add_left a _).trans (le_max_right _ _)
  have hinv_eq : invXHom K F =
      algebraMap K[X] K⟮X⟯ (revPoly d F.num) / algebraMap K[X] K⟮X⟯ (revPoly d F.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [map_div₀, invXHom_algebraMap, invXHom_algebraMap, algebraMap_revPoly hU_le,
      algebraMap_revPoly hV_le, mul_div_mul_left _ _ (pow_ne_zero d RatFunc.X_ne_zero)]
  exact isCoprime_denom_of_eq_div hinv_eq
    (isCoprime_revPoly_denom ha hz F.denom d hV_le ha_le hcop)

/-- Inversion key transformation: if `0 < a` and `z ≠ 0`, then
`underlinedConstTerm a z F = underlinedConstTerm a z⁻¹ (invXHom K F)`. -/
theorem underlinedConstTerm_invX {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {z : K} (hz : z ≠ 0)
    {F : K⟮X⟯} (hcop : IsCoprime F.denom (1 - Polynomial.C z * Polynomial.X ^ a)) :
    underlinedConstTerm a z F = underlinedConstTerm a z⁻¹ (invXHom K F) := by
  classical
  let D : K[X] := 1 - Polynomial.C z * Polynomial.X ^ a
  let D' : K[X] := 1 - Polynomial.C z⁻¹ * Polynomial.X ^ a
  let A : K[X] := underlinedModPoly a z F
  have hA_deg : A.natDegree < a := underlinedModPoly_natDegree_lt ha z F
  rcases dvd_num_sub_underlinedModPoly_mul_denom ha hz hcop with ⟨Q, hQ⟩
  let d : ℕ := max F.num.natDegree (F.denom.natDegree + a)
  have hU_le : F.num.natDegree ≤ d := le_max_left _ _
  have hV_le : F.denom.natDegree ≤ d - a := by omega
  have ha_le : a ≤ d := (Nat.le_add_left a _).trans (le_max_right _ _)
  have hV_le_d : F.denom.natDegree ≤ d := (Nat.le_add_right _ a).trans (le_max_right _ _)
  have hAV_le : (A * F.denom).natDegree ≤ d :=
    (Polynomial.natDegree_mul_le (p := A) (q := F.denom)).trans
      ((Nat.add_le_add_right hA_deg.le _).trans (by omega))
  have hQ_le : Q.natDegree ≤ d - a := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hD_ne : D ≠ 0 := Polynomial.ne_zero_of_natDegree_gt
        (by rw [natDegree_one_sub_C_mul_X_pow ha hz]; exact ha)
      have hQD_deg : Q.natDegree + a = (F.num - A * F.denom).natDegree := by
        rw [hQ, mul_comm, Polynomial.natDegree_mul hQ0 hD_ne, natDegree_one_sub_C_mul_X_pow ha hz]
      have hle : (F.num - A * F.denom).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hU_le hAV_le)
      omega
  have hrev_U_sub : revPoly d F.num - revPoly a A * revPoly (d - a) F.denom =
      revPoly (d - a) Q * (-Polynomial.C z * D') := by
    have hk : d - a + a = d := Nat.sub_add_cancel ha_le
    have h1 := revPoly_mul hA_deg.le hV_le
    have h2 := revPoly_mul hQ_le (natDegree_one_sub_C_mul_X_pow ha hz).le
    rw [add_comm a (d - a), hk] at h1
    rw [hk, revPoly_one_sub_C_mul_X_pow ha hz] at h2
    have hQ' : F.num - A * F.denom = Q * D := by rw [hQ, mul_comm]
    have hsub := congrArg (revPoly d) hQ'
    rw [revPoly_sub, h1, h2] at hsub
    exact hsub
  have hrev_V_eq : revPoly d F.denom = Polynomial.X ^ a * revPoly (d - a) F.denom := by
    have h1 := revPoly_mul (d₁ := a) (P := (1 : K[X])) (Q := F.denom) (by simp) hV_le
    rw [Nat.add_sub_cancel' ha_le, one_mul, revPoly_one] at h1
    exact h1
  let sIco : Finset ℕ := (Finset.range a).erase 0
  let Ã : K[X] := Polynomial.C (A.coeff 0) +
    ∑ j ∈ sIco, Polynomial.C (A.coeff j * z⁻¹) * Polynomial.X ^ (a - j)
  have hÃ_deg : Ã.natDegree < a := by
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (by simpa using ha) ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_)
      (Nat.sub_lt ha zero_lt_one)
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hÃ_mul_z : Ã * Polynomial.C z = Polynomial.C (A.coeff 0) * Polynomial.C z +
      ∑ j ∈ sIco, Polynomial.C (A.coeff j) * Polynomial.X ^ (a - j) := by
    dsimp only [Ã]
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, mul_comm (Polynomial.X ^ (a - j)), ← mul_assoc, ← map_mul,
      mul_assoc, inv_mul_cancel₀ hz, mul_one]
  have hrevA_eq : revPoly a A = Polynomial.C (A.coeff 0) * Polynomial.X ^ a +
      ∑ j ∈ sIco, Polynomial.C (A.coeff j) * Polynomial.X ^ (a - j) := by
    dsimp [revPoly, sIco]
    rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt hA_deg, map_zero,
      zero_mul, add_zero, ← Finset.add_sum_erase (Finset.range a) _ (Finset.mem_range.mpr ha),
      Nat.sub_zero]
  have hdiffA : revPoly a A - Ã * Polynomial.X ^ a =
      (Polynomial.C (A.coeff 0) - Ã) * (-Polynomial.C z * D') := by
    have hXz : Polynomial.X ^ a - Polynomial.C z = -Polynomial.C z * D' := by
      dsimp [D']
      rw [mul_sub, mul_one, neg_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul]
      ring
    calc
      revPoly a A - Ã * Polynomial.X ^ a
          = (revPoly a A - Ã * Polynomial.C z) - Ã * (Polynomial.X ^ a - Polynomial.C z) := by ring
      _ = (Polynomial.C (A.coeff 0) * (Polynomial.X ^ a - Polynomial.C z)) -
            Ã * (Polynomial.X ^ a - Polynomial.C z) := by rw [hrevA_eq, hÃ_mul_z]; ring
      _ = (Polynomial.C (A.coeff 0) - Ã) * (Polynomial.X ^ a - Polynomial.C z) := by ring
      _ = (Polynomial.C (A.coeff 0) - Ã) * (-Polynomial.C z * D') := by rw [hXz]
  have hÃ_dvd : D' ∣ revPoly d F.num - Ã * revPoly d F.denom := by
    have hsplit : revPoly d F.num - Ã * revPoly d F.denom =
        (revPoly d F.num - revPoly a A * revPoly (d - a) F.denom) +
          (revPoly a A - Ã * Polynomial.X ^ a) * revPoly (d - a) F.denom := by
      rw [hrev_V_eq]; ring
    rw [hsplit, hrev_U_sub, hdiffA]
    refine dvd_add ⟨revPoly (d - a) Q * (-Polynomial.C z), by ring⟩
      ⟨(Polynomial.C (A.coeff 0) - Ã) * (-Polynomial.C z) * revPoly (d - a) F.denom, by ring⟩
  have hinv_eq : invXHom K F =
      algebraMap K[X] K⟮X⟯ (revPoly d F.num) / algebraMap K[X] K⟮X⟯ (revPoly d F.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [map_div₀, invXHom_algebraMap, invXHom_algebraMap, algebraMap_revPoly hU_le,
      algebraMap_revPoly hV_le_d, mul_div_mul_left _ _ (pow_ne_zero d RatFunc.X_ne_zero)]
  have hcopV' : IsCoprime (revPoly d F.denom) D' :=
    isCoprime_revPoly_denom ha hz F.denom d hV_le_d ha_le hcop
  have hV_ne : revPoly d F.denom ≠ 0 := by
    intro h0
    rw [h0, isCoprime_zero_left] at hcopV'
    have hdeg0 : D'.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcopV'
    rw [natDegree_one_sub_C_mul_X_pow ha (inv_ne_zero hz)] at hdeg0
    omega
  rw [underlinedConstTerm_eq_eval_zero_of_dvd ha (inv_ne_zero hz) hV_ne hinv_eq hcopV' hÃ_deg
    hÃ_dvd, underlinedConstTerm_eq_eval_zero ha]
  have hsum0 : (∑ j ∈ sIco, Polynomial.C (A.coeff j * z⁻¹) * Polynomial.X ^ (a - j)).eval 0 =
      0 := by
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_zero]
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hlt : j < a := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    have hja : a - j ≠ 0 := by omega
    simp [hja]
  dsimp only [Ã]
  rw [Polynomial.eval_add, Polynomial.eval_C, hsum0, add_zero, Polynomial.coeff_zero_eq_eval_zero]

/-- General Xin–Zhang key transformation: if `0 < a`, `w ≠ 0`, `u ≠ 0`,
`Nat.Coprime u.natAbs a`, and `IsCoprime F.denom (1 - C (w ^ u) * X ^ a)`, then
`underlinedConstTerm a (w ^ u) F = underlinedConstTerm a w (substZPow u hu F)`. -/
theorem underlinedConstTerm_keyTransform {K : Type*} [Field K] {a : ℕ} (ha : 0 < a) {w : K}
    (hw : w ≠ 0) {u : ℤ} (hu : u ≠ 0) (hcop_ua : Nat.Coprime u.natAbs a) {F : K⟮X⟯}
    (hcop : IsCoprime F.denom (1 - Polynomial.C (w ^ u) * Polynomial.X ^ a)) :
    underlinedConstTerm a (w ^ u) F = underlinedConstTerm a w (substZPow u hu F) := by
  have hm : 0 < u.natAbs := Int.natAbs_pos.mpr hu
  dsimp only [substZPow]
  split_ifs with hpos
  · have hwu : w ^ u = w ^ u.natAbs := by
      nth_rw 1 [← Int.natAbs_of_nonneg hpos, zpow_natCast]
    rw [hwu] at hcop ⊢
    exact underlinedConstTerm_substXPow ha hm hw hcop_ua hcop
  · have hu_eq : u = -(u.natAbs : ℤ) := by omega
    have hwu_inv : (w ^ u)⁻¹ = w ^ u.natAbs := by
      nth_rw 1 [hu_eq]
      rw [zpow_neg, zpow_natCast, inv_inv]
    have hwu_ne : w ^ u ≠ 0 := zpow_ne_zero u hw
    have hcop_inv : IsCoprime (invXHom K F).denom
        (1 - Polynomial.C (w ^ u.natAbs) * Polynomial.X ^ a) := by
      rw [← hwu_inv]
      exact isCoprime_denom_invXHom ha hwu_ne hcop
    have h1 := underlinedConstTerm_invX ha hwu_ne hcop
    rw [hwu_inv] at h1
    have h2 := underlinedConstTerm_substXPow ha hm hw hcop_ua hcop_inv
    have hcomm : substXPow u.natAbs hm (invXHom K F) =
        invXHom K (substXPow u.natAbs hm F) := by
      have hcomp : ∀ r : K[X],
          Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯) (Polynomial.expand K u.natAbs r) =
            substXPow u.natAbs hm (Polynomial.aeval (RatFunc.X⁻¹ : K⟮X⟯) r) := by
        intro r
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ hr₁ hr₂ => simp only [map_add, hr₁, hr₂]
        | monomial n c =>
          simp only [Polynomial.expand_monomial, Polynomial.aeval_monomial,
            RatFunc.algebraMap_eq_C, map_mul, map_inv₀, map_pow, substXPow_C, substXPow_X,
            inv_pow, ← pow_mul, mul_comm n]
      induction F using RatFunc.induction_on with
      | f p q _ => simp only [map_div₀, invXHom_algebraMap, substXPow_algebraMap, hcomp p, hcomp q]
    rw [h1, h2, hcomm]
    rfl

end KeyTransformation

end RatFunc
