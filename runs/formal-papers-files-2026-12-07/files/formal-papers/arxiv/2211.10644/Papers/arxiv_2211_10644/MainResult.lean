module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Robu, "A Generalisation of Euler
   Totient Function", arXiv:2211.10644v1, https://arxiv.org/abs/2211.10644v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10644.Defs
public import Papers.arxiv_2211_10644.GaloisDensity
public import Papers.arxiv_2211_10644.Mertens
public import Papers.arxiv_2211_10644.TotientFormula

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Main Asymptotic Lower Bound for the Generalized Euler Totient Function

This module completes the formalization of Vlad Robu's *A Generalisation of Euler's Totient
Function* (`arXiv:2211.10644`), all proved under standard Lean axioms:

* Theorem 2.1 (`main.tex:274-278`): for any nonconstant irreducible $P \in \mathbb{Z}[X]$ of
  degree $d$ with fixed divisor $\delta = \gcd_{k \ge 0} P(k)$ and root-fixing Galois proportion
  $q$, there exists a constant $c > 0$ (independent of $\varepsilon$) such that for every
  $\varepsilon > 0$ and all sufficiently large $n \ge 2$ with $\gcd(n, \delta) = 1$,
  $\varphi_P(n) \ge c n (\log \log n)^{-q d - \varepsilon}$.
* Section 3 (`main.tex:348`): the explicit-constant degree-$d$ lower bound obtained by bounding
  $f_P(p) \le d$ directly without introducing $-\varepsilon$.
* Section 3 (`main.tex:352`): the degree-one comparison relating $\varphi_P(n)$ to the classical
  Euler totient bound when $\deg P = 1$ (equivalently $q = 1$).
* Intended-domain non-vacuity checks witnessing that the hypotheses of Theorem 2.1 are jointly
  satisfied by genuine irreducible polynomials of degree $d \ge 2$ (specifically $P(X) = X^2 + 1$
  and $P(X) = X^2 + X + 2$ with nontrivial fixed divisor $\delta = 2$).

## Main declarations

- `Papers.«arxiv-2211.10644».theorem_2_1`
- `Papers.«arxiv-2211.10644».phiPoly_lower_bound_degree_explicit`
- `Papers.«arxiv-2211.10644».phiPoly_degree_one_ge_totient`
- `Papers.«arxiv-2211.10644».phiPoly_degree_one_lower_bound`
- `Papers.«arxiv-2211.10644».theorem_2_1_nonvacuous_quadratic`
- `Papers.«arxiv-2211.10644».theorem_2_1_nonvacuous_nontrivial_fixedDivisor`

## Source correspondence

`main.tex` (`arXiv:2211.10644`):
- Section 2 (`main.tex:274-278`, proof `main.tex:328-342`): `theorem_2_1`.
- Section 3 (`main.tex:348`): `phiPoly_lower_bound_degree_explicit`.
- Section 3 (`main.tex:350-354`): `phiPoly_degree_one_ge_totient`, `phiPoly_degree_one_lower_bound`.
-/

@[expose] public section

open Filter Polynomial Finset
open scoped Topology

namespace Papers.arxiv_2211_10644

/-! ### Main Theorem (Theorem 2.1) -/

section MainTheorem

attribute [local instance] Gal.splits_ℚ_ℂ

private lemma smallPrimeProd_const_pos (d : ℕ) :
    0 < ∏ p ∈ Nat.primesLE d, (1 / (p : ℝ)) :=
  Finset.prod_pos fun p hp ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
    exact one_div_pos.mpr hp_pos

private lemma pi2Prime_lower_bound {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    let C : ℝ := ∏ k ∈ Finset.Icc 1 P.natDegree,
      Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p))
    0 < C ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          C * (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (P.natDegree : ℝ)) - ε) ≤
            midPrimeProd P n := by
  classical
  let d : ℕ := P.natDegree
  let α : ℕ → ℝ := fun k ↦
    (Nat.card {σ : (P.map (Int.castRingHom ℚ)).Gal //
        ((Gal.galActionHom (P.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType).count 1 = k} : ℝ) /
      (Nat.card (P.map (Int.castRingHom ℚ)).Gal : ℝ)
  let C : ℝ := ∏ k ∈ Finset.Icc 1 d,
    Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p))
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨hC_pos, fun ε hε ↦ ?_⟩
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hlogloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hloglog_top
  have hstep_k : ∀ k ∈ Finset.Icc 1 d,
      ∀ᶠ n : ℕ in atTop,
        primeReciprocalSum (primeSetWithRootCount P k) (Real.log (n : ℝ)) ≤
          (α k + ε / ((k : ℝ) * (d : ℝ))) * Real.log (Real.log (Real.log (n : ℝ))) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdeg
    have hδ_pos : 0 < ε / ((k : ℝ) * (d : ℝ)) := div_pos hε (mul_pos hk_pos hd_pos)
    have hdens : NumberField.Set.HasNaturalDensity (primeIdealSetWithRootCount P k) (α k) :=
      hasNaturalDensity_primeIdealSetWithRootCount hP hdeg k
    have hlim : Tendsto
        (fun x : ℝ ↦ primeReciprocalSum (primeSetWithRootCount P k) x / Real.log (Real.log x))
        atTop (𝓝 (α k)) :=
      tendsto_primeReciprocalSum_div_log_log_of_hasNaturalDensity hdens
    have hev_div : ∀ᶠ n : ℕ in atTop,
        primeReciprocalSum (primeSetWithRootCount P k) (Real.log (n : ℝ)) /
            Real.log (Real.log (Real.log (n : ℝ))) <
          α k + ε / ((k : ℝ) * (d : ℝ)) :=
      (hlim.comp hlog_top).eventually (gt_mem_nhds (lt_add_of_pos_right (α k) hδ_pos))
    filter_upwards [hev_div, hlogloglog_top.eventually_gt_atTop (0 : ℝ)] with n hdiv hpos
    exact ((div_lt_iff₀ hpos).mp hdiv).le
  have hall_k : ∀ᶠ n : ℕ in atTop,
      ∀ k ∈ Finset.Icc 1 d,
        primeReciprocalSum (primeSetWithRootCount P k) (Real.log (n : ℝ)) ≤
          (α k + ε / ((k : ℝ) * (d : ℝ))) * Real.log (Real.log (Real.log (n : ℝ))) :=
    (Finset.eventually_all (Finset.Icc 1 d)).mpr hstep_k
  have hev_all : ∀ᶠ n : ℕ in atTop,
      C * (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε) ≤
        midPrimeProd P n := by
    filter_upwards [hall_k, hloglog_top.eventually_gt_atTop (1 : ℝ)] with n hn hll1
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hll1
    have hpi2 := midPrimeProd_ge_pi2Prime hP hdeg n
    have hfactor_le : ∀ k ∈ Finset.Icc 1 d,
        Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p) -
            (k : ℝ) * ((α k + ε / ((k : ℝ) * (d : ℝ))) *
              Real.log (Real.log (Real.log (n : ℝ))))) ≤
          ∏ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊,
            (primeSetWithRootCount P k).mulIndicator
              (fun p : ℕ ↦ 1 - (k : ℝ) / (p : ℝ)) p := by
      intro k hk
      have hk_le : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hset_eq : primeSetWithRootCount P k ∩ {p | d < p} = primeSetWithRootCount P k := by
        ext p
        simp only [Set.mem_inter_iff, mem_primeSetWithRootCount_iff, Set.mem_ofPred_eq,
          and_iff_left_iff_imp]
        exact fun h ↦ h.2.1
      have hdef := prod_one_sub_div_ge_exp_defect (primeSetWithRootCount P k) hk_le
        (Real.log (n : ℝ))
      rw [hset_eq] at hdef
      refine le_trans ?_ hdef
      apply Real.exp_le_exp.mpr
      have hk_bound := hn k hk
      have hmul := mul_le_mul_of_nonneg_left hk_bound (Nat.cast_nonneg k)
      linarith
    have hprod_le :
        (∏ k ∈ Finset.Icc 1 d,
          Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p) -
            (k : ℝ) * ((α k + ε / ((k : ℝ) * (d : ℝ))) *
              Real.log (Real.log (Real.log (n : ℝ)))))) ≤ midPrimeProd P n :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfactor_le).trans hpi2
    have hsplit :
        (∏ k ∈ Finset.Icc 1 d,
          Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p) -
            (k : ℝ) * ((α k + ε / ((k : ℝ) * (d : ℝ))) *
              Real.log (Real.log (Real.log (n : ℝ)))))) =
          C * Real.exp
            (-(∑ k ∈ Finset.Icc 1 d,
                (k : ℝ) * (α k + ε / ((k : ℝ) * (d : ℝ)))) *
              Real.log (Real.log (Real.log (n : ℝ)))) := by
      simp_rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [← Real.exp_sum]
      congr 1
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_exp :
        (∑ k ∈ Finset.Icc 1 d, (k : ℝ) * (α k + ε / ((k : ℝ) * (d : ℝ)))) =
          rootFixProportion P r * (d : ℝ) + ε := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
      have hterm : ∀ k ∈ Finset.Icc 1 d,
          (k : ℝ) * (α k + ε / ((k : ℝ) * (d : ℝ))) = (k : ℝ) * α k + ε / (d : ℝ) := by
        intro k hk
        have hk_ne : (k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        field_simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        sum_mul_fixCount_density_eq hP hdeg r, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel₀ _ hd_ne]
    rw [hsplit, hsum_exp] at hprod_le
    have hrpow_eq :
        (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε) =
          Real.exp ((-(rootFixProportion P r * (d : ℝ)) - ε) *
            Real.log (Real.log (Real.log (n : ℝ)))) := by
      rw [Real.rpow_def_of_pos hll_pos, mul_comm]
    rw [hrpow_eq]
    have harg : (-(rootFixProportion P r * (d : ℝ)) - ε) *
          Real.log (Real.log (Real.log (n : ℝ))) =
        -(rootFixProportion P r * (d : ℝ) + ε) * Real.log (Real.log (Real.log (n : ℝ))) := by
      ring
    rwa [harg]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
  exact ⟨N, hN⟩

/-- Asymptotic lower bound for the generalized Euler totient function: let $P \in \mathbb{Z}[X]$
be a nonconstant irreducible polynomial of degree $d = \deg P$, let
$\delta = \gcd_{k \ge 0} P(k)$ be its fixed divisor, and let $q$ be the proportion of permutations
in $\mathrm{Gal}(P / \mathbb{Q})$ fixing a given root $r$ of $P$. Then there exists a constant
$c > 0$ (independent of $\varepsilon$) such that for every $\varepsilon > 0$ there exists
$N(\varepsilon)$ with
$$\varphi_P(n) \ge c \, n \, (\log \log n)^{-q d - \varepsilon}$$
for all integers $n \ge 2$ with $\gcd(n, \delta) = 1$ and $n > N(\varepsilon)$. -/
theorem theorem_2_1 {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    {E : Type*} [Field E] [Algebra ℚ E]
    [Fact (((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ E)).Splits)]
    (r : (P.map (Int.castRingHom ℚ)).rootSet E) :
    ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → Nat.Coprime n (fixedDivisor P) → N < n →
          c * (n : ℝ) *
            (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (P.natDegree : ℝ)) - ε) ≤
              (phiPoly P n : ℝ) := by
  set d : ℕ := P.natDegree
  set C₁ : ℝ := ∏ p ∈ Nat.primesLE d, (1 / (p : ℝ))
  have hC₁_pos : 0 < C₁ := smallPrimeProd_const_pos d
  obtain ⟨hC₂_pos, hpi2⟩ := pi2Prime_lower_bound hP hdeg r
  set C₂ : ℝ := ∏ k ∈ Finset.Icc 1 d,
    Real.exp (-(∑' p : ℕ, EulerProduct.mertensLogDefect (k : ℝ) p))
  set c : ℝ := C₁ * C₂ * (99 / 100 : ℝ)
  have hc_pos : 0 < c := mul_pos (mul_pos hC₁_pos hC₂_pos) (by norm_num)
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := hpi2 ε hε
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    ((tendsto_one_sub_div_log_rpow (d : ℝ)).eventually
      (lt_mem_nhds (by norm_num : (99 / 100 : ℝ) < 1)))
  set N₁ : ℕ := ⌈Real.exp ((d : ℝ) + 1)⌉₊
  refine ⟨max N₁ (max N₂ N₃), fun n _ hcop hn ↦ ?_⟩
  have hn_gt_N₁ : N₁ < n := (le_max_left _ _).trans_lt hn
  have hn_ge_N₂ : N₂ ≤ n := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hn.le
  have hn_ge_N₃ : N₃ ≤ n := (le_max_right _ _ |>.trans (le_max_right _ _)).trans hn.le
  have hn_exp : Real.exp ((d : ℝ) + 1) < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn_gt_N₁)
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans hn_exp
  have hsplit := phiPoly_div_eq_prod_three_parts P hn_exp
  have h1 : C₁ ≤ smallPrimeProd P n := smallPrimeProd_lower_bound hcop
  have h2 : C₂ * (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε) ≤
      midPrimeProd P n := hN₂ n hn_ge_N₂
  have h3 : (99 / 100 : ℝ) ≤ largePrimeProd P n :=
    (hN₃ n hn_ge_N₃).le.trans (largePrimeProd_lower_bound hP hdeg hn_exp)
  have hlog : (d : ℝ) + 1 < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hn_exp
    rwa [Real.log_exp] at this
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact Real.log_pos hlog_gt1
  have hrpow_pos : 0 < (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε) :=
    Real.rpow_pos_of_pos hll_pos _
  have hprod12 : C₁ * (C₂ * (Real.log (Real.log (n : ℝ))) ^
      (-(rootFixProportion P r * (d : ℝ)) - ε)) ≤ smallPrimeProd P n * midPrimeProd P n :=
    mul_le_mul h1 h2 (mul_nonneg hC₂_pos.le hrpow_pos.le) (hC₁_pos.le.trans h1)
  have hprod123 :
      c * (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε) ≤
        smallPrimeProd P n * midPrimeProd P n * largePrimeProd P n := by
    have hmul := mul_le_mul hprod12 h3 (by norm_num)
      ((mul_pos hC₁_pos (mul_pos hC₂_pos hrpow_pos)).le.trans hprod12)
    calc c * (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε)
        = C₁ * (C₂ * (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε)) *
            (99 / 100 : ℝ) := by dsimp only [c]; ring
      _ ≤ smallPrimeProd P n * midPrimeProd P n * largePrimeProd P n := hmul
  rw [← hsplit] at hprod123
  have hmul_n := mul_le_mul_of_nonneg_right hprod123 hn_pos.le
  rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul_n
  calc c * (n : ℝ) *
        (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε)
      = c * (Real.log (Real.log (n : ℝ))) ^ (-(rootFixProportion P r * (d : ℝ)) - ε) * (n : ℝ) :=
        by ring
    _ ≤ (phiPoly P n : ℝ) := hmul_n

end MainTheorem

/-! ### Section 3 Remarks: Explicit-Constant Degree-$d$ Bound and Degree-$1$ Comparison -/

section FinalRemarks

/-- Explicit-constant degree-$d$ lower bound avoiding $-\varepsilon$: for a nonconstant irreducible
polynomial $P \in \mathbb{Z}[X]$ of degree $d = \deg P$, there exists a lower bound
$b(n) \le \varphi_P(n)$ valid for all $n > e^{d + 1}$ with $\gcd(n, \delta) = 1$ such that
$b(n) \sim \bigl(\prod_{p \le d} \frac{1}{p}\bigr) \cdot \mathrm{mertensGenConst}(d)^d \cdot
n / (\log \log n)^d$. -/
theorem phiPoly_lower_bound_degree_explicit {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) :
    ∃ b : ℕ → ℝ,
      (∀ n : ℕ, Real.exp ((P.natDegree : ℝ) + 1) < (n : ℝ) →
        Nat.Coprime n (fixedDivisor P) → b n ≤ (phiPoly P n : ℝ)) ∧
      Asymptotics.IsEquivalent Filter.atTop b
        (fun n : ℕ ↦
          (∏ p ∈ Nat.primesLE P.natDegree, (1 / (p : ℝ))) *
            (EulerProduct.mertensGenConst (P.natDegree : ℝ)) ^ P.natDegree *
            (n : ℝ) / (Real.log (Real.log (n : ℝ))) ^ P.natDegree) := by
  set d : ℕ := P.natDegree
  set C₁ : ℝ := ∏ p ∈ Nat.primesLE d, (1 / (p : ℝ))
  have hC₁_pos : 0 < C₁ := smallPrimeProd_const_pos d
  let b : ℕ → ℝ := fun n ↦
    (n : ℝ) * C₁ * EulerProduct.mertensGenProd (d : ℝ) (Real.log (n : ℝ)) *
      (1 - (d : ℝ) / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
  refine ⟨b, ?_, ?_⟩
  · intro n hn hcop
    have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans hn
    have hlog : (d : ℝ) + 1 < Real.log (n : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hn
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hbase_pos : 0 < 1 - (d : ℝ) / Real.log (n : ℝ) := by
      rw [sub_pos, div_lt_one hlog_pos]; linarith
    have h1 : C₁ ≤ smallPrimeProd P n := smallPrimeProd_lower_bound hcop
    have h2 : EulerProduct.mertensGenProd (d : ℝ) (Real.log (n : ℝ)) ≤ midPrimeProd P n :=
      midPrimeProd_ge_mertensGenProd hP hdeg n
    have h3 : (1 - (d : ℝ) / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        largePrimeProd P n := largePrimeProd_lower_bound hP hdeg hn
    have h12 : C₁ * EulerProduct.mertensGenProd (d : ℝ) (Real.log (n : ℝ)) ≤
        smallPrimeProd P n * midPrimeProd P n :=
      mul_le_mul h1 h2 (EulerProduct.mertensGenProd_pos _ _).le (hC₁_pos.le.trans h1)
    have h123 :
        C₁ * EulerProduct.mertensGenProd (d : ℝ) (Real.log (n : ℝ)) *
            (1 - (d : ℝ) / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          smallPrimeProd P n * midPrimeProd P n * largePrimeProd P n :=
      mul_le_mul h12 h3 (Real.rpow_nonneg hbase_pos.le _)
        ((mul_pos hC₁_pos (EulerProduct.mertensGenProd_pos _ _)).le.trans h12)
    rw [← phiPoly_div_eq_prod_three_parts P hn] at h123
    have hmul := mul_le_mul_of_nonneg_left h123 hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    simpa only [b, mul_assoc] using hmul
  · have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog_top
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdeg
    have hmg_lim :=
      (EulerProduct.tendsto_mertensGenProd_mul_rpow_log hd_pos).comp hlog_top
    have hconst_pos : 0 < (EulerProduct.mertensGenConst (d : ℝ)) ^ d :=
      pow_pos (EulerProduct.mertensGenConst_pos _) d
    have hmg_equiv : Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ EulerProduct.mertensGenProd (d : ℝ) (Real.log (n : ℝ)))
        (fun n : ℕ ↦ (EulerProduct.mertensGenConst (d : ℝ)) ^ d /
          (Real.log (Real.log (n : ℝ))) ^ d) := by
      have hne : ∀ᶠ n : ℕ in atTop,
          (EulerProduct.mertensGenConst (d : ℝ)) ^ d / (Real.log (Real.log (n : ℝ))) ^ d ≠ 0 := by
        filter_upwards [hloglog_top.eventually_gt_atTop (0 : ℝ)] with n hn
        exact div_ne_zero hconst_pos.ne' (pow_ne_zero d hn.ne')
      rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
      have hdiv_lim : Tendsto
          (fun n : ℕ ↦
            (EulerProduct.mertensGenProd (d : ℝ) (Real.log (n : ℝ)) *
              (Real.log (Real.log (n : ℝ))) ^ (d : ℝ)) /
              (EulerProduct.mertensGenConst (d : ℝ)) ^ (d : ℝ))
          atTop (𝓝 1) := by
        have h := hmg_lim.div_const ((EulerProduct.mertensGenConst (d : ℝ)) ^ (d : ℝ))
        rw [div_self (Real.rpow_pos_of_pos (EulerProduct.mertensGenConst_pos _) _).ne'] at h
        exact h
      refine hdiv_lim.congr' ?_
      filter_upwards [hloglog_top.eventually_gt_atTop (0 : ℝ)] with n hn
      simp only [Pi.div_apply, Real.rpow_natCast]
      have hpow0 : (Real.log (Real.log (n : ℝ))) ^ d ≠ 0 := pow_ne_zero d hn.ne'
      have hcp0 : (EulerProduct.mertensGenConst (d : ℝ)) ^ d ≠ 0 := hconst_pos.ne'
      field_simp
    have htail_equiv : Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦
          (1 - (d : ℝ) / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
        (fun _ : ℕ ↦ (1 : ℝ)) :=
      (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr
        (tendsto_one_sub_div_log_rpow (d : ℝ))
    have hprod :=
      ((Asymptotics.IsEquivalent.refl (l := Filter.atTop) (u := fun n : ℕ ↦ (n : ℝ) * C₁)).mul
        hmg_equiv).mul htail_equiv
    have hleft : b =ᶠ[atTop]
        ((fun n : ℕ ↦ (n : ℝ) * C₁) *
          fun n : ℕ ↦ EulerProduct.mertensGenProd (d : ℝ) (Real.log (n : ℝ))) *
          fun n : ℕ ↦
            (1 - (d : ℝ) / Real.log (n : ℝ)) ^ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
      Filter.Eventually.of_forall fun n ↦ by simp only [b, Pi.mul_apply]
    have hright :
        ((fun n : ℕ ↦ (n : ℝ) * C₁) *
          fun n : ℕ ↦ (EulerProduct.mertensGenConst (d : ℝ)) ^ d /
            (Real.log (Real.log (n : ℝ))) ^ d) *
          (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦
          C₁ * (EulerProduct.mertensGenConst (d : ℝ)) ^ d * (n : ℝ) /
            (Real.log (Real.log (n : ℝ))) ^ d :=
      Filter.Eventually.of_forall fun n ↦ by
        simp only [Pi.mul_apply]
        ring
    exact hleft.isEquivalent.trans (hprod.trans hright.isEquivalent)

/-- For an irreducible linear polynomial $P \in \mathbb{Z}[X]$ ($\deg P = 1$) and every positive
integer $n \ge 1$, $\varphi(n) \le \varphi_P(n)$. -/
theorem phiPoly_degree_one_ge_totient {P : ℤ[X]} (hP : Irreducible P) (hdeg1 : P.natDegree = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    n.totient ≤ phiPoly P n := by
  have hP_pos : 0 < P.natDegree := by omega
  have hle_real : (n.totient : ℝ) ≤ (phiPoly P n : ℝ) := by
    rw [phiPoly_product_formula P hn]
    have htot : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
      have hq := Nat.totient_eq_mul_prod_factors n
      have hr : ((n.totient : ℚ) : ℝ) =
          (((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [hq]
      simpa [one_div] using hr
    rw [htot]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (Nat.cast_nonneg n)
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have h1p : 1 / (p : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hp'.pos)]
        exact_mod_cast hp'.one_lt.le
      linarith
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hp'⟩
      have hfp_le : polyZeroCount P p ≤ 1 := by
        have h1 := polyZeroCount_le_polyRootCountMod P
          (map_zmod_ne_zero_of_irreducible hP hP_pos p)
        have h2 := polyRootCountMod_le_natDegree P (p := p)
        omega
      have hdiv : (polyZeroCount P p : ℝ) / (p : ℝ) ≤ 1 / (p : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hfp_le) (Nat.cast_nonneg p)
      linarith
  exact_mod_cast hle_real

/-- For an irreducible linear polynomial $P \in \mathbb{Z}[X]$ ($\deg P = 1$, equivalently $q = 1$),
$\varphi_P(n)$ satisfies the exact same asymptotic lower bound
$b(n) \sim e^{-\gamma} n / \log \log n$ as Euler's totient function $\varphi(n)$. -/
theorem phiPoly_degree_one_lower_bound {P : ℤ[X]} (hP : Irreducible P) (hdeg1 : P.natDegree = 1) :
    ∃ b : ℕ → ℝ,
      (∀ n : ℕ, 3 ≤ n → b n ≤ (phiPoly P n : ℝ)) ∧
      Asymptotics.IsEquivalent Filter.atTop b
        (fun n : ℕ ↦
          Real.exp (-Real.eulerMascheroniConstant) * (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  obtain ⟨b, hb_le, hb_asymp⟩ := totient_lower_bound_asymptotic
  refine ⟨b, fun n hn ↦ ?_, hb_asymp⟩
  exact (hb_le n hn).trans (Nat.cast_le.mpr (phiPoly_degree_one_ge_totient hP hdeg1 (by omega)))

end FinalRemarks

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

attribute [local instance] Gal.splits_ℚ_ℂ

private lemma irreducible_X_sq_add_one_int : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
  have hmon : (X ^ 2 + 1 : ℤ[X]).Monic := by
    have hd : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [Monic, leadingCoeff, hd]; compute_degree!
  have hprim : (X ^ 2 + 1 : ℤ[X]).IsPrimitive := hmon.isPrimitive
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 2 + 1 := by simp
  rw [hmap]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun q hq ↦ ?_
  · have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hd]; decide
  · rw [Polynomial.IsRoot.def] at hq
    simp only [eval_add, eval_pow, eval_X, eval_one] at hq
    nlinarith [sq_nonneg q]

private lemma irreducible_X_sq_add_X_add_two_int : Irreducible (X ^ 2 + X + 2 : ℤ[X]) := by
  have hmon : (X ^ 2 + X + 2 : ℤ[X]).Monic := by
    have hd : (X ^ 2 + X + 2 : ℤ[X]).natDegree = 2 := by compute_degree!
    rw [Monic, leadingCoeff, hd]; compute_degree!
  have hprim : (X ^ 2 + X + 2 : ℤ[X]).IsPrimitive := hmon.isPrimitive
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap : (X ^ 2 + X + 2 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ 2 + X + 2 := by simp
  rw [hmap]
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun q hq ↦ ?_
  · have hd : (X ^ 2 + X + 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hd]; decide
  · rw [Polynomial.IsRoot.def] at hq
    simp only [eval_add, eval_pow, eval_X, eval_ofNat] at hq
    nlinarith [sq_nonneg (2 * q + 1)]

/-- Intended-domain non-vacuity witness for `theorem_2_1` on $P(X) = X^2 + 1 \in \mathbb{Z}[X]$
($\deg P = 2$, fixed divisor $\delta = 1$, root-fixing proportion $q = 1 / 2$, so $q d = 1$). -/
theorem theorem_2_1_nonvacuous_quadratic :
    ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → N < n →
          c * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (-(1 : ℝ) - ε) ≤
            (phiPoly (X ^ 2 + 1 : ℤ[X]) n : ℝ) := by
  set P : ℤ[X] := X ^ 2 + 1
  have hP : Irreducible P := irreducible_X_sq_add_one_int
  have hdeg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
  have hdeg_pos : 0 < P.natDegree := by omega
  have hPℚ_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    irreducible_map_rat_of_irreducible hP hdeg_pos
  have hcard : Fintype.card ((P.map (Int.castRingHom ℚ)).rootSet ℂ) = 2 := by
    rw [card_rootSet_eq_natDegree hPℚ_irr.separable Fact.out,
      natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega :
    0 < Fintype.card ((P.map (Int.castRingHom ℚ)).rootSet ℂ))
  have hqd : rootFixProportion P r * (P.natDegree : ℝ) = 1 := by
    rw [rootFixProportion_eq_inv_natDegree hP hdeg_pos r, hdeg]
    norm_num
  have hdelta : fixedDivisor P = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    have h0 : (fixedDivisor P : ℤ) ∣ P.eval (0 : ℕ) :=
      (dvd_fixedDivisor_iff P (fixedDivisor P)).mp dvd_rfl 0
    exact Int.ofNat_dvd.mp (by simpa [P] using h0)
  obtain ⟨c, hc_pos, hc⟩ := theorem_2_1 hP hdeg_pos r
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun n hn2 hnN ↦ ?_⟩
  have hcop : Nat.Coprime n (fixedDivisor P) := by rw [hdelta]; exact Nat.coprime_one_right n
  simpa only [hqd] using hN n hn2 hcop hnN

/-- Intended-domain non-vacuity witness for `theorem_2_1` on
$P(X) = X^2 + X + 2 \in \mathbb{Z}[X]$, which is irreducible of degree $2$ with nontrivial fixed
divisor $\delta = 2$ (so the coprimality hypothesis $\gcd(n, \delta) = 1$ selects all odd
integers $n$). -/
theorem theorem_2_1_nonvacuous_nontrivial_fixedDivisor :
    fixedDivisor (X ^ 2 + X + 2 : ℤ[X]) = 2 ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n : ℕ, 2 ≤ n → Odd n → N < n →
            c * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (-(1 : ℝ) - ε) ≤
              (phiPoly (X ^ 2 + X + 2 : ℤ[X]) n : ℝ) := by
  refine ⟨fixedDivisor_X_sq_add_X_add_two, ?_⟩
  set P : ℤ[X] := X ^ 2 + X + 2
  have hP : Irreducible P := irreducible_X_sq_add_X_add_two_int
  have hdeg : P.natDegree = 2 := by dsimp only [P]; compute_degree!
  have hdeg_pos : 0 < P.natDegree := by omega
  have hPℚ_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    irreducible_map_rat_of_irreducible hP hdeg_pos
  have hcard : Fintype.card ((P.map (Int.castRingHom ℚ)).rootSet ℂ) = 2 := by
    rw [card_rootSet_eq_natDegree hPℚ_irr.separable Fact.out,
      natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega :
    0 < Fintype.card ((P.map (Int.castRingHom ℚ)).rootSet ℂ))
  have hqd : rootFixProportion P r * (P.natDegree : ℝ) = 1 := by
    rw [rootFixProportion_eq_inv_natDegree hP hdeg_pos r, hdeg]
    norm_num
  obtain ⟨c, hc_pos, hc⟩ := theorem_2_1 hP hdeg_pos r
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun n hn2 hodd hnN ↦ ?_⟩
  have hcop : Nat.Coprime n (fixedDivisor P) := by
    rw [fixedDivisor_X_sq_add_X_add_two, Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.odd_iff.mp hodd |> fun hmod hdvd ↦ by omega)
  simpa only [hqd] using hN n hn2 hcop hnN

end NonVacuity

end Papers.arxiv_2211_10644
