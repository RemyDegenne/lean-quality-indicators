module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SubharmonicGreen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ergodic Averages of Smooth Fourier Series and Logarithmic Kernels

This module proves the Fourier ergodic average bound for exponentially decaying spectra along
Diophantine rotations $|\beta - p/q| \le 2/q^2$ (`ergodic_avg_exp_decay_fourier`), an exact
root-of-unity product identity (`prod_one_sub_rootsOfUnity`), and the pointwise exponential
lower bound on ergodic averages of $\log |1 - s e^{2\pi i (\theta + j\beta)}|$
(`exp_neg_log_prod_ergodic_le`).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Interval Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Smooth Fourier Ergodic Average -/

section SmoothFourierAverage

private lemma norm_cexp_two_pi_I_mul_real (t : ℝ) :
    ‖Complex.exp (2 * π * I * (t : ℂ))‖ = 1 := by
  have h : 2 * (π : ℂ) * I * (t : ℂ) = (((2 * π * t : ℝ) : ℂ) * I) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_two_pi_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (2 * π * I * (θ₁ : ℂ)) - Complex.exp (2 * π * I * (θ₂ : ℂ))‖ ≤
      2 * π * |θ₁ - θ₂| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (2 * π * I * (t : ℂ))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((2 * (π : ℂ) * I) * f t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 * (π : ℂ) * I) * (s : ℂ))
        (2 * (π : ℂ) * I) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (2 * (π : ℂ) * I)
    convert hlin.cexp using 1; ring
  have hcont : Continuous (fun t : ℝ ↦ (2 * (π : ℂ) * I) * f t) := by
    dsimp only [f]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := θ₂) (b := θ₁)
    (fun t _ ↦ hf_deriv t) (hcont.intervalIntegrable _ _)
  rw [← hftc]
  have hbound : ∀ t ∈ uIoc θ₂ θ₁, ‖(2 * (π : ℂ) * I) * f t‖ ≤ 2 * π :=
    fun t _ ↦ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      norm_cexp_two_pi_I_mul_real, mul_one]
  exact intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma geom_sum_cexp_rat_eq_zero {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) {k : ℤ} (hndvd : ¬ ((q : ℤ) ∣ k)) :
    (∑ j ∈ Finset.range q,
      Complex.exp (2 * π * I * (k : ℂ) * ((j : ℂ) * ((p : ℂ) / (q : ℂ))))) = 0 := by
  set ω : ℂ := Complex.exp (2 * π * I * (k : ℂ) * ((p : ℂ) / (q : ℂ)))
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * π * I * (k : ℂ) * ((j : ℂ) * ((p : ℂ) / (q : ℂ)))) = ω ^ j :=
    fun j ↦ by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  have hωq : ω ^ q = 1 := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have harg : (q : ℂ) * (2 * π * I * (k : ℂ) * ((p : ℂ) / (q : ℂ))) =
        ((k * p : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; field_simp [hq_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have heqC : (k : ℂ) * (p : ℂ) = (m : ℂ) * (q : ℂ) := by
      have h' : (2 * (π : ℂ) * I) * ((k : ℂ) * (p : ℂ) / (q : ℂ)) =
          (2 * (π : ℂ) * I) * (m : ℂ) := by
        linear_combination hm
      have h'' := mul_left_cancel₀ h2piI h'
      exact (div_eq_iff hq_ne).mp h''
    have heqZ : k * p = m * (q : ℤ) := by exact_mod_cast heqC
    have hdvd_kp : (q : ℤ) ∣ k * p := ⟨m, by linarith⟩
    have hcopZ : IsCoprime (q : ℤ) p := (Int.isCoprime_iff_nat_coprime.mpr hcop).symm
    exact hndvd (hcopZ.dvd_of_dvd_mul_right hdvd_kp)
  have hgeom := mul_geom_sum ω q
  rw [hωq, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)

private lemma summable_natAbs_mul_exp {R : ℝ} (hR : 0 < R) :
    Summable (fun k : ℤ ↦ (k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) := by
  have hpiR : 0 < π * R := mul_pos Real.pi_pos hR
  have hr0 : 0 ≤ Real.exp (-(π * R)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(π * R)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpiR)
  have hgeo_int : Summable (fun k : ℤ ↦ (Real.exp (-(π * R))) ^ k.natAbs) :=
    (summable_int_iff_summable_nat_and_neg
      (f := fun k : ℤ ↦ (Real.exp (-(π * R))) ^ k.natAbs)).mpr
      ⟨(summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ by rw [Int.natAbs_natCast],
       (summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ by
         rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
  have hsum_int : Summable (fun k : ℤ ↦ (π * R)⁻¹ * (Real.exp (-(π * R))) ^ k.natAbs) :=
    hgeo_int.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum_int
  rw [← Real.exp_nat_mul]
  have hu : (k.natAbs : ℝ) * (π * R) ≤ Real.exp ((k.natAbs : ℝ) * (π * R)) := by
    linarith [Real.add_one_le_exp ((k.natAbs : ℝ) * (π * R))]
  have hmul : (k.natAbs : ℝ) * (π * R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) ≤
      Real.exp ((k.natAbs : ℝ) * -(π * R)) := by
    calc (k.natAbs : ℝ) * (π * R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)
        ≤ Real.exp ((k.natAbs : ℝ) * (π * R)) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) :=
          mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = Real.exp ((k.natAbs : ℝ) * -(π * R)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpiR.le)
  have heq : (π * R)⁻¹ * ((k.natAbs : ℝ) * (π * R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) =
      (k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) := by
    field_simp [hpiR.ne']
  linarith

private lemma tsum_natAbs_mul_exp_le {R : ℝ} (hR : 0 < R) :
    (∑' k : ℤ, (k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) ≤
      2 / (π * R) ^ 2 := by
  have hpiR : 0 < π * R := mul_pos Real.pi_pos hR
  set r : ℝ := Real.exp (-(π * R))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpiR)
  have hdom_sum : Summable
      (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else (π * R)⁻¹ * r ^ k.natAbs) := by
    have hgeo0 : Summable (fun k : ℤ ↦ r ^ k.natAbs) :=
      (summable_int_iff_summable_nat_and_neg (f := fun k : ℤ ↦ r ^ k.natAbs)).mpr
        ⟨(summable_geometric_of_lt_one hr0.le hr1).congr fun n ↦ by rw [Int.natAbs_natCast],
         (summable_geometric_of_lt_one hr0.le hr1).congr fun n ↦ by
           rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
    have hgeo_int : Summable (fun k : ℤ ↦ (π * R)⁻¹ * r ^ k.natAbs) := hgeo0.mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hgeo_int
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; positivity
    · simp only [hk, ↓reduceIte, le_rfl]
  have hpt : ∀ k : ℤ, (k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) ≤
      if k = 0 then 0 else (π * R)⁻¹ * r ^ k.natAbs := fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, r, ← Real.exp_nat_mul]
      have hu : (k.natAbs : ℝ) * (π * R) ≤ Real.exp ((k.natAbs : ℝ) * (π * R)) := by
        linarith [Real.add_one_le_exp ((k.natAbs : ℝ) * (π * R))]
      have hmul : (k.natAbs : ℝ) * (π * R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) ≤
          Real.exp ((k.natAbs : ℝ) * -(π * R)) := by
        calc (k.natAbs : ℝ) * (π * R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)
            ≤ Real.exp ((k.natAbs : ℝ) * (π * R)) *
                Real.exp (-2 * π * (k.natAbs : ℝ) * R) :=
              mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
          _ = Real.exp ((k.natAbs : ℝ) * -(π * R)) := by
              rw [← Real.exp_add]; congr 1; ring
      have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpiR.le)
      have heq : (π * R)⁻¹ *
          ((k.natAbs : ℝ) * (π * R) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) =
          (k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) := by
        field_simp [hpiR.ne']
      linarith
  have htsum_eq : (∑' k : ℤ, if k = 0 then (0 : ℝ) else (π * R)⁻¹ * r ^ k.natAbs) =
      2 * (π * R)⁻¹ * (r / (1 - r)) := by
    have hpos : HasSum (fun n : ℕ ↦
        if (n : ℤ) = 0 then (0 : ℝ) else (π * R)⁻¹ * r ^ (n : ℤ).natAbs)
        ((π * R)⁻¹ * (r / (1 - r))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, ↓reduceIte, sub_zero]
      have hgeo := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r
      have hgeo2 := hgeo.mul_left (π * R)⁻¹
      refine hgeo2.congr_fun fun n ↦ ?_
      have hn : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hn, ↓reduceIte, Int.natAbs_natCast, pow_succ']
    have hneg : HasSum (fun n : ℕ ↦
        if (-((n : ℤ) + 1)) = 0 then (0 : ℝ) else
          (π * R)⁻¹ * r ^ (-((n : ℤ) + 1)).natAbs)
        ((π * R)⁻¹ * (r / (1 - r))) := by
      have hgeo := ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left r).mul_left (π * R)⁻¹
      refine hgeo.congr_fun fun n ↦ ?_
      have hn : (-((n : ℤ) + 1)) ≠ 0 := by omega
      have hnat : (-((n : ℤ) + 1)).natAbs = n + 1 := by
        rw [Int.natAbs_neg]; exact_mod_cast Int.natAbs_natCast (n + 1)
      simp only [hn, ↓reduceIte, hnat, pow_succ']
    have hboth := HasSum.of_nat_of_neg_add_one
      (f := fun k : ℤ ↦ if k = 0 then (0 : ℝ) else (π * R)⁻¹ * r ^ k.natAbs) hpos hneg
    rw [hboth.tsum_eq]; ring
  have hr_bound : r / (1 - r) ≤ (π * R)⁻¹ := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    rw [div_le_iff₀ h1r, inv_mul_eq_div, le_div_iff₀ hpiR]
    have hexp : 1 + π * R ≤ Real.exp (π * R) := by linarith [Real.add_one_le_exp (π * R)]
    have hmul : r * Real.exp (π * R) = 1 := by
      dsimp only [r]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left hexp hr0.le]
  calc (∑' k : ℤ, (k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R))
      ≤ ∑' k : ℤ, if k = 0 then (0 : ℝ) else (π * R)⁻¹ * r ^ k.natAbs :=
        Summable.tsum_le_tsum hpt (summable_natAbs_mul_exp hR) hdom_sum
    _ = 2 * (π * R)⁻¹ * (r / (1 - r)) := htsum_eq
    _ ≤ 2 * (π * R)⁻¹ * (π * R)⁻¹ := by gcongr
    _ = 2 / (π * R) ^ 2 := by ring

/-- Ergodic average of an analytic $1$-periodic function with exponentially decaying Fourier
coefficients along a rotation $\beta$ satisfying $|\beta - p/q| \le 2/q^2$. -/
theorem ergodic_avg_exp_decay_fourier {R A₀ : ℝ} (hR : 0 < R) (hA₀ : 0 ≤ A₀)
    {a : ℤ → ℂ} (ha0 : a 0 = 0)
    (ha : ∀ k : ℤ, k ≠ 0 → ‖a k‖ ≤ A₀ * Real.exp (-2 * π * (k.natAbs : ℝ) * R))
    {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    {β : ℝ} (hβ : |β - (p : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2)) (x : ℝ) :
    |(q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        (∑' k : ℤ, a k *
          Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ))).re| ≤
      3 * A₀ / (R ^ 2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsum_k : ∀ j : ℕ, Summable (fun k : ℤ ↦
      a k * Complex.exp (2 * π * I * (k : ℂ) *
        ((x + (j : ℝ) * β : ℝ) : ℂ))) := fun j ↦ by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_natAbs_mul_exp hR).mul_left A₀)
    by_cases hk : k = 0
    · simp only [hk, ha0, zero_mul, norm_zero]; positivity
    · have hrew : 2 * (π : ℂ) * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ) =
          2 * (π : ℂ) * I * (((k : ℝ) * (x + (j : ℝ) * β) : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, hrew, norm_cexp_two_pi_I_mul_real, mul_one]
      have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      exact (ha k hk).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.exp_pos _).le hk1) hA₀)
  have hswap : (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        (∑' k : ℤ, a k *
          Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ))).re =
      (∑' k : ℤ, a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) *
        (((q : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j ∈ Finset.range q,
            Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))).re := by
    rw [← Complex.re_sum, ← Summable.tsum_finsetSum (fun j _ ↦ hsum_k j)]
    have hmul : (q : ℝ)⁻¹ * (∑' k : ℤ, ∑ j ∈ Finset.range q,
        a k * Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ))).re =
        ((((q : ℝ)⁻¹ : ℝ) : ℂ) * ∑' k : ℤ, ∑ j ∈ Finset.range q,
          a k * Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ))).re := by
      simp
    rw [hmul, ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (2 * π * I * (k : ℂ) * ((x + (j : ℝ) * β : ℝ) : ℂ)) =
        Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) *
          Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hswap]
  let S : ℤ → ℂ := fun k ↦
    (((q : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range q,
      Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))
  have hS_bound : ∀ k : ℤ, k ≠ 0 → ‖S k‖ ≤ 4 * π * (k.natAbs : ℝ) / (q : ℝ) :=
    fun k hk ↦ by
    dsimp only [S]
    by_cases hdvd : (q : ℤ) ∣ k
    · have hq_le : (q : ℝ) ≤ (k.natAbs : ℝ) := by
        have hnat : q ∣ k.natAbs := Int.natCast_dvd.mp hdvd
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hk) hnat
      have htri : ‖∑ j ∈ Finset.range q,
          Complex.exp (2 * π * I * (k : ℂ) *
            (((j : ℝ) * β : ℝ) : ℂ))‖ ≤ (q : ℝ) := by
        calc ‖∑ j ∈ Finset.range q,
              Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))‖
            ≤ ∑ j ∈ Finset.range q,
                ‖Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))‖ :=
              norm_sum_le _ _
          _ = ∑ _ ∈ Finset.range q, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
              have hrew : 2 * (π : ℂ) * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ) =
                  2 * (π : ℂ) * I * (((k : ℝ) * ((j : ℝ) * β) : ℝ) : ℂ) := by
                push_cast; ring
              rw [hrew, norm_cexp_two_pi_I_mul_real]
          _ = (q : ℝ) := by simp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
      have h1 : (q : ℝ)⁻¹ * (q : ℝ) = 1 := inv_mul_cancel₀ hq_pos.ne'
      have hle1 : (q : ℝ)⁻¹ * ‖∑ j ∈ Finset.range q,
          Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))‖ ≤ 1 := by
        rw [← h1]; exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hq_pos.le)
      have h1_le : (1 : ℝ) ≤ 4 * π * (k.natAbs : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]; nlinarith [Real.pi_gt_three]
      exact hle1.trans h1_le
    · have hzero := geom_sum_cexp_rat_eq_zero hq hcop hdvd
      rw [← sub_zero (∑ j ∈ Finset.range q, _), ← hzero, ← Finset.sum_sub_distrib,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
      have hsum_le : ‖∑ j ∈ Finset.range q,
          (Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ)) -
            Complex.exp (2 * π * I * (k : ℂ) * ((j : ℂ) * ((p : ℂ) / (q : ℂ)))))‖ ≤
          (q : ℝ) * (4 * π * (k.natAbs : ℝ) / (q : ℝ)) := by
        calc ‖∑ j ∈ Finset.range q, _‖
            ≤ ∑ j ∈ Finset.range q,
                ‖Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ)) -
                  Complex.exp (2 * π * I * (k : ℂ) * ((j : ℂ) * ((p : ℂ) / (q : ℂ))))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.range q, (4 * π * (k.natAbs : ℝ) / (q : ℝ)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
              have h1 : 2 * (π : ℂ) * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ) =
                  2 * (π : ℂ) * I * ((((k : ℝ) * (j : ℝ) * β : ℝ) : ℂ)) := by
                push_cast; ring
              have h2 : 2 * (π : ℂ) * I * (k : ℂ) * ((j : ℂ) * ((p : ℂ) / (q : ℂ))) =
                  2 * (π : ℂ) * I *
                    ((((k : ℝ) * (j : ℝ) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ)) := by
                push_cast; ring
              rw [h1, h2]
              have hdiff := norm_cexp_two_pi_I_sub_le ((k : ℝ) * (j : ℝ) * β)
                ((k : ℝ) * (j : ℝ) * ((p : ℝ) / (q : ℝ)))
              have habs :
                  |(k : ℝ) * (j : ℝ) * β - (k : ℝ) * (j : ℝ) * ((p : ℝ) / (q : ℝ))| =
                  (k.natAbs : ℝ) * (j : ℝ) * |β - (p : ℝ) / (q : ℝ)| := by
                rw [show (k : ℝ) * (j : ℝ) * β -
                    (k : ℝ) * (j : ℝ) * ((p : ℝ) / (q : ℝ)) =
                    (k : ℝ) * (j : ℝ) * (β - (p : ℝ) / (q : ℝ)) by ring,
                  abs_mul, abs_mul, abs_of_nonneg (a := (j : ℝ)) (Nat.cast_nonneg j)]
                congr 2; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [habs] at hdiff
              refine hdiff.trans ?_
              have hprod : (j : ℝ) * |β - (p : ℝ) / (q : ℝ)| ≤ 2 / (q : ℝ) := by
                calc (j : ℝ) * |β - (p : ℝ) / (q : ℝ)|
                    ≤ (q : ℝ) * (2 / (q : ℝ) ^ 2) :=
                      mul_le_mul hj_lt hβ (abs_nonneg _) hq_pos.le
                  _ = 2 / (q : ℝ) := by field_simp [hq_pos.ne']
              calc 2 * π * ((k.natAbs : ℝ) * (j : ℝ) * |β - (p : ℝ) / (q : ℝ)|)
                  = 2 * π * (k.natAbs : ℝ) *
                      ((j : ℝ) * |β - (p : ℝ) / (q : ℝ)|) := by ring
                _ ≤ 2 * π * (k.natAbs : ℝ) * (2 / (q : ℝ)) := by gcongr
                _ = 4 * π * (k.natAbs : ℝ) / (q : ℝ) := by ring
          _ = (q : ℝ) * (4 * π * (k.natAbs : ℝ) / (q : ℝ)) := by simp
      calc (q : ℝ)⁻¹ * ‖∑ j ∈ Finset.range q, _‖
          ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (4 * π * (k.natAbs : ℝ) / (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hq_pos.le)
        _ = 4 * π * (k.natAbs : ℝ) / (q : ℝ) := by field_simp [hq_pos.ne']
  have hterm_le : ∀ k : ℤ,
      ‖a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) * S k‖ ≤
        (4 * π * A₀ / (q : ℝ)) *
          ((k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) := fun k ↦ by
    by_cases hk : k = 0
    · simp only [hk, ha0, zero_mul, norm_zero]; positivity
    · rw [norm_mul, norm_mul,
        show 2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ) =
          2 * (π : ℂ) * I * (((k : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
        norm_cexp_two_pi_I_mul_real, mul_one]
      calc ‖a k‖ * ‖S k‖
          ≤ (A₀ * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) *
              (4 * π * (k.natAbs : ℝ) / (q : ℝ)) :=
            mul_le_mul (ha k hk) (hS_bound k hk) (norm_nonneg _) (by positivity)
        _ = (4 * π * A₀ / (q : ℝ)) *
              ((k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) := by ring
  have hsum_norm : Summable (fun k : ℤ ↦
      ‖a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) * S k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_natAbs_mul_exp hR).mul_left _)
  have htsum_le :
      ‖∑' k : ℤ, a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) * S k‖ ≤
      3 * A₀ / (R ^ 2 * (q : ℝ)) := by
    calc ‖∑' k : ℤ, a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) * S k‖
        ≤ ∑' k : ℤ, ‖a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) * S k‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℤ, (4 * π * A₀ / (q : ℝ)) *
            ((k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R)) :=
          Summable.tsum_le_tsum hterm_le hsum_norm ((summable_natAbs_mul_exp hR).mul_left _)
      _ = (4 * π * A₀ / (q : ℝ)) *
            ∑' k : ℤ, (k.natAbs : ℝ) * Real.exp (-2 * π * (k.natAbs : ℝ) * R) :=
          tsum_mul_left
      _ ≤ (4 * π * A₀ / (q : ℝ)) * (2 / (π * R) ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_natAbs_mul_exp_le hR) (by positivity)
      _ = (8 / π) * (A₀ / (R ^ 2 * (q : ℝ))) := by
          field_simp [Real.pi_ne_zero, hR.ne', hq_pos.ne']; ring
      _ ≤ 3 * (A₀ / (R ^ 2 * (q : ℝ))) := by
          gcongr; rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      _ = 3 * A₀ / (R ^ 2 * (q : ℝ)) := by ring
  have hrew : (∑' k : ℤ, a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) *
        (((q : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j ∈ Finset.range q,
          Complex.exp (2 * π * I * (k : ℂ) * (((j : ℝ) * β : ℝ) : ℂ))) =
      ∑' k : ℤ, a k * Complex.exp (2 * π * I * (k : ℂ) * (x : ℂ)) * S k := by
    refine tsum_congr fun k ↦ ?_; dsimp only [S]; ring
  rw [hrew]
  exact (Complex.abs_re_le_norm _).trans htsum_le

end SmoothFourierAverage

/-! ### 2. Root-of-Unity Product Identity and Trigonometric Lower Bounds -/

section TrigAndRoots

/-- Exact root-of-unity product identity: for coprime $p, q$ ($q > 0$) and any $w \in \mathbb{C}$,
$\prod_{j=0}^{q-1} (1 - w e^{2\pi i j p / q}) = 1 - w^q$. -/
theorem prod_one_sub_rootsOfUnity {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q) (w : ℂ) :
    (∏ j ∈ Finset.range q,
      ((1 : ℂ) - w * Complex.exp (2 * π * I * (j : ℂ) * ((p : ℂ) / (q : ℂ))))) =
      1 - w ^ q := by
  by_cases hw : w = 0
  · subst hw; simp [zero_pow hq.ne']
  set ζ : ℂ := Complex.exp (2 * π * I * ((p : ℂ) / (q : ℂ)))
  have hζ : IsPrimitiveRoot ζ q := by
    have h := Complex.isPrimitiveRoot_exp_of_isCoprime p q hq.ne'
      (Int.isCoprime_iff_nat_coprime.mpr hcop)
    simpa [ζ] using h
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * π * I * (j : ℂ) * ((p : ℂ) / (q : ℂ))) = ζ ^ j := fun j ↦ by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  have himg : (Finset.range q).image (fun j : ℕ ↦ ζ ^ j) =
      Polynomial.nthRootsFinset q (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Polynomial.mem_nthRootsFinset hq, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦
        hζ.injOn_pow (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab),
        Finset.card_range]
      exact hζ.card_nthRootsFinset.le
  have hpoly := Polynomial.X_pow_sub_one_eq_prod hq hζ
  have heval := congrArg (Polynomial.eval w⁻¹) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at heval
  rw [← himg, Finset.prod_image (fun a ha b hb hab ↦
    hζ.injOn_pow (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab)] at heval
  calc (∏ j ∈ Finset.range q, ((1 : ℂ) - w * ζ ^ j))
      = ∏ j ∈ Finset.range q, (w * (w⁻¹ - ζ ^ j)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [mul_sub, mul_inv_cancel₀ hw]
    _ = w ^ q * ∏ j ∈ Finset.range q, (w⁻¹ - ζ ^ j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = w ^ q * (w⁻¹ ^ q - 1) := by rw [← heval]
    _ = (w * w⁻¹) ^ q - w ^ q := by rw [mul_sub, ← mul_pow, mul_one]
    _ = 1 - w ^ q := by rw [mul_inv_cancel₀ hw, one_pow]

/-- Exact modulus-squared identity
$|1 - s e^{2\pi i \varphi}|^2 = (1 - s)^2 + 4 s \sin^2(\pi \varphi)$. -/
theorem norm_one_sub_cexp_sq (s φ : ℝ) :
    ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖ ^ 2 =
      (1 - s) ^ 2 + 4 * s * (Real.sin (π * φ)) ^ 2 := by
  have harg : 2 * (π : ℂ) * I * (φ : ℂ) = (((2 * π * φ : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((1 : ℂ) - (s : ℂ) *
      (Complex.cos ((2 * π * φ : ℝ) : ℂ) + Complex.sin ((2 * π * φ : ℝ) : ℂ) * I)).re =
      1 - s * Real.cos (2 * π * φ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im]
    ring
  have him : ((1 : ℂ) - (s : ℂ) *
      (Complex.cos ((2 * π * φ : ℝ) : ℂ) + Complex.sin ((2 * π * φ : ℝ) : ℂ) * I)).im =
      -(s * Real.sin (2 * π * φ)) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.mul_re]
    ring
  rw [hre, him]
  have hsc := Real.sin_sq_add_cos_sq (2 * π * φ)
  have hcos2 : Real.cos (2 * π * φ) = 1 - 2 * Real.sin (π * φ) ^ 2 := by
    have := Real.cos_two_mul' (π * φ)
    rw [show 2 * (π * φ) = 2 * π * φ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (π * φ)]
  linear_combination s ^ 2 * hsc - 2 * s * hcos2

private lemma norm_one_sub_cexp_ge_half_abs_sin {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (φ : ℝ) :
    (1 / 2 : ℝ) * |Real.sin (π * φ)| ≤
      ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖ := by
  by_cases hs : s ≤ 1 / 2
  · have h1 : 1 - s ≤ ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖ := by
      have hsq := norm_one_sub_cexp_sq s φ
      have h2 : (1 - s) ^ 2 ≤
          ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖ ^ 2 := by
        nlinarith [sq_nonneg (Real.sin (π * φ))]
      nlinarith [norm_nonneg ((1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ)))]
    have hsin : |Real.sin (π * φ)| ≤ 1 := Real.abs_sin_le_one _
    linarith
  · push Not at hs
    have hsq := norm_one_sub_cexp_sq s φ
    have h2 : ((1 / 2 : ℝ) * |Real.sin (π * φ)|) ^ 2 ≤
        ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖ ^ 2 := by
      rw [hsq, mul_pow, sq_abs]
      nlinarith [sq_nonneg (1 - s), sq_nonneg (Real.sin (π * φ))]
    nlinarith [norm_nonneg ((1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))),
      abs_nonneg (Real.sin (π * φ))]

private lemma two_mul_fracDist_le_abs_sin (φ : ℝ) :
    2 * min (Int.fract φ) (1 - Int.fract φ) ≤ |Real.sin (π * φ)| := by
  set u : ℝ := Int.fract φ
  have hu0 : 0 ≤ u := Int.fract_nonneg φ
  have hu1 : u < 1 := Int.fract_lt_one φ
  have hsin_eq : |Real.sin (π * φ)| = Real.sin (π * u) := by
    have hφ : π * φ = π * u + (⌊φ⌋ : ℝ) * π := by
      have hfl := Int.floor_add_fract φ
      dsimp only [u]; linear_combination -π * hfl
    have hsin_int : ∀ n : ℤ, |Real.sin (π * u + (n : ℝ) * π)| = |Real.sin (π * u)| := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [show π * u + (((k : ℤ) + 1 : ℤ) : ℝ) * π =
            (π * u + ((k : ℤ) : ℝ) * π) + π by push_cast; ring,
          Real.sin_add_pi, abs_neg, ih]
      | pred k ih =>
        rw [show π * u + (((-(k : ℤ) - 1 : ℤ) : ℤ) : ℝ) * π =
            (π * u + ((-(k : ℤ) : ℤ) : ℝ) * π) - π by push_cast; ring,
          Real.sin_sub_pi, abs_neg, ih]
    rw [hφ, hsin_int,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]))]
  rw [hsin_eq]
  rcases le_total u (1 / 2) with hle | hge
  · rw [min_eq_left (by linarith)]
    have h1 := Real.mul_le_sin (by positivity : 0 ≤ π * u) (by nlinarith [Real.pi_pos])
    have h2 : 2 / π * (π * u) = 2 * u := by field_simp [Real.pi_ne_zero]
    linarith
  · rw [min_eq_right (by linarith)]
    have h1 := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ π * (1 - u))
      (by nlinarith [Real.pi_pos])
    have h2 : 2 / π * (π * (1 - u)) = 2 * (1 - u) := by field_simp [Real.pi_ne_zero]
    have h3 : Real.sin (π * (1 - u)) = Real.sin (π * u) := by
      rw [show π * (1 - u) = π - π * u by ring, Real.sin_pi_sub]
    linarith

private lemma neg_two_mul_le_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -(2 * t) ≤ Real.log (1 - t) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hprod : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
  have hle : 1 ≤ Real.exp (2 * t) * (1 - t) :=
    hprod.trans (mul_le_mul_of_nonneg_right hexp (by linarith))
  calc Real.exp (-(2 * t)) = Real.exp (-(2 * t)) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-(2 * t)) * (Real.exp (2 * t) * (1 - t)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = (Real.exp (-(2 * t)) * Real.exp (2 * t)) * (1 - t) := by ring
    _ = 1 - t := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma harmonic_Ico_le_log {q : ℕ} (hq : 13 ≤ q) :
    (∑ k ∈ Finset.Ico 13 q, ((k : ℝ)⁻¹)) ≤ Real.log (q : ℝ) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 0 < k - 1 := by omega
      exact_mod_cast this
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← Real.log_div hk_pos.ne' hk1_pos.ne', Real.le_log_iff_exp_le (div_pos hk_pos hk1_pos),
      le_div_iff₀ hk1_pos, hcast]
    have h1 : 1 - (k : ℝ)⁻¹ ≤ Real.exp (-(k : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp (-(k : ℝ)⁻¹)]
    have h2 : (k : ℝ) - 1 = (k : ℝ) * (1 - (k : ℝ)⁻¹) := by field_simp [hk_pos.ne']
    have h3 : Real.exp (k : ℝ)⁻¹ * Real.exp (-(k : ℝ)⁻¹) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (k : ℝ)⁻¹).le
    rw [h3] at h4
    have h5 : Real.exp (k : ℝ)⁻¹ * ((k : ℝ) - 1) ≤ (k : ℝ) := by
      rw [h2]
      calc Real.exp (k : ℝ)⁻¹ * ((k : ℝ) * (1 - (k : ℝ)⁻¹))
          = (k : ℝ) * (Real.exp (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹)) := by ring
        _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left h4 hk_pos.le
        _ = (k : ℝ) := mul_one _
    exact h5
  have htele' : ∀ d : ℕ,
      (∑ k ∈ Finset.Ico 13 (13 + d), ((k : ℝ)⁻¹)) ≤
        Real.log ((12 + d : ℕ) : ℝ) - Real.log 12 := by
    intro d
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [show 13 + (d + 1) = (13 + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hs := hstep (13 + d) (by omega)
      rw [show 13 + d - 1 = 12 + d by omega] at hs
      rw [show 12 + (d + 1) = 13 + d by omega]
      linarith
  have hfin := htele' (q - 13)
  rw [show 13 + (q - 13) = q by omega, show 12 + (q - 13) = q - 1 by omega] at hfin
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hlog_q : Real.log ((q - 1 : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < q - 1))
      (by exact_mod_cast Nat.sub_le q 1)
  linarith

/-- Pointwise exponential lower bound on the ergodic average of
$\log |1 - s e^{2\pi i (\theta + j\beta)}|$
for $q \ge 60$, $|\beta - p/q| \le 2/q^2$, and $s \in (0, 1)$. -/
theorem exp_neg_log_prod_ergodic_le {p : ℤ} {q : ℕ} (hq60 : 60 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) {β : ℝ}
    (hβ : |β - (p : ℝ) / (q : ℝ)| ≤ 2 / ((q : ℝ) ^ 2))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {θ : ℝ}
    (hsin_q : Real.sin (π * (q : ℝ) * θ) ≠ 0)
    (hsin_j : ∀ j < q, Real.sin (π * (θ + (j : ℝ) * β)) ≠ 0) :
    Real.exp (-(104 : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
        Real.log ‖(1 : ℂ) - (s : ℂ) *
          Complex.exp (2 * π * I * ((θ + (j : ℝ) * β : ℝ) : ℂ))‖) ≤
      Real.exp 1 * (q : ℝ) *
        (((q : ℝ) / 2) * |Real.sin (π * (q : ℝ) * θ)| ^ (-(52 : ℝ)⁻¹) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range q,
            |Real.sin (π * (θ + (j : ℝ) * β))| ^ (-(2 : ℝ)⁻¹)) := by
  have hq : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_ge60 : (60 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq60
  let α : ℕ → ℝ := fun j ↦ θ + (j : ℝ) * ((p : ℝ) / (q : ℝ))
  let γ : ℕ → ℝ := fun j ↦ θ + (j : ℝ) * β
  let f : ℝ → ℝ :=
    fun φ ↦ ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖
  have hf_pos : ∀ φ : ℝ, 0 < f φ := fun φ ↦ by
    dsimp only [f]
    have hsq := norm_one_sub_cexp_sq s φ
    have hpos : 0 < (1 - s) ^ 2 + 4 * s * (Real.sin (π * φ)) ^ 2 := by
      have : 0 < (1 - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hs1)
      nlinarith [sq_nonneg (Real.sin (π * φ))]
    rw [← hsq] at hpos
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hpos; exact lt_irrefl 0 hpos
  have hf_le2 : ∀ φ : ℝ, f φ ≤ 2 := fun φ ↦ by
    dsimp only [f]
    calc ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.exp (2 * π * I * (φ : ℂ))‖ :=
          norm_sub_le _ _
      _ = 1 + s := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
            norm_cexp_two_pi_I_mul_real, mul_one]
      _ ≤ 2 := by linarith
  have hf_diff : ∀ j < q, |f (γ j) - f (α j)| ≤ 4 * π / (q : ℝ) := fun j hj ↦ by
    dsimp only [f]
    have h1 : |‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (γ j : ℂ))‖ -
        ‖(1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (α j : ℂ))‖| ≤
        ‖((1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (γ j : ℂ))) -
          ((1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (α j : ℂ)))‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : ((1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (γ j : ℂ))) -
        ((1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (α j : ℂ))) =
        (s : ℂ) * (Complex.exp (2 * π * I * (α j : ℂ)) -
          Complex.exp (2 * π * I * (γ j : ℂ))) := by ring
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le] at h1
    have h3 := norm_cexp_two_pi_I_sub_le (α j) (γ j)
    have hαγ : |α j - γ j| ≤ 2 / (q : ℝ) := by
      have hj_le : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hj.le
      have heq : α j - γ j = -((j : ℝ) * (β - (p : ℝ) / (q : ℝ))) := by
        dsimp only [α, γ]; ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      calc (j : ℝ) * |β - (p : ℝ) / (q : ℝ)|
          ≤ (q : ℝ) * (2 / (q : ℝ) ^ 2) := mul_le_mul hj_le hβ (abs_nonneg _) hq_pos.le
        _ = 2 / (q : ℝ) := by field_simp [hq_pos.ne']
    calc |f (γ j) - f (α j)| ≤ s * ‖Complex.exp (2 * π * I * (α j : ℂ)) -
            Complex.exp (2 * π * I * (γ j : ℂ))‖ := h1
      _ ≤ 1 * (2 * π * (2 / (q : ℝ))) :=
          mul_le_mul hs1.le (h3.trans (mul_le_mul_of_nonneg_left hαγ Real.two_pi_pos.le))
            (norm_nonneg _) zero_le_one
      _ = 4 * π / (q : ℝ) := by ring
  have hprod_α : (∑ j ∈ Finset.range q, Real.log (f (α j))) =
      Real.log ‖(1 : ℂ) - ((s ^ q : ℝ) : ℂ) *
        Complex.exp (2 * π * I * (((q : ℝ) * θ : ℝ) : ℂ))‖ := by
    rw [← Real.log_prod (fun j _ ↦ (hf_pos (α j)).ne'), ← norm_prod]
    congr 2
    set w : ℂ := (s : ℂ) * Complex.exp (2 * π * I * (θ : ℂ))
    have hrew : (∏ j ∈ Finset.range q,
        ((1 : ℂ) - (s : ℂ) * Complex.exp (2 * π * I * (α j : ℂ)))) =
        ∏ j ∈ Finset.range q,
          ((1 : ℂ) - w * Complex.exp (2 * π * I * (j : ℂ) * ((p : ℂ) / (q : ℂ)))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [α, w]
      have hexp : Complex.exp (2 * π * I * ((θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)) : ℝ) : ℂ)) =
          Complex.exp (2 * π * I * (θ : ℂ)) *
            Complex.exp (2 * π * I * (j : ℂ) * ((p : ℂ) / (q : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hrew, prod_one_sub_rootsOfUnity hq hcop w]
    dsimp only [w]
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 3; ring
  have hprod_ge : Real.log |Real.sin (π * (q : ℝ) * θ)| - Real.log 2 ≤
      ∑ j ∈ Finset.range q, Real.log (f (α j)) := by
    rw [hprod_α]
    have hsq0 : 0 < s ^ q := pow_pos hs0 q
    have hsq1 : s ^ q < 1 := pow_lt_one₀ hs0.le hs1 hq.ne'
    have hge := norm_one_sub_cexp_ge_half_abs_sin hsq0 hsq1 ((q : ℝ) * θ)
    have hsin_pos : 0 < |Real.sin (π * (q : ℝ) * θ)| := abs_pos.mpr hsin_q
    have hmul : (1 / 2 : ℝ) * |Real.sin (π * (q : ℝ) * θ)| =
        |Real.sin (π * (q : ℝ) * θ)| / 2 := by ring
    rw [show π * ((q : ℝ) * θ) = π * (q : ℝ) * θ by ring, hmul] at hge
    have hlog := Real.log_le_log (div_pos hsin_pos zero_lt_two) hge
    rwa [Real.log_div hsin_pos.ne' two_ne_zero] at hlog
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  -- Establish a unified lower bound with a subset B ⊆ range q of cardinality ≤ 26
  have hexists_B : ∃ B : Finset ℕ, B ⊆ Finset.range q ∧ B.card ≤ 26 ∧
      Real.log |Real.sin (π * (q : ℝ) * θ)| +
        (∑ j ∈ B, Real.log |Real.sin (π * γ j)|) - 52 - 26 * Real.log (q : ℝ) ≤
      ∑ j ∈ Finset.range q, Real.log (f (γ j)) := by
    by_cases hs : s ≤ 1 / 2
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      simp only [Finset.sum_empty, add_zero]
      have hdiff_j : ∀ j ∈ Finset.range q,
          Real.log (f (α j)) - 16 * π / (q : ℝ) ≤ Real.log (f (γ j)) := fun j hj ↦ by
        have hα_ge : (1 / 2 : ℝ) ≤ f (α j) := by
          dsimp only [f]
          have hsq := norm_one_sub_cexp_sq s (α j)
          have h2 : (1 / 2 : ℝ) ^ 2 ≤ f (α j) ^ 2 := by
            dsimp only [f]; rw [hsq]; nlinarith [sq_nonneg (Real.sin (π * α j))]
          nlinarith [hf_pos (α j)]
        have hstep : f (α j) * (1 - 8 * π / (q : ℝ)) ≤ f (γ j) := by
          have hd := (abs_le.mp (hf_diff j (Finset.mem_range.mp hj))).1
          have hpiq : 0 ≤ 8 * π / (q : ℝ) := by positivity
          have hmul : 4 * π / (q : ℝ) ≤ f (α j) * (8 * π / (q : ℝ)) := by
            have hhalf : (1 / 2 : ℝ) * (8 * π / (q : ℝ)) = 4 * π / (q : ℝ) := by ring
            nlinarith
          linarith
        have ht0 : 0 ≤ 8 * π / (q : ℝ) := by positivity
        have ht1 : 8 * π / (q : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hq_pos]; linarith
        have hlog_ge := Real.log_le_log (mul_pos (hf_pos (α j)) (by linarith)) hstep
        rw [Real.log_mul (hf_pos (α j)).ne' (by linarith)] at hlog_ge
        have hlog1 := neg_two_mul_le_log_one_sub ht0 ht1
        have h16 : 2 * (8 * π / (q : ℝ)) = 16 * π / (q : ℝ) := by ring
        linarith
      have hsum_ge := Finset.sum_le_sum hdiff_j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ hq_pos.ne'] at hsum_ge
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
      linarith
    · push Not at hs
      have hf_ge_sin : ∀ φ : ℝ, |Real.sin (π * φ)| ≤ f φ := fun φ ↦ by
        dsimp only [f]
        have hsq := norm_one_sub_cexp_sq s φ
        have h2 : |Real.sin (π * φ)| ^ 2 ≤ f φ ^ 2 := by
          dsimp only [f]; rw [hsq, sq_abs]
          nlinarith [sq_nonneg (1 - s), sq_nonneg (Real.sin (π * φ))]
        nlinarith [hf_pos φ, abs_nonneg (Real.sin (π * φ))]
      set m₀ : ℤ := ⌊(q : ℝ) * θ⌋
      set τ : ℝ := Int.fract ((q : ℝ) * θ)
      have hτ0 : 0 ≤ τ := Int.fract_nonneg _
      have hτ1 : τ < 1 := Int.fract_lt_one _
      let r : ℕ → ℕ := fun j ↦ ((m₀ + (j : ℤ) * p) % (q : ℤ)).toNat
      have hr_lt : ∀ j : ℕ, r j < q := fun j ↦ by
        dsimp only [r]
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        have hmod := Int.emod_lt_of_pos (m₀ + (j : ℤ) * p) hqZ
        have hnn := Int.emod_nonneg (m₀ + (j : ℤ) * p) hqZ.ne'
        omega
      have hr_inj : Set.InjOn r (Finset.range q : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hj₁' : j₁ < q := Finset.mem_range.mp hj₁
        have hj₂' : j₂ < q := Finset.mem_range.mp hj₂
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        have hmod_eq :
            (m₀ + (j₁ : ℤ) * p) % (q : ℤ) = (m₀ + (j₂ : ℤ) * p) % (q : ℤ) := by
          have h1 := Int.emod_nonneg (m₀ + (j₁ : ℤ) * p) hqZ.ne'
          have h2 := Int.emod_nonneg (m₀ + (j₂ : ℤ) * p) hqZ.ne'
          dsimp only [r] at heq
          omega
        have hdvd_sub : (q : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * p := by
          have hsub : (m₀ + (j₁ : ℤ) * p) - (m₀ + (j₂ : ℤ) * p) =
              ((j₁ : ℤ) - (j₂ : ℤ)) * p := by ring
          rw [← hsub]
          exact Int.dvd_iff_emod_eq_zero.mpr
            (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq)
        have hcopZ : IsCoprime (q : ℤ) p := (Int.isCoprime_iff_nat_coprime.mpr hcop).symm
        have hdvd_j : (q : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
          hcopZ.dvd_of_dvd_mul_right hdvd_sub
        obtain ⟨c, hc⟩ := hdvd_j
        have hlt : |(j₁ : ℤ) - (j₂ : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have hc0 : c = 0 := by
          rw [hc, abs_mul, abs_of_pos hqZ] at hlt
          by_contra hcne
          have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hcne
          nlinarith
        rw [hc0, mul_zero] at hc
        omega
      have hr_img : (Finset.range q).image r = Finset.range q := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (hr_lt j)
        · rw [Finset.card_image_of_injOn hr_inj]
      have hfract_α : ∀ j : ℕ, Int.fract (α j) = ((r j : ℝ) + τ) / (q : ℝ) :=
        fun j ↦ by
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        set kZ : ℤ := (m₀ + (j : ℤ) * p) / (q : ℤ)
        have hdiv : m₀ + (j : ℤ) * p = (q : ℤ) * kZ + ((r j : ℕ) : ℤ) := by
          have h1 := Int.mul_ediv_add_emod (m₀ + (j : ℤ) * p) (q : ℤ)
          have hnn := Int.emod_nonneg (m₀ + (j : ℤ) * p) hqZ.ne'
          dsimp only [r, kZ]
          omega
        have hα_eq : α j = (kZ : ℝ) + ((r j : ℝ) + τ) / (q : ℝ) := by
          have hqθ : (q : ℝ) * θ = (m₀ : ℝ) + τ := by
            dsimp only [m₀, τ]; linarith [Int.floor_add_fract ((q : ℝ) * θ)]
          have hdivR :
              (m₀ : ℝ) + (j : ℝ) * (p : ℝ) = (q : ℝ) * (kZ : ℝ) + (r j : ℝ) := by
            exact_mod_cast hdiv
          dsimp only [α]
          field_simp [hq_pos.ne']
          linarith
        rw [hα_eq, Int.fract_intCast_add, Int.fract_eq_self.mpr]
        constructor
        · positivity
        · rw [div_lt_one hq_pos]
          have hr1 : (r j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hr_lt j
          linarith
      let m : ℕ → ℕ := fun j ↦ min (r j) (q - 1 - r j)
      have hm_le_frac : ∀ j : ℕ,
          (m j : ℝ) / (q : ℝ) ≤ min (Int.fract (α j)) (1 - Int.fract (α j)) :=
        fun j ↦ by
          rw [hfract_α j]
          have h1 : (m j : ℝ) / (q : ℝ) ≤ ((r j : ℝ) + τ) / (q : ℝ) := by
            gcongr; have : m j ≤ r j := min_le_left _ _
            have : (m j : ℝ) ≤ (r j : ℝ) := by exact_mod_cast this
            linarith
          have h2 : (m j : ℝ) / (q : ℝ) ≤ 1 - ((r j : ℝ) + τ) / (q : ℝ) := by
            have hle : m j ≤ q - 1 - r j := min_le_right _ _
            have hlt : r j ≤ q - 1 := Nat.le_sub_one_of_lt (hr_lt j)
            have hcast : ((q - 1 - r j : ℕ) : ℝ) = (q : ℝ) - 1 - (r j : ℝ) := by
              rw [Nat.cast_sub hlt, Nat.cast_sub hq, Nat.cast_one]
            have hleR : (m j : ℝ) ≤ (q : ℝ) - 1 - (r j : ℝ) := by
              rw [← hcast]; exact_mod_cast hle
            rw [le_sub_iff_add_le, ← add_div, div_le_one hq_pos]
            linarith
          exact le_min h1 h2
      let B : Finset ℕ := (Finset.range q).filter (fun j ↦ m j < 13)
      have hB_sub : B ⊆ Finset.range q := Finset.filter_subset _ _
      have hB_card : B.card ≤ 26 := by
        have hsub_img : B.image r ⊆ Finset.range 13 ∪ Finset.Ico (q - 13) q := by
          intro x hx
          obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hx
          have hj_lt := hr_lt j
          have hm_lt : m j < 13 := (Finset.mem_filter.mp hjB).2
          rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          dsimp only [m] at hm_lt
          omega
        calc B.card = (B.image r).card :=
              (Finset.card_image_of_injOn (hr_inj.mono (by exact_mod_cast hB_sub))).symm
          _ ≤ (Finset.range 13 ∪ Finset.Ico (q - 13) q).card := Finset.card_le_card hsub_img
          _ ≤ (Finset.range 13).card + (Finset.Ico (q - 13) q).card := Finset.card_union_le _ _
          _ ≤ 13 + 13 := by simp only [Finset.card_range, Nat.card_Ico]; omega
      refine ⟨B, hB_sub, hB_card, ?_⟩
      -- Bound good indices (range q \ B)
      have hgood : ∀ j ∈ Finset.range q \ B,
          Real.log (f (α j)) - 4 * π / (m j : ℝ) ≤ Real.log (f (γ j)) := fun j hj ↦ by
        have hjr : j ∈ Finset.range q := (Finset.mem_sdiff.mp hj).1
        have hjnotB : j ∉ B := (Finset.mem_sdiff.mp hj).2
        have hm13 : 13 ≤ m j := by
          by_contra hlt; push Not at hlt
          exact hjnotB (Finset.mem_filter.mpr ⟨hjr, hlt⟩)
        have hm_pos : (0 : ℝ) < (m j : ℝ) := by positivity
        have hm_ge13 : (13 : ℝ) ≤ (m j : ℝ) := by exact_mod_cast hm13
        have hα_ge : 2 * (m j : ℝ) / (q : ℝ) ≤ f (α j) := by
          calc 2 * (m j : ℝ) / (q : ℝ) = 2 * ((m j : ℝ) / (q : ℝ)) := by ring
            _ ≤ 2 * min (Int.fract (α j)) (1 - Int.fract (α j)) := by gcongr; exact hm_le_frac j
            _ ≤ |Real.sin (π * α j)| := two_mul_fracDist_le_abs_sin (α j)
            _ ≤ f (α j) := hf_ge_sin (α j)
        have hstep : f (α j) * (1 - 2 * π / (m j : ℝ)) ≤ f (γ j) := by
          have hd := (abs_le.mp (hf_diff j (Finset.mem_range.mp hjr))).1
          have h1 : 4 * π / (q : ℝ) ≤ f (α j) * (2 * π / (m j : ℝ)) := by
            calc 4 * π / (q : ℝ) = (2 * (m j : ℝ) / (q : ℝ)) * (2 * π / (m j : ℝ)) := by
                  field_simp [hq_pos.ne', hm_pos.ne']; ring
              _ ≤ f (α j) * (2 * π / (m j : ℝ)) := by gcongr
          linarith
        have ht0 : 0 ≤ 2 * π / (m j : ℝ) := by positivity
        have ht1 : 2 * π / (m j : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hm_pos]; linarith
        have hlog_ge := Real.log_le_log (mul_pos (hf_pos (α j)) (by linarith)) hstep
        rw [Real.log_mul (hf_pos (α j)).ne' (by linarith)] at hlog_ge
        have hlog1 := neg_two_mul_le_log_one_sub ht0 ht1
        have h4 : 2 * (2 * π / (m j : ℝ)) = 4 * π / (m j : ℝ) := by ring
        linarith
      -- Bound ∑_{j ∉ B} 1 / m j ≤ 2 * log q
      have hharm :
          (∑ j ∈ Finset.range q \ B, ((m j : ℝ)⁻¹)) ≤ 2 * Real.log (q : ℝ) := by
        let g₁ : ℕ → ℝ := fun k ↦ if 13 ≤ k then (k : ℝ)⁻¹ else 0
        let g₂ : ℕ → ℝ :=
          fun k ↦ if 13 ≤ q - 1 - k then ((q - 1 - k : ℕ) : ℝ)⁻¹ else 0
        have hpt : ∀ j ∈ Finset.range q \ B,
            ((m j : ℝ)⁻¹) ≤ g₁ (r j) + g₂ (r j) := fun j hj ↦ by
          have hjr : j ∈ Finset.range q := (Finset.mem_sdiff.mp hj).1
          have hjnotB : j ∉ B := (Finset.mem_sdiff.mp hj).2
          have hm13 : 13 ≤ m j := by
            by_contra hlt; push Not at hlt
            exact hjnotB (Finset.mem_filter.mpr ⟨hjr, hlt⟩)
          have hr13 : 13 ≤ r j := hm13.trans (min_le_left _ _)
          have hq13 : 13 ≤ q - 1 - r j := hm13.trans (min_le_right _ _)
          dsimp only [g₁, g₂]
          simp only [hr13, hq13, ↓reduceIte]
          rcases le_total (r j) (q - 1 - r j) with hle | hge
          · have hmeq : m j = r j := min_eq_left hle
            rw [hmeq]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (q - 1 - r j))]
          · have hmeq : m j = q - 1 - r j := min_eq_right hge
            rw [hmeq]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (r j))]
        have hsum1 : (∑ k ∈ Finset.range q, g₁ k) ≤ Real.log (q : ℝ) := by
          have heq :
              (∑ k ∈ Finset.range q, g₁ k) = ∑ k ∈ Finset.Ico 13 q, ((k : ℝ)⁻¹) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [heq]; exact harmonic_Ico_le_log (by omega)
        have hsum2 : (∑ k ∈ Finset.range q, g₂ k) ≤ Real.log (q : ℝ) := by
          have heq : (∑ k ∈ Finset.range q, g₂ k) = ∑ k ∈ Finset.range q, g₁ k := by
            refine Finset.sum_bij (fun k _ ↦ q - 1 - k) (fun k hk ↦ ?_)
              (fun a ha b hb hab ↦ ?_)
              (fun k hk ↦ ⟨q - 1 - k, ?_, ?_⟩) (fun k _ ↦ rfl)
            · simp only [Finset.mem_range] at hk ⊢; omega
            · simp only [Finset.mem_range] at ha hb; omega
            · simp only [Finset.mem_range] at hk ⊢; omega
            · simp only [Finset.mem_range] at hk; omega
          rw [heq]; exact hsum1
        calc (∑ j ∈ Finset.range q \ B, ((m j : ℝ)⁻¹))
            ≤ ∑ j ∈ Finset.range q \ B, (g₁ (r j) + g₂ (r j)) := Finset.sum_le_sum hpt
          _ ≤ ∑ j ∈ Finset.range q, (g₁ (r j) + g₂ (r j)) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ ↦ by
                dsimp only [g₁, g₂]; split_ifs <;> positivity
          _ = ∑ k ∈ (Finset.range q).image r, (g₁ k + g₂ k) :=
              (Finset.sum_image (f := fun k ↦ g₁ k + g₂ k)
                (fun a ha b hb hab ↦ hr_inj ha hb hab)).symm
          _ = (∑ k ∈ Finset.range q, g₁ k) + ∑ k ∈ Finset.range q, g₂ k := by
              rw [hr_img, Finset.sum_add_distrib]
          _ ≤ Real.log (q : ℝ) + Real.log (q : ℝ) := add_le_add hsum1 hsum2
          _ = 2 * Real.log (q : ℝ) := by ring
      -- Bound bad indices B
      have hbad : ∀ j ∈ B,
          Real.log (f (α j)) - Real.log 2 +
            Real.log |Real.sin (π * γ j)| ≤ Real.log (f (γ j)) :=
        fun j hj ↦ by
          have h1 : Real.log (f (α j)) ≤ Real.log 2 :=
            Real.log_le_log (hf_pos (α j)) (hf_le2 (α j))
          have hj_lt : j < q := Finset.mem_range.mp (hB_sub hj)
          have h2 : Real.log |Real.sin (π * γ j)| ≤ Real.log (f (γ j)) :=
            Real.log_le_log (abs_pos.mpr (hsin_j j hj_lt)) (hf_ge_sin (γ j))
          linarith
      -- Combine good and bad sums
      have hsplit_γ : (∑ j ∈ Finset.range q, Real.log (f (γ j))) =
          (∑ j ∈ Finset.range q \ B, Real.log (f (γ j))) +
            ∑ j ∈ B, Real.log (f (γ j)) := by
        rw [Finset.sum_sdiff hB_sub]
      have hsplit_α : (∑ j ∈ Finset.range q, Real.log (f (α j))) =
          (∑ j ∈ Finset.range q \ B, Real.log (f (α j))) +
            ∑ j ∈ B, Real.log (f (α j)) := by
        rw [Finset.sum_sdiff hB_sub]
      have hsum_good := Finset.sum_le_sum hgood
      rw [Finset.sum_sub_distrib] at hsum_good
      have hgood_err : (∑ j ∈ Finset.range q \ B, (4 * π / (m j : ℝ))) ≤
          8 * π * Real.log (q : ℝ) := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
        calc 4 * π * ∑ j ∈ Finset.range q \ B, ((m j : ℝ)⁻¹)
            ≤ 4 * π * (2 * Real.log (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hharm (by positivity)
          _ = 8 * π * Real.log (q : ℝ) := by ring
      have hsum_bad := Finset.sum_le_sum hbad
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul] at hsum_bad
      have hB_cardR : (B.card : ℝ) ≤ 26 := by exact_mod_cast hB_card
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      nlinarith [hprod_ge, hsplit_γ, hsplit_α, hsum_good, hgood_err, hsum_bad]
  obtain ⟨B, hB_sub, hB_card, hlow⟩ := hexists_B
  -- Multiply by -(104)⁻¹ and exponentiate
  have hlog_neg : -(104 : ℝ)⁻¹ * (∑ j ∈ Finset.range q, Real.log (f (γ j))) ≤
      1 / 2 + (1 / 4 : ℝ) * Real.log (q : ℝ) +
        (-(104 : ℝ)⁻¹) * Real.log |Real.sin (π * (q : ℝ) * θ)| +
        ∑ j ∈ B, (-(104 : ℝ)⁻¹) * Real.log |Real.sin (π * γ j)| := by
    rw [← Finset.mul_sum]; linarith
  have hexp_le : Real.exp (-(104 : ℝ)⁻¹ * ∑ j ∈ Finset.range q, Real.log (f (γ j))) ≤
      Real.exp 1 * (q : ℝ) *
        |Real.sin (π * (q : ℝ) * θ)| ^ (-(104 : ℝ)⁻¹) *
        ∏ j ∈ B, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹) := by
    have h1 := Real.exp_le_exp.mpr hlog_neg
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_sum] at h1
    have hsinq_pos : 0 < |Real.sin (π * (q : ℝ) * θ)| := abs_pos.mpr hsin_q
    have hpow_q : Real.exp (-(104 : ℝ)⁻¹ * Real.log |Real.sin (π * (q : ℝ) * θ)|) =
        |Real.sin (π * (q : ℝ) * θ)| ^ (-(104 : ℝ)⁻¹) := by
      rw [Real.rpow_def_of_pos hsinq_pos]; congr 1; ring
    have hpow_B : (∏ j ∈ B, Real.exp (-(104 : ℝ)⁻¹ * Real.log |Real.sin (π * γ j)|)) =
        ∏ j ∈ B, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Real.rpow_def_of_pos (abs_pos.mpr (hsin_j j (Finset.mem_range.mp (hB_sub hj))))]
      congr 1; ring
    have hq_rpow : Real.exp ((1 / 4 : ℝ) * Real.log (q : ℝ)) ≤ (q : ℝ) := by
      have : (1 / 4 : ℝ) * Real.log (q : ℝ) ≤ Real.log (q : ℝ) := by
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (q : ℝ))]
      exact (Real.exp_le_exp.mpr this).trans (by rw [Real.exp_log hq_pos])
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    rw [hpow_q, hpow_B] at h1
    refine h1.trans ?_
    have hprod_nn : 0 ≤ ∏ j ∈ B, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹) :=
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsinq_nn : 0 ≤ |Real.sin (π * (q : ℝ) * θ)| ^ (-(104 : ℝ)⁻¹) :=
      Real.rpow_nonneg (abs_nonneg _) _
    have hpref : Real.exp (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
        Real.exp 1 * (q : ℝ) :=
      mul_le_mul hexp_half hq_rpow (Real.exp_pos _).le (Real.exp_pos _).le
    gcongr
  -- Eliminate B using max ≤ sum
  have hge1 : ∀ j < q, (1 : ℝ) ≤ |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹) := by
    intro j hj
    have hs_pos : 0 < |Real.sin (π * γ j)| := abs_pos.mpr (hsin_j j hj)
    have hs_le1 : |Real.sin (π * γ j)| ≤ 1 := Real.abs_sin_le_one _
    rw [Real.rpow_def_of_pos hs_pos]
    exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hs_pos.le hs_le1)
      (by norm_num))
  have hge1_q : ∀ j < q, (1 : ℝ) ≤ |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹) := by
    intro j hj
    have hs_pos : 0 < |Real.sin (π * γ j)| := abs_pos.mpr (hsin_j j hj)
    have hs_le1 : |Real.sin (π * γ j)| ≤ 1 := Real.abs_sin_le_one _
    rw [Real.rpow_def_of_pos hs_pos]
    exact Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hs_pos.le hs_le1)
      (by norm_num))
  have hprod_B_le : (∏ j ∈ B, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹)) ≤
      ∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹) := by
    by_cases hBne : B.Nonempty
    · obtain ⟨j₀, hj₀B, hj₀max⟩ :=
        Finset.exists_max_image B (fun j ↦ |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹)) hBne
      have hj₀_lt : j₀ < q := Finset.mem_range.mp (hB_sub hj₀B)
      have hbase_ge1 : (1 : ℝ) ≤ |Real.sin (π * γ j₀)| ^ (-(104 : ℝ)⁻¹) :=
        hge1 j₀ hj₀_lt
      have hpow_eq : (|Real.sin (π * γ j₀)| ^ (-(104 : ℝ)⁻¹)) ^ (26 : ℕ) =
          |Real.sin (π * γ j₀)| ^ (-(4 : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; norm_num
      have hple : ∀ S : Finset ℕ, S ⊆ B →
          (∏ j ∈ S, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹)) ≤
            ∏ _ ∈ S, |Real.sin (π * γ j₀)| ^ (-(104 : ℝ)⁻¹) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S ha ih =>
          intro hsub
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have haB : a ∈ B := hsub (Finset.mem_insert_self a S)
          have hSsub : S ⊆ B := Finset.Subset.trans (Finset.subset_insert a S) hsub
          exact mul_le_mul (hj₀max a haB) (ih hSsub)
            (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _)
      calc (∏ j ∈ B, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹))
          ≤ ∏ _ ∈ B, |Real.sin (π * γ j₀)| ^ (-(104 : ℝ)⁻¹) := hple B Subset.rfl
        _ = (|Real.sin (π * γ j₀)| ^ (-(104 : ℝ)⁻¹)) ^ B.card := Finset.prod_const _
        _ ≤ (|Real.sin (π * γ j₀)| ^ (-(104 : ℝ)⁻¹)) ^ (26 : ℕ) :=
            pow_le_pow_right₀ hbase_ge1 hB_card
        _ = |Real.sin (π * γ j₀)| ^ (-(4 : ℝ)⁻¹) := hpow_eq
        _ ≤ ∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹) :=
            Finset.single_le_sum (f := fun j ↦ |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹))
              (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hB_sub hj₀B)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.prod_empty]
      calc (1 : ℝ) ≤ |Real.sin (π * γ 0)| ^ (-(4 : ℝ)⁻¹) := hge1_q 0 hq
        _ ≤ ∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹) :=
            Finset.single_le_sum (f := fun j ↦ |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹))
              (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_range.mpr hq)
  -- Apply ab ≤ (a² + b²)/2 termwise
  set A : ℝ := |Real.sin (π * (q : ℝ) * θ)| ^ (-(104 : ℝ)⁻¹)
  have hA_sq : A ^ 2 = |Real.sin (π * (q : ℝ) * θ)| ^ (-(52 : ℝ)⁻¹) := by
    dsimp only [A]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; norm_num
  have hAMGM : A * (∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹)) ≤
      ((q : ℝ) / 2) * |Real.sin (π * (q : ℝ) * θ)| ^ (-(52 : ℝ)⁻¹) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(2 : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range q,
        A * |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹) ≤
          (1 / 2 : ℝ) * |Real.sin (π * (q : ℝ) * θ)| ^ (-(52 : ℝ)⁻¹) +
            (1 / 2 : ℝ) * |Real.sin (π * γ j)| ^ (-(2 : ℝ)⁻¹) := fun j _ ↦ by
      have hB_sq : (|Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹)) ^ 2 =
          |Real.sin (π * γ j)| ^ (-(2 : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; norm_num
      nlinarith [sq_nonneg (A - |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹)), hA_sq, hB_sq]
    calc (∑ j ∈ Finset.range q, A * |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹))
        ≤ ∑ j ∈ Finset.range q,
            ((1 / 2 : ℝ) * |Real.sin (π * (q : ℝ) * θ)| ^ (-(52 : ℝ)⁻¹) +
              (1 / 2 : ℝ) * |Real.sin (π * γ j)| ^ (-(2 : ℝ)⁻¹)) :=
          Finset.sum_le_sum hterm
      _ = ((q : ℝ) / 2) * |Real.sin (π * (q : ℝ) * θ)| ^ (-(52 : ℝ)⁻¹) +
            (1 / 2 : ℝ) *
              ∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(2 : ℝ)⁻¹) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
  calc Real.exp (-(104 : ℝ)⁻¹ * ∑ j ∈ Finset.range q, Real.log (f (γ j)))
      ≤ Real.exp 1 * (q : ℝ) * A *
          ∏ j ∈ B, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹) := hexp_le
    _ = Real.exp 1 * (q : ℝ) *
          (A * ∏ j ∈ B, |Real.sin (π * γ j)| ^ (-(104 : ℝ)⁻¹)) := by ring
    _ ≤ Real.exp 1 * (q : ℝ) *
          (A * ∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(4 : ℝ)⁻¹)) := by
        have hA_nn : 0 ≤ A := Real.rpow_nonneg (abs_nonneg _) _
        gcongr
    _ ≤ Real.exp 1 * (q : ℝ) *
          (((q : ℝ) / 2) * |Real.sin (π * (q : ℝ) * θ)| ^ (-(52 : ℝ)⁻¹) +
            (1 / 2 : ℝ) *
              ∑ j ∈ Finset.range q, |Real.sin (π * γ j)| ^ (-(2 : ℝ)⁻¹)) := by
        gcongr

end TrigAndRoots


end Dynamics
