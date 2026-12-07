module

public import PaperLib.NumberTheory.QSeries.RamanujanTheta

/-!
# Lebesgue's Identity, Euler's $q$-Exponential Theorem, and Sparse Coefficient Extraction

Formal $q$-series identities built on `PaperLib.NumberTheory.QSeries.RamanujanTheta` over
arbitrary commutative rings: Euler's $q$-exponential theorem, Lebesgue's series-product identity
(for general parameter $z \in R$ and specialized at $z = 1$), and sparse-series
coefficient-extraction bridges for `pentagonalSeries`, `signedPentagonalSeries`, `ramanujanPsi`,
`signedTriangularSeries`, and `ramanujanPhi`.

## Main declarations

* `PowerSeries.hasSum_euler_qExp_base`, `PowerSeries.hasSum_euler_qExp`,
  `PowerSeries.hasSum_euler_qExp_field`: Euler's $q$-exponential theorem in `R⟦X⟧` and `k⟦X⟧`.
* `PowerSeries.hasSum_lebesgue`, `PowerSeries.hasSum_lebesgue_one`,
  `PowerSeries.hasSum_lebesgue_one_field`: Lebesgue's series-product identity in `R⟦X⟧` and `k⟦X⟧`.
* `PowerSeries.coeff_mul_tsum_nat_eq_sum_range`, `PowerSeries.coeff_mul_tsum_nat`,
  `PowerSeries.coeff_mul_tsum_int_eq_sum_Icc`, `PowerSeries.coeff_mul_tsum_int`: general
  coefficient-extraction bridges for Cauchy products with sparse formal power series.
* `PowerSeries.coeff_mul_pentagonalSeries`, `PowerSeries.coeff_mul_pentagonalSeries_neg`,
  `PowerSeries.coeff_mul_expand_two_pentagonalSeries`,
  `PowerSeries.coeff_mul_signedPentagonalSeries`, `PowerSeries.coeff_mul_ramanujanPsi`,
  `PowerSeries.coeff_mul_expand_four_ramanujanPsi`,
  `PowerSeries.coeff_mul_signedTriangularSeries`, `PowerSeries.coeff_mul_ramanujanPhi`,
  `PowerSeries.coeff_mul_rescale_neg_one_ramanujanPhi`,
  `PowerSeries.coeff_mul_expand_two_ramanujanPhi`,
  `PowerSeries.coeff_mul_expand_two_rescale_neg_one_ramanujanPhi`: instantiated finite-support
  `finsum` coefficient formulas.
-/

@[expose] public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Euler's $q$-Exponential Theorem and Lebesgue's Identity -/

section EulerAndLebesgue
variable {R : Type*} [CommRing R]

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri m

private lemma le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have := two_mul_tri k; rcases k with _ | _ <;> [simp; nlinarith]

private lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ} (h : X ^ (n + 1) ∣ f - g) :
    coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma cc_prod_sub {q : R⟦X⟧} (hq : constantCoeff q = 0) (m : ℕ) :
    constantCoeff (∏ i ∈ Finset.range m, (1 - q ^ (i + 1))) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq]

private lemma cc_prod_add {q : R⟦X⟧} (hq : constantCoeff q = 0) (m : ℕ) :
    constantCoeff (∏ i ∈ Finset.range m, (1 + q ^ (i + 1))) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq]

private lemma dvd_one_add_X_pow {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩

private lemma cc_tprod_one_sub_odd [TopologicalSpace R] [T2Space R] :
    constantCoeff (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) = 1 := by
  have heq : (fun n : ℕ ↦ (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      fun n : ℕ ↦ 1 - (X : R⟦X⟧) * (X ^ 2) ^ n := by funext n; rw [← pow_mul, ← pow_succ']
  rw [heq, constantCoeff_tprod_one_sub_mul_pow (X : R⟦X⟧) (by simp)]; simp

private lemma X_pow_dvd_tprod_sub_prod_range [TopologicalSpace R] [T2Space R] {g : ℕ → R⟦X⟧}
    (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma hasSum_of_X_pow_dvd_sum_sub [TopologicalSpace R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (B : ℕ → ℕ) (hsupp : ∀ d m, B d ≤ m → X ^ (d + 1) ∣ f m)
    (heq : ∀ d, coeff d (∑ m ∈ Finset.range (B d), f m) = coeff d g) : HasSum f g := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

private lemma X_pow_dvd_sum_sub_of_hasSum [TopologicalSpace R] [T2Space R] {f : ℕ → R⟦X⟧}
    {g : R⟦X⟧} (hf : HasSum f g) {d B : ℕ} (hB : ∀ m, B ≤ m → X ^ (d + 1) ∣ f m) :
    X ^ (d + 1) ∣ (∑ m ∈ Finset.range B, f m) - g := by
  rw [X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp
    (hB m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e he).unique
    ((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf e)

private lemma X_pow_dvd_qBinom_sub_invOfUnit {q : R⟦X⟧} (hq : constantCoeff q = 0)
    {d N m : ℕ} (hNm : d ≤ N - m) (hmN : m ≤ N) :
    X ^ (d + 1) ∣ qBinom q N m - invOfUnit (qPochhammer q q m) 1 := by
  have hcc : ∀ k, constantCoeff (qPochhammer q q k) = 1 := fun k ↦ by
    rw [qPochhammer_self_eq_prod_range]; exact cc_prod_sub hq k
  have hsub : ∀ {M k : ℕ}, M ≤ k → q ^ (M + 1) ∣ qPochhammer q q k - qPochhammer q q M := by
    intro M k hMk; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hMk
    rw [qPochhammer_add, ← mul_sub_one, ← pow_succ']
    refine dvd_mul_of_dvd_right ?_ _; clear hMk; induction t with
    | zero => simp
    | succ t ih =>
      rw [qPochhammer_succ_right, show qPochhammer (q ^ (M + 1)) q t *
          (1 - q ^ (M + 1) * q ^ t) - 1 = (qPochhammer (q ^ (M + 1)) q t - 1) -
          q ^ (M + 1) * (qPochhammer (q ^ (M + 1)) q t * q ^ t) by ring]
      exact dvd_sub ih (dvd_mul_right _ _)
  have hdvd : X ^ (d + 1) ∣ qPochhammer q q m * qPochhammer q q (N - m) *
      (qBinom q N m - invOfUnit (qPochhammer q q m) 1) := by
    rw [show qPochhammer q q m * qPochhammer q q (N - m) *
          (qBinom q N m - invOfUnit (qPochhammer q q m) 1) =
        (qPochhammer q q N - qPochhammer q q d) -
          (qPochhammer q q (N - m) - qPochhammer q q d) by
      rw [mul_sub, show qPochhammer q q m * qPochhammer q q (N - m) * qBinom q N m =
          qBinom q N m * qPochhammer q q m * qPochhammer q q (N - m) by ring,
        qBinom_mul_qPochhammer_mul_qPochhammer q hmN, mul_right_comm,
        mul_invOfUnit _ 1 (hcc m), one_mul]; ring]
    exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hq) (d + 1)).trans
      (dvd_sub (hsub (by omega : d ≤ N)) (hsub hNm))
  obtain ⟨u, hu⟩ : IsUnit (qPochhammer q q m * qPochhammer q q (N - m)) := by
    rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
  rw [← hu] at hdvd
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    dvd_mul_of_dvd_right hdvd (u⁻¹ : (R⟦X⟧)ˣ).val

private lemma invOfUnit_mul_invOfUnit {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit a 1 * invOfUnit b 1 = invOfUnit (a * b) 1 := by
  have hu : IsUnit (a * b) := by
    rw [isUnit_iff_constantCoeff, map_mul, ha, hb, mul_one]; exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [mul_invOfUnit _ 1 (by rw [map_mul, ha, hb, mul_one]; rfl),
    show a * b * (invOfUnit a 1 * invOfUnit b 1) =
      (a * invOfUnit a 1) * (b * invOfUnit b 1) by ring,
    mul_invOfUnit _ 1 ha, mul_invOfUnit _ 1 hb, mul_one]

/-- **General-base Euler $q$-exponential theorem** in `R⟦X⟧` ($q(0) = 0$). -/
theorem hasSum_euler_qExp_base [TopologicalSpace R] [T2Space R] (u : R⟦X⟧) {q : R⟦X⟧}
    (hq : constantCoeff q = 0) :
    HasSum (fun m : ℕ ↦ u ^ m * q ^ (m * (m - 1) / 2) *
        invOfUnit (∏ i ∈ Finset.range m, (1 - q ^ (i + 1))) 1)
      (∏' n : ℕ, (1 + u * q ^ n)) := by
  have hXq : X ∣ q := X_dvd_iff.mpr hq
  have hge : ∀ d m, d + 2 ≤ m → d + 1 ≤ m * (m - 1) / 2 := fun d m hm ↦ by
    have := two_mul_tri_pred m; have : (d + 2) * (d + 1) ≤ m * (m - 1) :=
      Nat.mul_le_mul hm (by omega); nlinarith
  refine hasSum_of_X_pow_dvd_sum_sub (· + 2) (fun d m hm ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right ((pow_dvd_pow (X : R⟦X⟧) (hge d m hm)).trans
      (pow_dvd_pow_of_dvd hXq _)) _) _) fun d ↦ ?_
  set N := 2 * d + 2
  have hprod := coeff_eq_of_X_pow_dvd_sub (X_pow_dvd_tprod_sub_prod_range
    (g := fun n : ℕ ↦ 1 + u * q ^ n) (fun e ↦ ⟨e + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right
        ((pow_dvd_pow (X : R⟦X⟧) hi).trans (pow_dvd_pow_of_dvd hXq i)) u⟩) d N fun i hi ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right
        ((pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ i)).trans (pow_dvd_pow_of_dvd hXq i)) u)
  rw [hprod, prod_one_add_mul_pow q u N]; refine (coeff_eq_of_X_pow_dvd_sub ?_).symm
  rw [← Finset.sum_sdiff (Finset.range_mono (by omega : d + 2 ≤ N + 1)), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine dvd_add (Finset.dvd_sum fun m hm ↦ ?_) (Finset.dvd_sum fun m hm ↦ ?_)
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      ((pow_dvd_pow (X : R⟦X⟧) (hge d m (by omega))).trans (pow_dvd_pow_of_dvd hXq _)) _) _
  · rw [Finset.mem_range] at hm
    rw [← qPochhammer_self_eq_prod_range, show qBinom q N m * q ^ (m * (m - 1) / 2) * u ^ m -
        u ^ m * q ^ (m * (m - 1) / 2) * invOfUnit (qPochhammer q q m) 1 =
      (qBinom q N m - invOfUnit (qPochhammer q q m) 1) * (u ^ m * q ^ (m * (m - 1) / 2)) by ring]
    exact dvd_mul_of_dvd_left (X_pow_dvd_qBinom_sub_invOfUnit hq (by omega) (by omega)) _

/-- **Euler's $q$-exponential theorem** in `R⟦X⟧`. -/
theorem hasSum_euler_qExp [TopologicalSpace R] [T2Space R] (u : R⟦X⟧) :
    HasSum (fun m : ℕ ↦ u ^ m * (X : R⟦X⟧) ^ (m * (m + 1) / 2) *
        invOfUnit (∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))) 1)
      (∏' n : ℕ, (1 + u * (X : R⟦X⟧) ^ (n + 1))) := by
  have h := hasSum_euler_qExp_base (u * X) (q := (X : R⟦X⟧)) constantCoeff_X
  rw [show (∏' n : ℕ, (1 + (u * X) * (X : R⟦X⟧) ^ n)) =
      ∏' n : ℕ, (1 + u * (X : R⟦X⟧) ^ (n + 1)) by
        congr 1; funext n; rw [mul_assoc, ← pow_succ']] at h
  refine h.congr_fun fun m ↦ ?_
  have hexp : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    rcases m with _ | k
    · rfl
    · have h1 := two_mul_tri (k + 1); have h2 := two_mul_tri_pred (k + 1)
      simp only [Nat.add_sub_cancel] at h2 ⊢; linarith
  rw [← hexp, pow_add, mul_pow]; ring

private lemma tprod_one_add_X_pow_shift [TopologicalSpace R] [T2Space R] (k : ℕ) :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ k * (X : R⟦X⟧) ^ (n + 1))) =
      invOfUnit (∏ i ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ (i + 1))) 1 *
        ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1)) := by
  have hcc := cc_prod_add (R := R) constantCoeff_X k
  refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [← mul_assoc, mul_invOfUnit _ 1 hcc, one_mul]; ext e
  have h1 := X_pow_dvd_tprod_sub_prod_range (g := fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ k * X ^ (n + 1))
    (fun e' ↦ ⟨e' + 1, fun n hn ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _⟩)
    e (e + 1) fun n hn ↦ by
      rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _
  have h2 := X_pow_dvd_tprod_sub_prod_range (g := fun n : ℕ ↦ 1 + (X : R⟦X⟧) ^ (n + 1))
    (by simpa only [one_mul] using dvd_one_add_X_pow (R := R) one_ne_zero 1) e (k + (e + 1))
    fun n hn ↦ by rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)
  rw [coeff_eq_of_X_pow_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 _),
    coeff_eq_of_X_pow_dvd_sub h2,
    Finset.prod_range_add (fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1))) k (e + 1)]
  apply congrArg (coeff e)
  apply congrArg ((∏ i ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ (i + 1))) * ·)
  refine Finset.prod_congr rfl fun n _ ↦ ?_; rw [← pow_add, show k + (n + 1) = k + n + 1 by omega]

private lemma lebesgue_term_eq_sum (z : R) (j : ℕ) :
    (∏ i ∈ Finset.range j, (1 + C z * (X : R⟦X⟧) ^ i)) *
        invOfUnit (∏ i ∈ Finset.range j, (1 - (X : R⟦X⟧) ^ (i + 1))) 1 *
        (X : R⟦X⟧) ^ (j * (j + 1) / 2) =
      ∑ k ∈ Finset.range (j + 1),
        C z ^ k * (X : R⟦X⟧) ^ (k ^ 2 + k * (j - k) + (j - k) * (j - k + 1) / 2) *
          invOfUnit (∏ i ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (i + 1))) 1 *
          invOfUnit (∏ i ∈ Finset.range (j - k), (1 - (X : R⟦X⟧) ^ (i + 1))) 1 := by
  set P : ℕ → R⟦X⟧ := fun k ↦ invOfUnit (∏ i ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (i + 1))) 1
  rw [prod_one_add_mul_pow X (C z) j, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hqb : qBinom (X : R⟦X⟧) j k * P j = P k * P (j - k) := by
    have hcc := cc_prod_sub (R := R) constantCoeff_X
    have hmul := qBinom_mul_qPochhammer_mul_qPochhammer (X : R⟦X⟧) hkj
    simp only [qPochhammer_self_eq_prod_range] at hmul
    have hu : IsUnit ((∏ i ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (i + 1))) *
        ∏ i ∈ Finset.range (j - k), (1 - (X : R⟦X⟧) ^ (i + 1))) := by
      rw [isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
    refine hu.mul_left_cancel ?_
    rw [show (∏ i ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range (j - k), (1 - X ^ (i + 1))) * (qBinom X j k * P j) =
        (qBinom X j k * (∏ i ∈ Finset.range k, (1 - X ^ (i + 1))) *
          (∏ i ∈ Finset.range (j - k), (1 - X ^ (i + 1)))) * P j by ring,
      hmul, mul_invOfUnit _ 1 (hcc j),
      show (∏ i ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (i + 1))) *
          (∏ i ∈ Finset.range (j - k), (1 - X ^ (i + 1))) * (P k * P (j - k)) =
        ((∏ i ∈ Finset.range k, (1 - X ^ (i + 1))) * P k) *
          ((∏ i ∈ Finset.range (j - k), (1 - X ^ (i + 1))) * P (j - k)) by ring,
      mul_invOfUnit _ 1 (hcc k), mul_invOfUnit _ 1 (hcc (j - k)), mul_one]
  have hexp : k * (k - 1) / 2 + j * (j + 1) / 2 =
      k ^ 2 + k * (j - k) + (j - k) * (j - k + 1) / 2 := by
    set m := j - k; rw [show j = k + m by omega]; rcases k with _ | k'
    · simp
    · have h1 := two_mul_tri_pred (k' + 1); have h2 := two_mul_tri m
      have h3 := two_mul_tri (k' + 1 + m); simp only [Nat.add_sub_cancel] at h1 ⊢; linarith
  calc qBinom (X : R⟦X⟧) j k * X ^ (k * (k - 1) / 2) * C z ^ k * P j * X ^ (j * (j + 1) / 2)
      = C z ^ k * (X ^ (k * (k - 1) / 2) * X ^ (j * (j + 1) / 2)) * (qBinom X j k * P j) := by ring
    _ = _ := by rw [← pow_add, hexp, hqb]; ring

/-- **Lebesgue's identity** in `R⟦X⟧` for any parameter $z \in R$. -/
theorem hasSum_lebesgue [TopologicalSpace R] [T2Space R] (z : R) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, (1 + C z * (X : R⟦X⟧) ^ i)) *
        invOfUnit (∏ i ∈ Finset.range j, (1 - (X : R⟦X⟧) ^ (i + 1))) 1 *
        (X : R⟦X⟧) ^ (j * (j + 1) / 2))
      ((∏' n : ℕ, (1 + C z * (X : R⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1)))) := by
  refine hasSum_of_X_pow_dvd_sum_sub (· + 1) (fun d j hj ↦ dvd_mul_of_dvd_right
    (pow_dvd_pow (X : R⟦X⟧) (by have := le_tri j; omega)) _) fun d ↦ ?_
  simp_rw [lebesgue_term_eq_sum]
  set P : ℕ → R⟦X⟧ := fun k ↦ invOfUnit (∏ i ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (i + 1))) 1
  set P2 : ℕ → R⟦X⟧ := fun k ↦ invOfUnit (∏ i ∈ Finset.range k, (1 - ((X : R⟦X⟧) ^ 2) ^ (i + 1))) 1
  set E : R⟦X⟧ := ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))
  let F : ℕ × ℕ → R⟦X⟧ := fun p ↦
    C z ^ p.1 * (X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 * (p.2 + 1) / 2) * P p.1 * P p.2
  have hrect : X ^ (d + 1) ∣ (∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (j + 1), F (k, j - k))
      - ∑ k ∈ Finset.range (d + 1), C z ^ k * (X : R⟦X⟧) ^ k ^ 2 * P k *
          ∑ m ∈ Finset.range (d + 1),
            ((X : R⟦X⟧) ^ k) ^ m * (X : R⟦X⟧) ^ (m * (m + 1) / 2) * P m := by
    have htri : (∑ j ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (j + 1), F (k, j - k)) =
        ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 ≤ d),
          F p := by
      rw [Finset.sum_sigma']
      refine Finset.sum_nbij' (fun s ↦ (s.2, s.1 - s.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
        (fun s hs ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hs; simp; omega)
        (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                       simp; omega)
        (fun s hs ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hs
                       exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl))
        (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                       exact Prod.ext rfl (by dsimp only; omega)) (fun _ _ ↦ rfl)
    have hsq : (∑ k ∈ Finset.range (d + 1), C z ^ k * (X : R⟦X⟧) ^ k ^ 2 * P k *
          ∑ m ∈ Finset.range (d + 1),
            ((X : R⟦X⟧) ^ k) ^ m * (X : R⟦X⟧) ^ (m * (m + 1) / 2) * P m) =
        ∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1), F p := by
      rw [Finset.sum_product]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [F]; rw [← pow_mul, pow_add, pow_add]; ring
    rw [htri, hsq, ← Finset.sum_sdiff (Finset.filter_subset (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ d)
      (Finset.range (d + 1) ×ˢ Finset.range (d + 1))), sub_add_cancel_right]
    refine dvd_neg.mpr (Finset.dvd_sum fun p hp ↦ ?_)
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hp1 : p.1 ≤ p.1 ^ 2 := Nat.le_self_pow two_ne_zero p.1; have hp2 := le_tri p.2
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow (X : R⟦X⟧) (by omega)) _) _) _
  have hmid : X ^ (d + 1) ∣
      (∑ k ∈ Finset.range (d + 1), C z ^ k * (X : R⟦X⟧) ^ k ^ 2 * P k *
        ∑ m ∈ Finset.range (d + 1), ((X : R⟦X⟧) ^ k) ^ m * (X : R⟦X⟧) ^ (m * (m + 1) / 2) * P m) -
      (∑ k ∈ Finset.range (d + 1), (C z * X) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * P2 k) *
        E := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun k _ ↦ ?_
    have hP2 : P k * invOfUnit (∏ i ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ (i + 1))) 1 = P2 k := by
      rw [invOfUnit_mul_invOfUnit (cc_prod_sub constantCoeff_X k) (cc_prod_add constantCoeff_X k),
        ← Finset.prod_mul_distrib]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_mul, show 2 * (i + 1) = (i + 1) + (i + 1) by omega, pow_add]; ring
    have hexp : k + 2 * (k * (k - 1) / 2) = k ^ 2 := by
      rcases k with _ | k'
      · rfl
      · have := two_mul_tri_pred (k' + 1); simp only [Nat.add_sub_cancel] at this ⊢; linarith
    rw [show (C z * X) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * P2 k * E =
        C z ^ k * X ^ k ^ 2 * P k *
          (invOfUnit (∏ i ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ (i + 1))) 1 * E) by
      rw [← hP2, mul_pow, ← pow_mul, mul_assoc (C z ^ k), ← pow_add, hexp]; ring, ← mul_sub]
    have he := hasSum_euler_qExp ((X : R⟦X⟧) ^ k); rw [tprod_one_add_X_pow_shift k] at he
    exact dvd_mul_of_dvd_right (X_pow_dvd_sum_sub_of_hasSum he fun m hm ↦
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧)
        (by have := le_tri m; omega)) _) _) _
  have hlast : X ^ (d + 1) ∣
      (∑ k ∈ Finset.range (d + 1), (C z * X) ^ k * ((X : R⟦X⟧) ^ 2) ^ (k * (k - 1) / 2) * P2 k) -
        ∏' n : ℕ, (1 + C z * (X : R⟦X⟧) ^ (2 * n + 1)) := by
    have he2 := hasSum_euler_qExp_base (C z * X) (q := (X : R⟦X⟧) ^ 2) (by simp)
    rw [show (∏' n : ℕ, (1 + (C z * X) * ((X : R⟦X⟧) ^ 2) ^ n)) =
        ∏' n : ℕ, (1 + C z * (X : R⟦X⟧) ^ (2 * n + 1)) by
      congr 1; funext n; rw [← pow_mul, mul_assoc, ← pow_succ']] at he2
    exact X_pow_dvd_sum_sub_of_hasSum he2 fun k hk ↦ by
      rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow (X : R⟦X⟧) hk) _) _) _
  exact coeff_eq_of_X_pow_dvd_sub (by
    simpa only [sub_mul, sub_add_sub_cancel] using
      dvd_add (dvd_add hrect hmid) (dvd_mul_of_dvd_left hlast E))

/-- **Lebesgue's identity at $z = 1$** in `R⟦X⟧`, expressing the Lebesgue series as
`(-X; X^2)_∞ * (X; X^2)_∞⁻¹`. -/
theorem hasSum_lebesgue_one [TopologicalSpace R] [T2Space R] :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, (1 + (X : R⟦X⟧) ^ i)) *
        invOfUnit (∏ i ∈ Finset.range j, (1 - (X : R⟦X⟧) ^ (i + 1))) 1 *
        (X : R⟦X⟧) ^ (j * (j + 1) / 2))
      ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
        invOfUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) 1) := by
  have h := hasSum_lebesgue (R := R) (1 : R); simp only [map_one, one_mul] at h
  have hcc := cc_tprod_one_sub_odd (R := R)
  have heq : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))) =
      invOfUnit (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) 1 := by
    refine (isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_right_cancel ?_
    rw [tprod_one_add_succ_mul_tprod_one_sub_odd, invOfUnit_mul _ 1 hcc]
  rwa [heq] at h

/-- **Euler's $q$-exponential theorem** over a Hausdorff field `k` using group-with-zero `⁻¹`. -/
theorem hasSum_euler_qExp_field {k : Type*} [Field k] [TopologicalSpace k] [T2Space k] (u : k⟦X⟧) :
    HasSum (fun m : ℕ ↦ u ^ m * (X : k⟦X⟧) ^ (m * (m + 1) / 2) *
        (∏ i ∈ Finset.range m, (1 - (X : k⟦X⟧) ^ (i + 1)))⁻¹)
      (∏' n : ℕ, (1 + u * (X : k⟦X⟧) ^ (n + 1))) :=
  (hasSum_euler_qExp u).congr_fun fun m ↦ by
    rw [invOfUnit_eq' _ 1 (cc_prod_sub constantCoeff_X m)]

/-- **Lebesgue's identity at $z = 1$** over a Hausdorff field `k` using group-with-zero `⁻¹`. -/
theorem hasSum_lebesgue_one_field {k : Type*} [Field k] [TopologicalSpace k] [T2Space k] :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, (1 + (X : k⟦X⟧) ^ i)) *
        (∏ i ∈ Finset.range j, (1 - (X : k⟦X⟧) ^ (i + 1)))⁻¹ *
        (X : k⟦X⟧) ^ (j * (j + 1) / 2))
      ((∏' n : ℕ, (1 + (X : k⟦X⟧) ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - (X : k⟦X⟧) ^ (2 * n + 1)))⁻¹) := by
  have h := hasSum_lebesgue_one (R := k)
  rw [invOfUnit_eq' _ 1 cc_tprod_one_sub_odd] at h
  exact h.congr_fun fun j ↦ by rw [invOfUnit_eq' _ 1 (cc_prod_sub constantCoeff_X j)]

end EulerAndLebesgue

/-! ### Coefficient-Extraction Bridges for Sparse $q$-Series -/

section CoeffExtraction
variable {R : Type*} [CommRing R]

private lemma coeff_mul_of_hasSum_finset [TopologicalSpace R] [T2Space R] {ι : Type*}
    {f g : R⟦X⟧} {c : ι → R} {e : ι → ℕ} (hg : HasSum (fun k ↦ c k • (X : R⟦X⟧) ^ e k) g)
    {n : ℕ} {s : Finset ι} (hs : ∀ k, k ∉ s → n < e k) :
    coeff n (f * g) = ∑ k ∈ s, c k * Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) := by
  have hcoeff_g : ∀ m ≤ n, coeff m g = ∑ k ∈ s, if m = e k then c k else 0 := fun m hm ↦ by
    have h2 : HasSum (fun k ↦ coeff m (c k • (X : R⟦X⟧) ^ e k))
        (∑ k ∈ s, coeff m (c k • (X : R⟦X⟧) ^ e k)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [map_smul, coeff_X_pow]; have := hs k hk
        simp only [show m ≠ e k by omega, ↓reduceIte, smul_zero]
    rw [((WithPiTopology.hasSum_iff_hasSum_coeff R).mp hg m).unique h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, coeff_X_pow]; split_ifs <;> simp
  rw [coeff_mul]
  calc ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g
      = ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * ∑ k ∈ s, if p.2 = e k then c k else 0 :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [hcoeff_g p.2 (by rw [Finset.mem_antidiagonal] at hp; omega)]
    _ = ∑ k ∈ s, ∑ p ∈ Finset.antidiagonal n, if p.2 = e k then coeff p.1 f * c k else 0 := by
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]; exact Finset.sum_comm
    _ = ∑ k ∈ s, c k * Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hle : e k ≤ n
        · rw [Finset.sum_eq_single (n - e k, e k)]
          · simp only [↓reduceIte, Int.extendZero_of_nonneg _ (by omega : (0 : ℤ) ≤ (n : ℤ) - e k),
              show ((n : ℤ) - e k).toNat = n - e k by omega, mul_comm]
          · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
            simp only [show p.2 ≠ e k from fun h ↦ hne (Prod.ext (by omega) h), ↓reduceIte]
          · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) h
        · rw [Int.extendZero_of_neg _ (by omega), mul_zero]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp; simp only [show p.2 ≠ e k by omega, ↓reduceIte]

/-- Coefficient of `X ^ n` in `f * ∑' k : ℕ, c k • X ^ e k` as a finite `Finset.range B` sum when
`n < e k` for all `B ≤ k`. -/
theorem coeff_mul_tsum_nat_eq_sum_range [TopologicalSpace R] [T2Space R] (f : R⟦X⟧)
    {c : ℕ → R} {e : ℕ → ℕ} (hs : Summable fun k : ℕ ↦ c k • (X : R⟦X⟧) ^ e k)
    {n B : ℕ} (hB : ∀ k : ℕ, B ≤ k → n < e k) :
    coeff n (f * ∑' k : ℕ, c k • (X : R⟦X⟧) ^ e k) =
      ∑ k ∈ Finset.range B, c k * Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) :=
  coeff_mul_of_hasSum_finset hs.hasSum fun k hk ↦
    hB k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))

/-- Coefficient of `X ^ n` in `f * ∑' k : ℕ, c k • X ^ e k` as a `finsum` over `ℕ` when `n < e k`
for all `B ≤ k`. -/
theorem coeff_mul_tsum_nat [TopologicalSpace R] [T2Space R] (f : R⟦X⟧)
    {c : ℕ → R} {e : ℕ → ℕ} (hs : Summable fun k : ℕ ↦ c k • (X : R⟦X⟧) ^ e k)
    {n B : ℕ} (hB : ∀ k : ℕ, B ≤ k → n < e k) :
    coeff n (f * ∑' k : ℕ, c k • (X : R⟦X⟧) ^ e k) =
      ∑ᶠ k : ℕ, c k * Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) := by
  rw [coeff_mul_tsum_nat_eq_sum_range f hs hB, Int.finsum_eq_sum_range]
  intro k hk; rw [Int.extendZero_of_neg _ (by have := hB k hk; omega), mul_zero]

/-- Coefficient of `X ^ n` in `f * ∑' k : ℤ, c k • X ^ e k` as a symmetric `Finset.Icc (-B) B` sum
when `n < e k` for all `B < |k|`. -/
theorem coeff_mul_tsum_int_eq_sum_Icc [TopologicalSpace R] [T2Space R] (f : R⟦X⟧)
    {c : ℤ → R} {e : ℤ → ℕ} (hs : Summable fun k : ℤ ↦ c k • (X : R⟦X⟧) ^ e k)
    {n : ℕ} {B : ℤ} (hB : ∀ k : ℤ, B < |k| → n < e k) :
    coeff n (f * ∑' k : ℤ, c k • (X : R⟦X⟧) ^ e k) =
      ∑ k ∈ Finset.Icc (-B) B, c k * Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) :=
  coeff_mul_of_hasSum_finset hs.hasSum fun k hk ↦ hB k <| by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    exact hk.elim (fun h ↦ lt_of_lt_of_le (lt_neg.mp h) (neg_le_abs k))
      (fun h ↦ lt_of_lt_of_le h (le_abs_self k))

/-- Coefficient of `X ^ n` in `f * ∑' k : ℤ, c k • X ^ e k` as a bilateral `finsum` over `ℤ` when
`n < e k` for all `B < |k|`. -/
theorem coeff_mul_tsum_int [TopologicalSpace R] [T2Space R] (f : R⟦X⟧)
    {c : ℤ → R} {e : ℤ → ℕ} (hs : Summable fun k : ℤ ↦ c k • (X : R⟦X⟧) ^ e k)
    {n : ℕ} {B : ℤ} (hB : ∀ k : ℤ, B < |k| → n < e k) :
    coeff n (f * ∑' k : ℤ, c k • (X : R⟦X⟧) ^ e k) =
      ∑ᶠ k : ℤ, c k * Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) := by
  rw [coeff_mul_tsum_int_eq_sum_Icc f hs hB, Int.finsum_eq_sum_Icc_symm]
  intro k hk; rw [Int.extendZero_of_neg _ (by have := hB k hk; omega), mul_zero]

private lemma nat_lt_pentagonal {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) : n < pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk; nlinarith
  · rw [abs_of_neg h0] at hk; nlinarith

private lemma nat_lt_sq_of_lt_abs {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) : n < k.natAbs ^ 2 := by
  rw [← Int.natCast_natAbs] at hk; have : n < k.natAbs := by omega
  nlinarith

private lemma coeff_mul_int_units {f g : R⟦X⟧} (u : ℤ → ℤˣ) (e : ℤ → ℕ) {n : ℕ} {B : ℤ}
    (hg : ∀ [TopologicalSpace R], HasSum (fun k : ℤ ↦ u k • (X : R⟦X⟧) ^ e k) g)
    (hB : ∀ k : ℤ, B < |k| → n < e k) :
    coeff n (f * g) = ∑ᶠ k : ℤ, u k • Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hg' : HasSum (fun k : ℤ ↦ ((u k : ℤ) : R) • (X : R⟦X⟧) ^ e k) g :=
    hg.congr_fun fun k ↦ by rw [Units.smul_def, zsmul_eq_mul, Algebra.smul_def, algebraMap_eq]; simp
  rw [← hg'.tsum_eq]
  simpa only [Units.smul_def, zsmul_eq_mul] using coeff_mul_tsum_int f hg'.summable hB

private lemma coeff_mul_int_one {f g : R⟦X⟧} (e : ℤ → ℕ) {n : ℕ} {B : ℤ}
    (hg : ∀ [TopologicalSpace R], HasSum (fun k : ℤ ↦ (X : R⟦X⟧) ^ e k) g)
    (hB : ∀ k : ℤ, B < |k| → n < e k) :
    coeff n (f * g) = ∑ᶠ k : ℤ, Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hg' : HasSum (fun k : ℤ ↦ (1 : R) • (X : R⟦X⟧) ^ e k) g := hg.congr_fun fun _ ↦ one_smul R _
  rw [← hg'.tsum_eq]; simpa only [one_mul] using coeff_mul_tsum_int f hg'.summable hB

private lemma coeff_mul_nat_one {f g : R⟦X⟧} (e : ℕ → ℕ) {n B : ℕ}
    (hg : ∀ [TopologicalSpace R], HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ e k) g)
    (hB : ∀ k : ℕ, B ≤ k → n < e k) :
    coeff n (f * g) = ∑ᶠ k : ℕ, Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - e k) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hg' : HasSum (fun k : ℕ ↦ (1 : R) • (X : R⟦X⟧) ^ e k) g := hg.congr_fun fun _ ↦ one_smul R _
  rw [← hg'.tsum_eq]; simpa only [one_mul] using coeff_mul_tsum_nat f hg'.summable hB

/-- Coefficient of `X ^ n` in `f * pentagonalSeries R` as a bilateral `finsum` with `pentagonal k`
shifts. -/
theorem coeff_mul_pentagonalSeries (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * pentagonalSeries R) =
      ∑ᶠ k : ℤ, k.negOnePow • Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - pentagonal k) :=
  coeff_mul_int_units Int.negOnePow pentagonal
    (fun {_} ↦ (WithPiTopology.hasSum_pentagonalSeries R).congr_fun
      fun k ↦ by rw [Units.smul_def, zsmul_eq_mul]) (B := n) fun _ hk ↦ nat_lt_pentagonal hk

/-- Coefficient of `X ^ n` in `f * pentagonalSeries R` reindexed by `k ↦ -k` with
`pentagonal (-k) = k(3k+1)/2` shifts. -/
theorem coeff_mul_pentagonalSeries_neg (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * pentagonalSeries R) =
      ∑ᶠ k : ℤ, k.negOnePow • Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - pentagonal (-k)) := by
  rw [coeff_mul_pentagonalSeries, ← finsum_comp_equiv (Equiv.neg ℤ)]; congr 1; funext k; simp

/-- Coefficient of `X ^ n` in `f * expand 2 (pentagonalSeries R)` as a bilateral `finsum` with
`2 * pentagonal k` shifts. -/
theorem coeff_mul_expand_two_pentagonalSeries (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      ∑ᶠ k : ℤ, k.negOnePow • Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - 2 * pentagonal k) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    coeff_mul_int_units (f := f) Int.negOnePow (fun k ↦ 2 * pentagonal k)
      (fun {_} ↦ (hasSum_expand (WithPiTopology.hasSum_pentagonalSeries R) 2
        (NeZero.ne 2)).congr_fun fun k ↦ by
          rw [map_mul, map_pow, expand_X, ← pow_mul, Units.smul_def, zsmul_eq_mul]; simp)
      (B := n) fun _ hk ↦ by have := nat_lt_pentagonal hk; omega

/-- Coefficient of `X ^ n` in `f * signedPentagonalSeries R` as a bilateral `finsum` with
`(-1)^⌈k/2⌉` signs and `pentagonal (-k)` shifts. -/
theorem coeff_mul_signedPentagonalSeries (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * signedPentagonalSeries R) =
      ∑ᶠ k : ℤ, (Int.ceilHalf k).negOnePow •
        Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - pentagonal (-k)) :=
  coeff_mul_int_units (fun k ↦ (Int.ceilHalf k).negOnePow) (fun k ↦ pentagonal (-k))
    (fun {_} ↦ hasSum_signedPentagonalSeries) (B := n) fun _ hk ↦
      nat_lt_pentagonal (by simpa only [abs_neg] using hk)

/-- Coefficient of `X ^ n` in `f * ramanujanPsi R` as a one-sided `finsum` over triangular
numbers `k(k+1)/2`. -/
theorem coeff_mul_ramanujanPsi (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * ramanujanPsi R) =
      ∑ᶠ k : ℕ, Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - (k * (k + 1) / 2 : ℕ)) :=
  coeff_mul_nat_one (fun k ↦ k * (k + 1) / 2) (fun {_} ↦ hasSum_ramanujanPsi) (B := n + 1)
    fun k hk ↦ by have := le_tri k; omega

/-- Coefficient of `X ^ n` in `f * expand 4 (ramanujanPsi R)` as a one-sided `finsum` with
`4 * (k(k+1)/2) = 2k(k+1)` shifts. -/
theorem coeff_mul_expand_four_ramanujanPsi (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * expand 4 (NeZero.ne 4) (ramanujanPsi R)) =
      ∑ᶠ k : ℕ, Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - 4 * (k * (k + 1) / 2 : ℕ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    coeff_mul_nat_one (f := f) (fun k ↦ 4 * (k * (k + 1) / 2))
      (fun {_} ↦ (hasSum_expand (hasSum_ramanujanPsi (R := R)) 4 (NeZero.ne 4)).congr_fun fun k ↦ by
        rw [map_pow, expand_X, ← pow_mul])
      (B := n + 1) fun k hk ↦ by have := le_tri k; omega

/-- Coefficient of `X ^ n` in `f * signedTriangularSeries R` as a one-sided `finsum` with
`(-1)^⌈k/2⌉` signs and triangular shifts `k(k+1)/2`. -/
theorem coeff_mul_signedTriangularSeries (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * signedTriangularSeries R) =
      ∑ᶠ k : ℕ, (Int.ceilHalf (k : ℤ)).negOnePow •
        Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - (k * (k + 1) / 2 : ℕ)) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hg' : HasSum (fun k : ℕ ↦
      (((Int.ceilHalf (k : ℤ)).negOnePow : ℤ) : R) • (X : R⟦X⟧) ^ (k * (k + 1) / 2))
      (signedTriangularSeries R) :=
    (hasSum_signedTriangularSeries (R := R)).congr_fun fun k ↦ by
      rw [Units.smul_def, zsmul_eq_mul, Algebra.smul_def, algebraMap_eq]; simp
  rw [← hg'.tsum_eq]
  simpa only [Units.smul_def, zsmul_eq_mul] using
    coeff_mul_tsum_nat f hg'.summable (B := n + 1) fun k hk ↦ by have := le_tri k; omega

/-- Coefficient of `X ^ n` in `f * ramanujanPhi R` as a bilateral `finsum` over squares `k ^ 2`. -/
theorem coeff_mul_ramanujanPhi (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * ramanujanPhi R) =
      ∑ᶠ k : ℤ, Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - k ^ 2) := by
  simpa only [Nat.cast_pow, Int.natAbs_sq] using
    coeff_mul_int_one (f := f) (fun k ↦ k.natAbs ^ 2) (fun {_} ↦ hasSum_ramanujanPhi) (B := n)
      fun _ hk ↦ nat_lt_sq_of_lt_abs hk

/-- Coefficient of `X ^ n` in `f * rescale (-1) (ramanujanPhi R)` as an alternating bilateral
`finsum` over squares `k ^ 2`. -/
theorem coeff_mul_rescale_neg_one_ramanujanPhi (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * rescale (-1) (ramanujanPhi R)) =
      ∑ᶠ k : ℤ, k.negOnePow • Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - k ^ 2) := by
  simpa only [Nat.cast_pow, Int.natAbs_sq] using
    coeff_mul_int_units (f := f) Int.negOnePow (fun k ↦ k.natAbs ^ 2)
      (fun {_} ↦ hasSum_rescale_neg_one_ramanujanPhi) (B := n) fun _ hk ↦ nat_lt_sq_of_lt_abs hk

/-- Coefficient of `X ^ n` in `f * expand 2 (ramanujanPhi R)` as a bilateral `finsum` over double
squares `2 * k ^ 2`. -/
theorem coeff_mul_expand_two_ramanujanPhi (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * expand 2 (NeZero.ne 2) (ramanujanPhi R)) =
      ∑ᶠ k : ℤ, Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - 2 * k ^ 2) := by
  have h := coeff_mul_int_one (f := f) (n := n) (fun k ↦ 2 * k.natAbs ^ 2)
    (fun {_} ↦ (hasSum_expand (hasSum_ramanujanPhi (R := R)) 2 (NeZero.ne 2)).congr_fun fun k ↦ by
      rw [map_pow, expand_X, ← pow_mul])
    (B := n) fun _ hk ↦ by have := nat_lt_sq_of_lt_abs hk; omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_sq] using h

/-- Coefficient of `X ^ n` in `f * expand 2 (rescale (-1) (ramanujanPhi R))` as an alternating
bilateral `finsum` over double squares `2 * k ^ 2`. -/
theorem coeff_mul_expand_two_rescale_neg_one_ramanujanPhi (f : R⟦X⟧) (n : ℕ) :
    coeff n (f * expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R))) =
      ∑ᶠ k : ℤ, k.negOnePow • Int.extendZero (fun m ↦ coeff m f) ((n : ℤ) - 2 * k ^ 2) := by
  have h := coeff_mul_int_units (f := f) (n := n) Int.negOnePow (fun k ↦ 2 * k.natAbs ^ 2)
    (fun {_} ↦ (hasSum_expand (hasSum_rescale_neg_one_ramanujanPhi (R := R)) 2
      (NeZero.ne 2)).congr_fun fun k ↦ by
        symm; rw [Units.smul_def, map_zsmul, map_pow, expand_X, ← pow_mul, ← Units.smul_def])
    (B := n) fun _ hk ↦ by have := nat_lt_sq_of_lt_abs hk; omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.natAbs_sq] using h

end CoeffExtraction
end PowerSeries
