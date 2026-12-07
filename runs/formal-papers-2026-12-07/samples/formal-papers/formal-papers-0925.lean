public section

open Polynomial Finset TauCeti ExponentialSum

open scoped BigOperators IntermediateField PowerSeries

namespace Papers.arxiv_2201_06232

section WeilBound

theorem weil_mulChar_sum_bound {F : Type*} [Field F] [Fintype F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {f : F[X]}
    (hf : ∀ (k : F) (g : F[X]), f ≠ Polynomial.C k * g ^ orderOf χ) :
    ‖∑ x : F, χ (f.eval x)‖ ≤ ((f.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
  classical
  set n := orderOf χ
  have hn_ge2 : 2 ≤ n := by
    have := orderOf_mulChar_pos χ
    have : n ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1)
    omega
  have hn_pos : 0 < n := by omega
  have hf_ne : f ≠ 0 := fun h0 ↦ hf 0 0 (by simp [h0])
  set M := UniqueFactorizationMonoid.normalizedFactors f; set S := M.toFinset
  let e : F[X] → ℕ := fun q ↦ M.count q
  have hS : ∀ q ∈ S, q.Monic ∧ Irreducible q := fun q hq ↦ by
    have hm := (Polynomial.mem_normalizedFactors_iff hf_ne).mp (Multiset.mem_toFinset.mp hq)
    exact ⟨hm.2.1, hm.1⟩
  have he_pos : ∀ q ∈ S, 1 ≤ e q := fun q hq ↦
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)
  have hf_eq : f = C f.leadingCoeff * ∏ q ∈ S, q ^ e q := by
    rw [show ∏ q ∈ S, q ^ e q = M.prod by simpa using (Finset.prod_multiset_map_count M id).symm,
      Polynomial.leadingCoeff_mul_prod_normalizedFactors f]
  have hf_deg : f.natDegree = ∑ q ∈ S, e q * q.natDegree := by
    conv_lhs => rw [hf_eq]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf_ne), natDegree_prod_pow hS]
  have hex_not_dvd : ∃ q₁ ∈ S, ¬ n ∣ e q₁ := by
    by_contra hall; push Not at hall
    refine hf f.leadingCoeff (∏ q ∈ S, q ^ (e q / n)) ?_
    conv_lhs => rw [hf_eq]
    rw [← prod_pow]
    exact congrArg (C f.leadingCoeff * ·) (prod_congr rfl fun q hq ↦ by
      rw [← pow_mul, Nat.div_mul_cancel (hall q hq)])
  set ℓ := Nat.gcd n (S.gcd e); have hℓ_pos : 0 < ℓ := Nat.gcd_pos_of_pos_left _ hn_pos
  have hℓ_n : ℓ ∣ n := Nat.gcd_dvd_left _ _
  have hℓ_e : ∀ q ∈ S, ℓ ∣ e q := fun q hq ↦
    (Nat.gcd_dvd_right n (S.gcd e)).trans (Finset.gcd_dvd hq)
  set m := n / ℓ; have hℓm : ℓ * m = n := Nat.mul_div_cancel' hℓ_n
  have hm_ge2 : 2 ≤ m := by
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hℓ_n) hℓ_pos
    have hm_ne1 : m ≠ 1 := fun h1 ↦ by
      obtain ⟨q₁, hq₁, hnd⟩ := hex_not_dvd
      exact hnd ((show ℓ = n by rw [← hℓm, h1, mul_one]) ▸ hℓ_e q₁ hq₁)
    omega
  set ψ : MulChar F ℂ := χ ^ ℓ; have hψ_ord : orderOf ψ = m := by
    rw [orderOf_pow' χ hℓ_pos.ne', Nat.gcd_eq_right hℓ_n]
  let e' : F[X] → ℕ := fun q ↦ e q / ℓ
  have hℓe' : ∀ q ∈ S, ℓ * e' q = e q := fun q hq ↦ Nat.mul_div_cancel' (hℓ_e q hq)
  set S₀ := S.filter (fun q ↦ ¬ m ∣ e' q); let r : F[X] → ℕ := fun q ↦ e' q % m
  have hS₀ : ∀ q ∈ S₀, q.Monic ∧ Irreducible q := fun q hq ↦ hS q (mem_filter.mp hq).1
  have hr_pos : ∀ q ∈ S₀, 1 ≤ r q := fun q hq ↦
    Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp hq).2)
  have hcop : ∀ p : ℕ, p.Prime → p ∣ orderOf ψ → ∃ q ∈ S₀, ¬ p ∣ r q := by
    rw [hψ_ord]; intro p hp hpm; by_contra hall; push Not at hall
    have hall_S : ∀ q ∈ S, (ℓ * p) ∣ e q := fun q hq ↦ by
      rw [← hℓe' q hq]; refine mul_dvd_mul_left ℓ ?_
      by_cases hmq : m ∣ e' q
      · exact hpm.trans hmq
      · rw [← Nat.div_add_mod (e' q) m]
        exact dvd_add (hpm.trans (dvd_mul_right m _)) (hall q (mem_filter.mpr ⟨hq, hmq⟩))
    have := Nat.le_of_dvd hℓ_pos
      (Nat.dvd_gcd (hℓm ▸ mul_dvd_mul_left ℓ hpm) (Finset.dvd_gcd hall_S))
    nlinarith [hp.two_le]
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : orderOf ψ ≠ 1)
    obtain ⟨q, hq, _⟩ := hcop p hp hpm; exact ⟨q, hq⟩
  set h₀ := ∏ q ∈ S₀, q ^ r q
  have hred_bound := norm_sum_mulChar_eval_reduced_le (hψ_ord ▸ hm_ge2) hS₀_ne hS₀ hr_pos hcop
  set Z := univ.filter (fun x : F ↦ f.eval x = 0 ∧ h₀.eval x ≠ 0)
  have hagree : ∀ x : F, x ∉ Z → χ (f.eval x) = χ f.leadingCoeff * ψ (h₀.eval x) := by
    intro x hxZ; simp only [Z, mem_filter, mem_univ, true_and, not_and_or, not_not] at hxZ
    rcases hxZ with hfx_ne | hh₀x0
    · have hfx_eq : f.eval x = f.leadingCoeff * ∏ q ∈ S, (q.eval x) ^ e q := by
        conv_lhs => rw [hf_eq]
        simp [eval_mul, eval_prod, eval_pow]
      have hq_ne0 : ∀ q ∈ S, q.eval x ≠ 0 := fun q hq h0 ↦ hfx_ne <| by
        rw [hfx_eq, ← mul_prod_erase S _ hq, h0, zero_pow (by have := he_pos q hq; omega),
          zero_mul, mul_zero]
      have hχ_pow_n : ∀ {a : F}, a ≠ 0 → χ (a ^ n) = 1 := fun {a} ha ↦ by
        have h1 := congrArg (fun ξ : MulChar F ℂ ↦ ξ (Units.mk0 a ha : F)) (pow_orderOf_eq_one χ)
        rwa [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← map_pow] at h1
      rw [hfx_eq, show h₀.eval x = ∏ q ∈ S₀, (q.eval x) ^ r q by simp [h₀, eval_prod, eval_pow],
        map_mul, map_prod, map_prod]; congr 1
      rw [← prod_filter_mul_prod_filter_not S (fun q ↦ ¬ m ∣ e' q)]
      have hprod1 : (∏ q ∈ S₀, χ ((q.eval x) ^ e q)) = ∏ q ∈ S₀, ψ ((q.eval x) ^ r q) :=
        prod_congr rfl fun q hqS₀ ↦ by
          have hqS := (mem_filter.mp hqS₀).1
          have he_d : e q = n * (e' q / m) + ℓ * r q := by
            calc e q = ℓ * (m * (e' q / m) + r q) := by rw [← hℓe' q hqS, Nat.div_add_mod]
              _ = n * (e' q / m) + ℓ * r q := by rw [← hℓm]; ring
          rw [he_d, pow_add, map_mul, pow_mul, map_pow, hχ_pow_n (hq_ne0 q hqS), one_pow,
            one_mul, pow_mul, map_pow, map_pow, ← MulChar.pow_apply' χ hℓ_pos.ne', ← map_pow]
      have hprod2 : (∏ q ∈ S.filter (fun q ↦ ¬ ¬ m ∣ e' q), χ ((q.eval x) ^ e q)) = 1 :=
        prod_eq_one fun q hq ↦ by
          have hqS := (mem_filter.mp hq).1; obtain ⟨t, ht⟩ := not_not.mp (mem_filter.mp hq).2
          rw [show e q = n * t by rw [← hℓe' q hqS, ht, ← mul_assoc, hℓm],
            pow_mul, map_pow, hχ_pow_n (hq_ne0 q hqS), one_pow]
      rw [hprod1, hprod2, mul_one]
    · obtain ⟨q, hqS₀, hqp0⟩ := prod_eq_zero_iff.mp
        (show (∏ q ∈ S₀, (q.eval x) ^ r q) = 0 by simpa [h₀, eval_prod, eval_pow] using hh₀x0)
      have hqS := (mem_filter.mp hqS₀).1
      have hfx0 : f.eval x = 0 := by
        rw [hf_eq, eval_mul, eval_C, eval_prod, ← mul_prod_erase S _ hqS, eval_pow,
          eq_zero_of_pow_eq_zero hqp0, zero_pow (by have := he_pos q hqS; omega), zero_mul,
          mul_zero]
      rw [hfx0, hh₀x0, MulChar.map_nonunit χ not_isUnit_zero,
        MulChar.map_nonunit ψ not_isUnit_zero, mul_zero]
  have hZ_maps : ∀ x ∈ Z, X - C x ∈ S \ S₀ := fun x hx ↦ by
    obtain ⟨hfx0, hh₀x_ne⟩ := (mem_filter.mp hx).2
    obtain ⟨q, hqS, hqp0⟩ := prod_eq_zero_iff.mp (show (∏ q ∈ S, (q.eval x) ^ e q) = 0 by
      rw [hf_eq, eval_mul, eval_C, eval_prod] at hfx0
      simpa [eval_pow] using (mul_eq_zero.mp hfx0).resolve_left (leadingCoeff_ne_zero.mpr hf_ne))
    have hqx0 : q.eval x = 0 := eq_zero_of_pow_eq_zero hqp0
    have hq_not_S₀ : q ∉ S₀ := fun hqS₀ ↦ hh₀x_ne <| by
      rw [show h₀.eval x = ∏ q' ∈ S₀, (q'.eval x) ^ r q' by simp [h₀, eval_prod, eval_pow],
        ← mul_prod_erase S₀ _ hqS₀, hqx0, zero_pow (by have := hr_pos q hqS₀; omega), zero_mul]
    have hq_eq : X - C x = q := eq_of_monic_of_associated (monic_X_sub_C x) (hS q hqS).1
      ((irreducible_X_sub_C x).associated_of_dvd (hS q hqS).2 (dvd_iff_isRoot.mpr hqx0))
    exact mem_sdiff.mpr ⟨hq_eq ▸ hqS, hq_eq ▸ hq_not_S₀⟩
  have he_ge2_sdiff : ∀ q ∈ S \ S₀, 2 ≤ e q * q.natDegree := fun q hq ↦ by
    obtain ⟨hqS, hqnot⟩ := mem_sdiff.mp hq
    have hmdvd : m ∣ e' q := by by_contra hnd; exact hqnot (mem_filter.mpr ⟨hqS, hnd⟩)
    have he'_pos : 1 ≤ e' q := by have := he_pos q hqS; have := hℓe' q hqS; nlinarith
    have := Nat.le_of_dvd he'_pos hmdvd; have := hℓe' q hqS
    have : 1 ≤ q.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS q hqS).2)
    nlinarith
  have hdeg_ineq : h₀.natDegree + 2 * Z.card ≤ f.natDegree := by
    rw [hf_deg, ← sum_sdiff (filter_subset (fun q ↦ ¬ m ∣ e' q) S), add_comm (∑ q ∈ S \ S₀, _)]
    refine add_le_add (by
      rw [natDegree_prod_pow hS₀]; refine sum_le_sum fun q hqS₀ ↦ Nat.mul_le_mul_right _ ?_
      exact (Nat.mod_le _ _).trans ((Nat.le_mul_of_pos_left _ hℓ_pos).trans_eq
        (hℓe' q (mem_filter.mp hqS₀).1))) ?_
    have himg_sub : Z.image (fun x ↦ X - C x) ⊆ S \ S₀ := image_subset_iff.mpr hZ_maps
    have hinj : Function.Injective (fun x : F ↦ X - C x) := fun _ _ h ↦
      neg_injective (by simpa using congrArg (fun g ↦ g.coeff 0) h)
    calc 2 * Z.card = ∑ _q ∈ Z.image (fun x ↦ X - C x), 2 := by
            rw [sum_const, card_image_of_injective Z hinj, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Z.image (fun x ↦ X - C x), e q * q.natDegree :=
            sum_le_sum fun q hq ↦ he_ge2_sdiff q (himg_sub hq)
      _ ≤ ∑ q ∈ S \ S₀, e q * q.natDegree :=
            sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ Nat.zero_le _)
  have hsum_decomp : (∑ x : F, χ (f.eval x)) =
      χ f.leadingCoeff * (∑ x : F, ψ (h₀.eval x)) -
        ∑ x ∈ Z, χ f.leadingCoeff * ψ (h₀.eval x) := by
    have h1 := (sum_sdiff (subset_univ Z) (f := fun x ↦ χ (f.eval x))).symm
    have h2 := (sum_sdiff (subset_univ Z) (f := fun x ↦ χ f.leadingCoeff * ψ (h₀.eval x))).symm
    have hZ0 : (∑ x ∈ Z, χ (f.eval x)) = 0 := sum_eq_zero fun x hx ↦ by
      rw [(mem_filter.mp hx).2.1, MulChar.map_nonunit χ not_isUnit_zero]
    rw [h1, mul_sum, h2, hZ0,
      sum_congr rfl fun x hx ↦ hagree x (mem_sdiff.mp hx).2]; ring
  have hZ_norm : ‖∑ x ∈ Z, χ f.leadingCoeff * ψ (h₀.eval x)‖ ≤ (Z.card : ℝ) :=
    (norm_sum_le _ _).trans <| (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ by
      rw [norm_mul]
      nlinarith [norm_mulChar_le_one χ f.leadingCoeff, norm_mulChar_le_one ψ (h₀.eval x),
        norm_nonneg (ψ (h₀.eval x))]).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_one])
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  have hdeg_real : (h₀.natDegree : ℝ) + 2 * (Z.card : ℝ) ≤ (f.natDegree : ℝ) := by
    exact_mod_cast hdeg_ineq
  have hlead_le : ‖χ f.leadingCoeff * ∑ x : F, ψ (h₀.eval x)‖ ≤
      ((h₀.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card F) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_mulChar_le_one χ _) (norm_nonneg _)).trans
      (by simpa using hred_bound)
  rw [hsum_decomp]
  exact (norm_sub_le _ _).trans ((add_le_add hlead_le hZ_norm).trans (by nlinarith))

end WeilBound
end Papers.arxiv_2201_06232
end
