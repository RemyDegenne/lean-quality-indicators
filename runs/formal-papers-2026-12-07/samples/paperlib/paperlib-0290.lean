@[expose] public section

open Finset MvPolynomial Filter Topology

open scoped Matrix

section MConvexClosure

theorem IsMConvex.union_shift {I : Type*} {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (T : Set I) :
    IsMConvex {a : I →₀ ℕ | ∃ t ∈ T, a + Finsupp.single t 1 ∈ S} := by
  classical
  rintro a ⟨r, hrT, haS⟩ b ⟨s, hsT, hbS⟩ p hbp
  let a' : I →₀ ℕ := a + Finsupp.single r 1; let b' : I →₀ ℕ := b + Finsupp.single s 1
  have hap : 1 ≤ a p := by omega
  by_cases hlt' : b' p < a' p
  · obtain ⟨q, hq_lt, hcS⟩ := hS a' haS b' hbS p hlt'
    by_cases hqab : a q < b q
    · refine ⟨q, hqab, r, hrT, ?_⟩; convert hcS using 1
      ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hvp : p = v <;> [subst hvp; skip] <;> simp only [↓reduceIte, *] <;> omega
    · have hqs : q = s := by
        by_contra hne
        have hbq : b' q = b q := by
          change b q + (Finsupp.single s 1) q = b q; rw [Finsupp.single_eq_of_ne hne, add_zero]
        have haq_ge : a q ≤ a' q := Nat.le_add_right _ _; omega
      subst hqs
      have hrq : r ≠ q := by
        rintro rfl; have : a' r = a r + 1 := by simp [a']
        have : b' r = b r + 1 := by simp [b']
        omega
      have has_eq : a q = b q := by
        have haq : a' q = a q := by
          change a q + (Finsupp.single r 1) q = a q; rw [Finsupp.single_eq_of_ne hrq.symm, add_zero]
        have hbq : b' q = b q + 1 := by simp [b']
        omega
      by_cases hrp : r = p
      · subst hrp
        have hasS : a + Finsupp.single q 1 ∈ S := by
          convert hcS using 1
          ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hvr : r = v <;> [subst hvr; skip] <;> simp only [↓reduceIte, *] <;> omega
        have hlt_q : ((b + Finsupp.single q 1 : I →₀ ℕ) r) <
            ((a + Finsupp.single q 1 : I →₀ ℕ) r) := by simp only [Finsupp.add_apply]; omega
        obtain ⟨q', hq'_lt, hq'S⟩ := hS _ hasS _ hbS r hlt_q
        refine ⟨q', by simp only [Finsupp.add_apply] at hq'_lt; omega, q, hsT, ?_⟩
        convert hq'S using 1
        ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hvr : r = v <;> [subst hvr; skip] <;> simp only [↓reduceIte, *] <;> omega
      · by_cases har : a r < b r
        · refine ⟨r, har, q, hsT, ?_⟩; convert hcS using 1
          ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hvp : p = v <;> [subst hvp; skip] <;> simp only [↓reduceIte, *] <;> omega
        · let c : I →₀ ℕ := a' - Finsupp.single p 1 + Finsupp.single q 1
          have hcr_gt : b' r < c r := by
            have hcr : c r = a r + 1 := by simp [c, a', hrp, hrq]
            have hbr : b' r = b r := by simp [b', hrq]
            omega
          obtain ⟨q', hq'_lt, hq'S⟩ := hS c hcS b' hbS r hcr_gt
          have hq'q : q' ≠ q := by
            rintro rfl; have hb'q : b' q' = b q' + 1 := by simp [b']
            by_cases hpq : p = q'
            · subst hpq; have hcq : c p = a p := by simp [c, a', hrp]; omega
              omega
            · have hcq : c q' = a q' + 1 := by simp [c, a', hrq, hpq]
              omega
          have hq'p : q' ≠ p := by
            rintro rfl
            by_cases hqp : q = q'
            · subst hqp; have hp' : b q + 1 < a q := by simpa [a', b', hrp] using hlt'
              omega
            · have hcp : c q' = a q' - 1 := by simp [c, a', hrp, hqp]
              have hbp : b' q' = b q' := by simp [b', hqp]
              omega
          have hq'r : q' ≠ r := by rintro rfl; omega
          have haq'_lt : a q' < b q' := by
            have hcq' : c q' = a q' := by simp [c, a', Ne.symm hq'r, Ne.symm hq'p, Ne.symm hq'q]
            have hb'q' : b' q' = b q' := by simp [b', Ne.symm hq'q]
            omega
          refine ⟨q', haq'_lt, q, hsT, ?_⟩; convert hq'S using 1
          ext v; simp only [c, a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hvp : p = v
          · subst hvp; simp only [↓reduceIte, hrp]; omega
          · by_cases hvr : r = v
            · subst hvr; simp only [↓reduceIte, hvp]; omega
            · simp only [↓reduceIte, hvp, hvr]; omega
  · have hps : p = s := by
      by_contra hne
      have hbp' : b' p = b p := by
        change b p + (Finsupp.single s 1) p = b p; rw [Finsupp.single_eq_of_ne hne, add_zero]
      have hap' : a p ≤ a' p := Nat.le_add_right _ _; omega
    subst hps
    have hpr : p ≠ r := by
      rintro rfl; have : a' p = a p + 1 := by simp [a']
      have : b' p = b p + 1 := by simp [b']
      omega
    have hap_eq : a p = b p + 1 := by
      have hap' : a' p = a p := by
        change a p + (Finsupp.single r 1) p = a p; rw [Finsupp.single_eq_of_ne hpr, add_zero]
      have hbp' : b' p = b p + 1 := by simp [b']
      omega
    by_cases har : a r < b r
    · refine ⟨r, har, p, hsT, ?_⟩; convert haS using 1
      ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hvp : p = v <;> [subst hvp; skip] <;> simp only [↓reduceIte, *] <;> omega
    · have hbr_lt : b' r < a' r := by
        have ha'r : a' r = a r + 1 := by simp [a']
        have hb'r : b' r = b r := by simp [b', hpr]
        omega
      obtain ⟨q, hq_lt, hqS⟩ := hS a' haS b' hbS r hbr_lt
      have hqp : q ≠ p := by
        rintro rfl; have ha'p : a' q = a q := by simp [a', hpr.symm]
        have hb'p : b' q = b q + 1 := by simp [b']
        omega
      have hqr : q ≠ r := by rintro rfl; omega
      have haq_lt : a q < b q := by
        have ha'q : a' q = a q := by simp [a', Ne.symm hqr]
        have hb'q : b' q = b q := by simp [b', Ne.symm hqp]
        omega
      refine ⟨q, haq_lt, p, hsT, ?_⟩; convert hqS using 1
      ext v; simp only [a', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hvp : p = v
      · subst hvp; simp only [↓reduceIte, Ne.symm hpr]; omega
      · by_cases hvr : r = v
        · subst hvr; simp only [↓reduceIte, hvp]; omega
        · simp only [↓reduceIte, hvp, hvr]; omega

end MConvexClosure
end
