public section

open scoped Matrix BigOperators

open TauCeti.AlgebraicGeometry.KempfFlag

namespace Matrix

section UnitBidiag

theorem det_submatrix_finUnitLowerBidiagMat {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) {rows cols : Fin k → Fin n} (hr : StrictMono rows) (hc : StrictMono cols) :
    ((finUnitLowerBidiagMat a).submatrix rows cols).det =
      ∏ r : Fin k, finUnitLowerBidiagMat a (rows r) (cols r) := by
  classical
  rw [det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp
  · intro σ _ hσ
    suffices ∃ r : Fin k, finUnitLowerBidiagMat a (rows (σ r)) (cols r) = 0 by
      obtain ⟨r, hr0⟩ := this
      simp only [submatrix_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ r) hr0, mul_zero]
    by_contra hall; push Not at hall
    let S := Finset.univ.filter fun x : Fin k ↦ σ x ≠ x
    have hne_set : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hσ; refine Equiv.ext fun x ↦ ?_
      have hx : x ∉ S := by simp [hempty]
      simpa [S] using hx
    let r : Fin k := S.min' hne_set
    have hσr_ne : σ r ≠ r := (Finset.mem_filter.mp (Finset.min'_mem S hne_set)).2
    have hmin : ∀ x : Fin k, x < r → σ x = x := fun x hx ↦ by
      by_contra hne
      exact not_lt_of_ge (Finset.min'_le S x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)) hx
    have hr_lt_σr : r < σ r := by
      rcases lt_trichotomy r (σ r) with hlt | heq | hgt
      · exact hlt
      · exact absurd heq.symm hσr_ne
      · exact absurd (σ.injective (hmin (σ r) hgt)) hσr_ne
    let s : Fin k := σ.symm r
    have hσs : σ s = r := σ.apply_symm_apply r
    have hs_ne : s ≠ r := fun h ↦ hσr_ne (by simpa [h] using hσs)
    have hr_lt_s : r < s := by
      rcases lt_trichotomy r s with hlt | heq | hgt
      · exact hlt
      · exact absurd heq.symm hs_ne
      · exact absurd (hmin s hgt ▸ hσs) hs_ne
    have h1 := hall r; have h2 := hall s; rw [hσs] at h2
    have hb1 : (rows (σ r)).1 ≤ (cols r).1 + 1 := by
      simp only [finUnitLowerBidiagMat_apply] at h1
      split_ifs at h1 <;> first | omega | exact absurd rfl h1
    have hb2 : (cols s).1 ≤ (rows r).1 := by
      simp only [finUnitLowerBidiagMat_apply] at h2
      split_ifs at h2 <;> first | omega | exact absurd rfl h2
    have hrows_lt : (rows r).1 < (rows (σ r)).1 := hr hr_lt_σr
    have hcols_lt : (cols r).1 < (cols s).1 := hc hr_lt_s
    omega
  · intro h1; exact absurd (Finset.mem_univ 1) h1

end UnitBidiag
end Matrix
end
