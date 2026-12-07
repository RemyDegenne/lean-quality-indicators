public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online

theorem sum_perm_gap {r : ℕ} (hr : 2 ≤ r) (ord : Equiv.Perm (Fin r)) :
    3 * ∑ τ : Equiv.Perm (Fin r),
        (Int.natAbs (((ord.symm (τ ⟨0, by omega⟩)).val : ℤ) -
          ((ord.symm (τ ⟨1, by omega⟩)).val : ℤ)) - 1) =
      Fintype.card (Equiv.Perm (Fin r)) * (r - 2) := by
  have hreidx :
      ∑ τ : Equiv.Perm (Fin r),
        (Int.natAbs (((ord.symm (τ ⟨0, by omega⟩)).val : ℤ) -
          ((ord.symm (τ ⟨1, by omega⟩)).val : ℤ)) - 1) =
      ∑ τ : Equiv.Perm (Fin r),
        (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1) := by
    refine Fintype.sum_equiv (Equiv.mulLeft ord.symm) _ _ fun τ ↦ rfl
  rw [hreidx]
  have h1 := sum_perm_pair_eq hr (fun a b : Fin r ↦ Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) - 1)
  have h2 := sum_ordered_pairs_gap r
  have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have h3 : r * (r - 1) * (3 * ∑ τ : Equiv.Perm (Fin r),
      (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1)) =
      r * (r - 1) * (Fintype.card (Equiv.Perm (Fin r)) * (r - 2)) := by
    calc r * (r - 1) * (3 * ∑ τ : Equiv.Perm (Fin r),
            (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1))
        = 3 * (r * (r - 1) * ∑ τ : Equiv.Perm (Fin r),
            (Int.natAbs (((τ ⟨0, by omega⟩).val : ℤ) - ((τ ⟨1, by omega⟩).val : ℤ)) - 1)) := by
          ring
      _ = 3 * (Fintype.card (Equiv.Perm (Fin r)) *
            ∑ p ∈ (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2),
              (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1)) := by rw [h1]
      _ = Fintype.card (Equiv.Perm (Fin r)) *
            (3 * ∑ p ∈ (Finset.univ.filter fun p : Fin r × Fin r ↦ p.1 ≠ p.2),
              (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ)) - 1)) := by ring
      _ = Fintype.card (Equiv.Perm (Fin r)) * (r * (r - 1) * (r - 2)) := by rw [h2]
      _ = r * (r - 1) * (Fintype.card (Equiv.Perm (Fin r)) * (r - 2)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos h3

end Papers.arxiv_2405_15963
end
