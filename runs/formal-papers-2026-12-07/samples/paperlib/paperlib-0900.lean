public section

namespace PaperLib.KrasnerNaryHyperring

open NaryHyperop

namespace CommKrasnerNaryHyperring

variable {m n : ℕ} {H : Type*} [Zero H] [Neg H] [One H] [CommKrasnerNaryHyperring m n H]

theorem mulN_eq_mul₂_mulN_update (i : Fin n) (a : Fin n → H) :
    HyperMulN.mulN a = mul₂ (a i) (HyperMulN.mulN (Function.update a i 1)) := by
  have hn := two_le_n (m := m) (n := n) (H := H)
  let i₀ : Fin n := ⟨0, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let b : Fin n → H := a ∘ σ
  have hb0 : b i₀ = a i := by simp [b, σ]
  have hcomp : Function.update a i (1 : H) ∘ σ = Function.update b i₀ 1 := by
    ext j
    simp only [Function.comp_apply, Function.update_apply, b]
    by_cases hj : j = i₀
    · subst hj; simp [σ]
    · have hne : σ j ≠ i := fun h ↦ hj (σ.injective (h.trans (by simp [σ])))
      simp [hj, hne]
  rw [← mulN_comm σ a, ← mulN_comm σ (Function.update a i 1), hcomp]
  change HyperMulN.mulN b = mul₂ (b i₀) (HyperMulN.mulN (Function.update b i₀ 1))
  rw [hb0, mulN_eq_listProd, mulN_eq_listProd]
  let tail : List H := List.ofFn fun j : Fin (n - 1) ↦ b ⟨j.1 + 1, by omega⟩
  have hofb : List.ofFn b = b i₀ :: tail := by
    apply List.ext_getElem
    · simp [tail]; omega
    · intro k h1 h2
      rw [List.getElem_ofFn]
      cases k with
      | zero => rfl
      | succ k => simp only [List.getElem_cons_succ, tail, List.getElem_ofFn]
  have hof1 : List.ofFn (Function.update b i₀ 1) = 1 :: tail := by
    apply List.ext_getElem
    · simp [tail]; omega
    · intro k h1 h2
      rw [List.getElem_ofFn]
      cases k with
      | zero => simp [i₀]
      | succ k =>
        simp only [List.getElem_cons_succ, tail, List.getElem_ofFn, Function.update_apply]
        have hne : (⟨k + 1, by simp only [List.length_ofFn] at h1; exact h1⟩ : Fin n) ≠ i₀ := by
          simp [i₀, Fin.ext_iff]
        simp [hne]
  rw [hofb, hof1, hb0]
  simp

end CommKrasnerNaryHyperring
end PaperLib.KrasnerNaryHyperring
end
