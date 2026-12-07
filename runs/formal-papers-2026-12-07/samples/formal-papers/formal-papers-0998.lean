public section

namespace Papers.arxiv_2507_08777

open SimpleGraph

scoped instance instDecidableRelFinCirculantGraphAdj (n : ℕ) (S : Set ℕ)
    [DecidablePred (· ∈ S)] :
    DecidableRel (finCirculantGraph n S).Adj :=
  fun _ _ ↦ decidable_of_iff _ finCirculantGraph_adj.symm

theorem davis_domke_cubic_circulant {n : ℕ} (hn : 3 ≤ n) {S : Set ℕ}
    [(finCirculantGraph n S).LocallyFinite]
    (hS : S ⊆ Set.Icc 1 (n / 2))
    (hcub : (finCirculantGraph n S).IsRegularOfDegree 3)
    (hconn : (finCirculantGraph n S).Connected) :
    (∃ m : ℕ, 2 ≤ m ∧ Nonempty (finCirculantGraph n S ≃g finCirculantGraph (2 * m) {1, m})) ∨
      (∃ m : ℕ, Odd m ∧ 3 ≤ m ∧
        Nonempty (finCirculantGraph n S ≃g finCirculantGraph (2 * m) {2, m})) := by
  obtain ⟨m, a, rfl, hm, ha1, ham, rfl⟩ := two_element_jump_set_of_degree_three hn hS hcub
  have : NeZero (2 * m) := ⟨by omega⟩
  have hSub_am : ({a, m} : Set ℕ) ⊆ Set.Ioo 0 (2 * m) := by
    rintro x (rfl | rfl) <;> exact ⟨by omega, by omega⟩
  have himg_am : ((Nat.cast : ℕ → ZMod (2 * m)) '' ({a, m} : Set ℕ)) =
      {(a : ZMod (2 * m)), (m : ZMod (2 * m))} := by simp
  let e_am : finCirculantGraph (2 * m) {a, m} ≃g
      circulantGraph ({(a : ZMod (2 * m)), (m : ZMod (2 * m))} : Set (ZMod (2 * m))) :=
    himg_am ▸ finCirculantGraphIsoCirculantGraph (2 * m) {a, m} hSub_am
  have hconn_z : (circulantGraph ({(a : ZMod (2 * m)), (m : ZMod (2 * m))} :
      Set (ZMod (2 * m)))).Connected := e_am.connected_iff.mp hconn
  have hcop : Nat.Coprime a m := coprime_of_connected_circulant_pair hm hconn_z
  rcases cubicCirculantUnitIso_exists hm hcop with iso1_ne | ⟨hm_odd, hm3, iso2_ne⟩
  · left
    rcases iso1_ne with ⟨iso1⟩
    have hSub_1m : ({1, m} : Set ℕ) ⊆ Set.Ioo 0 (2 * m) := by
      rintro x (rfl | rfl) <;> exact ⟨by omega, by omega⟩
    have himg_1m : ((Nat.cast : ℕ → ZMod (2 * m)) '' ({1, m} : Set ℕ)) =
        {(1 : ZMod (2 * m)), (m : ZMod (2 * m))} := by simp
    let e_1m : finCirculantGraph (2 * m) {1, m} ≃g
        circulantGraph ({(1 : ZMod (2 * m)), (m : ZMod (2 * m))} : Set (ZMod (2 * m))) :=
      himg_1m ▸ finCirculantGraphIsoCirculantGraph (2 * m) {1, m} hSub_1m
    exact ⟨m, hm, ⟨e_am.trans (iso1.symm.trans e_1m.symm)⟩⟩
  · right
    rcases iso2_ne with ⟨iso2⟩
    have hSub_2m : ({2, m} : Set ℕ) ⊆ Set.Ioo 0 (2 * m) := by
      rintro x (rfl | rfl) <;> exact ⟨by omega, by omega⟩
    have himg_2m : ((Nat.cast : ℕ → ZMod (2 * m)) '' ({2, m} : Set ℕ)) =
        {(2 : ZMod (2 * m)), (m : ZMod (2 * m))} := by simp
    let e_2m : finCirculantGraph (2 * m) {2, m} ≃g
        circulantGraph ({(2 : ZMod (2 * m)), (m : ZMod (2 * m))} : Set (ZMod (2 * m))) :=
      himg_2m ▸ finCirculantGraphIsoCirculantGraph (2 * m) {2, m} hSub_2m
    exact ⟨m, hm_odd, hm3, ⟨e_am.trans (iso2.symm.trans e_2m.symm)⟩⟩

end Papers.arxiv_2507_08777
end
