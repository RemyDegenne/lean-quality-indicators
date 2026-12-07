namespace Papers.arxiv_2012_08152

open scoped BigOperators

public section

theorem hornEdfSucceeds_of_interval_capacity {J : Type*} [Fintype J] [LinearOrder J]
    (r p D : J → ℕ) (H : ℕ) (hH : ∀ j : J, D j ≤ H)
    (hcap : ∀ a b : ℕ, a ≤ b → b ≤ H →
      (∑ j ∈ Finset.univ.filter (fun j : J ↦ a ≤ r j ∧ D j ≤ b), p j) ≤ b - a) :
    PreemptiveScheduling.hornEdfSucceeds r p D ∅ H := by
  classical
  let u := localHornEdfSchedule r p D H
  have hu_len : u.length = H := localOnlineEdfAux_length r p D (localEdfSortedJobs D) H
  have hu_le : ∀ j : J, localSlotCount u j ≤ p j :=
    fun j ↦ localOnlineEdfAux_slotCount_le r p D (localEdfSortedJobs D) H j
  have hu_cnt : ∀ j : J, localSlotCount u j = p j := by
    by_contra hfail
    push Not at hfail
    obtain ⟨j₀, hj₀_ne⟩ := hfail
    have hj₀_lt : localSlotCount u j₀ < p j₀ := Nat.lt_of_le_of_ne (hu_le j₀) hj₀_ne
    let b := D j₀
    have hbH : b ≤ H := hH j₀
    have hrj₀_lt_b : r j₀ < b := by
      by_contra hge
      rw [not_lt] at hge
      have hmem : j₀ ∈ Finset.univ.filter fun j : J ↦ b ≤ r j ∧ D j ≤ b :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hge, le_rfl⟩
      have hsum := hcap b b le_rfl hbH
      have hle_sum : p j₀ ≤ ∑ j ∈ Finset.univ.filter (fun j : J ↦ b ≤ r j ∧ D j ≤ b), p j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    have hslot_none_ne : ∀ (t : ℕ) (ht : t < H),
        r j₀ ≤ t → t < b → u[t]'(by rw [hu_len]; exact ht) ≠ none := by
      intro t ht hrt htb hnone
      have hget : (localOnlineEdfAux r p D (localEdfSortedJobs D) H)[t]'(by
          rw [localOnlineEdfAux_length]; exact ht) = none := hnone
      rw [localOnlineEdfAux_getElem r p D (localEdfSortedJobs D) ht] at hget
      dsimp only [localOnlineEdfStep] at hget
      rw [List.find?_eq_none] at hget
      have hfalse := hget j₀ (mem_localEdfSortedJobs D j₀)
      have hcnt_t : localSlotCount (localOnlineEdfAux r p D (localEdfSortedJobs D) t) j₀ <
          p j₀ := by
        have hsub : localSlotCount (u.take t) j₀ ≤ localSlotCount u j₀ :=
          (List.take_sublist t u).countP_le
        rw [← localOnlineEdfAux_take r p D (localEdfSortedJobs D) ht.le]
        exact lt_of_le_of_lt hsub hj₀_lt
      have htb' : t < D j₀ := htb
      simp [hrt, htb', hcnt_t] at hfalse
    have hslot_deadline_le : ∀ (t : ℕ) (ht : t < H) (k : J),
        r j₀ ≤ t → t < b → u[t]'(by rw [hu_len]; exact ht) = some k → D k ≤ b := by
      intro t ht k hrt htb huk
      have hcnt_t : localSlotCount (u.take t) j₀ < p j₀ :=
        lt_of_le_of_lt (List.take_sublist t u).countP_le hj₀_lt
      exact localHornEdfSchedule_min_deadline ht huk ⟨hrt, htb, hcnt_t⟩
    let badSlots : Finset ℕ := (Finset.range b).filter fun t ↦
      if ht : t < H then
        match u[t]'(by rw [hu_len]; exact ht) with
        | none => True
        | some k => b < D k
      else False
    have hbad_lt_r : ∀ t ∈ badSlots, t < r j₀ := by
      intro t ht_bad
      rw [Finset.mem_filter, Finset.mem_range] at ht_bad
      have ht_lt_b : t < b := ht_bad.1
      have ht_lt_H : t < H := lt_of_lt_of_le ht_lt_b hbH
      have hcond := ht_bad.2
      rw [dite_eq_left ht_lt_H] at hcond
      by_contra hle
      rw [not_lt] at hle
      cases hu_t : u[t]'(by rw [hu_len]; exact ht_lt_H) with
      | none => exact absurd hu_t (hslot_none_ne t ht_lt_H hle ht_lt_b)
      | some k =>
        rw [hu_t] at hcond
        dsimp only at hcond
        have hDk := hslot_deadline_le t ht_lt_H k hle ht_lt_b hu_t
        omega
    let a : ℕ := if h : badSlots.Nonempty then badSlots.max' h + 1 else 0
    have ha_le_r : a ≤ r j₀ := by
      dsimp only [a]
      split_ifs with hne
      · exact hbad_lt_r (badSlots.max' hne) (badSlots.max'_mem hne)
      · exact Nat.zero_le _
    have hab : a ≤ b := le_trans ha_le_r hrj₀_lt_b.le
    have hslot_good : ∀ t ∈ Finset.Ico a b,
        ∃ (ht : t < H) (k : J), u[t]'(by rw [hu_len]; exact ht) = some k ∧ a ≤ r k ∧ D k ≤ b := by
      intro t ht_ico
      rw [Finset.mem_Ico] at ht_ico
      have ht_lt_b : t < b := ht_ico.2
      have ht_lt_H : t < H := lt_of_lt_of_le ht_lt_b hbH
      have hnot_bad : t ∉ badSlots := by
        intro hmem
        dsimp only [a] at ht_ico
        have hne : badSlots.Nonempty := ⟨t, hmem⟩
        rw [dite_eq_left hne] at ht_ico
        have hle := Finset.le_max' badSlots t hmem
        omega
      have hnot_cond : ¬ (match u[t]'(by rw [hu_len]; exact ht_lt_H) with
          | none => True | some k => b < D k) := by
        intro hcond
        apply hnot_bad
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ht_lt_b, by rw [dite_eq_left ht_lt_H]; exact hcond⟩
      cases hu_t : u[t]'(by rw [hu_len]; exact ht_lt_H) with
      | none =>
        rw [hu_t] at hnot_cond
        exact absurd trivial hnot_cond
      | some k =>
        rw [hu_t] at hnot_cond
        dsimp only at hnot_cond
        have hDk : D k ≤ b := not_lt.mp hnot_cond
        have hrk : a ≤ r k := by
          by_contra hlt_a
          rw [not_le] at hlt_a
          have hne : badSlots.Nonempty := by
            dsimp only [a] at hlt_a
            split_ifs at hlt_a with h
            · exact h
            · omega
          have hlt_max : r k ≤ badSlots.max' hne := by
            dsimp only [a] at hlt_a
            rw [dite_eq_left hne] at hlt_a
            omega
          let t_bad := badSlots.max' hne
          have ht_bad_mem : t_bad ∈ badSlots := badSlots.max'_mem hne
          have ht_bad_lt_b : t_bad < b :=
            Finset.mem_range.mp (Finset.mem_filter.mp ht_bad_mem).1
          have ht_bad_lt_H : t_bad < H := lt_of_lt_of_le ht_bad_lt_b hbH
          have ht_bad_cond := (Finset.mem_filter.mp ht_bad_mem).2
          rw [dite_eq_left ht_bad_lt_H] at ht_bad_cond
          have hk_win :=
            localHornEdfSchedule_slot_props r p D H (by rw [hu_len]; exact ht_lt_H) hu_t
          have ht_bad_lt_t : t_bad < t := by
            dsimp only [a] at ht_ico
            rw [dite_eq_left hne] at ht_ico
            exact ht_ico.1
          have hcnt_bad : localSlotCount (u.take t_bad) k < p k := by
            have hsub : (u.take t_bad).Sublist (u.take t) := by
              have heq : u.take t_bad = (u.take t).take t_bad := by
                rw [List.take_take, Nat.min_eq_left ht_bad_lt_t.le]
              rw [heq]
              exact List.take_sublist _ _
            exact lt_of_le_of_lt hsub.countP_le hk_win.2.2
          have ht_bad_lt_Dk : t_bad < D k := lt_trans ht_bad_lt_t hk_win.2.1
          cases hu_bad : u[t_bad]'(by rw [hu_len]; exact ht_bad_lt_H) with
          | none =>
            have hget : (localOnlineEdfAux r p D (localEdfSortedJobs D) H)[t_bad]'(by
                rw [localOnlineEdfAux_length]; exact ht_bad_lt_H) = none := hu_bad
            rw [localOnlineEdfAux_getElem r p D (localEdfSortedJobs D) ht_bad_lt_H] at hget
            dsimp only [localOnlineEdfStep] at hget
            rw [List.find?_eq_none] at hget
            have hfalse := hget k (mem_localEdfSortedJobs D k)
            have hcnt_bad' : localSlotCount
                (localOnlineEdfAux r p D (localEdfSortedJobs D) t_bad) k < p k := by
              rwa [← localOnlineEdfAux_take r p D (localEdfSortedJobs D) ht_bad_lt_H.le]
            have hle_tb : r k ≤ t_bad := hlt_max
            simp [hle_tb, ht_bad_lt_Dk, hcnt_bad'] at hfalse
          | some k_bad =>
            rw [hu_bad] at ht_bad_cond
            dsimp only at ht_bad_cond
            have hD_le := localHornEdfSchedule_min_deadline ht_bad_lt_H hu_bad
              ⟨hlt_max, ht_bad_lt_Dk, hcnt_bad⟩
            omega
        exact ⟨ht_lt_H, k, hu_t, hrk, hDk⟩
    let S_ab := Finset.univ.filter fun j : J ↦ a ≤ r j ∧ D j ≤ b
    let occ : J → Finset ℕ := fun k ↦
      (Finset.Ico a b).filter fun t ↦ ∃ ht : t < H, u[t]'(by rw [hu_len]; exact ht) = some k
    have hico_eq : Finset.Ico a b = S_ab.biUnion occ := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, occ, S_ab]
      refine ⟨fun ht ↦ ?_, ?_⟩
      · obtain ⟨ht_H, k, huk, hrk, hDk⟩ := hslot_good t ht
        exact ⟨k, ⟨hrk, hDk⟩, ht, ht_H, huk⟩
      · rintro ⟨k, _, ht, _⟩
        exact ht
    have hcard_ico : (Finset.Ico a b).card = ∑ k ∈ S_ab, (occ k).card := by
      rw [hico_eq, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        simp only [Finset.mem_filter, occ] at h1 h2
        rcases h1.2 with ⟨ht1, hu1⟩
        rcases h2.2 with ⟨ht2, hu2⟩
        exact hne (Option.some.inj (hu1.symm.trans hu2))
    have hocc_le_cnt : ∀ k : J, (occ k).card ≤ localSlotCount u k := by
      intro k
      have hcard_u : localSlotCount u k =
          (Finset.univ.filter fun t : Fin u.length ↦ u[t.val] = some k).card := by
        have h1 := card_filter_fin_eq_countP u rfl
          (fun x ↦ @decide (x = some k) (Classical.propDecidable _))
        simp only [decide_eq_true_eq] at h1
        exact h1.symm
      have hsub : occ k ⊆ (Finset.univ.filter fun t : Fin u.length ↦ u[t.val] = some k).image
          Fin.val := by
        intro t ht
        simp only [occ, Finset.mem_filter] at ht
        rcases ht.2 with ⟨htH, huk⟩
        refine Finset.mem_image.mpr ⟨⟨t, by rw [hu_len]; exact htH⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact huk
      rw [hcard_u, ← Finset.card_image_of_injective _ Fin.val_injective]
      exact Finset.card_le_card hsub
    have hj₀_mem : j₀ ∈ S_ab :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ha_le_r, le_rfl⟩
    have hstrict : ∑ k ∈ S_ab, (occ k).card < ∑ k ∈ S_ab, p k := by
      refine Finset.sum_lt_sum (fun k _ ↦ (hocc_le_cnt k).trans (hu_le k)) ?_
      exact ⟨j₀, hj₀_mem, (hocc_le_cnt j₀).trans_lt hj₀_lt⟩
    have hcap_ab := hcap a b hab hbH
    change (∑ k ∈ S_ab, p k) ≤ b - a at hcap_ab
    rw [Nat.card_Ico] at hcard_ico
    omega
  have hu_feas : PreemptiveScheduling.IsDeadlineFeasibleAvoiding r p D ∅ u := by
    rw [PreemptiveScheduling.isDeadlineFeasibleAvoiding_iff]
    refine ⟨fun _ _ hmem ↦ absurd hmem (Finset.notMem_empty _), hu_cnt, fun t ht j hj ↦ ?_⟩
    have hp_t := localHornEdfSchedule_slot_props r p D H ht hj
    exact ⟨hp_t.1, hp_t.2.1⟩
  exact (PreemptiveScheduling.horn_edf_iff r p D ∅ H hH).mp ⟨u, hu_feas⟩

end
end Papers.arxiv_2012_08152
