public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section MeasureGridLIS

theorem measurePointLIS_sum_dirac_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ × ℝ)
    (a b c d : ℝ) :
    measurePointLIS (∑ r ∈ s, Measure.dirac (x r)) a b c d = by
      classical
      exact finsetPointLIS ((s.image x).filter (· ∈ Ico a b ×ˢ Ico c d)) := by
  classical
  let μ : Measure (ℝ × ℝ) := ∑ r ∈ s, Measure.dirac (x r)
  let B : Set (ℝ × ℝ) := Ico a b ×ˢ Ico c d
  have hμ_le_card : ∀ A : Set (ℝ × ℝ), μ A ≤ s.card := fun A ↦ by
    calc μ A ≤ μ univ := measure_mono (subset_univ A)
      _ = ∑ _r ∈ s, (Measure.dirac (x _r)) univ := by simp [μ, sum_apply]
      _ = s.card := by simp
  have hμB_lt : μ B < ∞ := lt_of_le_of_lt (hμ_le_card B) (ENNReal.natCast_lt_top s.card)
  have hmem_of_one_le : ∀ {A : Set (ℝ × ℝ)}, MeasurableSet A → 1 ≤ μ A → ∃ r ∈ s, x r ∈ A :=
    fun {A} hA h1 ↦ by
      by_contra hnone
      push Not at hnone
      have hzero : μ A = 0 := by
        simp only [μ, sum_apply]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem (hnone r hr)]
      rw [hzero] at h1
      exact one_pos.not_ge h1
  apply le_antisymm
  · rw [measurePointLIS_def]
    refine ciSup_le fun m ↦ ?_
    let N := 2 ^ m
    let W : ℕ → ℕ → ℕ := fun i j ↦ if 1 ≤ μ (planarGridCell a b c d N N i j) then 1 else 0
    have hW : ∀ i j, W i j ≤ 1 := fun i j ↦ by dsimp [W]; split_ifs <;> norm_num
    obtain ⟨C, hCsub, hCc, hC1, hCcard⟩ := exists_isGridChain_boxGridLIS_of_le_one hW 0 N 0 N
    rw [isGridChain_iff] at hCc
    have hex_pt : ∀ p ∈ C, ∃ r ∈ s, x r ∈ planarGridCell a b c d N N p.1 p.2 := fun p hp ↦ by
      have hp1 : 1 ≤ μ (planarGridCell a b c d N N p.1 p.2) := by
        have hp' := hC1 p hp
        dsimp [W] at hp'
        split_ifs at hp' with h
        exact h
      exact hmem_of_one_le (measurableSet_planarGridCell a b c d N N p.1 p.2) hp1
    let pick : ℕ × ℕ → ℝ × ℝ := fun p ↦
      if hp : p ∈ C then x (Classical.choose (hex_pt p hp)) else (0, 0)
    have hpick_mem : ∀ p ∈ C, pick p ∈ planarGridCell a b c d N N p.1 p.2 := fun p hp ↦ by
      simpa [pick, hp] using (Classical.choose_spec (hex_pt p hp)).2
    have hpick_inS : ∀ p ∈ C,
        pick p ∈ (s.image x).filter (· ∈ Ico a b ×ˢ Ico c d) := fun p hp ↦ by
      have hp' := Finset.mem_product.mp (hCsub hp)
      simp only [Finset.mem_Ico] at hp'
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Classical.choose (hex_pt p hp),
        (Classical.choose_spec (hex_pt p hp)).1, by simp [pick, hp]⟩,
        planarGridCell_subset hp'.1.2 hp'.2.2 (hpick_mem p hp)⟩
    have hpick_lt1 : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → (pick p).1 < (pick q).1 := by
      intro p hp q hq hpq
      have hne_cell : (planarGridCell a b c d N N p.1 p.2).Nonempty := ⟨pick p, hpick_mem p hp⟩
      have hab : a < b := by
        by_contra hle
        rw [planarGridCell_eq_empty_of_bad (Or.inl (not_lt.mp hle))] at hne_cell
        exact hne_cell.ne_empty rfl
      have h1 := hpick_mem p hp
      have h2 := hpick_mem q hq
      rw [planarGridCell_def, mem_prod, mem_Ico] at h1 h2
      have hle_bd : ((p.1 : ℝ) + 1) * (b - a) / N ≤ (q.1 : ℝ) * (b - a) / N := by
        have hle' : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast hpq
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle' (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg N)
      linarith [h1.1.2, h2.1.1]
    have hpick_lt2 : ∀ p ∈ C, ∀ q ∈ C, p.2 < q.2 → (pick p).2 < (pick q).2 := by
      intro p hp q hq hpq
      have hne_cell : (planarGridCell a b c d N N p.1 p.2).Nonempty := ⟨pick p, hpick_mem p hp⟩
      have hcd : c < d := by
        by_contra hle
        rw [planarGridCell_eq_empty_of_bad (Or.inr (Or.inl (not_lt.mp hle)))] at hne_cell
        exact hne_cell.ne_empty rfl
      have h1 := hpick_mem p hp
      have h2 := hpick_mem q hq
      rw [planarGridCell_def, mem_prod, mem_Ico] at h1 h2
      have hle_bd : ((p.2 : ℝ) + 1) * (d - c) / N ≤ (q.2 : ℝ) * (d - c) / N := by
        have hle' : ((p.2 : ℝ) + 1) ≤ (q.2 : ℝ) := by exact_mod_cast hpq
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle' (sub_nonneg.mpr hcd.le)) (Nat.cast_nonneg N)
      linarith [h1.2.2, h2.2.1]
    have hpick_inj : Set.InjOn pick (C : Set (ℕ × ℕ)) := fun p hp q hq heq ↦ by
      by_contra hpq
      rcases hCc p hp q hq hpq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hpick_lt1 p hp q hq h1).ne (congrArg Prod.fst heq)
      · exact (hpick_lt1 q hq p hp h1).ne (congrArg Prod.fst heq).symm
    have hpick_chain : IsPlanarChain (C.image pick) := by
      rw [isPlanarChain_iff]
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ huv (congrArg pick h)
      rcases hCc p hp q hq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hpick_lt1 p hp q hq h1, hpick_lt2 p hp q hq h2⟩
      · exact Or.inr ⟨hpick_lt1 q hq p hp h1, hpick_lt2 q hq p hp h2⟩
    rw [rectGridLIS_def, ← hCcard, ← Finset.card_image_of_injOn hpick_inj]
    exact card_le_finsetPointLIS (Finset.image_subset_iff.mpr hpick_inS) hpick_chain
  · obtain ⟨C, hCsub, hCc, hcard⟩ :=
      exists_isPlanarChain_card_eq ((s.image x).filter (· ∈ Ico a b ×ˢ Ico c d))
    by_cases hCempty : C = ∅
    · rw [← hcard, hCempty, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCempty
    have hp₀B := (Finset.mem_filter.mp (hCsub hp₀)).2
    simp only [mem_prod, mem_Ico] at hp₀B
    have hab : a < b := hp₀B.1.1.trans_lt hp₀B.1.2
    have hcd : c < d := hp₀B.2.1.trans_lt hp₀B.2.2
    rw [isPlanarChain_iff] at hCc
    have hm_ex : ∃ m : ℕ, ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
        (b - a) / ((2 ^ m : ℕ) : ℝ) < |p.1 - q.1| ∧
          (d - c) / ((2 ^ m : ℕ) : ℝ) < |p.2 - q.2| := by
      by_cases hoff : C.offDiag.Nonempty
      · let δ := C.offDiag.inf' hoff fun pq ↦ min |pq.1.1 - pq.2.1| |pq.1.2 - pq.2.2|
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_inf'_iff]
          intro pq hpq
          rw [Finset.mem_offDiag] at hpq
          rcases hCc pq.1 hpq.1 pq.2 hpq.2.1 hpq.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact lt_min (abs_pos.mpr (sub_ne_zero.mpr h1.ne))
              (abs_pos.mpr (sub_ne_zero.mpr h2.ne))
          · exact lt_min (abs_pos.mpr (sub_ne_zero.mpr h1.ne'))
              (abs_pos.mpr (sub_ne_zero.mpr h2.ne'))
        let m : ℕ := ⌈max (b - a) (d - c) / δ⌉₊ + 1
        refine ⟨m, fun p hp q hq hpq ↦ ?_⟩
        have hmem : (p, q) ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩
        have hδ_le := Finset.inf'_le (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
          min |pq.1.1 - pq.2.1| |pq.1.2 - pq.2.2|) hmem
        have hm_gt : max (b - a) (d - c) / δ < ((2 ^ m : ℕ) : ℝ) := by
          calc max (b - a) (d - c) / δ
              ≤ (⌈max (b - a) (d - c) / δ⌉₊ : ℝ) := Nat.le_ceil _
            _ < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self _
            _ < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
        have hm_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
        have hprod : max (b - a) (d - c) < δ * ((2 ^ m : ℕ) : ℝ) :=
          ((div_lt_iff₀ hδ_pos).mp hm_gt).trans_eq (mul_comm _ _)
        exact ⟨(div_lt_iff₀ hm_pos).mpr ((le_max_left _ _).trans_lt
            (hprod.trans_le (mul_le_mul_of_nonneg_right
              (hδ_le.trans (min_le_left _ _)) hm_pos.le))),
          (div_lt_iff₀ hm_pos).mpr ((le_max_right _ _).trans_lt
            (hprod.trans_le (mul_le_mul_of_nonneg_right
              (hδ_le.trans (min_le_right _ _)) hm_pos.le)))⟩
      · refine ⟨0, fun p hp q hq hpq ↦ ?_⟩
        exact (hoff ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩).elim
    obtain ⟨m, hm⟩ := hm_ex
    let N := 2 ^ m
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let idx : ℝ × ℝ → ℕ × ℕ := fun p ↦
      (⌊(p.1 - a) * N / (b - a)⌋₊, ⌊(p.2 - c) * N / (d - c)⌋₊)
    have hidx_mem : ∀ p ∈ C, idx p ∈ Finset.Ico 0 N ×ˢ Finset.Ico 0 N ∧
        p ∈ planarGridCell a b c d N N (idx p).1 (idx p).2 := by
      intro p hp
      have hpB := (Finset.mem_filter.mp (hCsub hp)).2
      simp only [mem_prod, mem_Ico] at hpB
      have hba : 0 < b - a := sub_pos.mpr hab
      have hdc : 0 < d - c := sub_pos.mpr hcd
      have hu1_nn : 0 ≤ (p.1 - a) * N / (b - a) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hpB.1.1) hN_pos.le) hba.le
      have hu1_lt : (p.1 - a) * N / (b - a) < N := by
        rw [div_lt_iff₀ hba]
        calc (p.1 - a) * (N : ℝ) < (b - a) * (N : ℝ) :=
              mul_lt_mul_of_pos_right (sub_lt_sub_right hpB.1.2 a) hN_pos
          _ = (N : ℝ) * (b - a) := mul_comm _ _
      have hu2_nn : 0 ≤ (p.2 - c) * N / (d - c) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hpB.2.1) hN_pos.le) hdc.le
      have hu2_lt : (p.2 - c) * N / (d - c) < N := by
        rw [div_lt_iff₀ hdc]
        calc (p.2 - c) * (N : ℝ) < (d - c) * (N : ℝ) :=
              mul_lt_mul_of_pos_right (sub_lt_sub_right hpB.2.2 c) hN_pos
          _ = (N : ℝ) * (d - c) := mul_comm _ _
      have hi_lt : (idx p).1 < N := (Nat.floor_lt hu1_nn).mpr hu1_lt
      have hj_lt : (idx p).2 < N := (Nat.floor_lt hu2_nn).mpr hu2_lt
      have hi_le : ((idx p).1 : ℝ) ≤ (p.1 - a) * N / (b - a) := Nat.floor_le hu1_nn
      have hi_gt : (p.1 - a) * N / (b - a) < ((idx p).1 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_le : ((idx p).2 : ℝ) ≤ (p.2 - c) * N / (d - c) := Nat.floor_le hu2_nn
      have hj_gt : (p.2 - c) * N / (d - c) < ((idx p).2 : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi_lt⟩,
        Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj_lt⟩⟩, ?_⟩
      rw [planarGridCell_def, mem_prod, mem_Ico, mem_Ico]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have h1 := mul_le_mul_of_nonneg_right hi_le (div_nonneg hba.le hN_pos.le)
        have h2 : (p.1 - a) * N / (b - a) * ((b - a) / N) = p.1 - a := by
          field_simp [hba.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show ((idx p).1 : ℝ) * ((b - a) / N) = ((idx p).1 : ℝ) * (b - a) / N by ring]
      · have h1 := mul_lt_mul_of_pos_right hi_gt (div_pos hba hN_pos)
        have h2 : (p.1 - a) * N / (b - a) * ((b - a) / N) = p.1 - a := by
          field_simp [hba.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show (((idx p).1 : ℝ) + 1) * ((b - a) / N) =
          (((idx p).1 : ℝ) + 1) * (b - a) / N by ring]
      · have h1 := mul_le_mul_of_nonneg_right hj_le (div_nonneg hdc.le hN_pos.le)
        have h2 : (p.2 - c) * N / (d - c) * ((d - c) / N) = p.2 - c := by
          field_simp [hdc.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show ((idx p).2 : ℝ) * ((d - c) / N) = ((idx p).2 : ℝ) * (d - c) / N by ring]
      · have h1 := mul_lt_mul_of_pos_right hj_gt (div_pos hdc hN_pos)
        have h2 : (p.2 - c) * N / (d - c) * ((d - c) / N) = p.2 - c := by
          field_simp [hdc.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show (((idx p).2 : ℝ) + 1) * ((d - c) / N) =
          (((idx p).2 : ℝ) + 1) * (d - c) / N by ring]
    have hidx_lt : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → (idx p).1 < (idx q).1 := by
      intro p hp q hq hpq
      have hpne : p ≠ q := fun h ↦ hpq.ne (congrArg Prod.fst h)
      have hgap := (hm p hp q hq hpne).1
      rw [abs_of_neg (sub_neg.mpr hpq), neg_sub] at hgap
      by_contra hle
      have hle' : (idx q).1 ≤ (idx p).1 := not_lt.mp hle
      have hp_cell := (hidx_mem p hp).2
      have hq_cell := (hidx_mem q hq).2
      rw [planarGridCell_def, mem_prod, mem_Ico] at hp_cell hq_cell
      have hle_bd : ((idx q).1 : ℝ) * (b - a) / N ≤ ((idx p).1 : ℝ) * (b - a) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle')
          (sub_nonneg.mpr hab.le)) hN_pos.le
      linarith [hp_cell.1.1, hq_cell.1.2,
        show (((idx q).1 : ℝ) + 1) * (b - a) / N =
          ((idx q).1 : ℝ) * (b - a) / N + (b - a) / N by ring]
    have hidx_lt2 : ∀ p ∈ C, ∀ q ∈ C, p.2 < q.2 → (idx p).2 < (idx q).2 := by
      intro p hp q hq hpq
      have hpne : p ≠ q := fun h ↦ hpq.ne (congrArg Prod.snd h)
      have hgap := (hm p hp q hq hpne).2
      rw [abs_of_neg (sub_neg.mpr hpq), neg_sub] at hgap
      by_contra hle
      have hle' : (idx q).2 ≤ (idx p).2 := not_lt.mp hle
      have hp_cell := (hidx_mem p hp).2
      have hq_cell := (hidx_mem q hq).2
      rw [planarGridCell_def, mem_prod, mem_Ico] at hp_cell hq_cell
      have hle_bd : ((idx q).2 : ℝ) * (d - c) / N ≤ ((idx p).2 : ℝ) * (d - c) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle')
          (sub_nonneg.mpr hcd.le)) hN_pos.le
      linarith [hp_cell.2.1, hq_cell.2.2,
        show (((idx q).2 : ℝ) + 1) * (d - c) / N =
          ((idx q).2 : ℝ) * (d - c) / N + (d - c) / N by ring]
    have hidx_inj : Set.InjOn idx (C : Set (ℝ × ℝ)) := fun p hp q hq heq ↦ by
      by_contra hpq
      rcases hCc p hp q hq hpq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hidx_lt p hp q hq h1).ne (congrArg Prod.fst heq)
      · exact (hidx_lt q hq p hp h1).ne (congrArg Prod.fst heq).symm
    have hidx_chain : IsGridChain (C.image idx) := by
      rw [isGridChain_iff]
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ huv (congrArg idx h)
      rcases hCc p hp q hq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hidx_lt p hp q hq h1, hidx_lt2 p hp q hq h2⟩
      · exact Or.inr ⟨hidx_lt q hq p hp h1, hidx_lt2 q hq p hp h2⟩
    have hrect_ge : C.card ≤ rectGridLIS μ a b c d N N := by
      rw [rectGridLIS_def, ← Finset.card_image_of_injOn hidx_inj]
      refine boxGridLIS_ge_of_isGridChain
        (Finset.image_subset_iff.mpr fun p hp ↦ (hidx_mem p hp).1) hidx_chain ?_
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp_img := Finset.mem_image.mp (Finset.mem_filter.mp (hCsub hp)).1
      rcases hp_img with ⟨r, hrs, hrp⟩
      have h1 : 1 ≤ μ (planarGridCell a b c d N N (idx p).1 (idx p).2) := by
        have hmeas := measurableSet_planarGridCell a b c d N N (idx p).1 (idx p).2
        have hr_mem : x r ∈ planarGridCell a b c d N N (idx p).1 (idx p).2 :=
          hrp ▸ (hidx_mem p hp).2
        have hdir : (1 : ℝ≥0∞) ≤ Measure.dirac (x r)
            (planarGridCell a b c d N N (idx p).1 (idx p).2) := by
          rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hr_mem]
          simp
        calc (1 : ℝ≥0∞) ≤ Measure.dirac (x r)
              (planarGridCell a b c d N N (idx p).1 (idx p).2) := hdir
          _ ≤ μ (planarGridCell a b c d N N (idx p).1 (idx p).2) := by
              simp only [μ, sum_apply]
              exact Finset.single_le_sum (f := fun i ↦
                Measure.dirac (x i) (planarGridCell a b c d N N (idx p).1 (idx p).2))
                (fun _ _ ↦ zero_le) hrs
      simp [h1]
    have hbdd : BddAbove (range fun k : ℕ ↦ rectGridLIS μ a b c d (2 ^ k) (2 ^ k)) := by
      refine ⟨⌊(μ B).toNNReal⌋₊, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact rectGridLIS_le_natFloor hμB_lt (2 ^ k) (2 ^ k)
    rw [← hcard, measurePointLIS_def]
    exact hrect_ge.trans (le_ciSup hbdd m)

end MeasureGridLIS
end ProbabilityTheory
end
