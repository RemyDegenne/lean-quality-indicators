public section

open Set Filter Topology MeasureTheory TauCeti

open scoped ENNReal NNReal

namespace TwoValuedBV

section StructureMain

theorem exists_strictMono_partition_of_memTwoValuedBV {a b α β : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hne : α ≠ β) (hu : MemTwoValuedBV a b α β u) :
    ∃ (N : ℕ) (s : Fin N → ℝ) (ū : ℝ → ℝ) (c : Fin (N + 1) → ℝ),
      N = (essJumpSet u (Ioo a b)).ncard ∧
      StrictMono s ∧
      Set.range s = essJumpSet u (Ioo a b) ∧
      (∀ i : Fin N, s i ∈ Ioo a b) ∧
      ū =ᵐ[volume.restrict (Ioo a b)] u ∧
      (∀ x ∈ Ioo a b, ContinuousWithinAt ū (Ici x) x) ∧
      (∀ k : Fin (N + 1), c k = α ∨ c k = β) ∧
      (∀ i : Fin N, c i.castSucc ≠ c i.succ) ∧
      (∀ x ∈ Ioo a (if h : 0 < N then s ⟨0, h⟩ else b), ū x = c 0) ∧
      (∀ i : Fin N, ∀ x ∈ Ico (s i) (if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b),
        ū x = c i.succ) := by
  obtain ⟨ū, hū_ae, hū_rc, hū_var, hū_val⟩ := exists_rightContinuous_rep_memTwoValuedBV hab hu
  have hū_bv : BoundedVariationOn ū (Ioo a b) := by
    rw [BoundedVariationOn, hū_var]; exact hu.totalVariationOn_lt_top.ne
  have hfin : (essJumpSet u (Ioo a b)).Finite :=
    finite_essJumpSet_of_memTwoValuedBV hab hne hu
  let J_fin := hfin.toFinset
  let N : ℕ := (essJumpSet u (Ioo a b)).ncard
  have hcard : J_fin.card = N := (Set.ncard_eq_toFinset_card _ hfin).symm
  let e := J_fin.orderEmbOfFin hcard
  let s : Fin N → ℝ := fun i ↦ e i
  have hs_mono : StrictMono s := e.strictMono
  have hs_range : Set.range s = essJumpSet u (Ioo a b) := by
    change Set.range e = essJumpSet u (Ioo a b)
    rw [Finset.range_orderEmbOfFin, hfin.coe_toFinset]
  have hs_mem : ∀ i : Fin N, s i ∈ Ioo a b := fun i ↦
    essJumpSet_subset u (Ioo a b) (hs_range ▸ mem_range_self i)
  have hjump_iff : ∀ x ∈ Ioo a b, x ∈ essJumpSet u (Ioo a b) ↔ ¬ ContinuousAt ū x := fun _ hx ↦
    essJumpSet_iff_not_continuousAt_of_rightContinuous hne hū_ae hū_bv hū_rc hū_val hx
  let d₀ : ℝ := if h : 0 < N then s ⟨0, h⟩ else b
  have hd₀_gt : a < d₀ := by
    dsimp only [d₀]; split_ifs with hN
    · exact (hs_mem ⟨0, hN⟩).1
    · exact hab
  have hd₀_le : d₀ ≤ b := by
    dsimp only [d₀]; split_ifs with hN
    · exact (hs_mem ⟨0, hN⟩).2.le
    · exact le_rfl
  have hd₀_sub : Ioo a d₀ ⊆ Ioo a b := Ioo_subset_Ioo_right hd₀_le
  have hd₀_disj : Disjoint (Ioo a d₀) (essJumpSet u (Ioo a b)) := by
    rw [Set.disjoint_left]
    intro x hx hxJ
    rw [← hs_range] at hxJ
    obtain ⟨i, rfl⟩ := hxJ
    have hN : 0 < N := Fin.pos i
    have hx' : s i < s ⟨0, hN⟩ := by
      dsimp only [d₀] at hx; simp only [hN, ↓reduceDIte] at hx; exact hx.2
    exact absurd (hs_mono.monotone (Nat.zero_le _)) hx'.not_ge
  have hd₀_cont : ContinuousOn ū (Ioo a d₀) := fun x hx ↦
    (by_contra fun hnc ↦ Set.disjoint_left.mp hd₀_disj hx
      ((hjump_iff x (hd₀_sub hx)).mpr hnc)).continuousWithinAt
  have hd₀_const : ∀ x ∈ Ioo a d₀, ∀ y ∈ Ioo a d₀, ū x = ū y :=
    eqOn_of_isPreconnected_continuousOn_twoValued hne isPreconnected_Ioo hd₀_cont
      fun x hx ↦ hū_val x (hd₀_sub hx)
  let c₀ : ℝ := ū ((a + d₀) / 2)
  have hc₀_eq : ∀ x ∈ Ioo a d₀, ū x = c₀ := fun x hx ↦
    hd₀_const x hx ((a + d₀) / 2) ⟨by linarith, by linarith⟩
  have hIco_const : ∀ i : Fin N,
      ∀ x ∈ Ico (s i) (if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b), ū x = ū (s i) := by
    intro i x hx
    let rᵢ : ℝ := if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b
    have hrᵢ_le : rᵢ ≤ b := by
      dsimp only [rᵢ]; split_ifs with hi
      · exact (hs_mem ⟨i + 1, hi⟩).2.le
      · exact le_rfl
    have hIco_sub : Ico (s i) rᵢ ⊆ Ioo a b := fun y hy ↦
      ⟨(hs_mem i).1.trans_le hy.1, hy.2.trans_le hrᵢ_le⟩
    have hIoo_disj : Disjoint (Ioo (s i) rᵢ) (essJumpSet u (Ioo a b)) := by
      rw [Set.disjoint_left]
      intro z hz hzJ
      rw [← hs_range] at hzJ
      obtain ⟨j, rfl⟩ := hzJ
      have hij : i < j := hs_mono.lt_iff_lt.mp hz.1
      have hi1 : (i : ℕ) + 1 < N := lt_of_le_of_lt hij j.2
      have hle : s ⟨(i : ℕ) + 1, hi1⟩ ≤ s j := hs_mono.monotone (by simp [Fin.le_def]; omega)
      have hz2 : s j < s ⟨(i : ℕ) + 1, hi1⟩ := by
        dsimp only [rᵢ] at hz; simp only [hi1, ↓reduceDIte] at hz; exact hz.2
      linarith
    have hIco_cont : ContinuousOn ū (Ico (s i) rᵢ) := fun y hy ↦ by
      rcases hy.1.eq_or_lt with hy_eq | hlt
      · rw [← hy_eq]; exact (hū_rc (s i) (hs_mem i)).mono Ico_subset_Ici_self
      · exact (by_contra fun hnc ↦ Set.disjoint_left.mp hIoo_disj ⟨hlt, hy.2⟩
          ((hjump_iff y (hIco_sub hy)).mpr hnc)).continuousWithinAt
    have hconst := eqOn_of_isPreconnected_continuousOn_twoValued hne isPreconnected_Ico hIco_cont
      fun y hy ↦ hū_val y (hIco_sub hy)
    have hsi_mem : s i ∈ Ico (s i) rᵢ := ⟨le_rfl, by
      dsimp only [rᵢ]; split_ifs with hi
      · exact hs_mono (by simp [Fin.lt_def])
      · exact (hs_mem i).2⟩
    exact hconst x hx (s i) hsi_mem
  let c : Fin (N + 1) → ℝ := Fin.cons c₀ (fun i : Fin N ↦ ū (s i))
  have hc_mem : ∀ k : Fin (N + 1), c k = α ∨ c k = β := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · exact hū_val ((a + d₀) / 2) (hd₀_sub ⟨by linarith, by linarith⟩)
    · exact hū_val (s i) (hs_mem i)
  have hc_alt : ∀ i : Fin N, c i.castSucc ≠ c i.succ := fun i heq ↦ by
    apply (hjump_iff (s i) (hs_mem i)).mp (hs_range ▸ mem_range_self i)
    rw [Metric.continuousAt_iff]
    let rᵢ : ℝ := if h : (i : ℕ) + 1 < N then s ⟨i + 1, h⟩ else b
    have hsi_lt : s i < rᵢ := by
      dsimp only [rᵢ]; split_ifs with hi
      · exact hs_mono (by simp [Fin.lt_def])
      · exact (hs_mem i).2
    let lᵢ : ℝ := if h : (i : ℕ) = 0 then a else s ⟨i - 1, by omega⟩
    have hli_lt : lᵢ < s i := by
      dsimp only [lᵢ]; split_ifs with hi0
      · exact (hs_mem i).1
      · exact hs_mono (by simp [Fin.lt_def]; omega)
    have hleft_const : ∀ y ∈ Ioo lᵢ (s i), ū y = c i.succ := fun y hy ↦ by
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
      · have hy_mem : y ∈ Ioo a d₀ := by
          have hy_a : a < y := by
            dsimp only [lᵢ] at hy; simp only [hi0, ↓reduceDIte] at hy; exact hy.1
          have hy_d : y < d₀ := by
            dsimp only [d₀]; simp only [Fin.pos i, ↓reduceDIte]
            exact hy.2.trans_le (hs_mono.monotone (by simp [Fin.le_def, hi0]))
          exact ⟨hy_a, hy_d⟩
        have hcs : i.castSucc = 0 := Fin.ext hi0
        rw [hc₀_eq y hy_mem]; rw [hcs] at heq; simpa [c] using heq
      · let j : Fin N := ⟨i - 1, by omega⟩
        have hj_succ : j.succ = i.castSucc := Fin.ext (by dsimp [j]; omega)
        have hj_next : (j : ℕ) + 1 < N := by dsimp [j]; omega
        have hy_mem : y ∈ Ico (s j) (if h : (j : ℕ) + 1 < N then s ⟨j + 1, h⟩ else b) := by
          simp only [hj_next, ↓reduceDIte]
          have hne0 : (i : ℕ) ≠ 0 := by omega
          dsimp only [lᵢ] at hy; simp only [hne0, ↓reduceDIte] at hy
          refine ⟨hy.1.le, ?_⟩
          convert hy.2 using 2; ext; dsimp [j]; omega
        have h1 : c i.castSucc = ū (s j) := by rw [← hj_succ]; simp [c]
        have h2 : c i.succ = ū (s i) := by simp [c]
        rw [hIco_const j y hy_mem, ← h1, heq, h2]
    intro ε hε
    refine ⟨min (s i - lᵢ) (rᵢ - s i), lt_min (sub_pos.mpr hli_lt) (sub_pos.mpr hsi_lt),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases lt_or_ge y (s i) with hy_lt | hy_ge
    · rw [hleft_const y ⟨by linarith [(abs_lt.mp hy).1, min_le_left (s i - lᵢ) (rᵢ - s i)],
        hy_lt⟩]
      simpa [c] using hε
    · rw [hIco_const i y ⟨hy_ge,
        by linarith [(abs_lt.mp hy).2, min_le_right (s i - lᵢ) (rᵢ - s i)]⟩, sub_self, abs_zero]
      exact hε
  refine ⟨N, s, ū, c, rfl, hs_mono, hs_range, hs_mem, hū_ae, hū_rc, hc_mem, hc_alt,
    fun x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · simp only [c, Fin.cons_zero]; exact hc₀_eq x hx
  · simp only [c, Fin.cons_succ]; exact hIco_const i x hx

end StructureMain
end TwoValuedBV
end
