public section

namespace Papers.arxiv_2211_00332

open SimpleGraph Cslib.Distributed.LocalGraph

section TransferAndReset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

theorem moveReset_phase_correct (N : PortNumbering G) (Astar : MobileAgentAlg)
    {C_tm : Config V} {B lam : ℕ} {itc : List V} {s : V} {stLC : SimStorage}
    (p₀ : Fin (G.degree s))
    (hwell : IsWellEncodedConfig C_tm B lam)
    (hloc : C_tm.loc = s)
    (hsloc : ∀ u, (decodeStorage (C_tm.storage u)).sloc = decide (u = s))
    (hori : ItcCycleOriented N itc C_tm)
    (hpost : TransMemPhasePost itc s stLC C_tm)
    (hitc0 : itc[0]'(by have := hori.1; omega) = s)
    (hitc1 : itc[1]'(by have := hori.1; omega) = portTarget N s p₀)
    (hspout : (decodeStorage (C_tm.storage s)).spout = (p₀.val : ℤ)) :
    let L := itc.length
    let C_mr := exec N (simAlg Astar) C_tm (L + 1)
    (∀ r, 1 ≤ r → r ≤ L + 1 →
      IsWellEncodedConfig (exec N (simAlg Astar) C_tm r) B lam) ∧
    (∀ r, 1 ≤ r → r ≤ L →
      ¬ IsLegalConfig (exec N (simAlg Astar) C_tm r)) ∧
    (∀ u, (decodeStorage (C_mr.storage u)).svars = (decodeStorage (C_tm.storage u)).svars) ∧
    MoveResetPhasePost N s p₀ (decodeStorage (C_tm.storage s)).smem C_mr := by
  have hL : 3 ≤ itc.length := hori.1
  have hnd : itc.Nodup := hori.2.1
  set L := itc.length
  set t := portTarget N s p₀
  have ht_ne_s : t ≠ s := portTarget_ne_self N s p₀
  have hs_mem : s ∈ itc := hitc0 ▸ List.getElem_mem (by omega)
  have ht_mem : t ∈ itc := hitc1 ▸ List.getElem_mem (by omega)
  have hitc_flags : ∀ u, u ∈ itc →
      (decodeStorage (C_tm.storage u)).dfsstat = 0 ∧
      (decodeStorage (C_tm.storage u)).sim = true ∧
      (decodeStorage (C_tm.storage u)).smemupd = true :=
    fun u hu ↦ let h := hpost.1 u hu; ⟨h.1, h.2.1, h.2.2.1⟩
  have hloop := moveReset_loop_inv N Astar p₀ hwell hloc hsloc hori hitc0 hitc1 hitc_flags hspout
  -- Handle step `r = 1` separately for well-encodedness and non-legality.
  have hstep1_mr : IsWellEncodedConfig (exec N (simAlg Astar) C_tm 1) B lam ∧
      ¬ IsLegalConfig (exec N (simAlg Astar) C_tm 1) := by
    set stS := decodeStorage (C_tm.storage s)
    obtain ⟨_, hsimS, hupdS⟩ := hitc_flags s hs_mem
    change stS.sim = true at hsimS
    change stS.smemupd = true at hupdS
    have hslocS : stS.sloc = true := by dsimp only [stS]; rw [hsloc s]; simp
    have hspoutS : stS.spout = (p₀.val : ℤ) := hspout
    have hres_eq : mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc)) =
        ((p₀.val : ℤ), { stS with sloc := false }) := by
      rw [hloc]
      change mainStep Astar (G.degree s) C_tm.entryPort stS = _
      rw [mainStep_of_smemupd Astar (G.degree s) C_tm.entryPort hupdS,
        moveResetStep_of_sloc C_tm.entryPort hslocS, hspoutS]
    have hwe_s := decodeStorage_wellEncoded hwell s
    set pOut : Fin (G.degree C_tm.loc) := ⟨p₀.val, hloc.symm ▸ p₀.isLt⟩
    have hrange1 : (mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc))).2.InRange B := by
      rw [hres_eq]; exact hwe_s.1
    have hlen1 : (mainStep Astar (G.degree C_tm.loc) C_tm.entryPort
        (decodeStorage (C_tm.storage C_tm.loc))).2.svars.length ≤ lam := by
      rw [hres_eq]; exact hwe_s.2
    obtain ⟨hC1, _, _, hwell1⟩ :=
      stepConfig_simAlg_move N Astar hwell pOut (by rw [hres_eq]) hrange1 hlen1
    refine ⟨by rw [exec_succ, exec_zero]; exact hwell1, fun hleg ↦ ?_⟩
    have hdec_s : decodeStorage ((exec N (simAlg Astar) C_tm 1).storage s) =
        { stS with sloc := false } := by
      rw [exec_succ, exec_zero, hC1]; dsimp only
      rw [hres_eq, hloc, Function.update_self]
      exact decodeStorage_encodeStorage hwe_s.1.nonNegShift
    have hsim0 := (hleg.1 s).2.1
    rw [hdec_s] at hsim0
    rw [hsimS] at hsim0
    exact Bool.noConfusion hsim0
  -- Extract final state at `j = L - 1` (`j + 2 = L + 1`).
  have hfinal_idx : L - 1 + 2 = L + 1 := by omega
  have hfin := hloop (L - 1) le_rfl
  rw [hfinal_idx] at hfin
  set C_mr := exec N (simAlg Astar) C_tm (L + 1)
  have hloc_mr : C_mr.loc = t := by
    rw [hfin.1]
    have hmod : (itc.length - (L - 1)) % itc.length = 1 := by
      have : itc.length - (L - 1) = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [← hitc1]; congr 1
  have hdec_s_mr : decodeStorage (C_mr.storage s) =
      { decodeStorage (C_tm.storage s) with sloc := false, sim := false, smemupd := false } := by
    have hne : L - 1 ≠ 0 := by omega
    simpa [hne] using hfin.2.2.2.2.2.1
  have hdec_t_mr : decodeStorage (C_mr.storage t) =
      { decodeStorage (C_tm.storage t) with
        sloc := true, spin := ((revPort N s p₀).val : ℤ),
        sim := false, smemupd := false } := hfin.2.2.2.2.1
  have hdec_i_mr : ∀ (i : ℕ) (hi : i < L), 2 ≤ i →
      decodeStorage (C_mr.storage itc[i]) =
        { decodeStorage (C_tm.storage itc[i]) with sim := false, smemupd := false } := by
    intro i hi hi2
    have h := hfin.2.2.2.2.2.2 i hi hi2
    have hlt : itc.length - (L - 1) < i := by omega
    simpa [hlt] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr1 hrL1
    by_cases hr_eq1 : r = 1
    · subst hr_eq1; exact hstep1_mr.1
    · have hj_le : r - 2 ≤ L - 1 := by omega
      have hstep := hloop (r - 2) hj_le
      have hidx : r - 2 + 2 = r := by omega
      rw [hidx] at hstep
      exact hstep.2.2.1
  · intro r hr1 hrL
    by_cases hr_eq1 : r = 1
    · subst hr_eq1; exact hstep1_mr.2
    · have hj_le : r - 2 ≤ L - 1 := by omega
      have hstep := hloop (r - 2) hj_le
      have hidx : r - 2 + 2 = r := by omega
      rw [hidx] at hstep
      intro hleg
      have h2 := hstep.2.2.2.2.2.2 2 (by omega) le_rfl
      have hnot : ¬ (itc.length - (r - 2) < 2) := by omega
      simp only [hnot, ↓reduceIte] at h2
      have hsim0 := (hleg.1 (itc[2]'(by omega))).2.1
      rw [h2] at hsim0
      have hsim1 := (hitc_flags (itc[2]'(by omega)) (List.getElem_mem (by omega))).2.1
      rw [hsim1] at hsim0
      exact Bool.noConfusion hsim0
  · intro u
    by_cases hu : u ∈ itc
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      by_cases hi0 : i = 0
      · subst hi0; rw [hitc0, hdec_s_mr]
      · by_cases hi1 : i = 1
        · subst hi1; rw [hitc1, hdec_t_mr]
        · rw [hdec_i_mr i hi (by omega)]
    · rw [hfin.2.2.2.1 u hu]
  · refine ⟨⟨?_, ?_, ?_⟩, hloc_mr, ?_, ?_⟩
    · intro u
      by_cases hu : u ∈ itc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        by_cases hi0 : i = 0
        · subst hi0; rw [hitc0, hdec_s_mr]
          exact ⟨(hitc_flags s hs_mem).1, rfl, rfl⟩
        · by_cases hi1 : i = 1
          · subst hi1; rw [hitc1, hdec_t_mr]
            exact ⟨(hitc_flags t ht_mem).1, rfl, rfl⟩
          · rw [hdec_i_mr i hi (by omega)]
            exact ⟨(hitc_flags itc[i] (List.getElem_mem hi)).1, rfl, rfl⟩
      · rw [hfin.2.2.2.1 u hu]; exact hpost.2.1 u hu
    · rw [hloc_mr, hdec_t_mr]
    · intro u hu
      rw [hloc_mr] at hu
      by_cases hmem : u ∈ itc
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        by_cases hi0 : i = 0
        · subst hi0; rw [hitc0, hdec_s_mr]
        · by_cases hi1 : i = 1
          · subst hi1; exact absurd hitc1 hu
          · rw [hdec_i_mr i hi (by omega)]
            have hus : itc[i] ≠ s := hitc0 ▸ itc_nodup_ne hnd hi (by omega) hi0
            dsimp only
            rw [hsloc itc[i]]; simp [hus]
      · rw [hfin.2.2.2.1 u hmem]
        have hus : u ≠ s := fun h ↦ hmem (h ▸ hs_mem)
        rw [hsloc u]; simp [hus]
    · rw [hdec_t_mr]
    · rw [hdec_t_mr]
      exact (hpost.1 t ht_mem).2.2.2

end TransferAndReset
end Papers.arxiv_2211_00332
end
