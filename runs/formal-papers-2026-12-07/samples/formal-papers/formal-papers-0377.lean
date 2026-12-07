public section

namespace Papers.arxiv_2408_02347

open Cslib

theorem binEquivAlg3_correct_of_supported_right (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (τ μ : PMF (Fin n → Bool)) (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (hagree : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle μ (binMargPrefixQueryOf n i w)) :
    (τ = μ → (2 / 3 : ℝ) ≤
      acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (binEquivAlg3 n ε)) ∧
    (ε < tvDist τ μ →
      acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (binEquivAlg3 n ε) ≤ 1 / 3) := by
  constructor
  · intro heq
    subst heq
    unfold binEquivAlg3
    split_ifs with h
    · obtain ⟨hρ0, hρn, _, _⟩ := equivThreshold_bounds h.1 hε h.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.1
      obtain ⟨_, _, hcomp, _⟩ := levinAlg1_correct (Y := Fin n × (Fin n → Bool)) 1 3073
        (div_pos hρ0 hn_pos) ((div_le_one hn_pos).mpr hρn)
      rw [acceptProb_eq_toReal, evalOracle_simProg, delta_levin_oracle_eq, ← acceptProb_eq_toReal]
      exact hcomp _ _ fun y hy t _ => delta_box_complete n h.1 τ Oμ hagree y hy t
    · simp [acceptProb_eq_toReal]; norm_num
  · intro hfar
    unfold binEquivAlg3
    split_ifs with h
    · obtain ⟨hρ0, hρn, _, _⟩ := equivThreshold_bounds h.1 hε h.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.1
      obtain ⟨_, _, _, hsound⟩ := levinAlg1_correct (Y := Fin n × (Fin n → Bool)) 1 3073
        (div_pos hρ0 hn_pos) ((div_le_one hn_pos).mpr hρn)
      rw [acceptProb_eq_toReal, evalOracle_simProg, delta_levin_oracle_eq, ← acceptProb_eq_toReal]
      refine hsound _ _
        (fun iw => singleBitChiSq (prefixCondBitProb τ iw.1 iw.2) (prefixCondBitProb μ iw.1 iw.2))
        (fun ⟨i, w⟩ => singleBitChiSq_le_one (prefixCondBitProb_mem_Icc τ i w)
          (prefixCondBitProb_mem_Icc μ i w))
        (by
          rw [unifIdxSampleDist_expect_chiSq]
          exact div_lt_div_of_pos_right (equivThreshold_lt_slicewiseChiSq h.1 hε hfar) hn_pos)
        fun y hy t _ hfy => delta_box_sound n h.1 τ μ Oμ hagree y hy t hfy
    · exfalso
      by_cases hn0 : 0 < n
      · have h1 : 1 < ε := not_le.mp fun hc => h ⟨hn0, hc⟩
        linarith [tvDist_le_one τ μ]
      · have hneq : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst hneq
        rw [pmf_fin_zero_eq τ μ, tvDist_eq_zero_iff.mpr rfl] at hfar
        linarith

end Papers.arxiv_2408_02347
end
