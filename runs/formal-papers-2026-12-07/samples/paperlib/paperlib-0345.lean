@[expose] public section

namespace FirstOrder.Language

lemma projRep_inv {n m : ℕ} {f : (Fin (n + m) → ℝ) → ℝ} (hf : ProjRep f) :
    ProjRep (fun x ↦ Real.wInvFun ![f x]) := by
  rcases hf with ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  let eB : Fin (B * 3) ≃ Fin B × Fin 3 := finProdFinEquiv.symm
  let K' : Fin (B * 3) → ℕ := fun idx ↦ K (eB idx).1
  let pF' : Fin (B * 3) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then pF (eB idx).1 + 1 else pF (eB idx).1
  let qG' : Fin (B * 3) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then qG (eB idx).1 else qG (eB idx).1 + 1
  let F' : ∀ idx, Fin (pF' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx u pt ↦
    if h : (eB idx).2 = 0 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun u₀ ↦ F (eB idx).1 u₀ pt) (P (eB idx).1 0 pt))
        (Fin.cast (by simp [pF', h]) u)
    else F (eB idx).1 (Fin.cast (by simp [pF', h]) u) pt
  let G' : ∀ idx, Fin (qG' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx v pt ↦
    if h : (eB idx).2 = 0 then
      G (eB idx).1 (Fin.cast (by simp [qG', h]) v) pt
    else if (eB idx).2 = 1 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ pt) (P (eB idx).1 0 pt))
        (Fin.cast (by simp [qG', h]) v)
    else
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ pt) (-P (eB idx).1 0 pt))
        (Fin.cast (by simp [qG', h]) v)
  let P' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if (eB idx).2 = 0 then 0 else Q (eB idx).1 0 pt
  let Q' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if (eB idx).2 = 0 then 1 else P (eB idx).1 0 pt
  refine ⟨B * 3, K', pF', qG', F', G', P', Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx u pt hpt
    by_cases h : (eB idx).2 = 0
    · simp only [F', dite_eq_left h]
      exact analyticAt_fin_snoc (fun u₀ ↦ hF (eB idx).1 u₀ pt hpt) (hP (eB idx).1 0 pt hpt) _
    · simp only [F', dite_eq_right h]; exact hF (eB idx).1 _ pt hpt
  · intro idx v pt hpt
    by_cases h : (eB idx).2 = 0
    · simp only [G', dite_eq_left h]; exact hG (eB idx).1 _ pt hpt
    · by_cases h1 : (eB idx).2 = 1
      · simp only [G', dite_eq_right h, ite_eq_left h1]
        exact analyticAt_fin_snoc (fun v₀ ↦ hG (eB idx).1 v₀ pt hpt) (hP (eB idx).1 0 pt hpt) _
      · simp only [G', dite_eq_right h, ite_eq_right h1]
        exact analyticAt_fin_snoc (fun v₀ ↦ hG (eB idx).1 v₀ pt hpt) (hP (eB idx).1 0 pt hpt).neg _
  · intro idx _ pt hpt
    by_cases h : (eB idx).2 = 0
    · simpa [P', h] using analyticAt_const
    · simpa [P', h] using hQ (eB idx).1 0 pt hpt
  · intro idx _ pt hpt
    by_cases h : (eB idx).2 = 0
    · simpa [Q', h] using analyticAt_const
    · simpa [Q', h] using hP (eB idx).1 0 pt hpt
  · intro idx pq rsw hpq hrsw hq hs hF0 hG0 i
    fin_cases i
    dsimp only [K'] at rsw hrsw hs ⊢
    by_cases h0 : (eB idx).2 = 0
    · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h0]) u.castSucc)
        simp only [F', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_castSucc] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v)
        simp only [G', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hP0 : P (eB idx).1 0 (pq, rsw) = 0 := by
        have := hF0 (Fin.cast (by simp [pF', h0]) (Fin.last (pF (eB idx).1)))
        simp only [F', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_last] at this
        exact this
      obtain ⟨_, hv⟩ := hsound (eB idx).1 pq rsw hpq hrsw hq hs hF₀ hG₀ 0
      have hf0 : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K (eB idx).1)))) =
          0 := by simpa [hP0] using hv
      refine ⟨by simp [Q', h0], ?_⟩
      simp [P', Q', h0, hf0]
    · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h0]) u)
        simp only [F', dite_eq_right h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v.castSucc)
        by_cases h1 : (eB idx).2 = 1
        · simp only [G', dite_eq_right h0, ite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
        · simp only [G', dite_eq_right h0, ite_eq_right h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
      have hPne : P (eB idx).1 0 (pq, rsw) ≠ 0 := by
        have := hG0 (Fin.cast (by simp [qG', h0]) (Fin.last (qG (eB idx).1)))
        by_cases h1 : (eB idx).2 = 1
        · simp only [G', dite_eq_right h0, ite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          exact ne_of_gt this
        · simp only [G', dite_eq_right h0, ite_eq_right h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          linarith
      obtain ⟨hQne, hv⟩ := hsound (eB idx).1 pq rsw hpq hrsw hq hs hF₀ hG₀ 0
      have hfv : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K (eB idx).1)))) =
          P (eB idx).1 0 (pq, rsw) / Q (eB idx).1 0 (pq, rsw) := hv
      refine ⟨by simpa [Q', h0] using hPne, ?_⟩
      simp only [P', Q', ite_eq_right h0]
      change Real.wInvFun ![f _] = _
      rw [Real.invUnaryFun_of_ne_zero (by simpa [hfv] using div_ne_zero hPne hQne)]
      simp [hfv]
  · intro pq rs hpq hrs hq hs
    obtain ⟨b, w, hw, hF0, hG0⟩ := hcomp pq rs hpq hrs hq hs
    rcases lt_trichotomy (P b 0 (pq, Fin.append rs w)) 0 with hneg | hzero | hpos
    · let idx := eB.symm (b, 2)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 2))
      have h2 : (eB idx).2 = 2 := congrArg Prod.snd (eB.apply_symm_apply (b, 2))
      clear_value idx; subst hb
      have h0 : (eB idx).2 ≠ 0 := by simp [h2]
      have h1 : (eB idx).2 ≠ 1 := by simp [h2]
      refine ⟨idx, w, hw, ?_, ?_⟩
      · intro u; simp [F', dite_eq_right h0, hF0]
      · intro v
        simp only [G', dite_eq_right h0, ite_eq_right h1]
        exact fin_snoc_apply_prop (P := (0 < ·)) hG0 (neg_pos.mpr hneg) _
    · let idx := eB.symm (b, 0)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 0))
      have h0 : (eB idx).2 = 0 := congrArg Prod.snd (eB.apply_symm_apply (b, 0))
      clear_value idx; subst hb
      refine ⟨idx, w, hw, ?_, ?_⟩
      · intro u
        simp only [F', dite_eq_left h0]
        exact fin_snoc_apply_prop (P := (· = 0)) hF0 hzero _
      · intro v; simp [G', dite_eq_left h0, hG0]
    · let idx := eB.symm (b, 1)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 1))
      have h1 : (eB idx).2 = 1 := congrArg Prod.snd (eB.apply_symm_apply (b, 1))
      clear_value idx; subst hb
      have h0 : (eB idx).2 ≠ 0 := by simp [h1]
      refine ⟨idx, w, hw, ?_, ?_⟩
      · intro u; simp [F', dite_eq_right h0, hF0]
      · intro v
        simp only [G', dite_eq_right h0, ite_eq_left h1]
        exact fin_snoc_apply_prop (P := (0 < ·)) hG0 hpos _

end FirstOrder.Language
end
