public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral

open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

section IterativeSequences

theorem melanLowerUpperSeq_monotone {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    (∀ n, InOrderSector L α β (melanLowerSeq a b c M N L p α n)) ∧
    (∀ n, InOrderSector L α β (melanUpperSeq a b c M N L p β n)) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α m x ≤ melanLowerSeq a b c M N L p α n x ∧
      iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α m) (Icc 0 L) x) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanUpperSeq a b c M N L p β n x ≤ melanUpperSeq a b c M N L p β m x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β m) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ∧
    (∀ n, ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α n x ≤ melanUpperSeq a b c M N L p β n x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) := by
  have hα_c2 : ContDiffOn ℝ 2 α (Icc 0 L) :=
    (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
  have hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L) :=
    (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  have hα_sec : InOrderSector L α β α := inOrderSector_left hα_c2 hord
  have hβ_sec : InOrderSector L α β β := inOrderSector_right hβ_c2 hord
  have hα_mem : ∀ n, InOrderSector L α β (melanLowerSeq a b c M N L p α n) :=
    fun n ↦ melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hα_sec n
  have hβ_mem : ∀ n, InOrderSector L α β (melanUpperSeq a b c M N L p β n) :=
    fun n ↦ melanIterSeq_mem_inOrderSector hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hβ_sec n
  have hshift_iter : ∀ (u : ℝ → ℝ) (m : ℕ),
      melanIterSeq a b c M N L p (melanIterSeq a b c M N L p u 1) m =
        melanIterSeq a b c M N L p u (m + 1) := by
    intro u m
    induction m with
    | zero => rfl
    | succ j ih =>
      rw [melanIterSeq_succ, ih, ← melanIterSeq_succ]
  have hα_step : ∀ k, ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α k x ≤ melanLowerSeq a b c M N L p α (k + 1) x ∧
      iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α (k + 1)) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α k) (Icc 0 L) x := fun k x hx ↦ by
    have h1 := (inOrderSector_iff.mp (hα_mem 1)).2
    have h := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hα_sec
      (hα_mem 1) (fun z hz ↦ ⟨(h1 z hz).1, (h1 z hz).2.2.2⟩) k x hx
    rw [melanLowerSeq_def] at h ⊢
    rwa [hshift_iter α k] at h
  have hβ_step : ∀ k, ∀ x ∈ Icc 0 L,
      melanUpperSeq a b c M N L p β (k + 1) x ≤ melanUpperSeq a b c M N L p β k x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β k) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β (k + 1)) (Icc 0 L) x := fun k x hx ↦ by
    have h1 := (inOrderSector_iff.mp (hβ_mem 1)).2
    have h := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd (hβ_mem 1)
      hβ_sec (fun z hz ↦ ⟨(h1 z hz).2.1, (h1 z hz).2.2.1⟩) k x hx
    rw [melanUpperSeq_def] at h ⊢
    rwa [hshift_iter β k] at h
  refine ⟨hα_mem, hβ_mem, ?_, ?_, ?_⟩
  · intro m n hmn x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      have hs := hα_step (m + j) x hx
      exact ⟨ih.1.trans hs.1, hs.2.trans ih.2⟩
  · intro m n hmn x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      have hs := hβ_step (m + j) x hx
      exact ⟨hs.1.trans ih.1, ih.2.trans hs.2⟩
  · intro n x hx
    exact melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
      hα_sec hβ_sec hord n x hx

end IterativeSequences
end Papers.arxiv_2512_24915
end
end
