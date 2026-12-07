public section

open Filter MeasureTheory NormedSpace Topology

open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

section OpenDissection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

variable (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
  (F_env : ∀ n : ℕ, Lp ℝ 1 (Measure.pi fun _ : Fin n ↦ μ))
  (hF_env : ∀ n (σ : Equiv.Perm (Fin n)),
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Ω) σ.symm)
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm) (F_env n) = F_env n)
  (g : ∀ n : ℕ, BoundedBorelMap (Config Ω n) ℝ) (hg_sym : ∀ n, IsEnvSymmetric (g n))

theorem correlationFunctional_eq_openDissection_tsum {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h_sum : Summable fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) * (‖g n‖ * ‖F_env n‖))
    (hq : (∑' r : ℕ, ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (r + 1)‖) < 1)
    (s : ℕ) (ψ : StateSector Ω μ 0) :
    let hK : ‖tracerPerturbationOp sys ε t F_env hF_env g hg_sym‖ < 1 := by
      rw [tracerPerturbationOp_def]
      exact (norm_tsum_le_tsum_norm (summable_norm_scatteringCumulantOp_zero_succ sys F_env hF_env
        g hg_sym hε ht h_sum)).trans_lt hq
    correlationFunctional sys ε t F_env hF_env g hg_sym hK s ψ =
      ∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n ψ := by
  intro hK
  let A₀ := fun r ↦ if r = 0 then (0 : StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0)
    else scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 r
  let P := tracerPerturbPowComp sys ε t F_env hF_env g hg_sym
  let q := ∑' r : ℕ, ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (r + 1)‖
  have hP_zero : ∀ k r, r < k → P k r = 0 := fun k r h ↦
    tracerPerturbPowComp_eq_zero_of_lt sys ε t F_env hF_env g hg_sym k r h
  have hA₀_succ_norm : Summable fun r ↦
      ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym 0 (r + 1)‖ :=
    summable_norm_scatteringCumulantOp_zero_succ sys F_env hF_env g hg_sym hε ht h_sum
  have hA₀_norm : Summable fun r ↦ ‖A₀ r‖ := by
    rw [← summable_nat_add_iff 1]; simpa [A₀] using hA₀_succ_norm
  have hA₀_tsum_norm : (∑' r, ‖A₀ r‖) = q := by
    rw [hA₀_norm.tsum_eq_zero_add]; simp [A₀, q]
  have hA₀_tsum : (∑' r, A₀ r) = tracerPerturbationOp sys ε t F_env hF_env g hg_sym := by
    rw [hA₀_norm.of_norm.tsum_eq_zero_add, tracerPerturbationOp_def]; simp [A₀]
  have hP : ∀ k : ℕ, (Summable fun n ↦ ‖P k n‖) ∧ (∑' n, ‖P k n‖) ≤ q ^ k ∧
      (∑' n, P k n) = (tracerPerturbationOp sys ε t F_env hF_env g hg_sym) ^ k := by
    intro k; induction k with
    | zero =>
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        have hne : n ≠ 0 := by simpa using hn
        simp [P, tracerPerturbPowComp, hne], ?_, ?_⟩
      · rw [tsum_eq_single 0 fun n hn ↦ by simp [P, tracerPerturbPowComp, hn]]
        simpa [P, tracerPerturbPowComp] using ContinuousLinearMap.norm_id_le
          (𝕜 := ℝ) (E := StateSector Ω μ 0)
      · rw [tsum_eq_single 0 fun n hn ↦ by simp [P, tracerPerturbPowComp, hn], pow_zero]
        rfl
    | succ k ih =>
      obtain ⟨hsk, hbk, heqk⟩ := ih
      have ⟨hs, hb, heq⟩ := tsum_antidiagonal_comp hA₀_norm hsk
      have hcongr : ∀ n, P (k + 1) n = ∑ p ∈ Finset.antidiagonal n, (A₀ p.1).comp (P k p.2) :=
        fun n ↦ tracerPerturbPowComp_succ_eq_antidiagonal sys ε t F_env hF_env g hg_sym k n
      refine ⟨hs.congr fun n ↦ by rw [hcongr n], ?_, ?_⟩
      · calc (∑' n, ‖P (k + 1) n‖) =
              ∑' n, ‖∑ p ∈ Finset.antidiagonal n, (A₀ p.1).comp (P k p.2)‖ :=
              tsum_congr fun n ↦ by rw [hcongr n]
          _ ≤ (∑' r, ‖A₀ r‖) * (∑' n, ‖P k n‖) := hb
          _ ≤ q * q ^ k := by
              rw [hA₀_tsum_norm]
              exact mul_le_mul_of_nonneg_left hbk (tsum_nonneg fun _ ↦ norm_nonneg _)
          _ = q ^ (k + 1) := by rw [pow_succ']
      · rw [tsum_congr hcongr, heq, hA₀_tsum, heqk, pow_succ']; rfl
  let D : ℕ → StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 :=
    fun r ↦ ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k • P k r
  have hq_nn : 0 ≤ q := tsum_nonneg fun _ ↦ norm_nonneg _
  have hgeom : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_nn hq
  have hpair_norm : Summable fun p : ℕ × ℕ ↦ ‖P p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun k ↦ (hP k).1, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (hP k).2.1) hgeom⟩
  have hD_norm : Summable fun r ↦ ‖D r‖ := by
    have hD_le : ∀ r, ‖D r‖ ≤ ∑' k : ℕ, ‖P k r‖ := fun r ↦ by
      refine (norm_sum_le _ _).trans ?_
      rw [tsum_eq_sum (s := Finset.range (r + 1)) fun k hk ↦ by
        rw [hP_zero k r (by have := Finset.mem_range.not.1 hk; omega), norm_zero]]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD_le
      ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).1 hpair_norm.prod_symm).2
  have hD_tsum : (∑' r : ℕ, D r) =
      ∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k := by
    let B : ℕ → ℕ → StateSector Ω μ 0 →L[ℝ] StateSector Ω μ 0 := fun r k ↦ (-1 : ℝ) ^ k • P k r
    have hB_norm : Summable fun p : ℕ × ℕ ↦ ‖B p.1 p.2‖ := by
      refine hpair_norm.prod_symm.congr fun p ↦ ?_
      dsimp [B]
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hB_sum : Summable (Function.uncurry B) := hB_norm.of_norm
    have hD_eq : ∀ r, D r = ∑' k : ℕ, B r k := fun r ↦
      (tsum_eq_sum (s := Finset.range (r + 1)) fun k hk ↦ by
        change (-1 : ℝ) ^ k • P k r = 0
        rw [hP_zero k r (by have := Finset.mem_range.not.1 hk; omega), smul_zero]).symm
    have hrow : ∀ r, Summable fun k ↦ B r k := fun r ↦
      summable_of_ne_finset_zero (s := Finset.range (r + 1)) fun k hk ↦ by
        change (-1 : ℝ) ^ k • P k r = 0
        rw [hP_zero k r (by have := Finset.mem_range.not.1 hk; omega), smul_zero]
    have hcol : ∀ k, Summable fun r ↦ B r k := fun k ↦
      ((hP k).1.of_norm).const_smul ((-1 : ℝ) ^ k)
    simp_rw [hD_eq]
    rw [← Summable.tsum_comm' (f := B) hB_sum hrow hcol]
    refine tsum_congr fun k ↦ ?_
    change (∑' r : ℕ, (-1 : ℝ) ^ k • P k r) = _
    rw [((hP k).1.of_norm).tsum_const_smul, (hP k).2.2, ← smul_pow, neg_one_smul]
  have hshift : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * (‖g (s + m)‖ * ‖F_env (s + m)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((summable_nat_add_iff s).2 h_sum)
    have h2 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (m + s + 1) :=
      pow_le_pow_right₀ one_le_two (by omega)
    rw [Nat.add_comm s m]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hAs_norm : Summable fun m ↦ ‖scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (norm_scatteringCumulantOp_le sys F_env hF_env g hg_sym hε ht s)
      (hshift.mul_left _)
  have ⟨hsV, _, heqV⟩ := tsum_antidiagonal_comp hAs_norm hD_norm
  have hV_eq : ∀ n, openDissectionOp sys ε t F_env hF_env g hg_sym s n =
      ∑ p ∈ Finset.antidiagonal n,
        (scatteringCumulantOp sys ε t F_env hF_env g hg_sym s p.1).comp (D p.2) := fun n ↦ by
    rw [openDissectionOp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦
      (scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m).comp (D r))]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hm)
    rw [show D (n - m) = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k • P k (n - m) by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
      rw [hP_zero k (n - m) (by have := Finset.mem_range.not.1 hnot; omega), smul_zero]]
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      map_sum, map_smul]
    rfl
  have hV_sum : Summable fun n ↦ openDissectionOp sys ε t F_env hF_env g hg_sym s n :=
    hsV.of_norm.congr fun n ↦ (hV_eq n).symm
  have hgeomK : Summable fun k : ℕ ↦
      (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k :=
    summable_geometric_of_norm_lt_one (by rwa [norm_neg])
  have h1 : (∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n) ψ =
      ∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n ψ :=
    (ContinuousLinearMap.apply ℝ (StateSector Ω μ s) ψ).map_tsum hV_sum
  have h2 : (∑' m : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m)
        ((∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ) =
      ∑' m : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m
        ((∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ) :=
    (ContinuousLinearMap.apply ℝ (StateSector Ω μ s) _).map_tsum hAs_norm.of_norm
  have h3 : (∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ =
      ∑' k : ℕ, ((-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) ψ :=
    (ContinuousLinearMap.apply ℝ (StateSector Ω μ 0) ψ).map_tsum hgeomK
  rw [correlationFunctional_eq_neumann_tsum sys ε t F_env hF_env g hg_sym hK s ψ, ← h3, ← h2, ← h1]
  have hOp : (∑' n : ℕ, openDissectionOp sys ε t F_env hF_env g hg_sym s n) =
      (∑' m : ℕ, scatteringCumulantOp sys ε t F_env hF_env g hg_sym s m).comp
        (∑' k : ℕ, (-(tracerPerturbationOp sys ε t F_env hF_env g hg_sym)) ^ k) := by
    rw [tsum_congr hV_eq, heqV, hD_tsum]
  rw [hOp, ContinuousLinearMap.comp_apply]

end OpenDissection
end
end Papers.arxiv_2412_09137
end
