@[expose] public section

noncomputable section

open Filter Function Set Topology

open scoped ENNReal NNReal lp ZeroAtInfty

namespace SchauderBasis

section BoundedlyCompleteDuality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem isBoundedlyComplete_tfae [CompleteSpace X] (b : SchauderBasis ℝ X) :
    List.TFAE
      [ b.IsBoundedlyComplete,
        b.dualBasis.IsShrinking,
        Bijective b.evalToDualBasisDual ] := by
  tfae_have 1 → 3 := fun hb ↦ by
    refine ⟨b.injective_evalToDualBasisDual, fun Φ ↦ ?_⟩
    have hbdd : BddAbove (range fun N ↦ ‖∑ i ∈ Finset.range N, Φ (b.dualBasis i) • b i‖) := by
      refine ⟨‖Φ‖ * b.nnNormProjBound, ?_⟩
      rintro _ ⟨N, rfl⟩
      apply NormedSpace.norm_le_dual_bound ℝ _ (by positivity)
      intro f
      have hf_mem : f.comp (b.proj N) ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (by
          rw [b.comp_proj_eq_sum]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
      have heq : f (∑ i ∈ Finset.range N, Φ (b.dualBasis i) • b i) =
          Φ ⟨f.comp (b.proj N), hf_mem⟩ := by
        have hsum_eq : (⟨f.comp (b.proj N), hf_mem⟩ :
            (Submodule.span ℝ (range b.coord)).topologicalClosure) =
            ∑ i ∈ Finset.range N, f (b i) • b.dualBasis i := by
          ext x
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_dualBasis_apply,
            b.comp_proj_eq_sum]
        rw [hsum_eq, map_sum]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      rw [heq]
      calc ‖Φ ⟨f.comp (b.proj N), hf_mem⟩‖
          ≤ ‖Φ‖ * ‖(⟨f.comp (b.proj N), hf_mem⟩ :
              (Submodule.span ℝ (range b.coord)).topologicalClosure)‖ := Φ.le_opNorm _
        _ = ‖Φ‖ * ‖f.comp (b.proj N)‖ := rfl
        _ ≤ ‖Φ‖ * (‖f‖ * b.nnNormProjBound) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le f (b.proj N)).trans
                (mul_le_mul_of_nonneg_left (b.norm_proj_le_nnNormProjBound N) (norm_nonneg f)))
              (norm_nonneg Φ)
        _ = (‖Φ‖ * b.nnNormProjBound) * ‖f‖ := by ring
    obtain ⟨x, hx⟩ := (b.isBoundedlyComplete_iff.mp hb) _ hbdd
    refine ⟨x, ?_⟩
    apply ContinuousLinearMap.ext_on b.dualBasis.dense_span
    rintro _ ⟨i, rfl⟩
    simpa [evalToDualBasisDual_apply, coe_dualBasis_apply] using hx i
  tfae_have 3 → 2 := fun hbij ↦ by
    rw [isShrinking_iff, Submodule.eq_top_iff']
    intro Φ
    obtain ⟨x, rfl⟩ := hbij.2 Φ
    have ht : Tendsto (fun N ↦ b.evalToDualBasisDual (b.proj N x)) atTop
        (𝓝 (b.evalToDualBasisDual x)) :=
      (b.evalToDualBasisDual.continuous.tendsto x).comp (b.tendsto_proj x)
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
      (Eventually.of_forall fun N ↦ ?_)
    have heq : b.evalToDualBasisDual (b.proj N x) =
        ∑ i ∈ Finset.range N, b.coord i x • b.dualBasis.coord i := by
      ext f
      simp only [evalToDualBasisDual_apply, proj_apply, map_sum, map_smul,
        FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, dualBasis_coord_apply]
    rw [heq]
    exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
  tfae_have 2 → 1 := fun hsh ↦ by
    rw [isBoundedlyComplete_iff]
    intro a ⟨C, hC⟩
    have hbound : ∀ N, ‖∑ i ∈ Finset.range N, a i • b i‖ ≤ C := fun N ↦ hC (mem_range_self N)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
    have h_exists_lim : ∀ f : (Submodule.span ℝ (range b.coord)).topologicalClosure,
        ∃ y : ℝ, Tendsto (fun N ↦ (f : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i))
          atTop (𝓝 y) := by
      intro f
      have hcauchy : CauchySeq
          (fun N ↦ (f : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hdense : Tendsto (fun N ↦ b.dualBasis.proj N f) atTop (𝓝 f) :=
          b.dualBasis.tendsto_proj f
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdense)
          (ε / (4 * (C + 1))) (by positivity)
        refine ⟨K, fun m hm n hn ↦ ?_⟩
        set s : ℕ → X := fun k ↦ ∑ i ∈ Finset.range k, a i • b i
        have hproj_eq : (b.dualBasis.proj K f : StrongDual ℝ X) (s m) =
            (b.dualBasis.proj K f : StrongDual ℝ X) (s n) := by
          rw [b.coe_dualBasis_proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
          congr 1
          rw [proj_apply, proj_apply]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ∈ Finset.range m :=
            Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hm)
          have hin : i ∈ Finset.range n :=
            Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn)
          rw [b.coord_sum a him, b.coord_sum a hin]
        rw [Real.dist_eq]
        have hdiff : (f : StrongDual ℝ X) (s m) - (f : StrongDual ℝ X) (s n) =
            ((f - b.dualBasis.proj K f : (Submodule.span ℝ (range b.coord)).topologicalClosure) :
              StrongDual ℝ X) (s m) -
            ((f - b.dualBasis.proj K f : (Submodule.span ℝ (range b.coord)).topologicalClosure) :
              StrongDual ℝ X) (s n) := by
          simp only [AddSubgroupClass.coe_sub, sub_apply]
          linarith
        rw [hdiff]
        have hnormK : ‖(f - b.dualBasis.proj K f :
            (Submodule.span ℝ (range b.coord)).topologicalClosure)‖ < ε / (4 * (C + 1)) := by
          simpa [dist_eq_norm, norm_sub_rev] using hK K le_rfl
        have h1 : |((f - b.dualBasis.proj K f :
            (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s m)| ≤
            ‖f - b.dualBasis.proj K f‖ * ‖s m‖ :=
          (f - b.dualBasis.proj K f : StrongDual ℝ X).le_opNorm _
        have h2 : |((f - b.dualBasis.proj K f :
            (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s n)| ≤
            ‖f - b.dualBasis.proj K f‖ * ‖s n‖ :=
          (f - b.dualBasis.proj K f : StrongDual ℝ X).le_opNorm _
        calc |((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s m) -
              ((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s n)|
            ≤ |((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s m)| +
              |((f - b.dualBasis.proj K f :
              (Submodule.span ℝ (range b.coord)).topologicalClosure) : StrongDual ℝ X) (s n)| :=
              abs_sub _ _
          _ ≤ ‖f - b.dualBasis.proj K f‖ * ‖s m‖ + ‖f - b.dualBasis.proj K f‖ * ‖s n‖ :=
              add_le_add h1 h2
          _ ≤ ‖f - b.dualBasis.proj K f‖ * C + ‖f - b.dualBasis.proj K f‖ * C :=
              add_le_add (mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _))
          _ = 2 * C * ‖f - b.dualBasis.proj K f‖ := by ring
          _ ≤ 2 * (C + 1) * ‖f - b.dualBasis.proj K f‖ := by
              nlinarith [norm_nonneg (f - b.dualBasis.proj K f)]
          _ < 2 * (C + 1) * (ε / (4 * (C + 1))) :=
              mul_lt_mul_of_pos_left hnormK (by positivity)
          _ = ε / 2 := by field_simp; ring
          _ < ε := half_lt_self hε
      exact cauchySeq_tendsto_of_complete hcauchy
    choose Φfun hΦlim using h_exists_lim
    let Φ : StrongDual ℝ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
      LinearMap.mkContinuous
        { toFun := Φfun
          map_add' := fun f g ↦ tendsto_nhds_unique (hΦlim (f + g))
            (((hΦlim f).add (hΦlim g)).congr fun N ↦ rfl)
          map_smul' := fun c f ↦ tendsto_nhds_unique (hΦlim (c • f))
            (((hΦlim f).const_mul c).congr fun N ↦ rfl) }
        C (fun f ↦ by
          refine le_of_tendsto (hΦlim f).norm (Eventually.of_forall fun N ↦ ?_)
          calc ‖(f : StrongDual ℝ X) (∑ i ∈ Finset.range N, a i • b i)‖
              ≤ ‖(f : StrongDual ℝ X)‖ * ‖∑ i ∈ Finset.range N, a i • b i‖ :=
                (f : StrongDual ℝ X).le_opNorm _
            _ ≤ ‖f‖ * C := mul_le_mul_of_nonneg_left (hbound N) (norm_nonneg _)
            _ = C * ‖f‖ := mul_comm _ _)
    have hΦ_basis : ∀ i, Φ (b.dualBasis i) = a i := fun i ↦ by
      refine tendsto_nhds_unique (hΦlim (b.dualBasis i)) ?_
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨i + 1, fun N hN ↦ ?_⟩)
      change a i = (b.dualBasis i : StrongDual ℝ X) (∑ j ∈ Finset.range N, a j • b j)
      rw [b.coe_dualBasis_apply]
      exact (b.coord_sum a (Finset.mem_range.2 (Nat.lt_of_succ_le hN))).symm
    have hΦ_exp :
        Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • b.dualBasis.coord i) atTop (𝓝 Φ) := by
      have h := hsh.dualBasis.tendsto_proj Φ
      simp only [proj_apply, IsShrinking.dualBasis_apply, IsShrinking.dualBasis_coord_apply,
        hΦ_basis] at h
      exact h
    have h_eval_lower : ∀ y : X, ‖y‖ ≤ b.nnNormProjBound * ‖b.evalToDualBasisDual y‖ := fun y ↦ by
      apply NormedSpace.norm_le_dual_bound ℝ _ (by positivity)
      intro f
      have ht : Tendsto (fun N ↦ f (b.proj N y)) atTop (𝓝 (f y)) :=
        (f.continuous.tendsto y).comp (b.tendsto_proj y)
      refine le_of_tendsto ht.norm (Eventually.of_forall fun N ↦ ?_)
      have hf_mem : f.comp (b.proj N) ∈ (Submodule.span ℝ (range b.coord)).topologicalClosure :=
        Submodule.le_topologicalClosure _ (by
          rw [b.comp_proj_eq_sum]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
      have heq : f (b.proj N y) = b.evalToDualBasisDual y ⟨f.comp (b.proj N), hf_mem⟩ := rfl
      rw [heq]
      calc ‖b.evalToDualBasisDual y ⟨f.comp (b.proj N), hf_mem⟩‖
          ≤ ‖b.evalToDualBasisDual y‖ * ‖f.comp (b.proj N)‖ :=
            (b.evalToDualBasisDual y).le_opNorm _
        _ ≤ ‖b.evalToDualBasisDual y‖ * (‖f‖ * b.nnNormProjBound) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.opNorm_comp_le f (b.proj N)).trans
                (mul_le_mul_of_nonneg_left (b.norm_proj_le_nnNormProjBound N) (norm_nonneg f)))
              (norm_nonneg _)
        _ = (b.nnNormProjBound * ‖b.evalToDualBasisDual y‖) * ‖f‖ := by ring
    have hs_cauchy : CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, a i • b i) := by
      have hΦ_cauchy := hΦ_exp.cauchySeq
      rw [Metric.cauchySeq_iff] at hΦ_cauchy ⊢
      intro ε hε
      have hK_pos : (0 : ℝ) < (b.nnNormProjBound : ℝ) + 1 := by positivity
      obtain ⟨N₀, hN₀⟩ := hΦ_cauchy (ε / ((b.nnNormProjBound : ℝ) + 1)) (by positivity)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have heval_sum : ∀ k, b.evalToDualBasisDual (∑ i ∈ Finset.range k, a i • b i) =
          ∑ i ∈ Finset.range k, a i • b.dualBasis.coord i := fun k ↦ by
        ext f; simp [evalToDualBasisDual_apply]
      have hle := h_eval_lower ((∑ i ∈ Finset.range m, a i • b i) - ∑ i ∈ Finset.range n, a i • b i)
      rw [map_sub, heval_sum, heval_sum] at hle
      have hdist : ‖(∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
          ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i‖ < ε / ((b.nnNormProjBound : ℝ) + 1) := by
        simpa [dist_eq_norm] using hN₀ m hm n hn
      calc ‖(∑ i ∈ Finset.range m, a i • b i) - ∑ i ∈ Finset.range n, a i • b i‖
          ≤ b.nnNormProjBound * ‖(∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
              ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i‖ := hle
        _ ≤ ((b.nnNormProjBound : ℝ) + 1) * ‖(∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
              ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i‖ := by
            nlinarith [norm_nonneg ((∑ i ∈ Finset.range m, a i • b.dualBasis.coord i) -
              ∑ i ∈ Finset.range n, a i • b.dualBasis.coord i)]
        _ < ((b.nnNormProjBound : ℝ) + 1) * (ε / ((b.nnNormProjBound : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hdist hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs_cauchy
    have hhs : HasSum (fun i ↦ a i • b i) x (SummationFilter.conditional ℕ) := by
      rwa [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact ⟨x, fun i ↦ b.coord_eq_of_hasSum hhs i⟩
  tfae_finish

end BoundedlyCompleteDuality
end SchauderBasis
end
end
