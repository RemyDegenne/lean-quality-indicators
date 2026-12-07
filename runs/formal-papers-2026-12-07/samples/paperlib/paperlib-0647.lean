public section

noncomputable section

namespace LegendreSobolev

open Filter MeasureTheory Set TauCeti TopologicalSpace

open scoped ENNReal InnerProductSpace Topology

section LegendreSobolevSpace

theorem isClosed_legendreSobolevSubmodule (k : ℕ) :
    IsClosed (legendreSobolevSubmodule k : Set (LegendreJet k)) := by
  refine IsSeqClosed.isClosed fun J_seq J hmem htend ↦ ?_
  rw [SetLike.mem_coe, mem_legendreSobolevSubmodule_iff]; intro j
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]; intro V hVc hVΩ
  have hVO : (V : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := subset_closure.trans hVΩ
  have hu_loc := (locallyIntegrableOn_of_memLp_weightedLebesgue (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
    (continuous_legendreWeight j.castSucc.val).measurable.aemeasurable
    (ae_legendreWeight_pos j.castSucc.val) (locallyIntegrableOn_inv_legendreWeight _)
    (Lp.memLp (J j.castSucc))).mono_set hVO
  have hv_loc := (locallyIntegrableOn_of_memLp_weightedLebesgue (Ω := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩)
    (continuous_legendreWeight j.succ.val).measurable.aemeasurable
    (ae_legendreWeight_pos j.succ.val) (locallyIntegrableOn_inv_legendreWeight _)
    (Lp.memLp (J j.succ))).mono_set hVO
  have hcont_coord : ∀ i : Fin (k + 1), Tendsto (fun n ↦ J_seq n i) atTop (𝓝 (J i)) := fun i ↦
    ((continuous_apply i).comp (PiLp.homeomorph 2 _).continuous).continuousAt.tendsto.comp htend
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hu_loc hv_loc
    (fun n ↦ ((mem_legendreSobolevSubmodule_iff k (J_seq n)).mp (hmem n) j).mono hVO)
    (tendsto_setLIntegral_enorm_sub_of_tendsto_legendreLp hVc hVΩ (hcont_coord j.castSucc))
    (tendsto_setLIntegral_enorm_sub_of_tendsto_legendreLp hVc hVΩ (hcont_coord j.succ))

end LegendreSobolevSpace
end LegendreSobolev
end
end
