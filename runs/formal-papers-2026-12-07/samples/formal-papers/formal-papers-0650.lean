public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2606_13112

section Lemniscate

theorem conj_mem_image_maMindaPhiLemniscate :
    ∀ w ∈ maMindaPhiLemniscate '' Metric.ball 0 1,
      starRingEnd ℂ w ∈ maMindaPhiLemniscate '' Metric.ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  have hre : 0 < (1 + z).re := one_add_re_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have harg : (starRingEnd ℂ (1 + z)).arg ≠ Real.pi := fun hpi ↦ by
    have hlt := (Complex.arg_eq_pi_iff.mp hpi).1
    rw [conj_re] at hlt
    linarith
  refine ⟨starRingEnd ℂ z, ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_conj]
    exact mem_ball_zero_iff.mp hz
  · have hc := Complex.cpow_conj (starRingEnd ℂ (1 + z)) ((1 / 2 : ℝ) : ℂ) harg
    simp only [conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply, map_add,
      map_one] at hc
    rw [maMindaPhiLemniscate_apply, maMindaPhiLemniscate_apply, hc]

end Lemniscate
end Papers.arxiv_2606_13112
end
