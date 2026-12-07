@[expose] public section

noncomputable section

open Filter Set Topology

namespace EuclideanSpace

section FiniteDimensional

variable {J : Type*} [Fintype J]

theorem mem_moreauYosidaResolvent_bridgeThreshold {q lam s : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hlam : 0 < lam) (hs : 0 < s) {w : EuclideanSpace ℝ J} (hw : ∀ j, 0 < w j)
    (z g : EuclideanSpace ℝ J) :
    EuclideanSpace.bridgeThreshold q (lam * s) w (z - s • g) ∈
      TauCeti.moreauYosidaResolvent
        (fun u : EuclideanSpace ℝ J ↦ ((lam * ∑ j : J, w j * |u j| ^ q : ℝ) : EReal))
        (Real.toNNReal s) (z - s • g) := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  set x := z - s • g
  set y := EuclideanSpace.bridgeThreshold q (lam * s) w x
  have hτ : 0 < Real.toNNReal s := Real.toNNReal_pos.mpr hs
  have hτ_coe : ((Real.toNNReal s : NNReal) : ℝ) = s := Real.coe_toNNReal s hs.le
  intro u
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, hτ_coe, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  have hsum :
      ∑ j : J, Real.bridgeProxObj q (lam * s * w j) (x j) (y j) ≤
        ∑ j : J, Real.bridgeProxObj q (lam * s * w j) (x j) (u j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hpos_j : 0 < lam * s * w j := mul_pos (mul_pos hlam hs) (hw j)
    simpa only [y, bridgeThreshold_apply, mul_assoc] using
      Real.bridgeProxObj_bridgeThreshold_le hq0 hq1 hpos_j (x j) (u j)
  have hrewrite : ∀ v : EuclideanSpace ℝ J,
      lam * (∑ j : J, w j * |v j| ^ q) + (∑ j : J, (x j - v j) ^ 2) / (2 * s) =
        s⁻¹ * ∑ j : J, Real.bridgeProxObj q (lam * s * w j) (x j) (v j) := by
    intro v
    have hsne : s ≠ 0 := hs.ne'
    simp only [Real.bridgeProxObj_def]
    have h1 : lam * ∑ j : J, w j * |v j| ^ q = ∑ j : J, s⁻¹ * (lam * s * w j * |v j| ^ q) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
    have h2 : (∑ j : J, (x j - v j) ^ 2) / (2 * s) = ∑ j : J, s⁻¹ * ((x j - v j) ^ 2 / 2) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp
    rw [h1, h2, add_comm, ← Finset.sum_add_distrib]
    simp_rw [← mul_add, ← Finset.mul_sum]
  rw [hrewrite y, hrewrite u]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs.le)

end FiniteDimensional
end EuclideanSpace
end
end
