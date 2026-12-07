@[expose] public section

noncomputable section

open Filter Set

namespace WaterWave

theorem capillaryGravityFreqSq_eq_zero_iff
    {g d σ k : ℝ} (hg : 0 < g) (hd : 0 < d) (hσ : 0 ≤ σ) :
    capillaryGravityFreqSq g d σ k = 0 ↔ k = 0 :=
  ⟨fun h ↦ by_contra fun hk ↦ (capillaryGravityFreqSq_pos_of_ne_zero hg hd hσ hk).ne' h,
    fun hk ↦ by simp [hk]⟩

end WaterWave
end
end
