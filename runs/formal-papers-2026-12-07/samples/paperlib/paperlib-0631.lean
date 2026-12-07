public section

noncomputable section

namespace Optimization

open MeasureTheory Real

theorem isotropicSecondMomentHat_nonneg {E : Type*} (cfg : AdamParams)
    (st : IsotropicAdamState E) (hβ0 : 0 ≤ cfg.beta2) (hβ1 : cfg.beta2 < 1)
    (hk : st.step ≠ 0) (hv : 0 ≤ st.secondMoment) :
    0 ≤ isotropicSecondMomentHat cfg st := by
  rw [isotropicSecondMomentHat_def]
  exact div_nonneg hv (sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 hk)).le

end Optimization
end
end
