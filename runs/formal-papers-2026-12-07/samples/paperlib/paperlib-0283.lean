public section

noncomputable section

open Function

namespace PaperLib.LeviCivita

section ComplexModulus

@[simp, grind =]
theorem absC_ofReal (a : LeviCivita ℝ) : absC (ofReal a) = |a| := by
  rw [absC_def, re_ofReal, im_ofReal, zero_pow two_ne_zero, add_zero, sqrt_sq_eq_abs]

end ComplexModulus
end PaperLib.LeviCivita
end
end
