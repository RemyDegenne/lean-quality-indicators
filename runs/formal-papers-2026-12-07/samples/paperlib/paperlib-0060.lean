public section

open Filter MeasureTheory Metric Set Topology

namespace PaperLib.ODE

namespace PeriodicC1

section Calculus

variable {T : ℝ}

@[simp]
theorem derivVal_of_mem_Icc (u : PeriodicC1 T) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    u.derivVal hT t = u.derivFun ⟨t, ht⟩ :=
  Set.IccExtend_of_mem hT u.derivFun ht

end Calculus
end PeriodicC1
end PaperLib.ODE
end
