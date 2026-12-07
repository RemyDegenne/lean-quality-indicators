public section

noncomputable section

open Filter Topology

open scoped PaperLib.SplitComplexOrder

namespace PaperLib

namespace HyperbolicSeminorm

section Basic

variable {X : Type*} [AddCommGroup X] [Module (Bicomplex ℝ) X]

@[simp]
theorem idempPlus_smul_bicomplex (p : HyperbolicSeminorm X) (μ : Bicomplex ℝ) (x : X) :
    p.idempPlus (μ • x) = ‖μ.peircePlus‖ * p.idempPlus x := by
  simp [idempPlus_def]

end Basic
end HyperbolicSeminorm
end PaperLib
end
end
