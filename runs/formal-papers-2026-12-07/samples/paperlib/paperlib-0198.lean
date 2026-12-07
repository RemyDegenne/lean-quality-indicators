public section

open Filter Topology

open scoped InnerProductSpace

namespace PaperLib

universe u v w

namespace KreinSpace

section Sesquilinear

variable {H : Type u} [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [KreinSpace H]

theorem kreinInner_polarization (x y : H) :
    4 * kreinInner x y =
      kreinInner (x + y) (x + y) - kreinInner (x - y) (x - y) -
        Complex.I * kreinInner (x + Complex.I • y) (x + Complex.I • y) +
        Complex.I * kreinInner (x - Complex.I • y) (x - Complex.I • y) := by
  simp only [kreinInner_add_left, kreinInner_add_right, kreinInner_sub_left, kreinInner_sub_right,
    kreinInner_smul_left, kreinInner_smul_right, Complex.conj_I]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination 2 * (kreinInner x y - kreinInner y x) * hI

end Sesquilinear
end KreinSpace
end PaperLib
end
