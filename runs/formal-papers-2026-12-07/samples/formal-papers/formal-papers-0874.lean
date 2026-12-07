@[expose] public section

namespace Papers.arxiv_2110_12517

open CategoryTheory CategoryTheory.NoetherianForm

universe w v u

variable {C : Type u} [Category.{v} C]

namespace DoubleComplex

section Salamander

variable {F : NoetherianForm.{w} C} (X : DoubleComplex F.toSubgroupForm)

theorem salamander_exact_45 {n m : ℤ}
    (hBbox : X.UpperBoxDefined n (m + 1)) (hBh : X.HorizHomologyDefined n (m + 1))
    (hDbox : X.UpperBoxDefined (n + 1) (m + 1)) :
    F.Exact (X.salamanderMap4 hBbox hBh) (X.salamanderMap5 hBh hDbox) := by
  refine (F.exact_subquotientIncl_subquotientMap_iff (X.dv n (m + 1))
    hBbox hBh hDbox _ _ _ _).mpr ?_
  have hrhs : F.inv (X.dv n (m + 1)) (F.im (X.diagIn (n + 1) (m + 1))) ⊓ F.ker (X.dh n (m + 1)) =
      (F.im (X.dhIn n (m + 1)) ⊔ F.ker (X.dv n (m + 1))) ⊓ F.ker (X.dh n (m + 1)) := by
    rw [X.im_diagIn_add_one n m, X.diagOut_def, F.im_comp, F.inv_dir, X.im_dhIn_add_one n m]
  rw [hrhs, sup_comm, inf_comm (F.ker (X.dh n (m + 1)))]
  exact F.restricted_modular_law_of_normal_conormal
    (F.isNormal_ker (X.dv n (m + 1))) hBh.isConormal (X.im_dhIn_le_ker_dh n (m + 1))

end Salamander
end DoubleComplex
end Papers.arxiv_2110_12517
end
