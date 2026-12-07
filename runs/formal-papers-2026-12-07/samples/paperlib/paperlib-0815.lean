public section

open Filter Set

open scoped Topology

namespace Optimization

section ParametricDefs

variable {X : Type*}

theorem isMinOn_div_of_dinkelbachVal_eq_zero {f g : X → ℝ} {K : Set X}
    (hgpos : ∀ x ∈ K, 0 < g x) {rStar : ℝ} (hroot : dinkelbachVal f g K rStar = 0)
    {xStar : X} (hxStar : xStar ∈ K) (hmin : IsMinOn (dinkelbachObj f g rStar) K xStar) :
    f xStar / g xStar = rStar ∧ IsMinOn (fun x ↦ f x / g x) K xStar := by
  have hobj_zero : dinkelbachObj f g rStar xStar = 0 := by
    rw [← IsMinOn.dinkelbachVal_eq hxStar hmin, hroot]
  have hratio : f xStar / g xStar = rStar :=
    (dinkelbachObj_eq_zero_iff (hgpos xStar hxStar)).mp hobj_zero
  refine ⟨hratio, (isMinOn_div_iff_isMinOn_dinkelbachObj hgpos hxStar).mpr ?_⟩
  rwa [hratio]

end ParametricDefs
end Optimization
end
