public section

namespace Papers.arxiv_2212_00274

open YangBaxter

open scoped Papers.arxiv_2212_00274

section CategoriesND

open CategoryTheory

universe u

scoped[Papers.arxiv_2212_00274] attribute [instance]
  NDHomCycleSetCat.str NDHomCycleSetCat.isDeltaBijective

theorem ndHomCycleSetToNDIHomBraid_comp_ndiHomBraidToNDHomCycleSet :
    ndHomCycleSetToNDIHomBraid.{u} ⋙ ndiHomBraidToNDHomCycleSet.{u} = 𝟭 NDHomCycleSetCat.{u} :=
  CategoryTheory.Functor.ext
    (fun C ↦ by cases C with | @mk X inst _ =>
      exact NDHomCycleSetCat.mk_eq_mk (@HomCycleSet.toHomCycleSet_toQuad X inst))
    fun _ _ _ ↦ NDHomCycleSetCat.Hom.ext_apply fun _ ↦ by
      simp only [NDHomCycleSetCat.comp_toFun, Function.comp_apply, NDHomCycleSetCat.eqToHom_toFun,
        Functor.id_map]
      rfl

end CategoriesND
end Papers.arxiv_2212_00274
end
