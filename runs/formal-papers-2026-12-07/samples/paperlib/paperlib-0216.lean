@[expose] public section

open PaperLib.AlgebraicGeometry.Shtuka HahnSeries Matrix

open scoped LaurentSeries PowerSeries

namespace AlgebraicGeometry.Parahoric

section OppositeIwahoriAndBruhat

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]

theorem inverseTranspose_mem_iwahoriOppSubgroup_iff (g : LoopGL m R) :
    Matrix.GeneralLinearGroup.inverseTranspose g ∈ iwahoriOppSubgroup m R ↔
      g ∈ iwahoriSubgroup m R := by
  rw [mem_iwahoriOppSubgroup_iff, mem_iwahoriSubgroup_iff]
  constructor
  · rintro ⟨hg', htri⟩
    have hg : g ∈ arcGL m R := inverseTranspose_mem_arcGL_iff.mp hg'
    refine ⟨hg, ?_⟩
    rw [arcEvalHom_inverseTranspose hg hg', Matrix.GeneralLinearGroup.coe_inverseTranspose,
      Matrix.transpose_transpose] at htri
    exact TauCeti.UpperTriangularGroup.mem_iff.mp
      ((Subgroup.inv_mem_iff (TauCeti.upperTriangularGroup m R)).1
        (TauCeti.UpperTriangularGroup.mem_iff.mpr htri))
  · rintro ⟨hg, htri⟩
    have hg' : Matrix.GeneralLinearGroup.inverseTranspose g ∈ arcGL m R :=
      inverseTranspose_mem_arcGL_iff.mpr hg
    refine ⟨hg', ?_⟩
    rw [arcEvalHom_inverseTranspose hg hg', Matrix.GeneralLinearGroup.coe_inverseTranspose,
      Matrix.transpose_transpose]
    exact TauCeti.UpperTriangularGroup.mem_iff.mp
      ((TauCeti.upperTriangularGroup m R).inv_mem (TauCeti.UpperTriangularGroup.mem_iff.mpr htri))

end OppositeIwahoriAndBruhat
end AlgebraicGeometry.Parahoric
end
