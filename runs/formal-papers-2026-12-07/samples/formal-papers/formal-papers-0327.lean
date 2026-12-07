@[expose] public section

namespace Papers.arxiv_2112_00327

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry

open scoped _root_.TensorProduct

namespace AlgebraicGeometry

universe u

section OpenClosedSubfunctors

variable {k : Type u} [CommRing k]

theorem isOpenSubfunctor_basicOpenSubfunctor (R : CommAlgCat.{u} k) (𝔯 : Ideal R) :
    IsOpenSubfunctor (basicOpenSubfunctor R 𝔯) := fun S f ↦ by
  let ψ : R ⟶ S := f.app S (𝟙 S)
  have hf : f = coyonedaAlgMap ψ := by
    ext A φ; exact coyonedaAlg_natTrans_app f A φ
  refine ⟨Ideal.map ψ.hom.toRingHom 𝔯, ?_⟩
  rw [hf]
  exact preimage_basicOpenSubfunctor_coyonedaAlgMap ψ 𝔯

end OpenClosedSubfunctors
end AlgebraicGeometry
end Papers.arxiv_2112_00327
end
