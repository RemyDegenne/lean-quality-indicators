public section

namespace PaperLib.ColorHom

section NovikovBilinear

variable {R Γ A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]

variable [AddCommGroup B] [Module R B]

theorem isEvenBilinearMap_novikovMatchedMul [AddCommGroup Γ]
    {𝒜 : Γ → Submodule R A} {ℬ : Γ → Submodule R B}
    {mulA : A →ₗ[R] A →ₗ[R] A} {mulB : B →ₗ[R] B →ₗ[R] B}
    {lA rA : A →ₗ[R] Module.End R B} {lB rB : B →ₗ[R] Module.End R A}
    (hmulA : IsEvenBilinearMap 𝒜 𝒜 𝒜 mulA) (hmulB : IsEvenBilinearMap ℬ ℬ ℬ mulB)
    (hlA : IsEvenBilinearMap 𝒜 ℬ ℬ lA) (hrA : IsEvenBilinearMap 𝒜 ℬ ℬ rA)
    (hlB : IsEvenBilinearMap ℬ 𝒜 𝒜 lB) (hrB : IsEvenBilinearMap ℬ 𝒜 𝒜 rB) :
    IsEvenBilinearMap (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ) (prodGrading 𝒜 ℬ)
      (novikovMatchedMul mulA mulB lA rA lB rB) := by
  intro i j p q hp hq
  rw [novikovMatchedMul_apply]
  refine ⟨Submodule.add_mem _ (Submodule.add_mem _ (hmulA hp.1 hq.1) (hlB hp.2 hq.1)) ?_,
    Submodule.add_mem _ (Submodule.add_mem _ (hmulB hp.2 hq.2) (hlA hp.1 hq.2)) ?_⟩
  · rw [add_comm i j]; exact hrB hq.2 hp.1
  · rw [add_comm i j]; exact hrA hq.1 hp.2

end NovikovBilinear
end PaperLib.ColorHom
end
