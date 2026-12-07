public section

open CategoryTheory AlgebraicGeometry Set Finset Polynomial

open scoped Pointwise

namespace AlgebraicGeometry

section GroupActionOnProjScheme

universe u v

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [IsGradedMulSemiringAction G 𝒜]

@[simp] theorem projActionIso_hom_preimage_gitSemistableOpens (g : G) :
    (projActionIso G 𝒜 g).hom ⁻¹ᵁ gitSemistableOpens G 𝒜 = gitSemistableOpens G 𝒜 := by
  ext x; simp only [SetLike.mem_coe]
  rw [Scheme.Hom.mem_preimage, mem_gitSemistableOpens_iff_exists, mem_gitSemistableOpens_iff_exists]
  refine exists_congr fun f ↦ and_congr_right fun ⟨_, _, _, hinv⟩ ↦ ?_
  rw [← Scheme.Hom.mem_preimage, projActionIso_hom_def, Proj.map_preimage_basicOpen,
    gradedActionHom_apply, hinv g⁻¹]

end GroupActionOnProjScheme
end AlgebraicGeometry
end
