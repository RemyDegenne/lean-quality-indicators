public section

open Polynomial

namespace AlgebraicGeometry

section MultiBranchEnriquesTree

namespace EnriquesTree

variable {B : Type*} (T : EnriquesTree B)

theorem sum_vertexMultiplicity_mul_eq_noetherIntersection [Fintype B] (b₁ b₂ : B) :
    (∑ v : T.TreeVertex, T.vertexMultiplicity b₁ v * T.vertexMultiplicity b₂ v) =
      EnriquesBranchDiagram.noetherIntersection (T.branch b₁) (T.branch b₂)
        (T.contactLength b₁ b₂) (T.contactLength_le_left b₁ b₂)
        (T.contactLength_le_right b₁ b₂) := by
  classical
  let img := Finset.univ.image (T.mkTreeVertex b₁)
  have hsum_img :
      (∑ v : T.TreeVertex, T.vertexMultiplicity b₁ v * T.vertexMultiplicity b₂ v) =
        ∑ v ∈ img, T.vertexMultiplicity b₁ v * T.vertexMultiplicity b₂ v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    have hall : ∀ i : Fin (T.stemLength b₁ + 1), T.mkTreeVertex b₁ i ≠ v := fun i hi ↦
      hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [T.vertexMultiplicity_eq_zero_of_forall_ne b₁ v hall, zero_mul]
  rw [hsum_img, Finset.sum_image (fun i _ j _ hij ↦ T.mkTreeVertex_injective b₁ hij)]
  simp only [T.vertexMultiplicity_mkTreeVertex_self, T.vertexMultiplicity_mkTreeVertex]
  let k := T.contactLength b₁ b₂
  have hk₁ : k ≤ T.stemLength b₁ + 1 := T.contactLength_le_left b₁ b₂
  have hk₂ : k ≤ T.stemLength b₂ + 1 := T.contactLength_le_right b₁ b₂
  let emb : Fin k → Fin (T.stemLength b₁ + 1) := fun t ↦ ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₁⟩
  have hemb_inj : ∀ a ∈ (Finset.univ : Finset (Fin k)), ∀ b ∈ (Finset.univ : Finset (Fin k)),
      emb a = emb b → a = b := fun _ _ _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
  rw [EnriquesBranchDiagram.noetherIntersection_def]
  calc
    (∑ i : Fin (T.stemLength b₁ + 1),
        (T.branch b₁).branchMultiplicity i *
          if hlt : i.1 < k then
            (T.branch b₂).branchMultiplicity ⟨i.1, Nat.lt_of_lt_of_le hlt hk₂⟩
          else 0)
      = ∑ i ∈ Finset.univ.image emb,
          (T.branch b₁).branchMultiplicity i *
            if hlt : i.1 < k then
              (T.branch b₂).branchMultiplicity ⟨i.1, Nat.lt_of_lt_of_le hlt hk₂⟩
            else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        have hnot : ¬ i.1 < k := fun hlt ↦
          hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [hnot]
    _ = ∑ t : Fin k,
          (T.branch b₁).branchMultiplicity (emb t) *
            (T.branch b₂).branchMultiplicity ⟨t.1, Nat.lt_of_lt_of_le t.2 hk₂⟩ := by
        rw [Finset.sum_image hemb_inj]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hlt : (emb t).1 < k := t.2
        simp [emb, hlt]

end EnriquesTree
end MultiBranchEnriquesTree
end AlgebraicGeometry
end
