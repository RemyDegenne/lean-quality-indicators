@[expose] public section

open Finset

open scoped SimpleGraph

namespace Papers.arxiv_2609_32937

section PotentialsAndRamsey

theorem edgeExpectation_const {L R : Type*} [Fintype L] [Fintype R]
    {G : SimpleGraph (L ⊕ R)} (hG : (bipEdges G).Nonempty) (c : ℝ) :
    edgeExpectation G (fun _ _ ↦ c) = c := by
  rw [edgeExpectation_def, Finset.sum_const, nsmul_eq_mul]
  have hpos : (#(bipEdges G) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hG).ne'
  field_simp

end PotentialsAndRamsey
end Papers.arxiv_2609_32937
end
