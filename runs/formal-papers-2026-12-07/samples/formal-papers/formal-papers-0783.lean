public section

namespace Papers.arxiv_2606_23735

open scoped Matrix Pointwise

section AffinePerm

theorem exists_affine_isPanmagicPerm_iff {n : ℕ} [NeZero n] :
    (∃ σ ∈ affinePermSubgroup n, IsPanmagicPerm σ) ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  refine ⟨fun ⟨σ, _, hσ⟩ ↦ exists_isPanmagicPerm_iff.mp ⟨σ, hσ⟩, fun ⟨hnot2, hnot3⟩ ↦ ?_⟩
  let u2 : (ZMod n)ˣ := ZMod.unitOfCoprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2)
  let u3 : (ZMod n)ˣ := ZMod.unitOfCoprime 3 (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3)
  refine ⟨affinePerm u2 0, affinePerm_mem_affinePermSubgroup u2 0,
    isPanmagicPerm_affinePerm_iff.mpr (isPanmagicUnit_iff.mpr ⟨?_, ?_⟩)⟩
  · have h1 : (u2 : ZMod n) - 1 = 1 := by
      change ((2 : ℕ) : ZMod n) - 1 = 1; push_cast; ring
    rw [h1]; exact isUnit_one
  · have h3 : (u2 : ZMod n) + 1 = u3 := by
      change ((2 : ℕ) : ZMod n) + 1 = ((3 : ℕ) : ZMod n); push_cast; ring
    rw [h3]; exact u3.isUnit

end AffinePerm
end Papers.arxiv_2606_23735
end
