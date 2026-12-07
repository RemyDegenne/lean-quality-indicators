@[expose] public section

open scoped commutatorElement

namespace Subgroup

section PerfectNormalGeneration

variable {G : Type*} [Group G] [Group.IsPerfect G]

theorem normalClosure_mul_zpow_singleton_eq_top {a b : G} (m : ℤ)
    (hgen : closure ({a, b} : Set G) = ⊤) :
    normalClosure ({a * b ^ m} : Set G) = ⊤ := by
  have hba : closure (insert b ({a} : Set G)) = ⊤ := by rwa [Set.pair_comm] at hgen
  simpa only [Set.image_singleton] using
    normalClosure_mul_zpow_image_eq_top (x₀ := b) (S := {a}) (fun _ ↦ m) hba

end PerfectNormalGeneration
end Subgroup
end
