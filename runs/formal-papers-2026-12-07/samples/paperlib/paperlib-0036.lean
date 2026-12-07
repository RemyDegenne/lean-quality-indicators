public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.AbelianVariety

open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

open PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

variable {K : Type u} [Field K]

section AbelianSubvarieties

theorem isTorsionCoset_translateSubscheme_iff {A : AbelianVariety K} {x : (RationalPoints A)}
    {B : A.toScheme.IdealSheafData} (hB : IsAbelianSubvariety A B) :
    IsTorsionCoset A (translateSubscheme A x B) ↔
      (RationalPointsIn A (translateSubscheme A x B) ∩
        (AddCommGroup.torsion (RationalPoints A) : Set (RationalPoints A))).Nonempty := by
  constructor
  · rintro ⟨t, B₁, ht, hB₁, heq⟩
    refine ⟨t, ?_, ht⟩
    rw [heq, mem_rationalPointsIn_translateSubscheme_iff, sub_self]; exact hB₁.zero_mem
  · rintro ⟨t, htx, ht⟩
    rw [mem_rationalPointsIn_translateSubscheme_iff] at htx
    refine ⟨t, B, ht, hB, ?_⟩
    rw [← sub_add_cancel t x, add_comm (t - x) x, translateSubscheme_add,
      hB.translateSubscheme_eq_self htx]

end AbelianSubvarieties
end
end PaperLib.AlgebraicGeometry.AbelianVariety
end
