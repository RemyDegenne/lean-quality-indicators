public section

open scoped BigOperators

namespace Papers.arxiv_2607_08521

section CanonicalFractionalForm

@[simp]
lemma mpdaMeasFracCoeff_apply {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaMeasFracCoeff μE μT (i, j, τ) =
      (1 / μE.clutter j) *
        ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2) :=
  rfl

end CanonicalFractionalForm
end Papers.arxiv_2607_08521
end
