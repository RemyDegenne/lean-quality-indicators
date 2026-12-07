public section

namespace Papers.arxiv_2411_02197

open Set Function MeasureTheory

section FiniteSetFunctions

universe u

variable {S S₁ S₂ : Type*}

lemma kAltSum_def (φ : Set S → ℝ) (k : ℕ) (A₀ : Set S) (A : Fin k → Set S) :
    kAltSum φ k A₀ A =
      ∑ K : Finset (Fin k), (-1 : ℝ) ^ K.card * φ (A₀ ∪ ⋃ i ∈ K, A i) :=
  Matroid.kAltSum_def φ k A₀ A

end FiniteSetFunctions
end Papers.arxiv_2411_02197
end
