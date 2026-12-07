public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂ u' v' w'

section SignatureMorphisms

section MapSimp

variable {Pred₁ : ℕ → Type u} {Cons₁ : Type v} {Nom₁ : Type w}
  {Pred₂ : ℕ → Type u'} {Cons₂ : Type v'} {Nom₂ : Type w'}
  (fP : ∀ {n : ℕ}, Pred₁ n → Pred₂ n) (fC : Cons₁ → Cons₂) (fN : Nom₁ → Nom₂)

@[simp] lemma Form.mapSymbols_top :
    (.top : Form Pred₁ Cons₁ Nom₁).mapSymbols fP fC fN = .top := by
  simp [Form.top_def]

end MapSimp
end SignatureMorphisms
end Papers.arxiv_2412_01484
end
