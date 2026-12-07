public section

universe u v

namespace Papers.arxiv_2011_06253

namespace PartialDFA

variable {α : Type u} {Q : Type v}

variable (A : PartialDFA α Q)

namespace TwoTuplePath

variable {A}

@[simp]
theorem take_start (Φ : TwoTuplePath A) (m : ℕ) (hm : m ≤ Φ.length) :
    (Φ.take m hm).start = Φ.start := by
  rfl

end TwoTuplePath
end PartialDFA
end Papers.arxiv_2011_06253
end
