public section

namespace PaperLib

namespace Ring

namespace CartierOperator

section SemiringBasic

variable {R : Type*} [CommSemiring R] {p e : ℕ}

theorem imageIdeal_mono (φ : CartierOperator R p e) {I J : Ideal R} (h : I ≤ J) :
    φ.imageIdeal I ≤ φ.imageIdeal J := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

end SemiringBasic
end CartierOperator
end Ring
end PaperLib
end
