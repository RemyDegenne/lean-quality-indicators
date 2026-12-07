public section

namespace PaperLib

namespace SquareComplex

section Cayley

variable {G : Type*} [Group G]

lemma dihedralClosure_mul_eq_one {R : G → G → G → G → Prop}
    (hR : ∀ {a b c d : G}, R a b c d → a * b * c * d = 1) {s₁ s₂ s₃ s₄ : G}
    (h : dihedralClosure R s₁ s₂ s₃ s₄) : s₁ * s₂ * s₃ * s₄ = 1 := by
  have rot : ∀ {a b c d : G}, a * b * c * d = 1 → b * c * d * a = 1 := fun {a _ _ _} hab ↦ by
    simpa [mul_assoc] using congrArg (fun x ↦ a⁻¹ * x * a) hab
  have rev : ∀ {a b c d : G}, a * b * c * d = 1 → d⁻¹ * c⁻¹ * b⁻¹ * a⁻¹ = 1 := fun hab ↦ by
    simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv hab
  rcases h with h | h | h | h | h | h | h | h
  · exact hR h
  · exact rot (rot (rot (hR h)))
  · exact rot (rot (hR h))
  · exact rot (hR h)
  · simpa using rev (hR h)
  · simpa using rot (rev (hR h))
  · simpa using rot (rot (rev (hR h)))
  · simpa using rot (rot (rot (rev (hR h))))

end Cayley
end SquareComplex
end PaperLib
end
