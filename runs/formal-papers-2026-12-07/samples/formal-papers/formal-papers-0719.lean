public section

namespace Papers.arxiv_2512_08579

open QuantumAlgebra

open QuantumAlgebra.LAlgebra

section Example310AndLemma311

section Lemma311

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y] {ρ : Operation X Y}

@[simp, grind =] lemma mem_quotOpKerSet (I : Ideal X) (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I) (u : Y) :
    u ∈ quotOpKerSet (ρ := ρ) I h1 ↔
      quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I) := by rfl

end Lemma311
end Example310AndLemma311
end Papers.arxiv_2512_08579
end
