public section

open Finset Function Polynomial

namespace InformationTheory

noncomputable scoped instance instFintypeGaloisField (p : ℕ) [Fact p.Prime]
    (n : ℕ) : Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

theorem one_mem_delsarteGoethalsCode (m s : ℕ) : 1 ∈ delsarteGoethalsCode m s :=
  ⟨0, 0, 0, 0, 1, by ext p; simp⟩

end InformationTheory
end
