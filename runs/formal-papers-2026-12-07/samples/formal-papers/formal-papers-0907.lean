public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

noncomputable scoped instance instFintypeMulCharComplex {G : Type*} [CommGroup G] [Fintype G] :
    Fintype (MulChar G ℂ) :=
  Fintype.ofFinite _

@[simp]
theorem charOrthonormalBasis_apply {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} [NeZero N]
    (p : (Fin (N - 1) → G) × MulChar G ℂ) :
    charOrthonormalBasis G N p = charState p.1 p.2 := by
  classical
  simp [charOrthonormalBasis]

end Papers.arxiv_2011_01951
end
