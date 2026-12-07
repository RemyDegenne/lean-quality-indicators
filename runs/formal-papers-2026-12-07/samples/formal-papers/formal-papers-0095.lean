public section

namespace Papers.arxiv_2412_19503

open QAnalogue

open scoped Polynomial

section BosonicXPlus

@[simp, grind =] lemma bosonicXPlus_zero_right {R : Type*} [Semiring R] (L : ℕ) :
    bosonicXPlus (R := R) L 0 = 1 := by
  simp [bosonicXPlus_def]

end BosonicXPlus
end Papers.arxiv_2412_19503
end
