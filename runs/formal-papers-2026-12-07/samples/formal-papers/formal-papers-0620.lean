public section

namespace Papers.arxiv_2205_03083

namespace SymmetricMIFE

theorem UniversalCorrect.correct {n : ℕ} {Fn CT SK : Type*}
    {scheme : SymmetricMIFE n Fn CT SK} (h : scheme.UniversalCorrect) : scheme.Correct :=
  fun _ K _ f x ↦ h K f x

end SymmetricMIFE
end Papers.arxiv_2205_03083
end
