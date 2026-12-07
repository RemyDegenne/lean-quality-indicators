namespace Papers.arxiv_2208_04607

public section

universe u v w

namespace ModalSequent

section Basics

variable {P : Type u}

@[simp, grind =] lemma mul_succ (S T : ModalSequent P) : (S * T).succ = S.succ + T.succ := by rfl

end Basics
end ModalSequent
end
end Papers.arxiv_2208_04607
