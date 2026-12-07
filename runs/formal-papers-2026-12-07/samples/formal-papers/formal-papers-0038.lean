@[expose] public section

namespace Papers.arxiv_2307_06305

open Matrix

namespace DACSR

section Basic

variable {m n nnz : ℕ} {R : Type*}

theorem rowptr_castSucc_le_succ (D : DACSR m n nnz R) (r : Fin m) :
    D.rowptr r.castSucc ≤ D.rowptr r.succ :=
  D.rowptr_mono (Fin.castSucc_le_succ r)

end Basic
end DACSR
end Papers.arxiv_2307_06305
end
