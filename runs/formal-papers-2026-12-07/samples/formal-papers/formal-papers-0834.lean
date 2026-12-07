public section

namespace Papers.arxiv_2607_01037

open Matrix SimpleGraph

theorem covMarketGraph_def {V : Type*} (cov : Matrix V V ℝ) (hcov : cov.IsSymm) (lam : ℝ) :
    covMarketGraph cov hcov lam =
      marketGraph (correlationMatrix cov) (correlationMatrix_isSymm hcov) lam := by rfl

end Papers.arxiv_2607_01037
end
