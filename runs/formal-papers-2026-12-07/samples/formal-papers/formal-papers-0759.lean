public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice Superconformal

section CentralCharge

theorem quinticLevels_isCriticalModel : IsCriticalModel quinticLevels := by
  rw [isCriticalModel_def]
  exact totalN2CentralCharge_quintic

end CentralCharge
end Papers.arxiv_2406_15144
end
