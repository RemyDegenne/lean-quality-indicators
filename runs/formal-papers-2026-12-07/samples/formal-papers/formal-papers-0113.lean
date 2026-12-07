@[expose] public section

namespace Papers.arxiv_2610_24425

open BSpline

section UnitDataSitesAPI

variable {s : ℕ} {t : Fin (s + 1) → ℝ}

theorem IsUnitDataSites.injective (ht : IsUnitDataSites t) : Function.Injective t :=
  ht.strictMono.injective

end UnitDataSitesAPI
end Papers.arxiv_2610_24425
end
