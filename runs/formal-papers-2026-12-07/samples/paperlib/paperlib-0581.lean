@[expose] public section

open IsLocalRing PowerSeries

namespace Iwasawa.DigitMuVanishing

theorem muInvariant_dyadicUnregStickelbergerSeries_padicInt_chiTwelve :
    (dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
      (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
      (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])).muInvariant = 0 :=
  muInvariant_dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal
    3 (by decide) (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
    (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])

end Iwasawa.DigitMuVanishing
end
