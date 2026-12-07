@[expose] public section

namespace Papers.arxiv_2607_27900

open Filter Set Topology

open scoped Pointwise NNReal

theorem isAttractive_def {d m k : ℕ} (hk : 0 < k) (F : Set (Euclid d))
    (Ω : Fin m → CompactTarget d) (x : CenterSpace d k) (j : Fin k) :
    IsAttractive hk F Ω x j = (attractionSet hk F Ω x j).Nonempty := rfl

end Papers.arxiv_2607_27900
end
