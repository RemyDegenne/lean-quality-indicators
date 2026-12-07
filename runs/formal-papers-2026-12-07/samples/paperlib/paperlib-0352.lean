@[expose] public section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace

universe u v w

namespace ProbabilityTheory

namespace RewardFreeMDP

variable {X : Type u} {A : Type v} {H : ℕ} (M : RewardFreeMDP X A H)

lemma tsum_l1Coverage_le {Pi₀ : Set (RandPolicy X A H)} {h : Fin H} {ε : ℝ≥0∞}
    {p : PMF (RandPolicy X A H)} {π : RandPolicy X A H} (hπ : π ∈ Pi₀) :
    (∑' xa : X × A,
      M.stateActionOccupancy π h xa *
        (M.stateActionOccupancy π h xa /
          (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa))) ≤
      M.l1Coverage Pi₀ h ε p :=
  le_iSup₂ (f := fun π _ ↦ ∑' xa : X × A,
    M.stateActionOccupancy π h xa *
      (M.stateActionOccupancy π h xa /
        (M.mixStateActionOccupancy p h xa + ε * M.stateActionOccupancy π h xa))) π hπ

end RewardFreeMDP
end ProbabilityTheory
end
