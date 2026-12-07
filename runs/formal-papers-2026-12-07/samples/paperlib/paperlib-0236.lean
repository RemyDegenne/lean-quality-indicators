public section

open Set _root_.SymbolicDynamics.FullShift

namespace PaperLib.SymbolicDynamics.FullShift

section MarkerRight

variable {d : ℕ} {α : Type*}

section

variable [TopologicalSpace α] [DiscreteTopology α]

theorem exists_markerDesubstitution_right (X : Subshift α (Fin d → ℤ)) (i : Fin d) (M : Set α)
    (hM : IsMarkerSet (X : Set _) i M) :
    ∃ (Y : Subshift (MarkerRightAlphabet α M) (Fin d → ℤ)),
      (∀ y ∈ (Y : Set _), IsRuleCompatible (markerRightRule i M) y) ∧
      (markerRightRule i M).shiftClosure (Y : Set _) = (X : Set _) ∧
      IsRecognizableOn (markerRightRule i M) (Y : Set _) (X : Set _) := by
  classical
  refine ⟨markerRightSubshift X i M, gap2_desubstitution
    (fun c j hj ↦ shape_markerRightRule_ne hj M c) (markerRightRule_injective i M) X fun w hw ↦ ?_⟩
  let S : Set ℤ := {z : ℤ | w (Pi.single i z) ∉ M}
  have hS : ∀ z : ℤ, z ∈ S ∨ z + 1 ∈ S := fun z ↦ by
    by_cases hz : z ∈ S; · exact Or.inl hz
    · right
      exact (hM.mem_iff_of_coord_eq hw (by simp)).not.mp (hM.not_mem_add_single hw (not_not.mp hz))
  let y : (Fin d → ℤ) → MarkerRightAlphabet α M := fun q ↦
    let n₀ := Function.update q i (gap2Enum S (q i))
    have ha : w n₀ ∉ M := by rw [hM.layer_iff hw n₀]; simpa [n₀, S] using (gap2Enum_spec hS).1 (q i)
    if h1 : gap2Enum S (q i) + 1 ∈ S then .inl ⟨w n₀, ha⟩
    else .inr (⟨w n₀, ha⟩, ⟨w (n₀ + Pi.single i 1), by
      rw [hM.layer_iff hw]; simpa [n₀, S] using not_not.mp h1⟩)
  refine ⟨S, y, hS, fun q h1 ↦ by simp [y, h1], fun q h1 ↦ by simp [y, h1], fun y' k' hp' ↦ ?_⟩
  ext z; rw [mem_range_axisPartition_sub_iff hp'.1 i (k' i) z, mem_ofPred_eq]
  set t := partitionCell (markerRightRule i M) y' hp'.1 i (k' i + z)
  have hsp : axisPartition (markerRightRule i M) y' i t ≤ k' i + z ∧
      k' i + z < axisPartition (markerRightRule i M) y' i (t + 1) := partitionCell_spec _ _ _ _ _
  have hadd := axisPartition_add_one (markerRightRule i M) y' i t
  let r : ℕ := (k' i + z - axisPartition (markerRightRule i M) y' i t).toNat
  obtain ⟨p, hpi, hwz⟩ := centered_axis_eval (fun c j hj ↦ shape_markerRightRule_ne hj M c) hp' z t
    (r := r) (by omega) (by omega)
  have hentry : ∀ (c : MarkerRightAlphabet α M) (q : ∀ j, Fin ((markerRightRule i M c).shape j)),
      (markerRightRule i M c).entry q ∉ M ↔ (q i).1 = 0 := by
    rintro (a | ⟨a, m⟩) q
    · have := (q i).2; simp only [markerRightRule_inl, shape_markerWord1] at this
      change a.1 ∉ M ↔ _; simp [show (q i).1 = 0 by omega, a.2]
    · simp only [markerRightRule_inr]; by_cases hq0 : (q i).1 = 0
      · rw [entry_markerWord2_zero i a.1 m.1 q hq0]; simp [hq0, a.2]
      · have := (q i).2; simp only [markerRightRule_inr, shape_markerWord2_self] at this
        rw [entry_markerWord2_one i a.1 m.1 q (by omega)]; simp [hq0, m.2]
  rw [hwz, hentry, hpi]; change k' i + z = axisPartition _ y' i t ↔ r = 0; dsimp only [r]; omega

end
end MarkerRight
end PaperLib.SymbolicDynamics.FullShift
end
