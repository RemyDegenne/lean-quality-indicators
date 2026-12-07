public section

namespace PaperLib

section SylowDerivedLength

theorem Group.HasSylowDerivedLengthLe.of_surjective.{u, v} {p l : ℕ} [Fact p.Prime]
    {K : Type u} {L : Type v} [Group K] [Group L] [Finite K]
    (hK : Group.HasSylowDerivedLengthLe p l K) (φ : K →* L) (hφ : Function.Surjective φ) :
    Group.HasSylowDerivedLengthLe p l L := by
  intro Q
  obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective (hf := hφ) p Q
  let ψ : (P : Subgroup K) →* ((P.mapSurjective hφ : Sylow p L) : Subgroup L) :=
    (φ.comp (P : Subgroup K).subtype).codRestrict _ fun x ↦
      _root_.Subgroup.mem_map_of_mem φ x.2
  have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := _root_.Subgroup.mem_map.mp (show y ∈ (P : Subgroup K).map φ from hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  have hnilp : _root_.Group.IsNilpotent (P : Subgroup K) := P.isPGroup.isNilpotent
  have e : ((P : Subgroup K) ⧸ ψ.ker) ≃* ((P.mapSurjective hφ : Sylow p L) : Subgroup L) :=
    QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
  have hle : _root_.Group.derivedLength ((P.mapSurjective hφ : Sylow p L) : Subgroup L) ≤
      _root_.Group.derivedLength (P : Subgroup K) := by
    rw [← e.derivedLength_eq]
    exact _root_.Group.derivedLength_quotient_le ψ.ker
  exact hle.trans (hK P)

end SylowDerivedLength
end PaperLib
end
