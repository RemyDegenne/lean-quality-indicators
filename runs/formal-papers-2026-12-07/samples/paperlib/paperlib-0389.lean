public section

noncomputable section

open Set Metric MeasureTheory intervalIntegral

open scoped Real ENNReal InnerProductSpace Topology

namespace MeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section DispersionCoords

variable {φ ψ φ' : ℝ → ℝ}

theorem image_prodMap_twoCenterCutoff_eq (hφ0 : φ 0 = 0)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hψφ : ∀ r ≥ 0, ψ (φ r) = r)
    (hφψ : ∀ u ≥ 0, φ (ψ u) = u) (k Λ : ℝ) :
    Prod.map φ φ '' {q ∈ twoCenterRegion k | q.1 + q.2 < Λ} =
      dispersionBipolarCutoffRegion ψ k Λ := by
  ext ⟨u, w⟩; constructor
  · rintro ⟨⟨p, l⟩, ⟨hpl, hsum⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hp, hl, _⟩ := pos_of_mem_twoCenterRegion hpl
    exact ⟨⟨hφ0 ▸ hφ_mono (le_refl 0) hp.le hp, hφ0 ▸ hφ_mono (le_refl 0) hl.le hl,
      by rwa [hψφ p hp.le, hψφ l hl.le]⟩, by rwa [hψφ p hp.le, hψφ l hl.le]⟩
  · rintro ⟨⟨hu, hw, hψ⟩, hsum⟩
    exact ⟨(ψ u, ψ w), ⟨hψ, hsum⟩, Prod.ext (hφψ u hu.le) (hφψ w hw.le)⟩

end DispersionCoords
end MeasureTheory
end
end
