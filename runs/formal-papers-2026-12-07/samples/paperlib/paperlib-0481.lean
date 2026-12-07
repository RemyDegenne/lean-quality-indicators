@[expose] public section

universe u v

open Set

open scoped ENNReal Topology

namespace CechProximity

section ProximalContinuity

variable {X Y Z : Type*}

lemma IsProximalHomeomorph.comp {ζX : CechProximity X} {ζY : CechProximity Y}
    {ζZ : CechProximity Z} {g : Y → Z} {f : X → Y} (hg : ζY.IsProximalHomeomorph ζZ g)
    (hf : ζX.IsProximalHomeomorph ζY f) : ζX.IsProximalHomeomorph ζZ (g ∘ f) := by
  obtain ⟨hgc, g', hgL, hgR, hg'c⟩ := hg
  obtain ⟨hfc, f', hfL, hfR, hf'c⟩ := hf
  exact ⟨hgc.comp hfc, f' ∘ g', fun x ↦ by simp [hgL (f x), hfL x],
    fun z ↦ by simp [hfR (g' z), hgR z], hf'c.comp hg'c⟩

end ProximalContinuity
end CechProximity
end
