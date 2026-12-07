public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.NovikovModule

open TauCeti.Floer

section IdempotentAndKernelProduct

variable {R : Type*} [CommRing R]

theorem spectralInvariant_nonneg_of_homologyProduct_self {S : Type*} {F : S → ℝ}
    {d : NovikovModule R F →ₗ[R] NovikovModule R F} (hd : d ∘ₗ d = 0)
    (B : NovikovModule R F →ₗ[R] NovikovModule R F →ₗ[R] NovikovModule R F)
    (hcyc : ∀ {a b}, d a = 0 → d b = 0 → d (B a b) = 0)
    (hbnd₁ : ∀ {a b}, a ∈ LinearMap.range d → d b = 0 → B a b ∈ LinearMap.range d)
    (hbnd₂ : ∀ {a b}, d a = 0 → b ∈ LinearMap.range d → B a b ∈ LinearMap.range d)
    (hB : ∀ a b, actionLevel (B a b) ≤ actionLevel a + actionLevel b)
    {e : d.homology hd} (he : homologyProduct hd hd hd B hcyc hbnd₁ hbnd₂ e e = e)
    (hbot : ⊥ < spectralInvariant d hd e) : (0 : EReal) ≤ spectralInvariant d hd e := by
  have hprod := spectralInvariant_homologyProduct_le hd hd hd B hcyc hbnd₁ hbnd₂
    (C := 0) (fun a b ↦ by simpa using hB a b) e e
  rw [he, EReal.coe_zero, add_zero] at hprod
  lift spectralInvariant d hd e to ℝ using ⟨spectralInvariant_ne_top d hd e, hbot.ne'⟩ with r
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hprod
  exact EReal.coe_nonneg.mpr (by linarith)

end IdempotentAndKernelProduct
end TauCeti.NovikovModule
end
end
