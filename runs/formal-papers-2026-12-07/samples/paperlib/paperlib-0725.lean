@[expose] public section

namespace MvPowerSeries

section ModuleCoeff

variable (R : Type*) [Semiring R] {σ M : Type*} [AddCommMonoid M] [Module R M]

theorem ext_moduleCoeff_iff {F G : MvPowerSeries σ M} :
    F = G ↔ ∀ e : σ →₀ ℕ, moduleCoeff R e F = moduleCoeff R e G :=
  ⟨fun h _ ↦ h ▸ rfl, ext_moduleCoeff R⟩

end ModuleCoeff
end MvPowerSeries
end
