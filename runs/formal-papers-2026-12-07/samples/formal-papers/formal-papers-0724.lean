public section

noncomputable section

namespace Papers.arxiv_2502_08329

open PDE.ShallowWater Filter MeasureTheory Set Topology

section DamConnectionStructure

theorem dam_connection_not_S1R2 {g b₀ b₁ : ℝ} {Vₗ V₀ V₁ : Fin 2 → ℝ}
    (hg : 0 < g)
    (hSR : ∃ Vm : Fin 2 → ℝ,
      IsOneShock g Vₗ Vm ∧ oneShockSpeed g (Vₗ 0) (Vₗ 1) (Vm 0) ≤ 0 ∧
      IsTwoRarefaction g Vm V₀ ∧ swEigenvalues g V₀ 1 ≤ 0 ∧
      swEigenvalues g Vm 1 ≤ swEigenvalues g V₀ 1)
    (hRH : ∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ)
    (hvac : IsRightVacuumConnection g V₁) : False := by
  rcases hSR with ⟨Vm, ⟨_, hhl_m, _⟩, _, ⟨hhm_pos, hhm_0, _⟩, hchar₂, _⟩
  rcases hRH with ⟨χ, _, hmass, _⟩
  have hh₀_pos : 0 < V₀ 0 := hhm_pos.trans hhm_0
  have hspeed_pos : 0 < Real.sqrt (g * V₀ 0) := Real.sqrt_pos.mpr (mul_pos hg hh₀_pos)
  rw [swEigenvalues_one, waveSpeed_def] at hchar₂
  have hu₀_neg : V₀ 1 < 0 := by linarith
  have hq₀_neg : V₀ 0 * V₀ 1 < 0 := mul_neg_of_pos_of_neg hh₀_pos hu₀_neg
  have hq₁_nonneg : 0 ≤ V₁ 0 * V₁ 1 := by
    rcases hvac with rfl | ⟨h1, h2, _⟩
    · simp
    · exact mul_nonneg h1.le h2.le
  linarith

end DamConnectionStructure
end Papers.arxiv_2502_08329
end
end
