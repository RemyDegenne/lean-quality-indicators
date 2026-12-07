public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory

open scoped ENNReal

section LinearInflowTransport

theorem linearTransportSol_def (a b α : ℝ) (u₀ g : ℝ → ℝ) (p : ℝ × ℝ) :
    linearTransportSol a b α u₀ g p =
      if 0 < α then
        if a + α * p.1 ≤ p.2 then u₀ (p.2 - α * p.1) else g (p.1 - (p.2 - a) / α)
      else if α < 0 then
        if p.2 ≤ b + α * p.1 then u₀ (p.2 - α * p.1) else g (p.1 - (p.2 - b) / α)
      else
        u₀ p.2 := (rfl)

end LinearInflowTransport
end TauCeti.PDE
end
end
