@[expose] public section

noncomputable section

open Filter Set Topology

open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

open MeasureTheory

section UltracontractivityIntegral

section GenInvAPI

variable {g g₁ g₂ : ℝ → ℝ} {r r₁ r₂ s t : ℝ}

theorem le_of_genAntiInv_lt (hg : AntitoneOn g (Ioi 0))
    (hne : {t : ℝ | 0 < t ∧ g t ≤ r}.Nonempty) (hlt : genAntiInv g r < s) : g s ≤ r :=
  let ⟨_, ⟨ht0, htr⟩, hts⟩ := exists_lt_of_csInf_lt hne hlt
  (hg ht0 (ht0.trans hts) hts.le).trans htr

end GenInvAPI
end UltracontractivityIntegral
end ProbabilityTheory
end
end
