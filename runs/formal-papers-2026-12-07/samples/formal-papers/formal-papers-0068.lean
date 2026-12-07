public section

namespace Papers.arxiv_2602_21730

open Matrix

open scoped Kronecker

open Cslib.Quantum

open Cslib.PCP

open Cslib.PCP.TwoProverGame

universe u v

theorem fito_lhv_chsh_le {Λ : Type u} (ρ : PMF Λ)
    (ha : Bool → Λ → Bool) (hb : Bool → Λ → Bool) :
    fitoLhvChshWinProb ρ ha hb ≤ 3 / 4 := by
  rw [fitoLhvChshWinProb, ← value_chsh]
  exact chsh.winProb_shared_le_value ρ ha hb

end Papers.arxiv_2602_21730
end
