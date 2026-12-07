public section

namespace Papers.arxiv_2412_01712

open Cslib.Logic.Kleene

theorem evalAux_bind_param (v : KleeneVariant) (M : NeutralStructure) {n m : ℕ}
    (env : Fin m → ℕ) (ρ : Fin n → ℕ) (φ : Formula n) :
    evalAux v M env (φ.bind (fun i ↦ .param (ρ i))) = evalAux v M ρ φ :=
  evalAux_bind_gen v M env (fun i ↦ .param (ρ i)) ρ (fun _ ↦ rfl) φ

end Papers.arxiv_2412_01712
end
