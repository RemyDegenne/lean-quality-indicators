public section

open Matrix Polynomial Finset

namespace Papers.arxiv_2304_00398

section InvariantCharpoly

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem signedCharpoly_eq_signedCharpoly_restrict_mul_of_isCompl (Φ : Module.End F V)
    {U W : Submodule F V} (hUW : IsCompl U W) (hU : U ∈ Φ.invtSubmodule)
    (hW : W ∈ Φ.invtSubmodule) :
    signedCharpoly Φ =
      signedCharpoly
          (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hU)) *
        signedCharpoly
          (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hW)) := by
  have hdim : Module.finrank F V = Module.finrank F U + Module.finrank F W := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    exact hsum
  rw [signedCharpoly_def, signedCharpoly_def, signedCharpoly_def,
    charpoly_eq_charpoly_restrict_mul_of_isCompl Φ hUW hU hW, hdim, pow_add]
  ring

end InvariantCharpoly
end Papers.arxiv_2304_00398
end
