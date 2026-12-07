public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2408_02588

section Claim2

theorem not_isApexPair_and_isBasePair {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hno : ¬ ∃ φ : Fin 10 → V, (tightCycle 3 10 (by decide)).IsHom H φ) {u v : V} :
    ¬ (IsApexPair H u v ∧ IsBasePair H u v) := by
  rintro ⟨hap | hap, hbp⟩
  · exact hno (isHom_tightCycle_ten_of_isApexArc_and_isBasePair hap hbp)
  · exact hno (isHom_tightCycle_ten_of_isApexArc_and_isBasePair hap hbp.symm)

end Claim2
end Papers.arxiv_2408_02588
end
