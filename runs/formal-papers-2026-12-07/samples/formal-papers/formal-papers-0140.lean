@[expose] public section

namespace Papers.arxiv_2609_30097

open scoped PowerSeries

section CatalyticAndAreaPerim

@[simp] lemma shiftCatalytic_C (p : MvPolynomial (Fin 3) ℤ) :
    shiftCatalytic (PowerSeries.C p) = shiftCoeffHom p := by
  apply PowerSeries.ext; intro n
  rw [coeff_shiftCatalytic, Finset.sum_eq_single 0 (fun m _ hm0 ↦ by
    rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hm0, map_zero, map_zero])
    (by simp)]
  simp

end CatalyticAndAreaPerim
end Papers.arxiv_2609_30097
end
