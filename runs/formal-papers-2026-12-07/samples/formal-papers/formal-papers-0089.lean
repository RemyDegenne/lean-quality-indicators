public section

namespace Papers.arxiv_2102_02126

open scoped BigOperators ENNReal NNReal Real

theorem llrDistinguisherScore_eq_sum_samples {m k q : ℕ} [NeZero q] (D : PMF (ZMod q))
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    llrDistinguisherScore D samples sHat =
      ∑ j : Fin m,
        Real.log ((q : ℝ) * (D ((samples j).2 - dotProduct (samples j).1 sHat)).toReal) := by
  rw [llrDistinguisherScore_eq_sum_mul_card]
  have hfiber :
      ∑ j : Fin m,
          Real.log ((q : ℝ) * (D ((samples j).2 - dotProduct (samples j).1 sHat)).toReal) =
      ∑ e : ZMod q,
        ∑ _j ∈ Finset.univ.filter (fun j : Fin m =>
            (samples j).2 - dotProduct (samples j).1 sHat = e),
          Real.log ((q : ℝ) * (D e).toReal) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin m =>
      (samples j).2 - dotProduct (samples j).1 sHat) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter] at hj
    rw [hj.2]
  rw [hfiber]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, errorCount_eq_card]

end Papers.arxiv_2102_02126
end
