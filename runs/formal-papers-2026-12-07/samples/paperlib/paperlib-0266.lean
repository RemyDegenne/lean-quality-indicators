@[expose] public section

namespace ModularSymbols.LandauDirichlet.Abscissa

open Complex Filter Finset

open scoped ComplexOrder Topology

@[simp]
theorem LSeriesHasSum_powerStretch_iff {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℂ} {s w : ℂ} :
    LSeriesHasSum (powerStretch m a) s w ↔ LSeriesHasSum a (m * s) w := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hinj : Function.Injective (fun k : ℕ ↦ k ^ m) := Nat.pow_left_injective hm0
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ k ^ m), LSeries.term (powerStretch m a) s n = 0 := by
    intro n hn
    exact term_powerStretch_of_not_exists_pow (fun k hk ↦ hn ⟨k, hk⟩) a s
  have hcomp : (LSeries.term (powerStretch m a) s ∘ fun k : ℕ ↦ k ^ m) =
      LSeries.term a (m * s) := funext (term_powerStretch_pow hm a s)
  rw [LSeriesHasSum, LSeriesHasSum, ← hcomp]
  exact (hinj.hasSum_iff hsupp).symm

end ModularSymbols.LandauDirichlet.Abscissa
end
