@[expose] public section

namespace Papers.arxiv_2501_05046

section ArrivalShiftAndInventory

variable {N K : Type*} {T : ℕ}

section CumulativeInventory

variable [DecidableEq N]

@[simp, grind =] theorem arrivalInflowLoad_apply {T : ℕ} (net : LogisticsNetwork N K)
    (arrFlow : K → Fin T → N × N → ℤ) (k : K) (t : Fin T) (i : N) :
    arrivalInflowLoad net arrFlow k t i =
      ∑ e ∈ net.arcs.filter (fun e ↦ e.2 = i), (arrFlow k t e : ℝ) * net.loadSize k := rfl

end CumulativeInventory
end ArrivalShiftAndInventory
end Papers.arxiv_2501_05046
end
