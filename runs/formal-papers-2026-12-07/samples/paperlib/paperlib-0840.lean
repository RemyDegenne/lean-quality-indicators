@[expose] public section

open Filter Set

open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

section SupportFunctions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem sSup_eval_finset_sum {ι : Type*} (s : Finset ι) {K : ι → Set (StrongDual ℝ E)}
    (hKne : ∀ i ∈ s, (K i).Nonempty) (hK : ∀ i ∈ s, IsWeakStarCompact (K i)) (g : E) :
    sSup ((fun v : StrongDual ℝ E ↦ v g) '' (∑ i ∈ s, K i)) =
      ∑ i ∈ s, sSup ((fun v : StrongDual ℝ E ↦ v g) '' K i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [set_zero_eq_singleton]
  | @insert a s ha ih =>
    have hs_ne : (∑ i ∈ s, K i).Nonempty :=
      set_nonempty_finset_sum s fun i hi ↦ hKne i (Finset.mem_insert_of_mem hi)
    have hs_comp : IsWeakStarCompact (∑ i ∈ s, K i) :=
      isWeakStarCompact_finset_sum s fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sSup_eval_add (hKne a (Finset.mem_insert_self a s)) (hK a (Finset.mem_insert_self a s))
        hs_ne hs_comp,
      ih (fun i hi ↦ hKne i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))]

end SupportFunctions
end VariationalAnalysis
end
