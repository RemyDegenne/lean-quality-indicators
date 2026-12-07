@[expose] public section

section Witnesses

@[simp, grind =]
lemma mem_oddCycleSumPolytope_iff {x : Fin 3 → ℝ} :
    x ∈ oddCycleSumPolytope ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 ≤ 1 ∧ x 1 + x 2 ≤ 1 ∧ x 0 + x 2 ≤ 1 :=
  Iff.rfl

end Witnesses
end
