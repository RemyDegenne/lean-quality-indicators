public section

namespace Papers.arxiv_2207_04413

open Filter

open scoped InnerProductSpace RealInnerProductSpace Matrix Topology

section ConcreteWitnesses

lemma q0Pair_newtonianPotential : Dynamics.newtonianPotential m2Eq q0Pair = 1 / 8 := by
  have h10 : ‖q0Pair 0 - q0Pair 1‖ = 2 := by rw [norm_sub_rev, q0Pair_norm_sub_zero_one]
  rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, h10]
  simp [m2Eq]; norm_num

end ConcreteWitnesses
end Papers.arxiv_2207_04413
end
