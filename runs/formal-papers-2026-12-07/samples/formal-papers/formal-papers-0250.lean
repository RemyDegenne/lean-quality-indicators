@[expose] public section

open TauCeti

open scoped commutatorElement

namespace Papers.arxiv_2505_04816

section ProfiniteModuleCriterion

@[simp]
theorem actionComm_one_right {G M : Type*} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (a : M) : actionComm a (1 : G) = 1 := by simp [actionComm]

end ProfiniteModuleCriterion
end Papers.arxiv_2505_04816
end
