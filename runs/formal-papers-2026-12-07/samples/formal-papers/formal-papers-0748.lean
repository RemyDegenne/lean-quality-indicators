public section

namespace Papers.arxiv_2401_07834

open scoped commutatorElement IsMulCommutative

section UniversalQuotient

variable {p m : ℕ} [hp : Fact p.Prime]

theorem universalSubgroupD_le_universalMaximalM (hm : 2 ≤ m) :
    universalSubgroupD p m ≤ universalMaximalM p m :=
  (universalSubgroupD_le_frattini hm).trans (frattini_universalGroupU_le_universalMaximalM hm)

end UniversalQuotient
end Papers.arxiv_2401_07834
end
