public section

open scoped Pointwise

namespace PaperLib

namespace NormalSubgroup

section Basic

variable {G H K : Type*} [Group G] [Group H] [Group K]

@[simp, grind =]
theorem toSubgroup_sInf (S : Set (NormalSubgroup G)) :
    (sInf S).toSubgroup = ⨅ N ∈ S, N.toSubgroup :=
  rfl

end Basic
end NormalSubgroup
end PaperLib
end
