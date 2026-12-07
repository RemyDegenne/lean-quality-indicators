public section

namespace InternalPi

universe u v

namespace HasFreeOut

variable {Name : Type u} {Const : Type v} {env : ConstEnv Name Const}

@[simp] theorem nil_iff (x : Name) : ¬ HasFreeOut env .nil x := by intro h; cases h

end HasFreeOut
end InternalPi
end
