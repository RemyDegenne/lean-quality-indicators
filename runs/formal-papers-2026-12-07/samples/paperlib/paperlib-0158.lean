@[expose] public section

universe u v w

namespace ClosureSpace

section ClosureOperation

variable {X : Type u}

theorem closureOperator_def (X : Type u) [ClosureSpace X] :
    ⇑(closureOperator X) = @closure X _ := rfl

end ClosureOperation
end ClosureSpace
end
