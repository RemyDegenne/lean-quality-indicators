@[expose] public section

namespace MultipleZeta

open MeasureTheory Set

section SumAndOptionPeeling

@[simp] lemma optionMaxOrder_not_le_none_some {X : Type*} [PartialOrder X] (u x : X) :
    ¬ @LE.le (Option X) (optionMaxOrder u).toLE none (some x) := id

end SumAndOptionPeeling
end MultipleZeta
end
