@[expose] public section

universe u

open CategoryTheory Opposite Order

namespace FormalTopology

section ConvergentCovers

variable {S : Type*}

namespace ConvergentCover

theorem toBasicCover_discrete (S : Type u) :
    (discrete S).toBasicCover = BasicCover.discrete S := rfl

end ConvergentCover
end ConvergentCovers
end FormalTopology
end
