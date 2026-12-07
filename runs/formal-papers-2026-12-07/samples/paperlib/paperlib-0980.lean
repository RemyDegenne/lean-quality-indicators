public section

namespace PaperLib

namespace Ring

section CleanQuasipolarDefs

variable {R : Type*} [Ring R]

theorem isDeltaQuasipolarElem_def (a : R) :
    IsDeltaQuasipolarElem a = (∃ p : R, IsDeltaSpectralIdempotent a p) := rfl

end CleanQuasipolarDefs
end Ring
end PaperLib
end
