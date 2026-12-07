universe u

public section

namespace PaperLib.Data.TreeAutSiloInterop

section BuchiAcceptance

variable {D B k : ℕ} {β : Type u}

theorem buchiAccepted_def (F : Set β) (t : Data.FullTree D β) (π : Data.Branch D) :
    BuchiAccepted F t π = (t.infOften π ∩ F).Nonempty := by rfl

end BuchiAcceptance
end PaperLib.Data.TreeAutSiloInterop
end
