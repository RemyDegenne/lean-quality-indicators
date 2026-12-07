public section

namespace PaperLib

namespace Order

namespace LocalicMap

section Basic

variable {L M N : Type*} [_root_.Order.Frame L] [_root_.Order.Frame M] [_root_.Order.Frame N]

@[simp, grind =]
lemma ofFrameHom_apply (h : FrameHom M L) (x : L) :
    ofFrameHom h x = h.rightAdjoint x := by
  rw [ofFrameHom_def]; rfl

end Basic
end LocalicMap
end Order
end PaperLib
end
