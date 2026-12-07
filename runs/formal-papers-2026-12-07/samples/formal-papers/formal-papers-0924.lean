@[expose] public section

universe u

namespace Papers.arxiv_2404_06071

open PaperLib

namespace Order

open _root_.Order PaperLib.Order

section MeetDistribEnvelopeAPI

variable {A : Type*} [SemilatticeInf A] [BoundedOrder A]

namespace MeetDistribEnvelope

section UniversalCharacterization

variable {D : Type*} [DistribLattice D] [BoundedOrder D] (e : A ↪o D)
  (hinf : ∀ x y : A, e (x ⊓ y) = e x ⊓ e y)
  (hdense : ∀ d : D, ∃ F : Finset A, F.sup e = d)
  (hadm : ∀ (F : Finset A) (a : A),
    IsAdmissibleSup (F : Set A) a → IsLUB (e '' (F : Set A)) (e a))

@[simp, grind =] theorem orderIsoOfFinsetSup_eta (a : A) :
    orderIsoOfFinsetSup e hinf hdense hadm (eta A a) = e a :=
  congr_arg OrderDual.ofDual
    (DistribEnvelope.orderIsoOfFinsetInf_eta (A := Aᵒᵈ) (D := Dᵒᵈ) e.dual
      (fun x y ↦ hinf (OrderDual.ofDual x) (OrderDual.ofDual y))
      (dual_exists_finset_inf e hdense) (dual_isGLB_of_isAdmissibleInf e hadm)
      (OrderDual.toDual a))

end UniversalCharacterization
end MeetDistribEnvelope
end MeetDistribEnvelopeAPI
end Order
end Papers.arxiv_2404_06071
end
