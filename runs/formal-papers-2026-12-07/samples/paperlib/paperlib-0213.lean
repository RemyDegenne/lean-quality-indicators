@[expose] public section

open scoped commutatorElement

namespace MulAction

section StructureTrichotomy

variable {G Ω : Type*} [Group G] [MulAction G Ω]

theorem nonempty_prodMulEquiv_socle_of_isPlinth_of_ne [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω]
    {M N : Subgroup G} (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) :
    Nonempty ((M × N) ≃* Subgroup.socle G) :=
  have := isQuasiPreprimitive_of_isPlinth_of_ne hM hN hMN; ⟨prodMulEquivSocle Ω hM.1 hN.1 hMN⟩

end StructureTrichotomy
end MulAction
end
