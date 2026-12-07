public section

section CorankOneDef

namespace PaperLib.LinearMap

universe w u v

variable {K : Type w} {M : Type u} {N : Type v} [DivisionRing K] [AddCommMonoid M]
  [AddCommGroup N] [Module K M] [Module K N]

theorem isCorankOne_iff_rank_quotient_range_eq_one (f : M →ₗ[K] N) :
    IsCorankOne f ↔ Module.rank K (N ⧸ _root_.LinearMap.range f) = 1 :=
  (isCorankOne_iff f).trans Module.rank_eq_one_iff_finrank_eq_one.symm

end PaperLib.LinearMap
end CorankOneDef
end
