public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry DihedralGroup

section DihedralC3v

variable {V : Type*} [MulAction (DihedralGroup 3) V] {G : SimpleGraph V} {p : V → Plane}

section C3vCounts

variable [Finite V]

theorem fixedVertexCount_c3v_r_le_one (hp_inj : Function.Injective p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 3) p) : fixedVertexCount V (r (1 : ZMod 3)) ≤ 1 :=
  fixedVertexCount_le_one_of_rotPlane hp_inj hp (dihedralPlaneRep_r 3 1)
    (by rw [cos_dihedralAngle_three 1 (by decide)]; norm_num)

end C3vCounts
end DihedralC3v
end Papers.arxiv_2108_06620
end
