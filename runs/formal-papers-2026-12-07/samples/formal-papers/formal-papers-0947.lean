public section

universe u v w w'

namespace Papers.arxiv_2203_06674

open Quiver (IsRegularVertex OrientedA2)

section Witnesses

namespace TensorLeavittPathAlgebra

variable (F : Type w) [CommRing F] [Nontrivial F] {V : Type u} [Quiver.{v} V] [Finite V]

@[simp] theorem invEdge_ne_zero {u w : V} (e : u ⟶ w) : invEdge F e ≠ 0 :=
  fun h0 ↦ vertex_ne_zero F w (by rw [← invEdge_mul_edge_self F e, h0, zero_mul])

end TensorLeavittPathAlgebra
end Witnesses
end Papers.arxiv_2203_06674
end
