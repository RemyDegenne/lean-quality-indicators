public section

universe u v w w₁ w₂

namespace FirstOrderModal

section BethDefinability

theorem copy₂_atom_of_mem {P : Type u} {σ : Set P} {p : P} (hp : p ∈ σ) :
    copy₂ σ (.atom p) = .atom (Sum.inl p) := by simp [hp]

end BethDefinability
end FirstOrderModal
end
