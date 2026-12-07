public section

namespace PaperLib

namespace Vector

open _root_.Vector

section VectorFinEquiv

scoped instance instAddVector {α : Type*} [Add α] {n : ℕ} :
    Add (Vector α n) := ⟨fun u v ↦ ofFn fun i ↦ u[i] + v[i]⟩

scoped instance instZeroVector {α : Type*} [Zero α] {n : ℕ} :
    Zero (Vector α n) := ⟨replicate n 0⟩

scoped instance instNegVector {α : Type*} [Neg α] {n : ℕ} :
    Neg (Vector α n) := ⟨fun v ↦ ofFn fun i ↦ -v[i]⟩

scoped instance instSubVector {α : Type*} [Sub α] {n : ℕ} :
    Sub (Vector α n) := ⟨fun u v ↦ ofFn fun i ↦ u[i] - v[i]⟩

scoped instance instSMulVector {R α : Type*} [SMul R α] {n : ℕ} :
    SMul R (Vector α n) := ⟨fun r v ↦ ofFn fun i ↦ r • v[i]⟩

@[scoped simp, scoped grind =] theorem vector_add_apply {α : Type*} [Add α] {n : ℕ}
    (u v : Vector α n) (i : ℕ) (hi : i < n) : (u + v)[i] = u[i] + v[i] := getElem_ofFn ..

end VectorFinEquiv
end Vector
end PaperLib
end
