public section

open scoped Matrix

namespace PaperLib.Matrix

scoped instance instPrimcodableMatrix {m n : ℕ} {α : Type*} [Primcodable α] :
    Primcodable (Matrix (Fin m) (Fin n) α) :=
  inferInstanceAs (Primcodable (Fin m → Fin n → α))

section ListEncoding

@[simp]
theorem listDet_nil : listDet [] = 1 := by
  simp [listDet]

end ListEncoding
end PaperLib.Matrix
end
