@[expose] public section

open scoped BigOperators Finset

namespace LusztigSymbolClass

theorem transpose_def (c : LusztigSymbolClass) :
    c.transpose = Quotient.map LusztigSymbol.transpose
      (fun _ _ (h : LusztigSymbol.Similar _ _) ↦ h.transpose) c := rfl

end LusztigSymbolClass
end
