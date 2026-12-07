public section

namespace PaperLib.List

open _root_.List

section BarilVajnovszki

lemma brgcAvoidZerosSuffix_zero (p r : ℕ) : brgcAvoidZerosSuffix 0 p r = [[]] := by
  rw [brgcAvoidZerosSuffix_def, brgcAvoidZerosLin_def, brgc_zero]
  simp only [filter_cons, filter_nil, hasMaxRun_nil, decide_true, ↓reduceIte]
  by_cases hr : r = 0 <;> simp [hr]

end BarilVajnovszki
end PaperLib.List
end
