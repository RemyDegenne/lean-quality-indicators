public section

namespace Complex

@[simp, grind =]
theorem rootLog_stdAddChar {k : ℕ} [NeZero k] (a : ZMod k) : rootLog k (ZMod.stdAddChar a) = a :=
  ZMod.injective_stdAddChar (stdAddChar_rootLog ((pow_eq_one_iff_exists_zmod k).mpr ⟨a, rfl⟩))

end Complex
end
