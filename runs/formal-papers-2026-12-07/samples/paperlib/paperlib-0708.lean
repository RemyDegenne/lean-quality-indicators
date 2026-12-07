public section

namespace AxialAlgebra

namespace Matsuo3C

section RingModule

variable {K : Type*} [Field K] {η : K}

theorem isFrobeniusForm_frobeniusForm :
    IsFrobeniusForm (frobeniusForm : LinearMap.BilinForm K (Matsuo3C K η)) :=
  isFrobeniusForm_iff.mpr ⟨⟨fun _ _ ↦ by simp only [frobeniusForm_apply]; ring⟩,
    fun _ _ _ ↦ by simp only [frobeniusForm_apply, mul_c0, mul_c1, mul_c2]; ring⟩

end RingModule
end Matsuo3C
end AxialAlgebra
end
