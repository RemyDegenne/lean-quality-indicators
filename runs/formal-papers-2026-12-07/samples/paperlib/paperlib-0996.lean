public section

namespace PaperLib.Complex

open _root_.Complex

open Filter

open scoped Topology

section FanoFactor

theorem fanoLineResponse_zero (z : ℝ) (p : ℂ) :
    fanoLineResponse z p z = 0 := by
  rw [fanoLineResponse_apply, sub_self, zero_pow two_ne_zero, zero_div]

end FanoFactor
end PaperLib.Complex
end
