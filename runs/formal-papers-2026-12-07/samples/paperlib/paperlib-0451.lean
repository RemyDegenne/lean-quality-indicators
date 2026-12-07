public section

namespace PaperLib.PosNum

open _root_.PosNum

theorem ofNat_eq_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    _root_.PosNum.ofNat m = _root_.PosNum.ofNat n ↔ m = n := by
  constructor
  · intro h
    have hnat := congrArg (fun p : PosNum ↦ (p : ℕ)) h
    rwa [ofNat_to_nat hm, ofNat_to_nat hn] at hnat
  · exact congrArg _root_.PosNum.ofNat

end PaperLib.PosNum
end
