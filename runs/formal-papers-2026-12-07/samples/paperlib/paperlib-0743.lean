@[expose] public section

namespace Computability

theorem computableInPolyTime_nthUnaryToken :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hr : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hfb : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ falseBefore q.1.1 q.2) :=
    (hL.prodMk psnd).comp computableInPolyTime_falseBefore
  exact hbound.count_lt ((pgetD hL psnd).and (peq hfb hr))

end Computability
end
