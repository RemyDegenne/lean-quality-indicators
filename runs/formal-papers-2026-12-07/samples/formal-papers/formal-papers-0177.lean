public section

namespace Papers.arxiv_2310_01004

open Turing.MultiTapeTM

theorem rawCompWF_apply (comps : List RawComponent) (c : RawComponent) :
    rawCompWF comps c = (
    decide (rawEntry c < rawNumNodes c) &&
    decide (rawExits c).Nodup &&
    (rawExits c).all (fun d => decide (d < rawNumNodes c)) &&
    (rawBoxLabels c).all (fun j => decide (j < comps.length)) &&
    decide ((rawNodeRules c).map Prod.fst).Nodup &&
    (rawNodeRules c).all (fun r =>
      decide (r.1 < rawNumNodes c ∧ r.1 ∉ rawExits c) &&
      rawDestWF c r.2.1 && rawDestWF c r.2.2) &&
    (List.range (rawNumNodes c)).all (fun n =>
      decide (n ∈ rawExits c) || (rawNodeRules c).any (fun r => decide (r.1 = n))) &&
    decide ((rawRetRules c).map Prod.fst).Nodup &&
    (rawRetRules c).all (fun r =>
      decide (r.1.1 < (rawBoxLabels c).length) &&
      decide (r.1.2 ∈ rawExits (comps.getD ((rawBoxLabels c).getD r.1.1 0) defaultRawComp)) &&
      rawDestWF c r.2.1 && rawDestWF c r.2.2) &&
    (List.range (rawBoxLabels c).length).all (fun b =>
      (rawExits (comps.getD ((rawBoxLabels c).getD b 0) defaultRawComp)).all (fun d =>
        (rawRetRules c).any (fun r => decide (r.1 = (b, d)))))) := rfl

end Papers.arxiv_2310_01004
end
