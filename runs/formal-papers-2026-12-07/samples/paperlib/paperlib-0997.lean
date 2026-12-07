@[expose] public section

namespace Computability

open PaperLib.Computability.Complexity.MaxKCover

theorem minKUnionDecisionLanguage_isNPHard :
    IsNPHard encodeMaxKCoverDecision minKUnionDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_minKUnion)

end Computability
end
