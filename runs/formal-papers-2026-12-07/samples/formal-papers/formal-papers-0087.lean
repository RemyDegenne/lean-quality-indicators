public section

namespace Papers.arxiv_2502_15982

open Computability

theorem polyTimeManyOneReducible_threeSAT_simpleHunting :
    PolyTimeManyOneReducible encodeThreeSAT encodeSimpleHunting
      threeSATLanguage simpleHuntingLanguage :=
  polyTimeManyOneReducible_threeSAT_digraphHunting.trans
    polyTimeManyOneReducible_digraphHunting_simpleHunting

end Papers.arxiv_2502_15982
end
