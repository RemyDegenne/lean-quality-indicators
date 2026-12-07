@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators Topology

theorem isSymmetricArray_simArrayTwoCaption : IsSymmetricArray simArrayTwoCaption 10 := by
  intro m; fin_cases m <;> norm_num [simArrayTwoCaption, Fin.rev]

end Papers.arxiv_2509_02166
end
