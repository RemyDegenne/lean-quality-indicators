public section

namespace Papers.arxiv_2103_11751

universe u v w

theorem withPromoted_eq {k : Type u} [HasSing k] {r : Sort v}
    (x : k) (f : ∀ {a : k}, HasSing.Sing a → r) :
    withPromoted x f = f (HasSing.promote x).sing :=
  rfl

end Papers.arxiv_2103_11751
end
