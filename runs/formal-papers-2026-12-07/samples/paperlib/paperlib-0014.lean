public section

namespace Setoid

theorem isHyperfiniteBorel_iSup_of_isFiniteBorel.{u} {X : Type u} [MeasurableSpace X]
    (E : ℕ → Setoid X) (hfin : ∀ n : ℕ, (E n).IsFiniteBorel)
    (hmono : ∀ (n : ℕ) ⦃x y : X⦄, E n x y → E (n + 1) x y) :
    (⨆ n : ℕ, E n).IsHyperfiniteBorel :=
  Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel hfin hmono
    (iSup_rel_iff_exists_of_monotone hmono)

end Setoid
end
