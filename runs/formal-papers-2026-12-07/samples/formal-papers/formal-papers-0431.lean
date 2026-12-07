public section

namespace Papers.arxiv_2609_03184

open scoped Pointwise

open SimpleGraph

theorem infinite_uniquelyColorable_circulant_chromaticNumber_ne_cliqueNum :
    ∃ (n : ℕ → ℕ) (s : ∀ k, Set (ZMod (n k))),
      StrictMono n ∧ (∀ k, 0 < n k) ∧
      (∀ k, (0 : ZMod (n k)) ∉ s k ∧ -s k = s k) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).IsUniquelyColorable) ∧
      (∀ k, (SimpleGraph.circulantGraph (s k)).chromaticNumber ≠
        ((SimpleGraph.circulantGraph (s k)).cliqueNum : ℕ∞)) ∧
      (∀ {j k}, j ≠ k →
        IsEmpty (SimpleGraph.circulantGraph (s j) ≃g SimpleGraph.circulantGraph (s k))) := by
  let P : ℕ → Prop := fun q ↦ q.Prime ∧ 5 ≤ q
  have hP_inf : {q : ℕ | P q}.Infinite := infinite_primes_ge_five
  let p : ℕ → ℕ := Nat.nth P
  have hp_mem : ∀ k, P (p k) := fun k ↦ Nat.nth_mem_of_infinite hP_inf k
  have hp_strict : StrictMono p := Nat.nth_strictMono hP_inf
  have hn_pos : ∀ k, 0 < 12 * p k := fun k ↦ Nat.mul_pos (by decide) (hp_mem k).1.pos
  have : ∀ k, NeZero (12 * p k) := fun k ↦ ⟨(hn_pos k).ne'⟩
  refine ⟨fun k ↦ 12 * p k,
    fun k ↦ {z : ZMod (12 * p k) | Nat.gcd z.val (12 * p k) ∈ ({2, p k} : Set ℕ)},
    fun j k hjk ↦ Nat.mul_lt_mul_of_pos_left (hp_strict hjk) (by decide), hn_pos,
    fun k ↦ gpGraph_circulant_symm (hp_mem k).2, ?_, ?_, ?_⟩
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact isUniquelyColorable_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro k
    rw [← gpGraph_eq_circulantGraph (p k)]
    exact chromaticNumber_ne_cliqueNum_gpGraph (hp_mem k).1 (hp_mem k).2
  · intro j k hjk
    refine ⟨fun e ↦ ?_⟩
    have hcard : Fintype.card (ZMod (12 * p j)) = Fintype.card (ZMod (12 * p k)) :=
      Fintype.card_congr e.toEquiv
    rw [ZMod.card, ZMod.card] at hcard
    exact hjk (hp_strict.injective (by omega))

end Papers.arxiv_2609_03184
end
