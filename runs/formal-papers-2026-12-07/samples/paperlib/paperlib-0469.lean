public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DMTPolynomialContainment

variable {V : Type*}

section CeilingSharpness

theorem exists_ballGrowth_le_not_hasPolynomialContainment_floor {d : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) :
    ∃ (V : Type) (G : SimpleGraph V),
      Infinite V ∧ Nonempty G.LocallyFinite ∧ G.Connected ∧
        ∃ (x₀ : V) (C : ℝ), 0 ≤ C ∧
          (∀ n : ℕ, 1 ≤ n → (ballGrowth G x₀ n : ℝ) ≤ C * (n : ℝ) ^ d) ∧
          ¬ HasPolynomialContainment G (d - 2) := by
  classical
  let V := Σ k : ℕ, Fin (layerSize d k); let G := layerCliqueGraph d
  let x₀ : V := ⟨0, ⟨0, one_le_layerSize d 0⟩⟩
  let C : ℝ := 2 * ((2 : ℝ) ^ (d - 1) + 1)
  refine ⟨V, G, inferInstance, ⟨inferInstance⟩, connected_layerCliqueGraph d, x₀, C,
    by positivity, ?_, ?_⟩
  · intro n hn
    have hball_eq : G.vertexMetricBall n x₀ =
        (((Finset.range (n + 1)).sigma fun _ ↦ Finset.univ : Finset V) : Set V) := by
      rw [vertexMetricBall_layerCliqueGraph hn]; ext ⟨k, i⟩; simp
    rw [ballGrowth_def, hball_eq, Set.ncard_coe_finset, Finset.card_sigma]
    simp only [Finset.card_fin]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (layerSize d k : ℝ) ≤ ((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1) := fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfloor_le : (Nat.floor (((k + 1 : ℕ) : ℝ) ^ (d - 1)) : ℝ) ≤
          (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) :=
        (Nat.floor_le (by positivity)).trans <|
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * n))
            (by linarith)).trans_eq (Real.mul_rpow (by positivity) hn_pos.le)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (d - 1) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
      dsimp only [layerSize]; rw [Nat.cast_add, Nat.cast_one]
      calc (Nat.floor (((k + 1 : ℕ) : ℝ) ^ (d - 1)) : ℝ) + 1
          ≤ (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) + (n : ℝ) ^ (d - 1) :=
            add_le_add hfloor_le h1_le
        _ = ((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1) := by ring
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) :=
      by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    calc ((∑ k ∈ Finset.range (n + 1), layerSize d k : ℕ) : ℝ)
        = ∑ k ∈ Finset.range (n + 1), (layerSize d k : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1)) :=
          Finset.sum_le_sum hterm
      _ = ((n + 1 : ℕ) : ℝ) * (((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1)) := by
          simp [Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (((2 : ℝ) ^ (d - 1) + 1) * (n : ℝ) ^ (d - 1)) := by gcongr
      _ = C * (n : ℝ) ^ d := by
          dsimp [C]; rw [mul_assoc 2, ← mul_rpow_sub_one hn_pos d]; ring
  · intro hpoly; obtain ⟨K, _, hcont⟩ := hasPolynomialContainment_iff.mp hpoly
    have h2d : 0 < 2 - d := sub_pos.mpr hd2
    obtain ⟨N₀, hN₀_1, hN₀_gt⟩ := exists_nat_lt_rpow h2d K
    let M : ℕ := ∑ k ∈ Finset.Icc 1 N₀, Nat.floor (K * (k : ℝ) ^ (d - 2))
    obtain ⟨R₀, hR₀_1, hR₀_gt⟩ := exists_nat_lt_rpow (sub_pos.mpr hd1) (M : ℝ)
    have hM_lt_layer : ∀ r : ℕ, R₀ ≤ r → M < layerSize d r := fun r hr ↦ by
      have hlt_floor : (M : ℝ) < (Nat.floor ((R₀ : ℝ) ^ (d - 1)) : ℝ) + 1 :=
        hR₀_gt.trans (Nat.lt_floor_add_one _)
      have hr1 : (R₀ : ℝ) ^ (d - 1) ≤ ((R₀ + 1 : ℕ) : ℝ) ^ (d - 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ R₀) (by linarith)
      exact ((by exact_mod_cast hlt_floor : M < Nat.floor ((R₀ : ℝ) ^ (d - 1)) + 1).trans_le
        (Nat.add_le_add_right (Nat.floor_mono hr1) 1)).trans_le (layerSize_mono hd1 hr)
    let F₀ : Set V := G.vertexMetricBall R₀ x₀
    obtain ⟨W, hW, hfin⟩ :=
      hasFireContainmentReal_iff.mp hcont F₀ (finite_vertexMetricBall_loc G R₀ x₀)
    have hW_zero : ∀ n : ℕ, N₀ ≤ n → W n = ∅ := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hK_lt : K < (n : ℝ) ^ (2 - d) := hN₀_gt.trans_le
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) h2d.le)
      have hprod_eq : (n : ℝ) ^ (2 - d) * (n : ℝ) ^ (d - 2) = 1 := by
        rw [← Real.rpow_add hn_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      have hcard_lt : ((W n).card : ℝ) < 1 := (hW.1 n (hN₀_1.trans hn)).trans_lt
        ((mul_lt_mul_of_pos_right hK_lt (Real.rpow_pos_of_pos hn_pos (d - 2))).trans_eq hprod_eq)
      exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hcard_lt))
    have hprot_le_M : ∀ n : ℕ, (fireProtected W n).ncard ≤ M := fun n ↦ by
      have hsub : fireProtected W n ⊆ fireProtected W N₀ := fun x hx ↦ by
        obtain ⟨k, hk1, _, hxk⟩ := mem_fireProtected_iff.mp hx
        have hkN₀ : k ≤ N₀ := by
          by_contra! hgt; rw [hW_zero k hgt.le] at hxk; simp at hxk
        exact mem_fireProtected_iff.mpr ⟨k, hk1, hkN₀, hxk⟩
      exact ((Set.ncard_le_ncard hsub (finite_fireProtected W N₀)).trans
        (ncard_fireProtected_le_sum W N₀)).trans
        (Finset.sum_le_sum fun k hk ↦ Nat.le_floor (hW.1 k (Finset.mem_Icc.mp hk).1))
    have hlayer_burnt : ∀ n : ℕ, ∃ i : Fin (layerSize d (R₀ + n)),
        (⟨R₀ + n, i⟩ : V) ∈ fireBurnt G W F₀ n := fun n ↦ by
      induction n with
      | zero =>
        refine ⟨⟨0, one_le_layerSize d R₀⟩, ?_⟩
        rw [fireBurnt_zero, show F₀ = G.vertexMetricBall R₀ x₀ from rfl,
          vertexMetricBall_layerCliqueGraph hR₀_1]; simp
      | succ n ih =>
        obtain ⟨i, hi⟩ := ih
        let L_set : Set V :=
          Set.range (fun j : Fin (layerSize d (R₀ + (n + 1))) ↦ ⟨R₀ + (n + 1), j⟩)
        have hinj : Function.Injective
            (fun j : Fin (layerSize d (R₀ + (n + 1))) ↦ (⟨R₀ + (n + 1), j⟩ : V)) :=
          fun _ _ h ↦ by cases h; rfl
        have hL_card : L_set.ncard = layerSize d (R₀ + (n + 1)) := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
        have hnot_sub : ¬ L_set ⊆ fireProtected W (n + 1) := fun hsub ↦ by
          have hle := (Set.ncard_le_ncard hsub (finite_fireProtected W (n + 1))).trans
            (hprot_le_M (n + 1))
          have hlt := hM_lt_layer (R₀ + (n + 1)) (Nat.le_add_right R₀ (n + 1)); omega
        obtain ⟨_, ⟨j, rfl⟩, hzp⟩ := Set.not_subset.mp hnot_sub
        refine ⟨j, ?_⟩; rw [fireBurnt_succ]
        by_cases hzn : (⟨R₀ + (n + 1), j⟩ : V) ∈ fireBurnt G W F₀ n
        · exact Or.inl hzn
        · exact Or.inr ⟨mem_outerVertexBoundary_iff.mpr ⟨hzn, ⟨R₀ + n, i⟩, hi,
            Or.inr (Or.inl (by ring))⟩, hzp⟩
    choose f_idx hf_idx using hlayer_burnt
    have hemb_inj : Function.Injective (fun n ↦ (⟨R₀ + n, f_idx n⟩ : V)) := fun _ _ h ↦ by
      have hfst := congrArg Sigma.fst h; dsimp at hfst; omega
    exact (Set.infinite_range_of_injective hemb_inj).mono
      (by rintro _ ⟨n, rfl⟩; exact fireBurnt_subset_fireTotalBurnt G W F₀ n (hf_idx n)) hfin

end CeilingSharpness
end DMTPolynomialContainment
end PaperLib.SimpleGraph
end
