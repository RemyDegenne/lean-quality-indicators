module

public import Papers.arxiv_2610_23478.W1SigmaSlice

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# The `ρ`-Slice `W_1[ρ] = V(R_ch)` and `lem:limit-small-slices` (§5.2)

This module formalizes the `ρ`-branch (`ρ : xy ≈ x^2 y`) and the combined Proposition
`lem:limit-small-slices` of `arXiv:2610.23478`:

1. Normal forms `F(L, 𝒜)` in `W_1[ρ]` (`rhoLinVars`, `rhoAntichain`) and separation in `R_ch`,
   proving `varietyW1_rho_eq_variety_RCh` (`W_1[ρ] = V(R_ch)`).
2. Unconditional classification of subvarieties of `W_1[ρ]` via `sqLeLinMixedEq`
   (`x^2 + (x + xy) ≈ x + xy`), showing `W_1[ρ] ∩ Mod(x^2 + (x + xy) ≈ x + xy) = V(D_2) ∨ V(E_nil)`
   and proving `isHereditarilyFinitelyBased_varietyW1_rho`
   (`IsHereditarilyFinitelyBasedClass W_1[ρ]`).
3. Combined `limit_small_slices` (`lem:limit-small-slices`) covering `λ`, `σ`, and `ρ`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Branch 3: `W_1[ρ] = V(R_ch)` and Hereditary Finite Basability -/

section RhoSlice

private lemma rho_algebra {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2) :
    (∀ x y : T, x * y = x * x * y) ∧ (∀ x : T, x * x = x * x * x) ∧
    (∀ x : T, x + x * x = x * x) ∧ (∀ x y : T, (x * y) * (x * y) = x * y) := by
  obtain ⟨hcomm, _, hsq, _, _, _⟩ := w1_laws_of_sat hW1
  have hr : ∀ x y : T, x * y = x * x * y := fun x y ↦ by
    rw [rhoEq_def] at hrho
    have := hrho ![x, y]; simpa using this
  have hx23 : ∀ x : T, x * x = x * x * x := fun x ↦ hr x x
  have hvar : ∀ x : T, x + x * x = x * x := fun x ↦ (hsq x).trans (hx23 x).symm
  have hprod : ∀ x y : T, (x * y) * (x * y) = x * y := fun x y ↦ by
    have hxy_y : (x * y) * y = x * y := by
      calc (x * y) * y = y * (x * y) := hcomm _ _
        _ = y * (y * x) := by rw [hcomm x y]
        _ = (y * y) * x := (mul_assoc _ _ _).symm
        _ = y * x := (hr y x).symm
        _ = x * y := hcomm y x
    have hyx_x : (y * x) * x = y * x := by
      calc (y * x) * x = x * (y * x) := hcomm _ _
        _ = x * (x * y) := by rw [hcomm y x]
        _ = (x * x) * y := (mul_assoc _ _ _).symm
        _ = x * y := (hr x y).symm
        _ = y * x := hcomm x y
    calc (x * y) * (x * y) = ((x * y) * x) * y := (mul_assoc _ _ _).symm
      _ = ((y * x) * x) * y := by rw [hcomm x y]
      _ = (y * x) * y := by rw [hyx_x]
      _ = (x * y) * y := by rw [hcomm y x]
      _ = x * y := hxy_y
  exact ⟨hr, hx23, hvar, hprod⟩

private lemma rho_lift_two_le_eq_normalHigh {T α : Type*} [AddIdempSemiring T] [LinearOrder α]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2) (v : α → T) {w : FreeSemigroup α}
    (hw : 2 ≤ w.length) :
    FreeSemigroup.lift v w = FreeSemigroup.lift v (normalHigh w.vars w.vars_nonempty) := by
  obtain ⟨hcomm, hcub, hsq, _, _, _⟩ := w1_laws_of_sat hW1
  have hpow := w1_derived_power hsq
  have hsw := w1_sq_swap hcomm hcub hpow
  obtain ⟨hr, hx23, _, _⟩ := rho_algebra hW1 hrho
  rw [lift_normalWord_eq hcomm hcub hpow hsw v w]
  rcases normalWord_cases (isNormalWord_normalWord w) with
    ⟨x, hnx⟩ | ⟨x, hnx⟩ | ⟨x, y, hxy, hnxy⟩ | ⟨_, hnh⟩
  · exfalso
    have hlen : (normalWord w).length = 1 := by rw [hnx, FreeSemigroup.length_of]
    rw [normalWord_def] at hlen
    split_ifs at hlen with h1 h2 hc
    · omega
    · simp [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen
    · simp [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen
    · have := length_normalHigh w.vars w.vars_nonempty; omega
  · have hv : w.vars = {x} := by rw [← vars_normalWord w, hnx]; simp
    have hnh_x : normalHigh w.vars w.vars_nonempty =
        normalHigh {x} (Finset.singleton_nonempty x) := by congr 1
    rw [hnx, hnh_x, lift_normalHigh_pivot hcomm hsw v {x} _ (Finset.mem_singleton_self x)]
    simp only [Finset.erase_singleton, Finset.sort_empty, List.foldl_nil, map_mul,
      FreeSemigroup.lift_of, ← hx23]
  · have hv : w.vars = {x, y} := by
      rw [← vars_normalWord w, hnxy]
      ext z; simp [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_insert,
        Finset.mem_singleton]
    have hnh_xy : normalHigh w.vars w.vars_nonempty =
        normalHigh {x, y} (Finset.insert_nonempty x {y}) := by congr 1
    rw [hnxy, hnh_xy, lift_normalHigh_pivot hcomm hsw v {x, y} _ (Finset.mem_insert_self x {y})]
    have her : (({x, y} : Finset α).erase x).sort (· ≤ ·) = [y] := by
      rw [Finset.erase_insert (by simp [hxy.ne]), Finset.sort_singleton]
    rw [her, List.foldl_cons, List.foldl_nil, map_mul, FreeSemigroup.lift_of,
      FreeSemigroup.lift_of, ← hx23 (v x), ← hr (v x) (v y)]
  · have hvar : (normalWord w).vars = w.vars := vars_normalWord w
    have hnh_eq : normalHigh (normalWord w).vars (normalWord w).vars_nonempty =
        normalHigh w.vars w.vars_nonempty := by congr 1
    rw [hnh, hnh_eq]

private lemma rho_normalHigh_natLE_of_subset {T α : Type*} [AddIdempSemiring T] [LinearOrder α]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (v : α → T) {Y Z : Finset α} (hY : Y.Nonempty) (hZ : Z.Nonempty) (hYZ : Y ⊆ Z) :
    natLE (FreeSemigroup.lift v (normalHigh Z hZ)) (FreeSemigroup.lift v (normalHigh Y hY)) := by
  obtain ⟨hcomm, _, hsq, _, habs, _⟩ := w1_laws_of_sat hW1
  exact w1_high_absorb hcomm hsq habs v hY (hYZ.trans (vars_normalHigh Z hZ).symm.subset)

private def rhoNonLinVars {n : ℕ} (t : addIdempSemiring.Term (Fin n)) :
    Finset (Finset (Fin n)) :=
  (t.wordSupport.filter fun w ↦ 2 ≤ w.length).image FreeSemigroup.vars

private def rhoAntichain {n : ℕ} (t : addIdempSemiring.Term (Fin n)) :
    Finset (Finset (Fin n)) :=
  (rhoNonLinVars t).filter fun Y ↦ ∀ Z ∈ rhoNonLinVars t, Z ⊆ Y → Z = Y

private def rhoLinVars {n : ℕ} (t : addIdempSemiring.Term (Fin n)) : Finset (Fin n) :=
  t.linearVars.filter fun x ↦ {x} ∉ rhoAntichain t

private lemma rhoAntichain_nonempty {n : ℕ} {t : addIdempSemiring.Term (Fin n)}
    {Y : Finset (Fin n)} (hY : Y ∈ rhoAntichain t) : Y.Nonempty := by
  have hmem := (Finset.mem_filter.mp hY).1
  rw [rhoNonLinVars, Finset.mem_image] at hmem
  rcases hmem with ⟨w, _, rfl⟩
  exact w.vars_nonempty

private lemma exists_subset_in_rhoAntichain {n : ℕ} (t : addIdempSemiring.Term (Fin n))
    {Y : Finset (Fin n)} (hY : Y ∈ rhoNonLinVars t) :
    ∃ Z ∈ rhoAntichain t, Z ⊆ Y := by
  classical
  let C : Finset (Finset (Fin n)) := (rhoNonLinVars t).filter fun Z ↦ Z ⊆ Y
  have hC : C.Nonempty := ⟨Y, Finset.mem_filter.mpr ⟨hY, Finset.Subset.rfl⟩⟩
  obtain ⟨Z, hZC, hZmin⟩ := Finset.exists_min_image C Finset.card hC
  have hZmem := Finset.mem_filter.mp hZC
  refine ⟨Z, Finset.mem_filter.mpr ⟨hZmem.1, fun W hW hWZ ↦ ?_⟩, hZmem.2⟩
  have hWC : W ∈ C := Finset.mem_filter.mpr ⟨hW, hWZ.trans hZmem.2⟩
  exact Finset.eq_of_subset_of_card_le hWZ (hZmin W hWC)

private lemma rho_realize_natLE_iff {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    {n : ℕ} (t : addIdempSemiring.Term (Fin n)) (v : Fin n → T) {b : T} :
    natLE (t.realize v) b ↔
      (∀ x ∈ rhoLinVars t, natLE (v x) b) ∧
      (∀ Y ∈ rhoAntichain t, ∀ hY : Y.Nonempty,
        natLE (FreeSemigroup.lift v (normalHigh Y hY)) b) := by
  obtain ⟨hcomm, hcub, hsq, _, _, _⟩ := w1_laws_of_sat hW1
  have hsw := w1_sq_swap hcomm hcub (w1_derived_power hsq)
  constructor
  · intro hb
    refine ⟨fun x hx ↦ ?_, fun Y hY _ ↦ ?_⟩
    · have hxw : FreeSemigroup.of x ∈ t.wordSupport :=
        (Term.mem_linearVars_iff_of_mem_wordSupport t x).mp (Finset.mem_filter.mp hx).1
      rw [realize_eq_finsetSum_wordSupport] at hb
      have hle := natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hxw
      rw [FreeSemigroup.lift_of] at hle
      exact natLE_trans hle hb
    · have hmem := (Finset.mem_filter.mp hY).1
      rw [rhoNonLinVars, Finset.mem_image] at hmem
      rcases hmem with ⟨w, hw_f, rfl⟩
      rcases Finset.mem_filter.mp hw_f with ⟨hw, hw2⟩
      rw [← rho_lift_two_le_eq_normalHigh hW1 hrho v hw2]
      rw [realize_eq_finsetSum_wordSupport] at hb
      exact natLE_trans (natLE_finsetSum t.wordSupport_nonempty (FreeSemigroup.lift v) hw) hb
  · rintro ⟨hL, hA⟩
    rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
    intro w hw
    have hw1 : 1 ≤ w.length := by
      rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
    rcases Nat.lt_or_eq_of_le hw1 with h2 | h1
    · have hw2 : 2 ≤ w.length := h2
      have hw_mem : w.vars ∈ rhoNonLinVars t :=
        Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hw2⟩, rfl⟩
      obtain ⟨Z, hZA, hZw⟩ := exists_subset_in_rhoAntichain t hw_mem
      have hZne := rhoAntichain_nonempty hZA
      rw [rho_lift_two_le_eq_normalHigh hW1 hrho v hw2]
      exact natLE_trans (rho_normalHigh_natLE_of_subset hW1 v hZne w.vars_nonempty hZw)
        (hA Z hZA hZne)
    · have hw_of := word_length_one_eq w h1.symm
      rw [hw_of, FreeSemigroup.lift_of]
      have hxL : w.head ∈ t.linearVars :=
        (Term.mem_linearVars_iff_of_mem_wordSupport t w.head).mpr (hw_of ▸ hw)
      by_cases hxA : ({w.head} : Finset (Fin n)) ∈ rhoAntichain t
      · have hle_c : natLE (v w.head) (v w.head * v w.head * v w.head) := w1_le_cube hsq (v w.head)
        have hnh : FreeSemigroup.lift v (normalHigh {w.head} (Finset.singleton_nonempty w.head)) =
            v w.head * v w.head * v w.head := by
          rw [lift_normalHigh_pivot hcomm hsw v {w.head} _ (Finset.mem_singleton_self w.head)]
          simp
        exact natLE_trans (hnh ▸ hle_c) (hA {w.head} hxA (Finset.singleton_nonempty w.head))
      · exact hL w.head (Finset.mem_filter.mpr ⟨hxL, hxA⟩)

private def nuRho {n : ℕ} (Y : Finset (Fin n)) (z : Fin n) : RCh :=
  if z ∈ Y then .e else .zero

private lemma rch_lift_of_ne_zero {α : Type*} [DecidableEq α] (v : α → RCh)
    {w : FreeSemigroup α} (hw : 2 ≤ w.length) (hne : ∀ a ∈ w.vars, v a ≠ RCh.zero) :
    FreeSemigroup.lift v w = RCh.infty := by
  have hval : ∀ u : FreeSemigroup α, (∀ a ∈ u.vars, v a ≠ RCh.zero) →
      FreeSemigroup.lift v u = RCh.e ∨ FreeSemigroup.lift v u = RCh.infty := by
    intro u hu
    induction u using FreeSemigroup.recOnMul with
    | ih1 b =>
      rw [FreeSemigroup.lift_of]
      cases hb : v b
      · exact absurd hb (hu b (by simp))
      · exact Or.inl rfl
      · exact Or.inr rfl
    | ih2 b r _ ihr =>
      have hbr : ∀ x y : RCh, x ≠ RCh.zero → (y = RCh.e ∨ y = RCh.infty) → x * y = RCh.infty := by
        rintro x y hx (rfl | rfl) <;> cases x <;> first | exact (hx rfl).elim | exact rfl
      rw [map_mul, FreeSemigroup.lift_of]
      exact Or.inr (hbr (v b) (FreeSemigroup.lift v r) (hu b (by simp))
        (ihr fun c hc ↦ hu c (by simp [hc])))
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [FreeSemigroup.length_of] at hw
  | ih2 a u _ _ =>
    have ha : v a ≠ RCh.zero := hne a (by simp)
    have hu := hval u (fun c hc ↦ hne c (by simp [hc]))
    rw [map_mul, FreeSemigroup.lift_of]
    rcases hu with hu | hu <;> rw [hu] <;> cases ha' : v a <;>
      first | exact (ha ha').elim | exact rfl

private lemma rch_lift_eq_zero_of_exists {α : Type*} [DecidableEq α] (v : α → RCh)
    {w : FreeSemigroup α} (hex : ∃ a ∈ w.vars, v a = RCh.zero) :
    FreeSemigroup.lift v w = RCh.zero := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    rcases hex with ⟨b, hb, hbv⟩
    have : b = a := by simpa using hb
    simpa [this] using hbv
  | ih2 a u _ ih =>
    rcases hex with ⟨b, hb, hbv⟩
    rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union,
      Finset.mem_singleton] at hb
    rw [map_mul, FreeSemigroup.lift_of]
    rcases hb with rfl | hbu
    · rw [hbv]; rfl
    · rw [ih ⟨b, hbu, hbv⟩]; cases v a <;> rfl

/-- `W_1[ρ] = V(R_ch)`. -/
theorem varietyW1_rho_eq_variety_RCh :
    varietyW1With rhoEq = AddIdempSemiring.variety RCh := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro A hA
    rw [AddIdempSemiring.mem_variety_iff]
    intro eq0 heq
    obtain ⟨inst, hstr, hw1, hrho⟩ := bundled_varietyW1With_laws A hA
    rw [satisfiesEquation_iff_of_toStructure_eq hstr]
    let _ : AddIdempSemiring A := inst
    have hW1R := fun e he ↦ RCh.satisfies_w1Basis_and_rho.1 e (Or.inr he)
    have hrhoR := RCh.satisfies_w1Basis_and_rho.2
    have hA_eq : rhoAntichain eq0.2.1 = rhoAntichain eq0.2.2 := by
      by_contra hne
      let Δ := symmDiff (rhoAntichain eq0.2.1) (rhoAntichain eq0.2.2)
      have hΔ : Δ.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hne (Finset.ext fun Y ↦ by
          have hY : Y ∉ Δ := hemp ▸ Finset.notMem_empty Y
          simp only [Δ, Finset.mem_symmDiff, not_or, not_and, Decidable.not_not] at hY
          exact ⟨hY.1, hY.2⟩)
      obtain ⟨Y, hYΔ, hYmin⟩ := Finset.exists_min_image Δ Finset.card hΔ
      have hsep : ∀ {t₁ t₂ : addIdempSemiring.Term (Fin eq0.1)}
          (h12 : SatisfiesEquation RCh t₁ t₂),
          Y ∈ rhoAntichain t₁ → Y ∉ rhoAntichain t₂ →
          (∀ Z ∈ symmDiff (rhoAntichain t₁) (rhoAntichain t₂), Y.card ≤ Z.card) → False := by
        intro t₁ t₂ h12 hY1 hY2 hmin
        have hYne := rhoAntichain_nonempty hY1
        have hv1 : t₁.realize (nuRho Y) = RCh.infty := by
          have hle := ((rho_realize_natLE_iff hW1R hrhoR t₁ (nuRho Y)).mp (natLE_refl _)).2
            Y hY1 hYne
          have hlen : 2 ≤ (normalHigh Y hYne).length :=
            le_trans (by decide) (length_normalHigh Y hYne)
          have hval := rch_lift_of_ne_zero (nuRho Y) hlen fun a ha ↦ by
            rw [vars_normalHigh] at ha; simp [nuRho, ha]
          rw [hval] at hle
          cases ht : t₁.realize (nuRho Y) with
          | zero => rw [ht, natLE_iff] at hle; cases hle
          | e => rw [ht, natLE_iff] at hle; cases hle
          | infty => rfl
        have hv2 : natLE (t₂.realize (nuRho Y)) RCh.e := by
          rw [rho_realize_natLE_iff hW1R hrhoR]
          refine ⟨fun x _ ↦ ?_, fun Z hZ hZne ↦ ?_⟩
          · rw [natLE_iff]; dsimp only [nuRho]; split_ifs <;> rfl
          · have hnot : ¬ Z ⊆ Y := fun hZY ↦ by
              by_cases hZeq : Z = Y
              · exact hY2 (hZeq ▸ hZ)
              · have hZ1 : Z ∉ rhoAntichain t₁ := fun hZt1 ↦
                  hZeq ((Finset.mem_filter.mp hY1).2 Z (Finset.mem_filter.mp hZt1).1 hZY)
                have hZΔ : Z ∈ symmDiff (rhoAntichain t₁) (rhoAntichain t₂) :=
                  Finset.mem_symmDiff.mpr (Or.inr ⟨hZ, hZ1⟩)
                have hcard_lt : Z.card < Y.card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hZY, hZeq⟩)
                exact absurd (hmin Z hZΔ) (Nat.not_le_of_lt hcard_lt)
            rw [Finset.not_subset] at hnot
            rcases hnot with ⟨a, haZ, haY⟩
            have hz : FreeSemigroup.lift (nuRho Y) (normalHigh Z hZne) = RCh.zero :=
              rch_lift_eq_zero_of_exists (nuRho Y) ⟨a, (vars_normalHigh Z hZne).symm ▸ haZ,
                by simp [nuRho, haY]⟩
            rw [hz, natLE_iff]; rfl
        rw [← h12 (nuRho Y), hv1] at hv2
        rw [natLE_iff] at hv2; cases hv2
      rcases Finset.mem_symmDiff.mp hYΔ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsep heq h1 h2 hYmin
      · exact hsep heq.symm h1 h2 fun Z hZ ↦ hYmin Z (by simpa [symmDiff_comm] using hZ)
    have hL_eq : rhoLinVars eq0.2.1 = rhoLinVars eq0.2.2 := by
      by_contra hne
      have hsep : ∀ {t₁ t₂ : addIdempSemiring.Term (Fin eq0.1)}
          (h12 : SatisfiesEquation RCh t₁ t₂) (hAeq : rhoAntichain t₁ = rhoAntichain t₂),
          ∀ x ∈ rhoLinVars t₁, x ∉ rhoLinVars t₂ → False := by
        intro t₁ t₂ h12 hAeq x hx1 hx2
        have hv1 : natLE RCh.e (t₁.realize (nuRho {x})) := by
          have hle := ((rho_realize_natLE_iff hW1R hrhoR t₁ (nuRho {x})).mp (natLE_refl _)).1 x hx1
          simpa [nuRho] using hle
        have hv2 : t₂.realize (nuRho {x}) = RCh.zero := by
          have hle : natLE (t₂.realize (nuRho {x})) RCh.zero := by
            rw [rho_realize_natLE_iff hW1R hrhoR]
            refine ⟨fun y hy ↦ ?_, fun Z hZ hZne ↦ ?_⟩
            · have hyx : y ≠ x := fun h ↦ hx2 (h ▸ hy)
              have hny : nuRho {x} y = RCh.zero := by simp [nuRho, hyx]
              rw [natLE_iff, hny]; rfl
            · have hnot : ¬ Z ⊆ {x} := fun hZx ↦ by
                have hZeq : Z = {x} := Finset.eq_singleton_iff_unique_mem.mpr
                  ⟨by obtain ⟨a, ha⟩ := hZne; exact Finset.mem_singleton.mp (hZx ha) ▸ ha,
                   fun a ha ↦ Finset.mem_singleton.mp (hZx ha)⟩
                rw [hZeq, ← hAeq] at hZ
                exact (Finset.mem_filter.mp hx1).2 hZ
              rw [Finset.not_subset] at hnot
              rcases hnot with ⟨a, haZ, hax⟩
              have hz := rch_lift_eq_zero_of_exists (nuRho {x})
                ⟨a, (vars_normalHigh Z hZne).symm ▸ haZ, by simp [nuRho, hax]⟩
              rw [hz, natLE_iff]; rfl
          cases ht : t₂.realize (nuRho {x}) with
          | zero => rfl
          | e => rw [ht, natLE_iff] at hle; cases hle
          | infty => rw [ht, natLE_iff] at hle; cases hle
        rw [h12 (nuRho {x}), hv2] at hv1
        rw [natLE_iff] at hv1; cases hv1
      by_cases hsub1 : rhoLinVars eq0.2.1 ⊆ rhoLinVars eq0.2.2
      · have hsub2 : ¬ rhoLinVars eq0.2.2 ⊆ rhoLinVars eq0.2.1 := fun h ↦
          hne (Finset.Subset.antisymm hsub1 h)
        rw [Finset.not_subset] at hsub2
        obtain ⟨x, hx2, hx1⟩ := hsub2
        exact hsep heq.symm hA_eq.symm x hx2 hx1
      · rw [Finset.not_subset] at hsub1
        obtain ⟨x, hx1, hx2⟩ := hsub1
        exact hsep heq hA_eq x hx1 hx2
    intro v
    refine natLE_antisymm ?_ ?_
    · rw [rho_realize_natLE_iff hw1 hrho]
      have hr := (rho_realize_natLE_iff hw1 hrho eq0.2.2 v).mp (natLE_refl _)
      exact ⟨fun x hx ↦ hr.1 x (hL_eq ▸ hx), fun Y hY hYne ↦ hr.2 Y (hA_eq ▸ hY) hYne⟩
    · rw [rho_realize_natLE_iff hw1 hrho]
      have hr := (rho_realize_natLE_iff hw1 hrho eq0.2.1 v).mp (natLE_refl _)
      exact ⟨fun x hx ↦ hr.1 x (hL_eq.symm ▸ hx), fun Y hY hYne ↦ hr.2 Y (hA_eq.symm ▸ hY) hYne⟩
  · have hcl := isEquationalVariety_iff_closed.mp (isEquationalVariety_varietyW1With rhoEq)
    rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
      Set.singleton_subset_iff, varietyW1With_def, mem_modelsFinEquations_iff]
    rintro eq0 (heq | heq)
    · exact RCh.satisfies_w1Basis_and_rho.1 eq0 heq
    · rw [Set.mem_singleton_iff.mp heq]
      exact RCh.satisfies_w1Basis_and_rho.2

/-- Additional identity `x^2 + (x + xy) ≈ x + xy` cutting out `V(D_2) ∨ V(E_nil)` inside
`W_1[ρ]`. -/
def sqLeLinMixedEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (powSuccTerm (.var 0) 1) (addTerm (.var 0) (mulTerm (.var 0) (.var 1))),
    addTerm (.var 0) (mulTerm (.var 0) (.var 1))⟩
theorem sqLeLinMixedEq_def : sqLeLinMixedEq =
    ⟨2, addTerm (powSuccTerm (.var 0) 1) (addTerm (.var 0) (mulTerm (.var 0) (.var 1))),
      addTerm (.var 0) (mulTerm (.var 0) (.var 1))⟩ := rfl

private lemma rho_sqLe_mixed_to_prod {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    (hsqLe : SatisfiesEquation T sqLeLinMixedEq.2.1 sqLeLinMixedEq.2.2) (x y z : T) :
    natLE (x * x) (x + y * z) := by
  obtain ⟨hcomm, _, _, _, habs, _⟩ := w1_laws_of_sat hW1
  obtain ⟨_, _, _, hprod⟩ := rho_algebra hW1 hrho
  have hs : natLE (x * x) (x + x * (y * z)) := by
    rw [sqLeLinMixedEq_def] at hsqLe
    have h := hsqLe ![x, y * z]
    simpa [natLE_iff] using h
  have ha3 : (y * z) * (y * z) * (y * z) = y * z := by
    rw [hprod y z, hprod y z]
  have hx_le : natLE (x * (y * z)) (y * z) := by
    have h1 := habs (y * z) x
    rw [ha3, hcomm (y * z) x, add_comm] at h1
    exact natLE_iff.mpr h1
  exact natLE_trans hs (add_natLE_iff.mpr ⟨natLE_add_left _ _,
    natLE_trans hx_le (natLE_add_right _ _)⟩)

private lemma d2_satisfies_w1_rho_sqLe :
    (∀ eq ∈ w1Basis, SatisfiesEquation D2 eq.2.1 eq.2.2) ∧
    SatisfiesEquation D2 rhoEq.2.1 rhoEq.2.2 ∧
    SatisfiesEquation D2 sqLeLinMixedEq.2.1 sqLeLinMixedEq.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro eq (heq | heq)
    · exact satisfies_aiAxioms eq (Finset.mem_coe.mp heq)
    · simp only [Finset.mem_coe, w1RelAxioms_def, Finset.mem_insert, Finset.mem_singleton] at heq
      rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [w1CommEq_def]; exact fun v ↦ (by decide : ∀ x y : D2, x * y = y * x) (v 0) (v 1)
      · rw [w1CubicEq_def]; exact fun v ↦ by
          simpa [mul_assoc] using (by decide : ∀ x y z : D2, x * y * z = x * x * x * y * z)
            (v 0) (v 1) (v 2)
      · rw [w1SquareEq_def]; exact fun v ↦ (by decide : ∀ x : D2, x + x * x = x * x * x) (v 0)
      · rw [w1MixedEq_def]; exact fun v ↦
          (by decide : ∀ x y : D2, x + x * y = x + x * y + x * x * x * y) (v 0) (v 1)
      · rw [w1AbsorbEq_def]; exact fun v ↦
          (by decide : ∀ x y : D2, x * x * x + x * y = x * x * x) (v 0) (v 1)
      · rw [w1QuadraticEq_def]; exact fun v ↦
          (by decide : ∀ x y : D2, x * x + y * y = x * x + y * y + x * y) (v 0) (v 1)
  · rw [rhoEq_def]
    exact fun v ↦ (by decide : ∀ x y : D2, x * y = x * x * y) (v 0) (v 1)
  · rw [sqLeLinMixedEq_def]
    exact fun v ↦ (by decide : ∀ x y : D2, x * x + (x + x * y) = x + x * y) (v 0) (v 1)

private lemma enil_satisfies_rho_and_sqLe :
    SatisfiesEquation ENil rhoEq.2.1 rhoEq.2.2 ∧
    SatisfiesEquation ENil sqLeLinMixedEq.2.1 sqLeLinMixedEq.2.2 := by
  refine ⟨?_, ?_⟩
  · rw [rhoEq_def]
    exact fun v ↦ (by decide : ∀ x y : ENil, x * y = x * x * y) (v 0) (v 1)
  · rw [sqLeLinMixedEq_def]
    exact fun v ↦ (by decide : ∀ x y : ENil, x * x + (x + x * y) = x + x * y) (v 0) (v 1)

private lemma freeSemigroup_exists_of_mul_of_two_le {α : Type*} {p : FreeSemigroup α}
    (hp : 2 ≤ p.length) : ∃ a r, p = FreeSemigroup.of a * r := by
  induction p using FreeSemigroup.recOnMul with
  | ih1 _ => simp [FreeSemigroup.length_of] at hp
  | ih2 a r _ _ => exact ⟨a, r, rfl⟩

private lemma varietyW1_rho_inter_sqLe_of {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    (hAsq' : SatisfiesEquation T sqLeLinMixedEq.2.1 sqLeLinMixedEq.2.2)
    {n : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin n)}
    (hD2 : SatisfiesEquation D2 t₁ t₂) (hENil : SatisfiesEquation ENil t₁ t₂) :
    SatisfiesEquation T t₁ t₂ := by
  rw [satisfiesEquation_D2_iff_forall_vars] at hD2
  rw [ENil.equivT2.satisfiesEquation_iff, satisfiesEquation_T2_iff] at hENil
  obtain ⟨_, hx23, hvar, _⟩ := rho_algebra hw1 hrho
  have habs_side : ∀ (u v : addIdempSemiring.Term (Fin n)),
      (∀ w₁ ∈ u.wordSupport, ∃ w₂ ∈ v.wordSupport, w₂.vars ⊆ w₁.vars) →
      ((u.IsProper ∧ v.IsProper) ∨ (¬ u.IsProper ∧ ¬ v.IsProper ∧ u.varFinset = v.varFinset)) →
      SatisfiesEquation T (addTerm u v) v := fun u v hvars hprop g ↦ by
    rw [realize_addTerm, ← natLE_iff, realize_eq_finsetSum_wordSupport u, finsetSum_natLE_iff]
    intro w₁ hw₁
    rcases hvars w₁ hw₁ with ⟨w₂, hw₂, hsub⟩
    have hw1_pos : 1 ≤ w₁.length := by
      rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w₁.toList_ne_nil
    have hw2_pos : 1 ≤ w₂.length := by
      rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr w₂.toList_ne_nil
    have hw2_le_v : natLE (FreeSemigroup.lift g w₂) (v.realize g) := by
      rw [realize_eq_finsetSum_wordSupport v]
      exact natLE_finsetSum v.wordSupport_nonempty (FreeSemigroup.lift g) hw₂
    rcases Nat.lt_or_eq_of_le hw1_pos with h1gt | h1eq
    · have hw1_2 : 2 ≤ w₁.length := h1gt
      rcases Nat.lt_or_eq_of_le hw2_pos with h2gt | h2eq
      · have hw2_2 : 2 ≤ w₂.length := h2gt
        rw [rho_lift_two_le_eq_normalHigh hw1 hrho g hw1_2]
        rw [rho_lift_two_le_eq_normalHigh hw1 hrho g hw2_2] at hw2_le_v
        exact natLE_trans
          (rho_normalHigh_natLE_of_subset hw1 g w₂.vars_nonempty w₁.vars_nonempty hsub) hw2_le_v
      · have hw2_eq := word_length_one_eq w₂ h2eq.symm
        have hy : w₂.head ∈ w₁.vars := hsub (by rw [hw2_eq]; simp)
        have hvp : v.IsProper := by
          rcases hprop with ⟨_, hv⟩ | ⟨hnu, _, _⟩
          · exact hv
          · exact absurd ((Term.isProper_iff_exists_wordSupport u).mpr ⟨w₁, hw₁, hw1_2⟩) hnu
        obtain ⟨p, hpv, hp2⟩ := (Term.isProper_iff_exists_wordSupport v).mp hvp
        obtain ⟨a, r, hp_eq⟩ := freeSemigroup_exists_of_mul_of_two_le hp2
        have hp_le : natLE (g a * FreeSemigroup.lift g r) (v.realize g) := by
          have hp_val : FreeSemigroup.lift g p = g a * FreeSemigroup.lift g r := by
            rw [hp_eq, map_mul, FreeSemigroup.lift_of]
          rw [← hp_val, realize_eq_finsetSum_wordSupport v]
          exact natLE_finsetSum v.wordSupport_nonempty (FreeSemigroup.lift g) hpv
        have hw1_le_y2 : natLE (FreeSemigroup.lift g w₁) (g w₂.head * g w₂.head) := by
          rw [rho_lift_two_le_eq_normalHigh hw1 hrho g hw1_2]
          have hle_nh := rho_normalHigh_natLE_of_subset hw1 g
            (Finset.singleton_nonempty w₂.head) w₁.vars_nonempty
            (Finset.singleton_subset_iff.mpr hy)
          obtain ⟨hcomm, hcub, hsq', _, _, _⟩ := w1_laws_of_sat hw1
          have hsw := w1_sq_swap hcomm hcub (w1_derived_power hsq')
          have hnh : FreeSemigroup.lift g
              (normalHigh {w₂.head} (Finset.singleton_nonempty _)) =
              g w₂.head * g w₂.head := by
            rw [lift_normalHigh_pivot hcomm hsw g {w₂.head} _ (Finset.mem_singleton_self _)]
            simp [← hx23]
          rwa [hnh] at hle_nh
        have hy2_le : natLE (g w₂.head * g w₂.head) (g w₂.head + g a * FreeSemigroup.lift g r) :=
          rho_sqLe_mixed_to_prod hw1 hrho hAsq' (g w₂.head) (g a) (FreeSemigroup.lift g r)
        rw [hw2_eq, FreeSemigroup.lift_of] at hw2_le_v
        have hsum_le : natLE (g w₂.head + g a * FreeSemigroup.lift g r) (v.realize g) :=
          add_natLE_iff.mpr ⟨hw2_le_v, hp_le⟩
        exact natLE_trans hw1_le_y2 (natLE_trans hy2_le hsum_le)
    · have hw1_eq := word_length_one_eq w₁ h1eq.symm
      rcases Nat.lt_or_eq_of_le hw2_pos with h2gt | h2eq
      · have hw2_vars : w₂.vars = {w₁.head} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨by obtain ⟨z, hz⟩ := w₂.vars_nonempty
              have hz1 := hsub hz; rw [hw1_eq, FreeSemigroup.vars_of, Finset.mem_singleton] at hz1
              exact hz1 ▸ hz,
           fun z hz ↦ by
             have hz1 := hsub hz; rwa [hw1_eq, FreeSemigroup.vars_of, Finset.mem_singleton] at hz1⟩
        rw [rho_lift_two_le_eq_normalHigh hw1 hrho g h2gt] at hw2_le_v
        have hnh_eq : normalHigh w₂.vars w₂.vars_nonempty =
            normalHigh {w₁.head} (Finset.singleton_nonempty w₁.head) := by congr 1
        obtain ⟨hcomm, hcub, hsq', _, _, _⟩ := w1_laws_of_sat hw1
        have hsw := w1_sq_swap hcomm hcub (w1_derived_power hsq')
        rw [hnh_eq, lift_normalHigh_pivot hcomm hsw g {w₁.head} _
          (Finset.mem_singleton_self _)] at hw2_le_v
        simp only [Finset.erase_singleton, Finset.sort_empty, List.foldl_nil, ← hx23] at hw2_le_v
        rw [hw1_eq, FreeSemigroup.lift_of]
        exact natLE_trans (by rw [natLE_iff]; exact hvar (g w₁.head)) hw2_le_v
      · have hw2_eq := word_length_one_eq w₂ h2eq.symm
        have hweq : w₂.head = w₁.head := by
          have hz1 := hsub (x := w₂.head) (by rw [hw2_eq]; simp)
          rwa [hw1_eq, FreeSemigroup.vars_of, Finset.mem_singleton] at hz1
        rw [hw1_eq, FreeSemigroup.lift_of, ← hweq]
        rwa [hw2_eq, FreeSemigroup.lift_of] at hw2_le_v
  have hL := habs_side t₁ t₂ hD2.1 hENil
  have hR := habs_side t₂ t₁ hD2.2 (hENil.elim (fun h ↦ Or.inl ⟨h.2, h.1⟩)
    (fun h ↦ Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩))
  intro g
  have h1 := hL g
  have h2 := hR g
  rw [realize_addTerm] at h1 h2
  rw [add_comm] at h2
  exact h2.symm.trans h1

private lemma varietyW1_rho_inter_sqLe_eq_join :
    varietyW1With rhoEq ∩ modelsFinEquations {sqLeLinMixedEq} =
      varietyJoin (AddIdempSemiring.variety D2) (AddIdempSemiring.variety ENil) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro A ⟨hArho, hAsq⟩
    rw [mem_varietyJoin_iff]
    intro eq0 hD2 hENil
    rw [mem_finEquationalTheory_iff] at hD2 hENil
    have hD2' : SatisfiesEquation D2 eq0.2.1 eq0.2.2 :=
      hD2 (bundled D2) (subset_classHSP _ (Set.mem_singleton _))
    have hENil' : SatisfiesEquation ENil eq0.2.1 eq0.2.2 :=
      hENil (bundled ENil) (subset_classHSP _ (Set.mem_singleton _))
    obtain ⟨inst, hstr, hw1, hrho⟩ := bundled_varietyW1With_laws A hArho
    have hAsq' : SatisfiesEquation A sqLeLinMixedEq.2.1 sqLeLinMixedEq.2.2 :=
      mem_modelsFinEquations_iff.mp hAsq sqLeLinMixedEq (Set.mem_singleton _)
    rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAsq' ⊢
    exact @varietyW1_rho_inter_sqLe_of A inst hw1 hrho hAsq' eq0.1 eq0.2.1 eq0.2.2 hD2' hENil'
  · have hV : IsEquationalVariety (varietyW1With rhoEq ∩ modelsFinEquations {sqLeLinMixedEq}) := by
      rw [varietyW1With_def, ← modelsFinEquations_union]
      exact isEquationalVariety_modelsFinEquations _
    rw [varietyJoin_subset_iff hV]
    have hcl := isEquationalVariety_iff_closed.mp hV
    refine ⟨?_, ?_⟩
    · rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
        Set.singleton_subset_iff, Set.mem_inter_iff, varietyW1With_def, mem_modelsFinEquations_iff,
        mem_modelsFinEquations_iff]
      refine ⟨?_, fun eq heq ↦ Set.mem_singleton_iff.mp heq ▸ d2_satisfies_w1_rho_sqLe.2.2⟩
      rintro eq (heq | heq)
      · exact d2_satisfies_w1_rho_sqLe.1 eq heq
      · rw [Set.mem_singleton_iff.mp heq]; exact d2_satisfies_w1_rho_sqLe.2.1
    · rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
        Set.singleton_subset_iff, Set.mem_inter_iff, varietyW1With_def, mem_modelsFinEquations_iff,
        mem_modelsFinEquations_iff]
      refine ⟨?_, fun eq heq ↦ Set.mem_singleton_iff.mp heq ▸ enil_satisfies_rho_and_sqLe.2⟩
      rintro eq (heq | heq)
      · exact ENil.satisfies_w1Basis_and_lambda.1 eq heq
      · rw [Set.mem_singleton_iff.mp heq]; exact enil_satisfies_rho_and_sqLe.1

private lemma rho_lift_in_x_or_x2 {T α : Type*} [AddIdempSemiring T] [DecidableEq α]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    (x : T) (v : α → T) (w : FreeSemigroup α)
    (hv : ∀ z ∈ w.vars, v z = x ∨ v z = x * x) :
    FreeSemigroup.lift v w = x ∨ FreeSemigroup.lift v w = x * x := by
  obtain ⟨_, hx23, _, _⟩ := rho_algebra hW1 hrho
  have hmul : ∀ a b : T, (a = x ∨ a = x * x) → (b = x ∨ b = x * x) → a * b = x * x := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · rw [← mul_assoc, ← hx23]
    · exact (hx23 _).symm
    · rw [← mul_assoc, ← hx23, ← hx23]
  revert hv
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => intro hv; simpa using hv a (by simp)
  | ih2 a u _ ih =>
    intro hv
    rw [map_mul, FreeSemigroup.lift_of]
    exact Or.inr (hmul (v a) (FreeSemigroup.lift v u) (hv a (by simp))
      (ih fun z hz ↦ hv z (by simp [hz])))

private lemma rho_lift_two_le_in_x_or_x2 {T α : Type*} [AddIdempSemiring T] [DecidableEq α]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    (x : T) (v : α → T) {w : FreeSemigroup α} (hw : 2 ≤ w.length)
    (hv : ∀ z ∈ w.vars, v z = x ∨ v z = x * x) :
    FreeSemigroup.lift v w = x * x := by
  obtain ⟨_, hx23, _, _⟩ := rho_algebra hW1 hrho
  have hmul : ∀ a b : T, (a = x ∨ a = x * x) → (b = x ∨ b = x * x) → a * b = x * x := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · rw [← mul_assoc, ← hx23]
    · exact (hx23 _).symm
    · rw [← mul_assoc, ← hx23, ← hx23]
  obtain ⟨a, r, rfl⟩ := freeSemigroup_exists_of_mul_of_two_le hw
  rw [map_mul, FreeSemigroup.lift_of]
  exact hmul (v a) (FreeSemigroup.lift v r) (hv a (by simp))
    (rho_lift_in_x_or_x2 hW1 hrho x v r fun z hz ↦ hv z (by simp [hz]))

private lemma rho_lift_mixed_x_xy {T α : Type*} [AddIdempSemiring T] [DecidableEq α]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    (x y : T) (v : α → T) (w : FreeSemigroup α)
    (hv : ∀ z ∈ w.vars, v z = x ∨ v z = x * y ∨ v z = x * x)
    (hex : ∃ z₀ ∈ w.vars, v z₀ = x * y) :
    FreeSemigroup.lift v w = x * y := by
  obtain ⟨hcomm, _, _, _⟩ := w1_laws_of_sat hW1
  obtain ⟨hr, hx23, _, hprod⟩ := rho_algebra hW1 hrho
  have h_l : ∀ a : T, (a = x ∨ a = x * y ∨ a = x * x) → a * (x * y) = x * y := by
    intro a ha
    rcases ha with ha | ha | ha <;> rw [ha]
    · rw [← mul_assoc, ← hr]
    · exact hprod x y
    · rw [← mul_assoc, ← hx23, ← hr]
  have h_r : ∀ b : T, (b = x ∨ b = x * x) → (x * y) * b = x * y := fun b hb ↦ by
    rw [hcomm]; exact h_l b (hb.imp id Or.inr)
  revert hv hex
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    intro _ hex
    rcases hex with ⟨z₀, hz₀, hzv⟩
    have : z₀ = a := by simpa using hz₀
    simpa [this] using hzv
  | ih2 a u _ ih =>
    intro hv hex
    rw [map_mul, FreeSemigroup.lift_of]
    by_cases huxy : ∃ z₀ ∈ u.vars, v z₀ = x * y
    · rw [ih (fun z hz ↦ hv z (by simp [hz])) huxy]
      exact h_l (v a) (hv a (by simp))
    · have ha : v a = x * y := by
        rcases hex with ⟨z₀, hz₀, hzv⟩
        rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union,
          Finset.mem_singleton] at hz₀
        rcases hz₀ with rfl | hzu
        · exact hzv
        · exact absurd ⟨z₀, hzu, hzv⟩ huxy
      have hu : ∀ z ∈ u.vars, v z = x ∨ v z = x * x := fun z hz ↦ by
        rcases hv z (by simp [hz]) with h1 | h2 | h3
        · exact Or.inl h1
        · exact absurd ⟨z, hz, h2⟩ huxy
        · exact Or.inr h3
      rw [ha]
      exact h_r (FreeSemigroup.lift v u) (rho_lift_in_x_or_x2 hW1 hrho x v u hu)

private lemma enil_realize_of_isProper {α : Type*}
    (u : addIdempSemiring.Term α) (hu : u.IsProper) (v : α → ENil) :
    u.realize v = ENil.infty := by
  induction u using term_ind with
  | var i => exact ((Term.isProper_var i).mp hu).elim
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm]
    rcases (Term.isProper_addTerm t₁ t₂).mp hu with h1 | h2
    · rw [ih₁ h1]; cases t₂.realize v <;> rfl
    · rw [ih₂ h2]; cases t₁.realize v <;> rfl
  | mul _ _ _ _ => rw [realize_mulTerm]; rfl

private lemma realize_not_isProper_const {T α : Type*} [AddIdempSemiring T]
    (u : addIdempSemiring.Term α) (hu : ¬ u.IsProper) (x : T) :
    u.realize (fun _ ↦ x) = x := by
  induction u using term_ind with
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    rw [realize_addTerm,
      ih₁ (fun h ↦ hu ((Term.isProper_addTerm t₁ t₂).mpr (Or.inl h))),
      ih₂ (fun h ↦ hu ((Term.isProper_addTerm t₁ t₂).mpr (Or.inr h))), add_self]
  | mul t₁ t₂ _ _ => exact (hu ((Term.isProper_mulTerm t₁ t₂).mpr trivial)).elim

private lemma rho_sat_wordSupport_absorb_of {T α : Type*} [AddIdempSemiring T] [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) (h : SatisfiesEquation T t₁ t₂) :
    (∀ w ∈ t₁.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₂) t₂) ∧
    (∀ w ∈ t₂.wordSupport, SatisfiesEquation T (addTerm w.toTerm t₁) t₁) :=
  (AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb t₁ t₂).mp h

/-- Extract an absorption `q ⪯ u` holding across `X ⊆ W_1` and failing in a non-member `S`. -/
theorem exists_absorb_refutation {X : Set (Bundled.{0} addIdempSemiring.Structure)}
    {S : Type} [AddIdempSemiring S] (hS : bundled S ∉ X) (hXvar : IsEquationalVariety X)
    (hXW : X ⊆ varietyW 1) :
    ∃ (n : ℕ) (q : FreeSemigroup (Fin n)) (u : addIdempSemiring.Term (Fin n)),
      (∀ A ∈ X, SatisfiesEquation A (addTerm q.toTerm u) u) ∧
      ¬ SatisfiesEquation S (addTerm q.toTerm u) u := by
  by_contra hnone
  push Not at hnone
  have hmem : bundled S ∈ modelsFinEquations (finEquationalTheory X) := by
    rw [mem_modelsFinEquations_iff]
    intro eq0 heq
    change SatisfiesEquation S eq0.2.1 eq0.2.2
    rw [AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb]
    constructor
    · intro q hq
      refine hnone eq0.1 q eq0.2.2 fun A hAX ↦ ?_
      obtain ⟨inst, hstr, _⟩ := bundled_w1_laws A (hXW hAX)
      have hAeq := heq A hAX
      rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAeq ⊢
      exact (rho_sat_wordSupport_absorb_of (T := A) eq0.2.1 eq0.2.2 hAeq).1 q hq
    · intro q hq
      refine hnone eq0.1 q eq0.2.1 fun A hAX ↦ ?_
      obtain ⟨inst, hstr, _⟩ := bundled_w1_laws A (hXW hAX)
      have hAeq := heq A hAX
      rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAeq ⊢
      exact (rho_sat_wordSupport_absorb_of (T := A) eq0.2.1 eq0.2.2 hAeq).2 q hq
  rw [← isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hXvar] at hmem
  exact hS hmem

private lemma rho_idem_of_absorb {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    {m : ℕ} {q : FreeSemigroup (Fin m)} {u : addIdempSemiring.Term (Fin m)}
    (hup : ¬ u.IsProper) (hqp : 2 ≤ q.length) (hAq : SatisfiesEquation T (addTerm q.toTerm u) u)
    (x : T) : x * x = x := by
  obtain ⟨_, _, hvar, _⟩ := rho_algebra hW1 hrho
  have hv := hAq (fun _ ↦ x)
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, realize_not_isProper_const u hup x,
    rho_lift_two_le_in_x_or_x2 hW1 hrho x (fun _ ↦ x) hqp (fun _ _ ↦ Or.inl rfl),
    ← natLE_iff] at hv
  exact natLE_antisymm hv (natLE_iff.mpr (hvar x))

private lemma rho_d2_eqs_of_idem {T : Type*} [AddIdempSemiring T]
    (hW1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hidem : ∀ x : T, x * x = x) :
    ∀ eq ∈ (aiAxioms : Set addIdempSemiring.FinEquation) ∪ d2RelAxioms,
      SatisfiesEquation T eq.2.1 eq.2.2 := by
  obtain ⟨hcomm, _, _, _, habs, _⟩ := w1_laws_of_sat hW1
  rintro eq (heq | heq)
  · exact satisfies_aiAxioms (S := T) eq (Finset.mem_coe.mp heq)
  · simp only [Finset.mem_coe, d2RelAxioms_def, Finset.mem_insert, Finset.mem_singleton] at heq
    rcases heq with rfl | rfl | rfl
    · exact fun v ↦ by simpa using hcomm (v 0) (v 1)
    · exact fun v ↦ by simpa using hidem (v 0)
    · exact fun v ↦ by
        have h1 := habs (v 0) (v 1)
        rw [hidem (v 0), hidem (v 0)] at h1
        simpa using h1

private lemma rho_lambda_of_absorb_zero {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    {n : ℕ} {q : FreeSemigroup (Fin n)} {u : addIdempSemiring.Term (Fin n)}
    (ν : Fin n → RCh) (hu_val : u.realize ν = RCh.zero)
    (hq_vars_nz : ∀ z ∈ q.vars, ν z ≠ RCh.zero)
    (hAq : SatisfiesEquation T (addTerm q.toTerm u) u) :
    SatisfiesEquation T lambdaEq.2.1 lambdaEq.2.2 := by
  obtain ⟨_, _, hvar, _⟩ := rho_algebra hw1 hrho
  rw [lambdaEq_def]
  intro v
  let x := v 0
  let y := v 1
  let g : Fin n → T := fun z ↦
    if ν z = RCh.zero then x * y else if ν z = RCh.e then x else x * x
  have hg_le := hAq g
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff] at hg_le
  have hgu : u.realize g = x * y := by
    rw [realize_eq_finsetSum_wordSupport]
    refine finsetSum_const_val u.wordSupport_nonempty fun w hw ↦ ?_
    have hw_z : FreeSemigroup.lift ν w = RCh.zero := by
      have hle : natLE (FreeSemigroup.lift ν w) RCh.zero := by
        rw [← hu_val, realize_eq_finsetSum_wordSupport]
        exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift ν) hw
      cases hvw : FreeSemigroup.lift ν w with
      | zero => rfl
      | e => rw [hvw, natLE_iff] at hle; exact absurd hle (by decide)
      | infty => rw [hvw, natLE_iff] at hle; exact absurd hle (by decide)
    have hex_z : ∃ z₀ ∈ w.vars, ν z₀ = RCh.zero := by
      by_contra hall
      push Not at hall
      have hpos : 1 ≤ w.length := by
        rw [← FreeSemigroup.length_toList]
        exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
      rcases Nat.lt_or_eq_of_le hpos with h2 | h1
      · rw [rch_lift_of_ne_zero ν h2 hall] at hw_z; cases hw_z
      · rw [word_length_one_eq w h1.symm, FreeSemigroup.lift_of] at hw_z
        exact hall w.head (FreeSemigroup.mem_vars.mpr (List.head_mem w.toList_ne_nil)) hw_z
    rcases hex_z with ⟨z₀, hz₀, hzv⟩
    refine rho_lift_mixed_x_xy hw1 hrho x y g w (fun z _ ↦ ?_)
      ⟨z₀, hz₀, by simp [g, hzv]⟩
    dsimp only [g]
    split_ifs <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)]
  have hxq : natLE x (FreeSemigroup.lift g q) := by
    have hqv : ∀ z ∈ q.vars, g z = x ∨ g z = x * x := fun z hz ↦ by
      dsimp only [g]
      have hz0 := hq_vars_nz z hz
      simp only [hz0, ↓reduceIte]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases rho_lift_in_x_or_x2 hw1 hrho x g q hqv with h1 | h2
    · exact h1 ▸ natLE_refl x
    · rw [h2, natLE_iff]; exact hvar x
  have hxy : natLE x (x * y) := hgu ▸ natLE_trans hxq hg_le
  simpa [x, y] using natLE_iff.mp hxy

private lemma rho_sqLe_of_absorb_e {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    {n : ℕ} {q : FreeSemigroup (Fin n)} {u : addIdempSemiring.Term (Fin n)}
    (ν : Fin n → RCh) (hu_val : u.realize ν = RCh.e)
    (hq_nz : FreeSemigroup.lift ν q ≠ RCh.zero)
    (hq_vars_nz : ∀ z ∈ q.vars, ν z ≠ RCh.zero)
    (hν : ¬ natLE (FreeSemigroup.lift ν q) (u.realize ν))
    (hAq : SatisfiesEquation T (addTerm q.toTerm u) u) :
    SatisfiesEquation T sqLeLinMixedEq.2.1 sqLeLinMixedEq.2.2 := by
  rw [sqLeLinMixedEq_def]
  intro v
  let x := v 0
  let y := v 1
  let g : Fin n → T := fun z ↦
    if ν z = RCh.zero then x * y else if ν z = RCh.e then x else x * x
  have hg_le := hAq g
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff] at hg_le
  have hgu_le : natLE (u.realize g) (x + x * y) := by
    rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
    intro w hw
    have hle_ν : natLE (FreeSemigroup.lift ν w) RCh.e := by
      rw [← hu_val, realize_eq_finsetSum_wordSupport]
      exact natLE_finsetSum u.wordSupport_nonempty (FreeSemigroup.lift ν) hw
    have hpos : 1 ≤ w.length := by
      rw [← FreeSemigroup.length_toList]
      exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
    rcases Nat.lt_or_eq_of_le hpos with h2 | h1
    · have hex_z : ∃ z₀ ∈ w.vars, ν z₀ = RCh.zero := by
        by_contra hall
        push Not at hall
        rw [rch_lift_of_ne_zero ν h2 hall, natLE_iff] at hle_ν
        exact absurd hle_ν (by decide)
      rcases hex_z with ⟨z₀, hz₀, hzv⟩
      have hgw := rho_lift_mixed_x_xy hw1 hrho x y g w (fun z _ ↦ by
        dsimp only [g]
        split_ifs <;>
          [exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)])
        ⟨z₀, hz₀, by simp [g, hzv]⟩
      rw [hgw]; exact natLE_add_right _ _
    · rw [word_length_one_eq w h1.symm, FreeSemigroup.lift_of] at hle_ν ⊢
      cases hnw : ν w.head with
      | zero =>
        have hgw : g w.head = x * y := by simp [g, hnw]
        rw [hgw]; exact natLE_add_right _ _
      | e =>
        have hgw : g w.head = x := by simp [g, hnw]
        rw [hgw]; exact natLE_add_left _ _
      | infty => rw [hnw, natLE_iff] at hle_ν; exact absurd hle_ν (by decide)
  have hgq : FreeSemigroup.lift g q = x * x := by
    have hqv : ∀ z ∈ q.vars, g z = x ∨ g z = x * x := fun z hz ↦ by
      dsimp only [g]
      have hz0 := hq_vars_nz z hz
      simp only [hz0, ↓reduceIte]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hq_pos : 1 ≤ q.length := by
      rw [← FreeSemigroup.length_toList]; exact List.length_pos_iff_ne_nil.mpr q.toList_ne_nil
    rcases Nat.lt_or_eq_of_le hq_pos with h2 | h1
    · exact rho_lift_two_le_in_x_or_x2 hw1 hrho x g h2 hqv
    · have hq_inf : FreeSemigroup.lift ν q = RCh.infty := by
        cases hqν : FreeSemigroup.lift ν q
        · exact (hq_nz hqν).elim
        · exfalso; apply hν; rw [hu_val, hqν, natLE_iff]; decide
        · rfl
      rw [word_length_one_eq q h1.symm, FreeSemigroup.lift_of] at hq_inf ⊢
      simp [g, hq_inf]
  simpa [x, y] using natLE_iff.mp (natLE_trans (hgq ▸ hg_le) hgu_le)

private lemma rho_lambda_of_absorb_d2 {T : Type*} [AddIdempSemiring T]
    (hw1 : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2)
    (hrho : SatisfiesEquation T rhoEq.2.1 rhoEq.2.2)
    {m : ℕ} {q₂ : FreeSemigroup (Fin m)} {u₂ : addIdempSemiring.Term (Fin m)}
    (g : Fin m → D2) (hu2_zero : u₂.realize g = D2.zero)
    (hq2_vars : ∀ z ∈ q₂.vars, g z = D2.one)
    (hAq : SatisfiesEquation T (addTerm q₂.toTerm u₂) u₂) :
    SatisfiesEquation T lambdaEq.2.1 lambdaEq.2.2 := by
  obtain ⟨_, _, hvar, _⟩ := rho_algebra hw1 hrho
  rw [lambdaEq_def]
  intro v
  let x := v 0
  let y := v 1
  let φ : Fin m → T := fun z ↦ if g z = D2.zero then x * y else x
  have hφ_le := hAq φ
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff] at hφ_le
  have h_ex_zero_of_lift : ∀ w : FreeSemigroup (Fin m),
      FreeSemigroup.lift g w = D2.zero → ∃ z₀ ∈ w.vars, g z₀ = D2.zero := fun w hwz ↦ by
    by_contra hall
    push Not at hall
    have hw_one : ∀ u : FreeSemigroup (Fin m),
        (∀ z₀ ∈ u.vars, g z₀ ≠ D2.zero) → FreeSemigroup.lift g u = D2.one := by
      intro u hu
      induction u using FreeSemigroup.recOnMul with
      | ih1 a =>
        cases ha : g a with
        | zero => exact (hu a (by simp) ha).elim
        | one => simp [FreeSemigroup.lift_of, ha]
      | ih2 a r _ ih =>
        have ha : g a = D2.one := by
          cases hga : g a with
          | zero => exact (hu a (by simp) hga).elim
          | one => rfl
        rw [map_mul, FreeSemigroup.lift_of, ha, ih fun z hz ↦ hu z (by simp [hz])]
        rfl
    rw [hw_one w hall] at hwz; cases hwz
  have hφu : u₂.realize φ = x * y := by
    rw [realize_eq_finsetSum_wordSupport]
    refine finsetSum_const_val u₂.wordSupport_nonempty fun w hw ↦ ?_
    have hw_z : FreeSemigroup.lift g w = D2.zero := by
      have hle : natLE (FreeSemigroup.lift g w) D2.zero := by
        rw [← hu2_zero, realize_eq_finsetSum_wordSupport]
        exact natLE_finsetSum u₂.wordSupport_nonempty (FreeSemigroup.lift g) hw
      cases hvw : FreeSemigroup.lift g w with
      | zero => rfl
      | one => rw [hvw, natLE_iff] at hle; exact absurd hle (by decide)
    rcases h_ex_zero_of_lift w hw_z with ⟨z₀, hz₀, hzv⟩
    refine rho_lift_mixed_x_xy hw1 hrho x y φ w (fun z _ ↦ ?_)
      ⟨z₀, hz₀, by simp [φ, hzv]⟩
    dsimp only [φ]
    split_ifs <;> [exact Or.inr (Or.inl rfl); exact Or.inl rfl]
  have hφq : natLE x (FreeSemigroup.lift φ q₂) := by
    have hqv : ∀ z ∈ q₂.vars, φ z = x ∨ φ z = x * x := fun z hz ↦ by
      left; simp [φ, hq2_vars z hz]
    rcases rho_lift_in_x_or_x2 hw1 hrho x φ q₂ hqv with h1 | h2
    · exact h1 ▸ natLE_refl x
    · rw [h2, natLE_iff]; exact hvar x
  simpa [x, y] using natLE_iff.mp (hφu ▸ natLE_trans hφq hφ_le)

/-- Every subvariety of `W_1[ρ] = V(R_ch)` is finitely based. -/
theorem isHereditarilyFinitelyBased_varietyW1_rho :
    IsHereditarilyFinitelyBasedClass (varietyW1With rhoEq) := by
  rw [isHereditarilyFinitelyBasedClass_iff]
  intro X hXvar hXW
  by_cases hRCh : bundled RCh ∈ X
  · have hX_eq : X = varietyW1With rhoEq := by
      refine Set.Subset.antisymm hXW ?_
      rw [varietyW1_rho_eq_variety_RCh]
      have hcl := isEquationalVariety_iff_closed.mp hXvar
      rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
        Set.singleton_subset_iff]
      exact hRCh
    rw [hX_eq, varietyW1With_def]
    exact isFinitelyBasedClass_modelsFinEquations_of_finite
      (finite_w1Basis.union (Set.finite_singleton rhoEq))
  · obtain ⟨n, q, u, hXq, hnotR⟩ := exists_absorb_refutation hRCh hXvar
      (hXW.trans (varietyW1With_subset_varietyW_one rhoEq))
    have hnot_ex : ∃ ν : Fin n → RCh, ¬ natLE (FreeSemigroup.lift ν q) (u.realize ν) := by
      by_contra h
      push Not at h
      exact hnotR fun ν ↦ by
        rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff]; exact h ν
    obtain ⟨ν, hν⟩ := hnot_ex
    have hq_nz : FreeSemigroup.lift ν q ≠ RCh.zero := fun hz ↦
      hν (hz ▸ by rw [natLE_iff]; cases u.realize ν <;> decide)
    have hq_vars_nz : ∀ z ∈ q.vars, ν z ≠ RCh.zero := fun z hz hzz ↦
      hq_nz (rch_lift_eq_zero_of_exists ν ⟨z, hz, hzz⟩)
    have hu_ninf : u.realize ν ≠ RCh.infty := fun hi ↦
      hν (hi ▸ by rw [natLE_iff]; cases FreeSemigroup.lift ν q <;> decide)
    have h_lambda_or_sqLe :
        (∀ A ∈ X, SatisfiesEquation A lambdaEq.2.1 lambdaEq.2.2) ∨
        (∀ A ∈ X, SatisfiesEquation A sqLeLinMixedEq.2.1 sqLeLinMixedEq.2.2) := by
      cases hu_val : u.realize ν
      · left
        intro A hAX
        obtain ⟨inst, hstr, hw1, hrho⟩ := bundled_varietyW1With_laws A (hXW hAX)
        have hAq := hXq A hAX
        rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAq ⊢
        exact @rho_lambda_of_absorb_zero A inst hw1 hrho n q u ν hu_val hq_vars_nz hAq
      · right
        intro A hAX
        obtain ⟨inst, hstr, hw1, hrho⟩ := bundled_varietyW1With_laws A (hXW hAX)
        have hAq := hXq A hAX
        rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAq ⊢
        exact @rho_sqLe_of_absorb_e A inst hw1 hrho n q u ν hu_val hq_nz hq_vars_nz hν hAq
      · exact (hu_ninf hu_val).elim
    rcases h_lambda_or_sqLe with hlam | hsqLe
    · have hX_lam : X ⊆ varietyW1With lambdaEq := fun A hAX ↦ by
        rw [mem_varietyW1With_iff]
        exact ⟨varietyW1With_subset_varietyW_one rhoEq (hXW hAX), hlam A hAX⟩
      exact isHereditarilyFinitelyBasedClass_iff.mp isHereditarilyFinitelyBased_varietyW1_lambda
        X hXvar hX_lam
    · have hX_join :
          X ⊆ varietyJoin (AddIdempSemiring.variety D2) (AddIdempSemiring.variety ENil) := by
        rw [← varietyW1_rho_inter_sqLe_eq_join]
        intro A hAX
        exact ⟨hXW hAX, mem_modelsFinEquations_iff.mpr fun eq heq ↦
          Set.mem_singleton_iff.mp heq ▸ hsqLe A hAX⟩
      by_cases hD2 : bundled D2 ∈ X
      · by_cases hENil : bundled ENil ∈ X
        · have hX_eq : X = varietyW1With rhoEq ∩ modelsFinEquations {sqLeLinMixedEq} := by
            refine Set.Subset.antisymm ?_ ?_
            · rwa [varietyW1_rho_inter_sqLe_eq_join]
            · rw [varietyW1_rho_inter_sqLe_eq_join, varietyJoin_subset_iff hXvar]
              have hcl := isEquationalVariety_iff_closed.mp hXvar
              refine ⟨?_, ?_⟩
              · rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
                  Set.singleton_subset_iff]
                exact hD2
              · rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
                  Set.singleton_subset_iff]
                exact hENil
          rw [hX_eq, varietyW1With_def, ← modelsFinEquations_union]
          exact isFinitelyBasedClass_modelsFinEquations_of_finite
            ((finite_w1Basis.union (Set.finite_singleton rhoEq)).union
              (Set.finite_singleton sqLeLinMixedEq))
        · obtain ⟨m, q₁, u₁, hXq₁, hnotE⟩ := exists_absorb_refutation hENil hXvar
            (hXW.trans (varietyW1With_subset_varietyW_one rhoEq))
          have hup : ¬ u₁.IsProper := fun hpr ↦ hnotE fun v ↦ by
            rw [realize_addTerm, enil_realize_of_isProper u₁ hpr v]
            cases q₁.toTerm.realize v <;> rfl
          have hqp : 2 ≤ q₁.length := by
            by_contra hlt
            have hq1_pos : 1 ≤ q₁.length := by
              rw [← FreeSemigroup.length_toList]
              exact List.length_pos_iff_ne_nil.mpr q₁.toList_ne_nil
            have hq_len1 : q₁.length = 1 := by omega
            have hq_eq := word_length_one_eq q₁ hq_len1
            have hD2_sat := hXq₁ (bundled D2) hD2
            change SatisfiesEquation D2 (addTerm q₁.toTerm u₁) u₁ at hD2_sat
            have hv_d2 := hD2_sat (fun z ↦ if z = q₁.head then D2.one else D2.zero)
            have hq_val : FreeSemigroup.lift
                (fun z ↦ if z = q₁.head then D2.one else D2.zero) q₁ = D2.one :=
              (congrArg (FreeSemigroup.lift fun z ↦ if z = q₁.head then D2.one else D2.zero)
                hq_eq).trans (by simp [FreeSemigroup.lift_of])
            rw [realize_addTerm, FreeSemigroup.realize_toTerm, hq_val] at hv_d2
            have hu_one : u₁.realize (fun z ↦ if z = q₁.head then D2.one else D2.zero) =
                D2.one := by
              cases hu : u₁.realize (fun z ↦ if z = q₁.head then D2.one else D2.zero)
              · rw [hu] at hv_d2; cases hv_d2
              · rfl
            rw [realize_eq_finsetSum_wordSupport] at hu_one
            have hex_w : ∃ w ∈ u₁.wordSupport,
                FreeSemigroup.lift (fun z ↦ if z = q₁.head then D2.one else D2.zero) w =
                  D2.one := by
              by_contra hnone
              push Not at hnone
              have hle : natLE (finsetSum u₁.wordSupport u₁.wordSupport_nonempty
                  (FreeSemigroup.lift fun z ↦ if z = q₁.head then D2.one else D2.zero))
                  D2.zero := (finsetSum_natLE_iff _ _).mpr fun w hw ↦ by
                cases hvw : FreeSemigroup.lift
                    (fun z ↦ if z = q₁.head then D2.one else D2.zero) w
                · exact natLE_refl _
                · exact (hnone w hw hvw).elim
              rw [hu_one, natLE_iff] at hle; revert hle; decide
            obtain ⟨w, hw, hwd2⟩ := hex_w
            have hw_len1 : w.length = 1 := by
              have hw_pos : 1 ≤ w.length := by
                rw [← FreeSemigroup.length_toList]
                exact List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
              by_contra hne1
              exact hup ((Term.isProper_iff_exists_wordSupport u₁).mpr ⟨w, hw, by omega⟩)
            have hw_eq := word_length_one_eq w hw_len1
            rw [hw_eq, FreeSemigroup.lift_of] at hwd2
            have hwh : w.head = q₁.head := by
              by_contra hne_h
              simp [hne_h] at hwd2
            have hq_mem : q₁ ∈ u₁.wordSupport := by rwa [hq_eq, ← hwh, ← hw_eq]
            apply hnotE
            intro v
            rw [realize_addTerm, FreeSemigroup.realize_toTerm, realize_eq_finsetSum_wordSupport,
              natLE_iff.mp (natLE_finsetSum u₁.wordSupport_nonempty (FreeSemigroup.lift v) hq_mem)]
          have hX_D2 : X ⊆ AddIdempSemiring.variety D2 := by
            have hbD2 := isBasisFor_D2
            rw [finEqTheory_eq_finEquationalTheory_singleton D2,
              isBasisFor_finEquationalTheory_iff_eq_classHSP.{0, 0, 0}] at hbD2
            have hbD2_eq : modelsFinEquations.{0, 0, 0}
                ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ d2RelAxioms) =
                AddIdempSemiring.variety D2 := by
              rw [AddIdempSemiring.variety_def]
              exact hbD2
            rw [← hbD2_eq]
            intro A hAX
            rw [mem_modelsFinEquations_iff]
            obtain ⟨inst, hstr, hw1, hrho⟩ := bundled_varietyW1With_laws A (hXW hAX)
            have hAq := hXq₁ A hAX
            rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAq
            have hidem : ∀ x : A, x * x = x :=
              @rho_idem_of_absorb A inst hw1 hrho m q₁ u₁ hup hqp hAq
            intro eq heq
            rw [satisfiesEquation_iff_of_toStructure_eq hstr]
            exact @rho_d2_eqs_of_idem A inst hw1 hidem eq heq
          have hX_eq : X = AddIdempSemiring.variety D2 := by
            refine Set.Subset.antisymm hX_D2 ?_
            have hcl := isEquationalVariety_iff_closed.mp hXvar
            rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
              Set.singleton_subset_iff]
            exact hD2
          rw [hX_eq]
          exact (AddIdempSemiring.isFinitelyBased_iff_isFinitelyBasedClass_variety D2).mp
            isFinitelyBased_D2
      · obtain ⟨m, q₂, u₂, hXq₂, hnotD2⟩ := exists_absorb_refutation hD2 hXvar
          (hXW.trans (varietyW1With_subset_varietyW_one rhoEq))
        have hnot_ex2 : ∃ g : Fin m → D2, ¬ natLE (FreeSemigroup.lift g q₂) (u₂.realize g) := by
          by_contra h
          push Not at h
          exact hnotD2 fun g ↦ by
            rw [realize_addTerm, FreeSemigroup.realize_toTerm, ← natLE_iff]; exact h g
        obtain ⟨g, hg⟩ := hnot_ex2
        have hq2_one : FreeSemigroup.lift g q₂ = D2.one := by
          cases hq : FreeSemigroup.lift g q₂
          · exfalso; apply hg; rw [hq, natLE_iff]; cases u₂.realize g <;> decide
          · rfl
        have hq2_vars : ∀ z ∈ q₂.vars, g z = D2.one := fun z hz ↦ by
          by_contra hgz
          have hz0 : g z = D2.zero := by cases h : g z <;> [rfl; exact (hgz h).elim]
          have hzero : ∀ u : FreeSemigroup (Fin m),
              z ∈ u.vars → FreeSemigroup.lift g u = D2.zero := by
            intro u hu
            induction u using FreeSemigroup.recOnMul with
            | ih1 a =>
              have : z = a := by simpa using hu
              simpa [this] using hz0
            | ih2 a r _ ih =>
              rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.mem_union,
                Finset.mem_singleton] at hu
              rw [map_mul, FreeSemigroup.lift_of]
              rcases hu with rfl | hzr
              · rw [hz0]; rfl
              · rw [ih hzr]; cases g a <;> rfl
          rw [hzero q₂ hz] at hq2_one; cases hq2_one
        have hu2_zero : u₂.realize g = D2.zero := by
          cases hu : u₂.realize g
          · rfl
          · exfalso; apply hg; rw [hu, hq2_one, natLE_iff]; decide
        have hX_lam : X ⊆ varietyW1With lambdaEq := fun A hAX ↦ by
          rw [mem_varietyW1With_iff]
          refine ⟨varietyW1With_subset_varietyW_one rhoEq (hXW hAX), ?_⟩
          obtain ⟨inst, hstr, hw1, hrho⟩ := bundled_varietyW1With_laws A (hXW hAX)
          have hAq := hXq₂ A hAX
          rw [satisfiesEquation_iff_of_toStructure_eq hstr] at hAq ⊢
          exact @rho_lambda_of_absorb_d2 A inst hw1 hrho m q₂ u₂ g hu2_zero hq2_vars hAq
        exact isHereditarilyFinitelyBasedClass_iff.mp isHereditarilyFinitelyBased_varietyW1_lambda
          X hXvar hX_lam

/-- **Proposition `lem:limit-small-slices`**: `W_1[λ] = V(E_nil)`, `W_1[σ] = V_1`,
`W_1[ρ] = V(R_ch)`, and all three slices are hereditarily finitely based. -/
theorem limit_small_slices :
    varietyW1With lambdaEq = AddIdempSemiring.variety ENil ∧
    varietyW1With sigmaEq = varietyV 1 ∧
    varietyW1With rhoEq = AddIdempSemiring.variety RCh ∧
    IsHereditarilyFinitelyBasedClass (varietyW1With lambdaEq) ∧
    IsHereditarilyFinitelyBasedClass (varietyW1With sigmaEq) ∧
    IsHereditarilyFinitelyBasedClass (varietyW1With rhoEq) :=
  ⟨varietyW1_lambda_eq_variety_ENil, varietyW1_sigma_eq_varietyV_one,
    varietyW1_rho_eq_variety_RCh, isHereditarilyFinitelyBased_varietyW1_lambda,
    isHereditarilyFinitelyBased_varietyW1_sigma, isHereditarilyFinitelyBased_varietyW1_rho⟩

end RhoSlice

end Papers.arxiv_2610_23478
