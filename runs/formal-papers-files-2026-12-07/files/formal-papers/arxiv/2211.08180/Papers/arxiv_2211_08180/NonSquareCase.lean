module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2211_08180.Defs
public import Papers.arxiv_2211_08180.NonSquarePrelims

import PaperLib.FieldTheory.FiniteDirection.Theorem
import PaperLib.LinearAlgebra.LinearSet.Basic
import PaperLib.LinearAlgebra.LinearSet.BlockingSet
import PaperLib.LinearAlgebra.LinearSet.StormeSziklai
import PaperLib.LinearAlgebra.LinearSet.TraceDuality
import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2211_08180.ModelsAndSystems
import Papers.arxiv_2211_08180.Section2Prelims

/-!
# Divisible Linear Rank Metric Codes: Non-Square Case

Formalizes Subsection 4.2 (Non-square case) of Olga Polverino, Paolo Santonastaso, John Sheekey,
and Ferdinando Zullo, *"Divisible Linear Rank Metric Codes"*, `arXiv:2211.08180` (IEEE Trans.
Inform. Theory, 2023):

1. **Theorem 4.11 (`nonSquare_linPoly_eDivisible_frobPow` and
   `nonSquare_linPoly_eDivisible_frobPow_gt_two`)**: every `e`-divisible `E`-linear multivariate
   linearized polynomial code `C = ⟨f_1, …, f_k⟩_E ≤ ((Fin ℓ → E) →ₗ[F] E)` with
   `⋂ i, ker (f i) = {0}` is equivalent to `C' = ⟨x_1, …, x_ℓ, g_{ℓ+1}, …, g_k⟩_E` where every
   `h ∈ C'` is `IntermediateField.frobeniusPow F E e`-linear (proved for all finite fields `F`,
   removing the paper's redundant `q > 2` restriction since `q^e ≥ 4 > 2` when `e ≥ 2`).
2. **Corollary 4.12 (`\label{cor:matrixmlmFqe}`,
   `nonSquare_matrixCode_divisible_iff_arisesFromExtension_direct` and
   `nonSquare_matrixCode_divisible_iff_arisesFromExtension`)**: a rectangular `E`-linear matrix
   code `C ≤ Matrix (Fin m) (Fin (ℓ * m)) F` (`1 ≤ ℓ`, `m = [E : F]`, `e = [K : F]`) whose
   matrices have trivial common kernel is `e`-divisible iff it arises from a rank metric code over
   `K`.

## Main declarations

* `Papers.arxiv_2211_08180.nonSquare_linPoly_eDivisible_frobPow`
* `Papers.arxiv_2211_08180.nonSquare_linPoly_eDivisible_frobPow_gt_two`
* `Papers.arxiv_2211_08180.nonSquare_matrixCode_divisible_iff_arisesFromExtension_direct`
* `Papers.arxiv_2211_08180.nonSquare_matrixCode_divisible_iff_arisesFromExtension`

## Source correspondence (`main.tex`, Subsection 4.2)

* Theorem 4.11 (`main.tex:678-710`): `nonSquare_linPoly_eDivisible_frobPow`,
  `nonSquare_linPoly_eDivisible_frobPow_gt_two`.
* Corollary 4.12 (`\label{cor:matrixmlmFqe}`, `main.tex:714-716`):
  `nonSquare_matrixCode_divisible_iff_arisesFromExtension_direct`,
  `nonSquare_matrixCode_divisible_iff_arisesFromExtension`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped LinearAlgebra.Projectivization Matrix

/-! ### 1. Counting, Orthogonality, and Subfield-Linearity Helpers -/

section Helpers

private lemma le_of_iInf_ker_eq_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {ℓ k : ℕ} (f : Fin k → ((Fin ℓ → E) →ₗ[F] E))
    (hker : ⨅ i : Fin k, LinearMap.ker (f i) = ⊥) : ℓ ≤ k := by
  let ψ : (Fin ℓ → E) →ₗ[F] (Fin k → E) :=
    { toFun := fun a i ↦ f i a
      map_add' := fun a b ↦ funext fun i ↦ (f i).map_add a b
      map_smul' := fun c a ↦ funext fun i ↦ (f i).map_smul c a }
  have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun a ha ↦ by
    rw [← Submodule.mem_bot (R := F), ← hker, Submodule.mem_iInf]; exact fun i ↦ congr_fun ha i
  have hle : Module.finrank F (Fin ℓ → E) ≤ Module.finrank F (Fin k → E) :=
    (LinearMap.finrank_range_of_inj hψ_inj).symm.trans_le (Submodule.finrank_le _)
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  exact Nat.le_of_mul_le_mul_right hle Module.finrank_pos

private lemma dvd_of_pow_sub_one_dvd_pow_sub_one {q e i : ℕ} (hq : 1 < q) (he : 1 ≤ e)
    (hdvd : q ^ e - 1 ∣ q ^ i - 1) : e ∣ i := by
  set t := i / e; set r := i % e
  have hi : e * t + r = i := Nat.div_add_mod i e
  have hr : r < e := Nat.mod_lt i (by omega)
  have h1et : 1 ≤ q ^ (e * t) := Nat.one_le_pow _ _ (by omega)
  have h1r : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
  have hpow_le : q ^ r ≤ q ^ r * q ^ (e * t) := Nat.le_mul_of_pos_right _ h1et
  have hdecomp : q ^ i - 1 = q ^ r * (q ^ (e * t) - 1) + (q ^ r - 1) := by
    rw [← hi, pow_add, mul_comm (q ^ (e * t)) (q ^ r), Nat.mul_sub_left_distrib, mul_one]; omega
  have hdvd_et : q ^ e - 1 ∣ q ^ (e * t) - 1 := by
    rw [pow_mul]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ e) 1 t
  have hdvd_r : q ^ e - 1 ∣ q ^ r - 1 := by
    rw [hdecomp] at hdvd; exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd_et _)).mp hdvd
  have hlt : q ^ r - 1 < q ^ e - 1 := by have := Nat.pow_lt_pow_right hq hr; omega
  have hr0 : r = 0 := by
    by_contra h; have := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt
    have := Nat.one_lt_pow h hq; omega
  exact Nat.dvd_of_mod_eq_zero hr0

private lemma finrank_restrictScalars_eq_mul {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] (R : Submodule E V) :
    Module.finrank F (R.restrictScalars F) = Module.finrank E R * Module.finrank F E := by
  change Module.finrank F ↥R = Module.finrank E ↥R * Module.finrank F E
  rw [← Module.finrank_mul_finrank F E R, mul_comm]

private lemma orthogonalBilin_orthogonalBilin_eq_self_of_isRefl {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {B : V →ₗ[E] V →ₗ[E] E}
    (hB : B.Nondegenerate) (hRefl : B.IsRefl) (S : Submodule E V) :
    (S.orthogonalBilin B).orthogonalBilin B = S := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) ?_).symm
  · rw [Submodule.mem_orthogonalBilin]; intro y hy
    rw [Submodule.mem_orthogonalBilin] at hy; exact hRefl.eq_iff.mp (hy x hx)
  · have := LinearMap.finrank_orthogonalBilin_add_finrank_eq Function.surjective_id hB S
    have := LinearMap.finrank_orthogonalBilin_add_finrank_eq Function.surjective_id hB
      (S.orthogonalBilin B)
    omega

/-- Storme–Sziklai intermediate-field linearity for `2 ≤ d` without `2 < Nat.card F` (since
`q ^ d ≥ 4 > 2` for every finite field `F`). -/
private lemma storme_sziklai_isLinearOver_frobeniusPow_of_two_le
    {F E V : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] [FiniteDimensional E V]
    (hn : 2 ≤ Module.finrank E V) {U : Submodule F V}
    (hUdim : Module.finrank F U = (Module.finrank E V - 1) * Module.finrank F E)
    (hD : 2 * (Projectivization.linearSet E U).ncard <
      (Nat.card E + 3) * Nat.card E ^ (Module.finrank E V - 2) +
        2 * Projectivization.qSum (Nat.card E) (Module.finrank E V - 2))
    {d : ℕ} (hd2 : 2 ≤ d)
    (hdvd : ∀ P ∈ Projectivization.linearSet E U, d ∣ Projectivization.linearSetWeight E U P) :
    d ∣ Module.finrank F E ∧
      Projectivization.IsLinearOver (IntermediateField.frobeniusPow F E d) U := by
  classical
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := FiniteDimensional.trans F E V
  have _ : Finite V := Module.finite_of_finite E
  set p := ringChar E; have hp : p.Prime := CharP.char_is_prime E p
  have _ : CharP F p := (RingHom.charP_iff_charP (algebraMap F E) p).mpr inferInstance
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := ZMod.algebra F p; let _ := ZMod.algebra E p
  set r := Module.finrank (ZMod p) F; set m := Module.finrank F E
  have hr_pos : 0 < r := Module.finrank_pos; have hm_pos : 0 < m := Module.finrank_pos
  have hcardF : Nat.card F = p ^ r := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hcardE : Nat.card E = Nat.card F ^ m :=
    Module.natCard_eq_pow_finrank (K := F) (V := E)
  have hUne : (Projectivization.linearSet E U).Nonempty := by
    have hUpos : 0 < Module.finrank F U := by rw [hUdim]; exact Nat.mul_pos (by omega) hm_pos
    exact Set.nonempty_iff_ne_empty.mpr (mt Projectivization.linearSet_eq_empty_iff.mp fun h0 ↦ by
      rw [h0, finrank_bot] at hUpos; omega)
  obtain ⟨P₀, hP₀⟩ := hUne
  have hwP₀_pos := (Projectivization.linearSetWeight_pos_iff_mem_linearSet U P₀).mpr hP₀
  have hwP₀_le := Projectivization.linearSetWeight_le_finrank_field U P₀
  let Dset : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦
    1 ≤ k ∧ ∀ P ∈ Projectivization.linearSet E U, k ∣ Projectivization.linearSetWeight E U P
  have hd_mem : d ∈ Dset := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by
      have := (Nat.le_of_dvd hwP₀_pos (hdvd P₀ hP₀)).trans hwP₀_le; omega), by omega, hdvd⟩
  let dstar := Dset.max' ⟨d, hd_mem⟩
  obtain ⟨_, hdstar1, hdstar_dvd⟩ := Finset.mem_filter.mp (Finset.max'_mem Dset ⟨d, hd_mem⟩)
  have hd_dvd_dstar : d ∣ dstar := by
    have hlcm_pos : 1 ≤ Nat.lcm d dstar :=
      Nat.lcm_pos (by omega : 0 < d) (by omega : 0 < dstar)
    have hlcm_dvd : ∀ P ∈ Projectivization.linearSet E U,
        Nat.lcm d dstar ∣ Projectivization.linearSetWeight E U P :=
      fun P hP ↦ Nat.lcm_dvd (hdvd P hP) (hdstar_dvd P hP)
    have hlcm_le_m := (Nat.le_of_dvd hwP₀_pos (hlcm_dvd P₀ hP₀)).trans hwP₀_le
    have hlcm_le : Nat.lcm d dstar ≤ dstar := Finset.le_max' Dset _
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlcm_pos, hlcm_dvd⟩)
    rw [← le_antisymm hlcm_le (Nat.le_of_dvd (by omega) (Nat.dvd_lcm_right d dstar))]
    exact Nat.dvd_lcm_left d dstar
  have hUcard : (U : Set V).ncard = Nat.card E ^ (Module.finrank E V - 1) := by
    have h1 : (U : Set V).ncard = Nat.card U := Nat.card_coe_set_eq (U : Set V)
    rw [h1, Module.natCard_eq_pow_finrank (K := F) (V := U), hUdim, mul_comm, pow_mul, ← hcardE]
  have hD' : 2 * (Projectivization.affineDirectionSet E (U : Set V)).ncard <
      (Nat.card E + 3) * Nat.card E ^ (Module.finrank E V - 2) +
        2 * Projectivization.qSum (Nat.card E) (Module.finrank E V - 2) := by
    rwa [Projectivization.affineDirectionSet_eq_linearSet]
  obtain ⟨_, e, hmax, _, _⟩ := Projectivization.storme_sziklai_line_multiplicity hn hUcard hD'
  have hmult_rdstar :
      Projectivization.HasAffineLineMultiplicityDvd E (p ^ (r * dstar)) (U : Set V) := by
    intro P hP v; rw [Projectivization.affineDirectionSet_eq_linearSet] at hP
    by_cases hne : ((U : Set V) ∩ Projectivization.affineLine E v P).Nonempty
    · obtain ⟨u₀, hu₀U, hu₀L⟩ := hne
      rw [← Projectivization.affineLine_eq_of_mem E hu₀L]
      have hbij : ((U : Set V) ∩ Projectivization.affineLine E u₀ P).ncard =
          ((P.submodule : Set V) ∩ (U : Set V)).ncard := by
        refine Set.ncard_congr (fun x _ ↦ x - u₀) (fun x ⟨hxU, hxL⟩ ↦ ⟨hxL, U.sub_mem hxU hu₀U⟩)
          (fun _ _ _ _ h ↦ sub_left_injective h)
          (fun z ⟨hzP, hzU⟩ ↦ ⟨z + u₀, ⟨U.add_mem hzU hu₀U, ?_⟩, add_sub_cancel_right z u₀⟩)
        rw [Projectivization.mem_affineLine_iff, add_sub_cancel_right]; exact hzP
      rw [hbij, Projectivization.ncard_submodule_inter_eq_pow_linearSetWeight, hcardF, ← pow_mul]
      obtain ⟨k, hk⟩ := hdstar_dvd P hP
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
        have hposP := (Projectivization.linearSetWeight_pos_iff_mem_linearSet U P).mpr hP
        rw [hk0, mul_zero] at hk; omega
      rw [hk, ← mul_assoc]; exact pow_dvd_pow p (Nat.le_mul_of_pos_right _ hk_pos)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; exact dvd_zero _
  have hrdstar_le_e : r * dstar ≤ e := hmax.2 (r * dstar) hmult_rdstar
  have hs2 : 2 < p ^ e := by
    have hp2 : 2 ≤ p ^ r := hcardF ▸ Finite.one_lt_card
    have h2d : 2 ≤ dstar := hd2.trans (Nat.le_of_dvd (by omega) hd_dvd_dstar)
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ (p ^ r) ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ (p ^ r) ^ dstar := Nat.pow_le_pow_right (by omega) h2d
      _ = p ^ (r * dstar) := (pow_mul p r dstar).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos hrdstar_le_e
  obtain ⟨K, W, hKcard, hWU⟩ :=
    Projectivization.storme_sziklai_submodule_of_zero_mem hn U.zero_mem hUcard hD' hmax hs2
  let L : IntermediateField F E :=
    { carrier := {x : E | ∀ u ∈ U, x • u ∈ U}
      add_mem' := fun ha hb u hu ↦ by rw [add_smul]; exact U.add_mem (ha u hu) (hb u hu)
      mul_mem' := fun ha hb u hu ↦ by rw [mul_smul]; exact ha _ (hb u hu)
      algebraMap_mem' := fun c u hu ↦ by rw [algebraMap_smul]; exact U.smul_mem c hu
      inv_mem' := fun {a} ha u hu ↦ by
        by_cases ha0 : a = 0
        · subst ha0; rw [inv_zero, zero_smul]; exact U.zero_mem
        · obtain ⟨y, hy⟩ := Finite.surjective_of_injective
            (f := fun x : U ↦ (⟨a • x.1, ha x.1 x.2⟩ : U))
            (fun _ _ h ↦ Subtype.ext (smul_right_injective V ha0 (congrArg Subtype.val h)))
            ⟨u, hu⟩
          have hay : a • y.1 = u := congrArg Subtype.val hy
          rw [← hay, inv_smul_smul₀ ha0]; exact y.2 }
  have hK_le_L : ∀ c ∈ K, c ∈ L := fun c hc u hu ↦ by
    change c • u ∈ (U : Set V); rw [← hWU]
    exact W.smul_mem ⟨c, hc⟩ (by change u ∈ (W : Set V); rwa [hWU])
  have hUL : Projectivization.IsLinearOver L U := fun c hc u hu ↦ hc u hu
  set t := Module.finrank F L
  have ht_pos : 1 ≤ t := Module.finrank_pos
  have ht_dvd_m : t ∣ m := ⟨Module.finrank L E, (Module.finrank_mul_finrank F L E).symm⟩
  have ht_le_dstar : t ≤ dstar := Finset.le_max' Dset t (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hm_pos ht_dvd_m; omega),
      ht_pos, fun P _ ↦ Projectivization.finrank_dvd_linearSetWeight_of_isLinearOver hUL P⟩)
  have he_le_rt : e ≤ r * t := by
    have hle_card : Nat.card K ≤ Nat.card L := Nat.card_le_card_of_injective
      (fun c : K ↦ (⟨c.1, hK_le_L c.1 c.2⟩ : L))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : L → E) h)
    rw [hKcard, Module.natCard_eq_pow_finrank (K := F) (V := L), hcardF, ← pow_mul] at hle_card
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_card
  have hd_dvd_t : d ∣ t := (by nlinarith : dstar = t) ▸ hd_dvd_dstar
  refine ⟨dvd_trans hd_dvd_t ht_dvd_m, fun c hc u hu ↦ hUL c ?_ u hu⟩
  rw [← IntermediateField.frobeniusPow_finrank L] at *
  exact IntermediateField.frobeniusPow_le_of_dvd hd_dvd_t hc

/-- Core trace-duality + Storme–Sziklai argument showing that every element `g ∈ C'` in a
canonical `e`-divisible code `C'` (`1 ≤ ℓ`, `LinearMap.proj i ∈ C'`) is
`frobeniusPow F E e`-linear. -/
private lemma frobeniusPow_linear_of_divisible_canon {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {ℓ e : ℕ} (hℓ : 1 ≤ ℓ) (he1 : 1 ≤ e)
    (he_dvd_m : e ∣ Module.finrank F E) {C' : Submodule E ((Fin ℓ → E) →ₗ[F] E)}
    (hdiv : IsDivisibleMvLinPolyCode e (C'.restrictScalars F))
    (hproj : ∀ i : Fin ℓ, (LinearMap.proj (R := F) i : (Fin ℓ → E) →ₗ[F] E) ∈ C')
    (g : (Fin ℓ → E) →ₗ[F] E) (hg : g ∈ C') :
    ∀ c ∈ IntermediateField.frobeniusPow F E e, ∀ x : Fin ℓ → E, g (c • x) = c * g x := by
  classical
  have _ : Finite E := Module.finite_of_finite F
  by_cases he_eq : e = 1
  · subst he_eq; intro c hc x
    rw [IntermediateField.frobeniusPow_one] at hc
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hc
    rw [algebraMap_smul, g.map_smul, Algebra.smul_def]
  have he2 : 2 ≤ e := by omega
  let embed : (Fin ℓ → E) →ₗ[F] (Fin (ℓ + 1) → E) :=
    { toFun := fun x ↦ Fin.snoc x (g x)
      map_add' := fun x y ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
      map_smul' := fun c x ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
  have hembed_inj : Function.Injective embed := fun x y h ↦ funext fun i ↦ by
    simpa [embed, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] using
      congr_fun h (Fin.castSucc i)
  let U : Submodule F (Fin (ℓ + 1) → E) := LinearMap.range embed
  have hUdim : Module.finrank F U = ℓ * Module.finrank F E := by
    rw [LinearMap.finrank_range_of_inj hembed_inj, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let B := LinearMap.dotProductBilinForm E (ℓ + 1)
  have hB_nd := LinearMap.nondegenerate_dotProductBilinForm E (ℓ + 1)
  have hB_refl := LinearMap.isRefl_dotProductBilinForm E (ℓ + 1)
  have hcompat : ∀ c : F, algebraMap F E (RingHom.id F c) = RingHom.id E (algebraMap F E c) :=
    fun _ ↦ rfl
  have htr : Algebra.trace F E ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
    rw [h0, LinearMap.zero_apply] at hx; exact zero_ne_one hx
  let σ := LinearMap.traceComposeSesqForm F B hcompat
  let Udual : Submodule F (Fin (ℓ + 1) → E) := U.orthogonalBilin σ
  have hP_orth_dim : ∀ P : ℙ E (Fin (ℓ + 1) → E),
      Module.finrank E (P.submodule.orthogonalBilin B) = ℓ := fun P ↦ by
    have hcodim := LinearMap.finrank_orthogonalBilin_add_finrank_eq
      Function.surjective_id hB_nd P.submodule
    rw [P.finrank_submodule, Module.finrank_fin_fun] at hcodim; linarith
  have hU_hyper : ∀ H : Submodule E (Fin (ℓ + 1) → E), Module.finrank E H = ℓ →
      e ∣ Module.finrank F ↥(U ⊓ H.restrictScalars F) := by
    intro H hHdim
    have hHperp_dim : Module.finrank E (H.orthogonalBilin B) = 1 := by
      have hcodim := LinearMap.finrank_orthogonalBilin_add_finrank_eq
        Function.surjective_id hB_nd H
      rw [Module.finrank_fin_fun, hHdim] at hcodim; linarith
    have hne : H.orthogonalBilin B ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hHperp_dim; omega
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hspan_v : Submodule.span E {v} = H.orthogonalBilin B :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
        (by rw [finrank_span_singleton hv0, hHperp_dim])
    have hH_eq : H = (Submodule.span E {v}).orthogonalBilin B := by
      rw [hspan_v, orthogonalBilin_orthogonalBilin_eq_self_of_isRefl hB_nd hB_refl H]
    let hv_lin : (Fin ℓ → E) →ₗ[F] E :=
      (∑ i : Fin ℓ, v (Fin.castSucc i) • (LinearMap.proj (R := F) i : (Fin ℓ → E) →ₗ[F] E)) +
        v (Fin.last ℓ) • g
    have hv_lin_mem : hv_lin ∈ C' := C'.add_mem
      (C'.sum_mem fun i _ ↦ C'.smul_mem _ (hproj i)) (C'.smul_mem _ hg)
    have hv_apply : ∀ x : Fin ℓ → E, hv_lin x = B v (embed x) := fun x ↦ by
      simp [hv_lin, B, dotProduct, Fin.sum_univ_castSucc, embed]
    have hmap_ker : (LinearMap.ker hv_lin).map embed = U ⊓ H.restrictScalars F := by
      ext u; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf,
        Submodule.restrictScalars_mem, U]
      constructor
      · rintro ⟨x, hx0, rfl⟩; refine ⟨⟨x, rfl⟩, ?_⟩
        rw [hH_eq, Submodule.mem_orthogonalBilin]; intro w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [B.map_smul, LinearMap.smul_apply, smul_eq_mul, ← hv_apply x, hx0, mul_zero]
      · rintro ⟨⟨x, rfl⟩, huH⟩; rw [hH_eq, Submodule.mem_orthogonalBilin] at huH
        exact ⟨x, (hv_apply x).trans (huH v (Submodule.subset_span rfl)), rfl⟩
    have hker_dim : Module.finrank F ↥(U ⊓ H.restrictScalars F) =
        Module.finrank F (LinearMap.ker hv_lin) := by
      rw [← hmap_ker]
      exact (Submodule.equivMapOfInjective embed hembed_inj _).finrank_eq.symm
    have hnull := mvLinPolyRank_add_finrank_ker hv_lin; rw [Fintype.card_fin] at hnull
    have hsub : Module.finrank F (LinearMap.ker hv_lin) =
        ℓ * Module.finrank F E - mvLinPolyRank hv_lin := by omega
    rw [hker_dim, hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right he_dvd_m ℓ)
      (isDivisibleMvLinPolyCode_iff.mp hdiv hv_lin hv_lin_mem)
  have hUdual_pt : ∀ P : ℙ E (Fin (ℓ + 1) → E),
      e ∣ Projectivization.linearSetWeight E Udual P := by
    intro P; let W := P.submodule.orthogonalBilin B; have hWdim := hP_orth_dim P
    have hdual := finrank_inf_traceDual_orthogonal hcompat htr Function.surjective_id
      Function.surjective_id hB_nd U W
    change Module.finrank F ↥(Udual ⊓ (W.orthogonalBilin B).restrictScalars F) +
        Module.finrank F U + Module.finrank F (W.restrictScalars F) =
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + Module.finrank F (Fin (ℓ + 1) → E) at hdual
    rw [orthogonalBilin_orthogonalBilin_eq_self_of_isRefl hB_nd hB_refl P.submodule, hUdim,
      finrank_restrictScalars_eq_mul, hWdim, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hdual
    have hplus : Projectivization.linearSetWeight E Udual P + (ℓ - 1) * Module.finrank F E =
        Module.finrank F ↥(U ⊓ W.restrictScalars F) := by
      rw [Projectivization.linearSetWeight_def, inf_comm]
      have h1 : (ℓ - 1) * Module.finrank F E + (ℓ + 1) * Module.finrank F E =
          ℓ * Module.finrank F E + ℓ * Module.finrank F E := by
        rw [← Nat.add_mul, show ℓ - 1 + (ℓ + 1) = ℓ + ℓ by omega, Nat.add_mul]
      linarith
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right he_dvd_m _)).mp (hplus ▸ hU_hyper W hWdim)
  have hUdual_hyper : ∀ H : Submodule E (Fin (ℓ + 1) → E), Module.finrank E H = ℓ →
      e ∣ Module.finrank F ↥(Udual ⊓ H.restrictScalars F) := by
    intro H _; let UH : Submodule F (Fin (ℓ + 1) → E) := Udual ⊓ H.restrictScalars F
    have _ : Finite (Fin (ℓ + 1) → E) := Module.finite_of_finite E
    let _ : Fintype (Projectivization.linearSet E UH) := Fintype.ofFinite _
    have hsum := Projectivization.sum_pow_linearSetWeight_sub_one (E := E) UH
    have hterm_dvd : ∀ P ∈ (Projectivization.linearSet E UH).toFinset,
        Nat.card F ^ e - 1 ∣ Nat.card F ^ Projectivization.linearSetWeight E UH P - 1 := by
      intro P hP
      have hPH : P.submodule ≤ H := by
        obtain ⟨z, ⟨hzP, _, hzH⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (Projectivization.mem_linearSet_iff_inf_ne_bot.mp (Set.mem_toFinset.mp hP))
        have hspan : Submodule.span E {z} = P.submodule := Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzP))
          (by rw [finrank_span_singleton hz0, P.finrank_submodule])
        rw [← hspan, Submodule.span_le, Set.singleton_subset_iff]; exact hzH
      have hsub :
          (P.submodule.restrictScalars F) ⊓ UH = (P.submodule.restrictScalars F) ⊓ Udual := by
        ext x; simp only [UH, Submodule.mem_inf, Submodule.restrictScalars_mem]
        exact ⟨fun ⟨hxP, hxU, _⟩ ↦ ⟨hxP, hxU⟩, fun ⟨hxP, hxU⟩ ↦ ⟨hxP, hxU, hPH hxP⟩⟩
      have hw_eq : Projectivization.linearSetWeight E UH P =
          Projectivization.linearSetWeight E Udual P := by
        rw [Projectivization.linearSetWeight_def, Projectivization.linearSetWeight_def, hsub]
      obtain ⟨t, ht⟩ := hw_eq ▸ hUdual_pt P
      rw [ht, pow_mul]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F ^ e) 1 t
    exact dvd_of_pow_sub_one_dvd_pow_sub_one Finite.one_lt_card he1
      (hsum ▸ Finset.dvd_sum hterm_dvd)
  have hU_pt : ∀ P ∈ Projectivization.linearSet E U,
      e ∣ Projectivization.linearSetWeight E U P := by
    intro P _; let H := P.submodule.orthogonalBilin B
    have hdual := finrank_inf_traceDual_orthogonal hcompat htr Function.surjective_id
      Function.surjective_id hB_nd U P.submodule
    change Module.finrank F ↥(Udual ⊓ H.restrictScalars F) + Module.finrank F U +
        Module.finrank F (P.submodule.restrictScalars F) =
      Module.finrank F ↥(U ⊓ P.submodule.restrictScalars F) +
        Module.finrank F (Fin (ℓ + 1) → E) at hdual
    rw [hUdim, finrank_restrictScalars_eq_mul, P.finrank_submodule, one_mul,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hdual
    have heq : Projectivization.linearSetWeight E U P =
        Module.finrank F ↥(Udual ⊓ H.restrictScalars F) := by
      rw [Projectivization.linearSetWeight_def, inf_comm]
      have : ℓ * Module.finrank F E + Module.finrank F E = (ℓ + 1) * Module.finrank F E := by
        rw [Nat.add_mul, one_mul]
      linarith
    rw [heq]; exact hUdual_hyper H (hP_orth_dim P)
  have hD_bound : 2 * (Projectivization.linearSet E U).ncard <
      (Nat.card E + 3) * Nat.card E ^ (Module.finrank E (Fin (ℓ + 1) → E) - 2) +
        2 * Projectivization.qSum (Nat.card E) (Module.finrank E (Fin (ℓ + 1) → E) - 2) := by
    have _ : Finite (Fin (ℓ + 1) → E) := Module.finite_of_finite E
    let _ : Fintype (Projectivization.linearSet E U) := Fintype.ofFinite _
    have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hq_ge : 3 ≤ Nat.card F ^ e - 1 := by
      have : 4 ≤ Nat.card F ^ e := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ Nat.card F ^ 2 := Nat.pow_le_pow_left hq2 2
        _ ≤ Nat.card F ^ e := Nat.pow_le_pow_right (by omega) he2
      omega
    have hmul_le : 3 * (Projectivization.linearSet E U).ncard ≤ Nat.card E ^ ℓ - 1 := by
      rw [Set.ncard_eq_toFinset_card' (Projectivization.linearSet E U)]
      calc 3 * (Projectivization.linearSet E U).toFinset.card
          = ∑ _ ∈ (Projectivization.linearSet E U).toFinset, 3 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ P ∈ (Projectivization.linearSet E U).toFinset,
              (Nat.card F ^ Projectivization.linearSetWeight E U P - 1) := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            have hmem := Set.mem_toFinset.mp hP
            have hpos := (Projectivization.linearSetWeight_pos_iff_mem_linearSet U P).mpr hmem
            have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ Nat.card F)
              (Nat.le_of_dvd hpos (hU_pt P hmem))
            exact hq_ge.trans (Nat.sub_le_sub_right hpow 1)
        _ = Nat.card F ^ Module.finrank F U - 1 :=
            Projectivization.sum_pow_linearSetWeight_sub_one (E := E) U
        _ = Nat.card E ^ ℓ - 1 := by
            rw [hUdim, mul_comm, pow_mul, Module.natCard_eq_pow_finrank (K := F) (V := E)]
    have hE1 : 1 ≤ Nat.card E := by have := Finite.one_lt_card (α := E); omega
    have hE_prev : 1 ≤ Nat.card E ^ (ℓ - 1) := Nat.one_le_pow _ _ hE1
    rw [Module.finrank_fin_fun, show ℓ + 1 - 2 = ℓ - 1 by omega]
    calc 2 * (Projectivization.linearSet E U).ncard
        ≤ 3 * (Projectivization.linearSet E U).ncard := by omega
      _ ≤ Nat.card E ^ ℓ - 1 := hmul_le
      _ < Nat.card E ^ ℓ := Nat.sub_lt (Nat.one_le_pow _ _ hE1) zero_lt_one
      _ = Nat.card E * Nat.card E ^ (ℓ - 1) := by
          conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one]
      _ ≤ (Nat.card E + 3) * Nat.card E ^ (ℓ - 1) +
            2 * Projectivization.qSum (Nat.card E) (ℓ - 1) := by nlinarith
  have hU_lin := (storme_sziklai_isLinearOver_frobeniusPow_of_two_le
    (by rw [Module.finrank_fin_fun]; omega)
    (by rw [hUdim, Module.finrank_fin_fun, Nat.add_sub_cancel])
    hD_bound he2 hU_pt).2
  intro c hc x
  obtain ⟨y, hy⟩ := hU_lin c hc (embed x) ⟨x, rfl⟩
  have hyx : y = c • x := funext fun i ↦ by
    simpa [embed, Fin.snoc_castSucc] using congr_fun hy (Fin.castSucc i)
  simpa [embed, Fin.snoc_last, hyx] using congr_fun hy (Fin.last ℓ)

end Helpers

/-! ### 2. Theorem 4.11 (`nonSquare_linPoly_eDivisible_frobPow`) -/

section Theorem411

/-- **Theorem 4.11** (`main.tex:678-710`, unconditional on `q`): let `E / F` be a finite
extension of finite fields, and let `C = Submodule.span E (Set.range f) ≤ ((Fin ℓ → E) →ₗ[F] E)`
be a `k`-dimensional `e`-divisible `E`-linear multivariate linearized polynomial code whose
generators have trivial common kernel `⨅ i, LinearMap.ker (f i) = ⊥`. Then `C` is equivalent via
`mvPrecompEquiv φ.symm` to `C'` containing all coordinate projections `LinearMap.proj i`, and
every `h ∈ C'` is linear over `IntermediateField.frobeniusPow F E e` (with `1 ≤ e` and
`e ∣ Module.finrank F E` whenever `1 ≤ ℓ`). -/
theorem nonSquare_linPoly_eDivisible_frobPow {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {ℓ k e : ℕ}
    (f : Fin k → ((Fin ℓ → E) →ₗ[F] E)) {C : Submodule E ((Fin ℓ → E) →ₗ[F] E)}
    (hspan : C = Submodule.span E (Set.range f)) (hdim : Module.finrank E C = k)
    (hker : ⨅ i : Fin k, LinearMap.ker (f i) = ⊥)
    (hdiv : IsDivisibleMvLinPolyCode e (C.restrictScalars F)) :
    ∃ φ : (Fin ℓ → E) ≃ₗ[F] (Fin ℓ → E),
      let C' : Submodule E ((Fin ℓ → E) →ₗ[F] E) := C.map (mvPrecompEquiv φ.symm).toLinearMap
      (1 ≤ ℓ → 1 ≤ e ∧ e ∣ Module.finrank F E) ∧
      AreEquivMvLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) ∧
      Module.finrank E C' = k ∧
      (∀ i : Fin ℓ, (LinearMap.proj (R := F) i : (Fin ℓ → E) →ₗ[F] E) ∈ C') ∧
      (∃ g : Fin k → ((Fin ℓ → E) →ₗ[F] E),
        LinearIndependent E g ∧ C' = Submodule.span E (Set.range g) ∧
        ∀ (i : Fin ℓ) (hℓk : ℓ ≤ k), g (Fin.castLE hℓk i) = LinearMap.proj (R := F) i) ∧
      ∀ h ∈ C', ∀ c ∈ IntermediateField.frobeniusPow F E e,
        ∀ x : Fin ℓ → E, h (c • x) = c * h x := by
  have hℓk : ℓ ≤ k := le_of_iInf_ker_eq_bot f hker
  obtain ⟨φ, hequiv, hdimC', hproj, g, hg_li, hg_span, hg_proj⟩ :=
    mvLinPoly_canonical_form_le f hspan hdim hℓk hker
  have h1e_dvd : 1 ≤ ℓ → 1 ≤ e ∧ e ∣ Module.finrank F E := fun hℓ ↦ by
    have hdivC' := (AreEquivMvLinPolyCodes.isDivisibleMvLinPolyCode_iff hequiv).mp hdiv
    have hrange0 : LinearMap.range (LinearMap.proj (R := F) (⟨0, hℓ⟩ : Fin ℓ) :
        (Fin ℓ → E) →ₗ[F] E) = ⊤ := eq_top_iff.mpr fun y _ ↦ ⟨fun _ ↦ y, rfl⟩
    have hedvd : e ∣ Module.finrank F E := by
      have hr := isDivisibleMvLinPolyCode_iff.mp hdivC' _ (hproj ⟨0, hℓ⟩)
      rwa [mvLinPolyRank_apply, hrange0, finrank_top] at hr
    have hm_pos : 0 < Module.finrank F E := Module.finrank_pos
    exact ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hedvd; omega, hedvd⟩
  refine ⟨φ, h1e_dvd, hequiv, hdimC', hproj, ⟨g, hg_li, hg_span, fun i _ ↦ hg_proj i⟩, ?_⟩
  intro h hhC' c hc x
  by_cases hℓ : 1 ≤ ℓ
  · obtain ⟨he1, hedvd⟩ := h1e_dvd hℓ
    exact frobeniusPow_linear_of_divisible_canon hℓ he1 hedvd
      ((AreEquivMvLinPolyCodes.isDivisibleMvLinPolyCode_iff hequiv).mp hdiv) hproj h hhC' c hc x
  · obtain rfl : ℓ = 0 := by omega
    rw [Subsingleton.elim x 0, smul_zero, map_zero, mul_zero]

/-- **Theorem 4.11 (`q > 2` variant matching `main.tex:678`)**: specialization of
`nonSquare_linPoly_eDivisible_frobPow` with `(hq2 : 2 < Nat.card F)`. -/
theorem nonSquare_linPoly_eDivisible_frobPow_gt_two {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {ℓ k e : ℕ} (_hq2 : 2 < Nat.card F)
    (f : Fin k → ((Fin ℓ → E) →ₗ[F] E)) {C : Submodule E ((Fin ℓ → E) →ₗ[F] E)}
    (hspan : C = Submodule.span E (Set.range f)) (hdim : Module.finrank E C = k)
    (hker : ⨅ i : Fin k, LinearMap.ker (f i) = ⊥)
    (hdiv : IsDivisibleMvLinPolyCode e (C.restrictScalars F)) :
    ∃ φ : (Fin ℓ → E) ≃ₗ[F] (Fin ℓ → E),
      let C' : Submodule E ((Fin ℓ → E) →ₗ[F] E) := C.map (mvPrecompEquiv φ.symm).toLinearMap
      (1 ≤ ℓ → 1 ≤ e ∧ e ∣ Module.finrank F E) ∧
      AreEquivMvLinPolyCodes (C.restrictScalars F) (C'.restrictScalars F) ∧
      Module.finrank E C' = k ∧
      (∀ i : Fin ℓ, (LinearMap.proj (R := F) i : (Fin ℓ → E) →ₗ[F] E) ∈ C') ∧
      (∃ g : Fin k → ((Fin ℓ → E) →ₗ[F] E),
        LinearIndependent E g ∧ C' = Submodule.span E (Set.range g) ∧
        ∀ (i : Fin ℓ) (hℓk : ℓ ≤ k), g (Fin.castLE hℓk i) = LinearMap.proj (R := F) i) ∧
      ∀ h ∈ C', ∀ c ∈ IntermediateField.frobeniusPow F E e,
        ∀ x : Fin ℓ → E, h (c • x) = c * h x :=
  nonSquare_linPoly_eDivisible_frobPow f hspan hdim hker hdiv

end Theorem411

/-! ### 3. Corollary 4.12 -/

section Corollary412

/-- **Corollary 4.12 (Direct Equality Form)** (`\label{cor:matrixmlmFqe}`, `main.tex:714-716`):
let `E / F` and `K / F` be extensions over a finite field `F` with `m = Module.finrank F E`,
`e = Module.finrank F K`, and `1 ≤ ℓ`, and let `C : Submodule F (Matrix (Fin m) (Fin (ℓ * m)) F)`
be an `E`-linear matrix rank metric code whose matrices have trivial common kernel. Then `C` is
`e`-divisible if and only if `C` directly arises from a rank metric code over `K`. -/
theorem nonSquare_matrixCode_divisible_iff_arisesFromExtension_direct
    {F E K : Type*} [Field F] [Finite F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    {m ℓ e : ℕ} (hm : m = Module.finrank F E) (he : e = Module.finrank F K) (hℓ : 1 ≤ ℓ)
    {C : Submodule F (Matrix (Fin m) (Fin (ℓ * m)) F)}
    (hlin : IsFqMLinearMatrixCode E C)
    (hker : ⨅ A ∈ C, LinearMap.ker (Matrix.mulVecLin A) = ⊥) :
    IsDivisibleMatrixCode e C ↔ ArisesFromExtensionMatrixCode K C := by
  subst hm; subst he
  refine ⟨fun hdiv ↦ ?_, fun har ↦ (arisesFromExtensionMatrixCode_dvd_and_divisible har).2.2⟩
  classical
  have hm_pos : 0 < Module.finrank F E := by
    by_contra h0; have hm0 : Module.finrank F E = 0 := by omega
    obtain ⟨R, _, ⟨eR⟩⟩ := isFqMLinearMatrixCode_iff.mp hlin
    let _ : Nontrivial R := eR.symm.injective.nontrivial
    let _ : IsEmpty (Fin (Module.finrank F E)) := ⟨fun i ↦ Fin.elim0 (hm0 ▸ i)⟩
    obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne R; exact hr (Subtype.ext (Subsingleton.elim r₁.1 r₂.1))
  let _ : FiniteDimensional F E := Module.finite_of_finrank_pos hm_pos
  let _ : Finite E := Module.finite_of_finite F
  let b : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
  let idxℓ : (Σ _ : Fin ℓ, Fin (Module.finrank F E)) ≃ Fin (ℓ * Module.finrank F E) :=
    (Equiv.sigmaEquivProd (Fin ℓ) (Fin (Module.finrank F E))).trans finProdFinEquiv
  let bℓ : Module.Basis (Fin (ℓ * Module.finrank F E)) F (Fin ℓ → E) :=
    (Pi.basis (fun _ : Fin ℓ ↦ b)).reindex idxℓ
  let toMat : ((Fin ℓ → E) →ₗ[F] E) ≃ₗ[F]
      Matrix (Fin (Module.finrank F E)) (Fin (ℓ * Module.finrank F E)) F :=
    LinearMap.toMatrix bℓ b
  have hmat_eq : ∀ f : (Fin ℓ → E) →ₗ[F] E,
      RankMetric.basisCoordMatrixLinearEquiv b (mvEvalBasisEquiv bℓ f) = toMat f := fun f ↦
    (RankMetric.basisCoordMatrixLinearEquiv_apply b _).trans
      (basisCoordMatrix_mvEvalBasisEquiv b bℓ f)
  have hrank_toMat : ∀ f : (Fin ℓ → E) →ₗ[F] E, (toMat f).rank = mvLinPolyRank f := fun f ↦ by
    rw [← basisCoordMatrix_mvEvalBasisEquiv b bℓ f, RankMetric.rank_basisCoordMatrix,
      vectorRankWeight_mvEvalBasisEquiv]
  obtain ⟨H, C'_mat, C_vec, hC'_map, hequiv_mat, hC'_eq, _⟩ :=
    exists_equiv_preimage_basisCoordMatrix_submodule b hlin
  let C_lp' : Submodule E ((Fin ℓ → E) →ₗ[F] E) :=
    C_vec.comap (mvEvalBasisEquiv bℓ).toLinearMap
  have hC'_mat_eq : C'_mat = (C_lp'.restrictScalars F).map toMat.toLinearMap := by
    ext M; simp only [Submodule.mem_map, Submodule.restrictScalars_mem, C_lp',
      Submodule.mem_comap]
    constructor
    · intro hM; rw [hC'_eq] at hM; obtain ⟨v, hv, rfl⟩ := hM
      refine ⟨(mvEvalBasisEquiv bℓ).symm v, by simpa using hv, ?_⟩
      simpa [LinearEquiv.apply_symm_apply] using (hmat_eq ((mvEvalBasisEquiv bℓ).symm v)).symm
    · rintro ⟨f, hf, rfl⟩; rw [hC'_eq]; exact ⟨mvEvalBasisEquiv bℓ f, hf, hmat_eq f⟩
  have hdiv_lp' : IsDivisibleMvLinPolyCode (Module.finrank F K) (C_lp'.restrictScalars F) := by
    rw [isDivisibleMvLinPolyCode_iff]; intro f hf; rw [← hrank_toMat f]
    exact isDivisibleMatrixCode_iff.mp (hequiv_mat.isDivisibleMatrixCode_iff.mp hdiv)
      (toMat f) (hC'_mat_eq ▸ ⟨f, hf, rfl⟩)
  let k := Module.finrank E C_lp'
  let bC : Module.Basis (Fin k) E C_lp' := Module.finBasis E C_lp'
  let f : Fin k → ((Fin ℓ → E) →ₗ[F] E) := fun i ↦ (bC i).1
  have hspan_lp' : C_lp' = Submodule.span E (Set.range f) := by
    refine le_antisymm (fun h hh ↦ ?_)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (bC i).2))
    have htop : (⟨h, hh⟩ : C_lp') ∈ (⊤ : Submodule E C_lp') := trivial
    rw [← bC.span_eq, Submodule.mem_span_range_iff_exists_fun] at htop; obtain ⟨c, hc⟩ := htop
    rw [show h = ∑ i : Fin k, c i • f i by simpa [f] using congrArg Subtype.val hc.symm]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hker_lp' : ⨅ i : Fin k, LinearMap.ker (f i) = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_iInf] at hx
    have hx_all : ∀ h ∈ C_lp', h x = 0 := fun h hh ↦ by
      rw [hspan_lp'] at hh; induction hh using Submodule.span_induction with
      | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact hx i
      | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h₁ => simp [h₁]
    let v : Fin (ℓ * Module.finrank F E) → F := bℓ.equivFun x
    have hv_ker : v ∈ ⨅ A ∈ C, LinearMap.ker (Matrix.mulVecLin A) := by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]; intro A hAC
      have hAC'_mem : (H⁻¹).1 * A ∈ C'_mat := by rw [hC'_map]; exact ⟨A, hAC, rfl⟩
      rw [hC'_mat_eq] at hAC'_mem; obtain ⟨h, hh, hM⟩ := hAC'_mem
      have hmul0 : (H⁻¹).1 *ᵥ (A *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hM]
        change LinearMap.toMatrix bℓ b h *ᵥ ⇑(bℓ.repr x) = 0
        rw [LinearMap.toMatrix_mulVec_repr bℓ b h, hx_all h hh, map_zero]; rfl
      calc A *ᵥ v = 1 *ᵥ (A *ᵥ v) := (Matrix.one_mulVec _).symm
        _ = (H.1 * (H⁻¹).1) *ᵥ (A *ᵥ v) := by rw [Units.mul_inv]
        _ = H.1 *ᵥ ((H⁻¹).1 *ᵥ (A *ᵥ v)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    rw [hker, Submodule.mem_bot] at hv_ker
    exact bℓ.equivFun.injective (hv_ker.trans (map_zero bℓ.equivFun).symm)
  obtain ⟨φ, h1e_dvd, _, _, _, _, hlin_C_lp''⟩ :=
    nonSquare_linPoly_eDivisible_frobPow f hspan_lp' rfl hker_lp' hdiv_lp'
  obtain ⟨he_pos, he_dvd_m⟩ := h1e_dvd hℓ
  let _ : FiniteDimensional F K := Module.finite_of_finrank_pos he_pos
  let _ : Finite K := Module.finite_of_finite F
  let C_lp'' : Submodule E ((Fin ℓ → E) →ₗ[F] E) :=
    C_lp'.map (mvPrecompEquiv φ.symm).toLinearMap
  let K₀ : IntermediateField F E := IntermediateField.frobeniusPow F E (Module.finrank F K)
  have hfinK₀ : Module.finrank F K₀ = Module.finrank F K :=
    IntermediateField.finrank_frobeniusPow_of_dvd he_dvd_m
  obtain ⟨ψ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := F) (K := K) (L := K₀) (by rw [hfinK₀])
  let _ : Fintype K := Fintype.ofFinite K; let _ : Fintype K₀ := Fintype.ofFinite K₀
  have hcard : Fintype.card K = Fintype.card K₀ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := K),
      Module.natCard_eq_pow_finrank (K := F) (V := K₀), hfinK₀]
  let eK : K ≃ₐ[F] K₀ := AlgEquiv.ofBijective ψ
    ⟨ψ.injective, (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨ψ.injective, hcard⟩ |>.2⟩
  let ι : K →+* E := K₀.val.toRingHom.comp eK.toRingHom
  let _ : Algebra K E := RingHom.toAlgebra ι
  let _ : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap F E c = K₀.val (eK (algebraMap F K c)); rw [eK.commutes]; rfl
  obtain ⟨m₀, hm₀⟩ := he_dvd_m
  have hfinKE : Module.finrank K E = m₀ :=
    Nat.eq_of_mul_eq_mul_left he_pos ((Module.finrank_mul_finrank F K E).trans hm₀)
  let bK : Module.Basis (Fin m₀) K E := Module.finBasisOfFinrankEq K E hfinKE
  let bKℓ : Module.Basis (Fin (ℓ * m₀)) K (Fin ℓ → E) := (Pi.basis (fun _ : Fin ℓ ↦ bK)).reindex
    ((Equiv.sigmaEquivProd (Fin ℓ) (Fin m₀)).trans finProdFinEquiv)
  let bK_cod : Module.Basis (Fin (Module.finrank F E)) F (Fin m₀ → K) :=
    b.map (bK.equivFun.restrictScalars F)
  let bK_dom : Module.Basis (Fin (ℓ * Module.finrank F E)) F (Fin (ℓ * m₀) → K) :=
    bℓ.map (bKℓ.equivFun.restrictScalars F)
  let C_K_lin : Submodule K ((Fin ℓ → E) →ₗ[K] E) :=
    { carrier := {hK : (Fin ℓ → E) →ₗ[K] E | hK.restrictScalars F ∈ C_lp''}
      add_mem' := C_lp''.add_mem, zero_mem' := C_lp''.zero_mem
      smul_mem' := fun k {hK} hhK ↦ by
        have hsmul : (k • hK).restrictScalars F = (ι k) • hK.restrictScalars F :=
          LinearMap.ext fun _ ↦ rfl
        change (k • hK).restrictScalars F ∈ C_lp''; rw [hsmul]; exact C_lp''.smul_mem (ι k) hhK }
  let toMatK : ((Fin ℓ → E) →ₗ[K] E) ≃ₗ[K] Matrix (Fin m₀) (Fin (ℓ * m₀)) K :=
    LinearMap.toMatrix bKℓ bK
  let C_K : Submodule K (Matrix (Fin m₀) (Fin (ℓ * m₀)) K) := C_K_lin.map toMatK.toLinearMap
  have h_embed_eq : ∀ hK : (Fin ℓ → E) →ₗ[K] E,
      embedMatrix bK_dom bK_cod (toMatK hK) = toMat (hK.restrictScalars F) := fun hK ↦ by
    have hmulVec : ∀ v : Fin (ℓ * Module.finrank F E) → F,
        embedMatrix bK_dom bK_cod (toMatK hK) *ᵥ v = toMat (hK.restrictScalars F) *ᵥ v := by
      intro v; let x : Fin ℓ → E := bℓ.equivFun.symm v
      have hv_bℓ : v = ⇑(bℓ.repr x) := (bℓ.equivFun.apply_symm_apply v).symm
      have hv_bK : v = ⇑(bK_dom.repr (bKℓ.equivFun x)) := by rw [hv_bℓ]; ext i; simp [bK_dom]
      have hLHS : embedMatrix bK_dom bK_cod (toMatK hK) *ᵥ v =
          bK_cod.equivFun (bK.equivFun (hK x)) := by
        rw [embedMatrix_def, hv_bK, LinearMap.toMatrix_mulVec_repr]
        change bK_cod.equivFun (toMatK hK *ᵥ ⇑(bKℓ.repr x)) = _
        rw [LinearMap.toMatrix_mulVec_repr]; rfl
      have hRHS : toMat (hK.restrictScalars F) *ᵥ v = b.equivFun (hK x) := by
        rw [hv_bℓ]; exact LinearMap.toMatrix_mulVec_repr bℓ b (hK.restrictScalars F) x
      rw [hLHS, hRHS]; ext i; simp [bK_cod]
    ext i j; simpa [Matrix.mulVec] using congr_fun (hmulVec (Pi.single j 1)) i
  let C_mat'' : Submodule F (Matrix (Fin (Module.finrank F E))
      (Fin (ℓ * Module.finrank F E)) F) :=
    (C_lp''.restrictScalars F).map toMat.toLinearMap
  have hC_mat''_ar : ArisesFromExtensionMatrixCode K C_mat'' := by
    rw [arisesFromExtensionMatrixCode_iff]; refine ⟨m₀, ℓ * m₀, bK_dom, bK_cod, C_K, ?_⟩
    ext M; simp only [C_mat'', mem_embedMatrixCode_iff, C_K, Submodule.mem_map,
      Submodule.restrictScalars_mem]
    refine ⟨?_, fun ⟨_, ⟨hK, hhK, rfl⟩, hM⟩ ↦
      hM ▸ ⟨hK.restrictScalars F, hhK, (h_embed_eq hK).symm⟩⟩
    rintro ⟨h, hh, rfl⟩; have hh_lin := hlin_C_lp'' h hh
    let hK : (Fin ℓ → E) →ₗ[K] E :=
      { toFun := h, map_add' := h.map_add
        map_smul' := fun k x ↦ hh_lin (ι k) (by change K₀.val (eK k) ∈ K₀; exact (eK k).2) x }
    exact ⟨toMatK hK, ⟨hK, hh, rfl⟩, h_embed_eq hK⟩
  let toMatℓ := LinearMap.toMatrixAlgEquiv bℓ
  let Φmat := toMatℓ φ.toLinearMap; let Φinv := toMatℓ φ.symm.toLinearMap
  have hΦΦ : Φmat * Φinv = 1 := by
    rw [← map_mul, show φ.toLinearMap * φ.symm.toLinearMap = 1 from by ext x; simp, map_one]
  have hΦΦ' : Φinv * Φmat = 1 := by
    rw [← map_mul, show φ.symm.toLinearMap * φ.toLinearMap = 1 from by ext x; simp, map_one]
  let Φinv_gl : Matrix.GeneralLinearGroup (Fin (ℓ * Module.finrank F E)) F :=
    ⟨Φinv, Φmat, hΦΦ', hΦΦ⟩
  have hcomp_φ : ∀ (h' : (Fin ℓ → E) →ₗ[F] E) (ψ : (Fin ℓ → E) →ₗ[F] (Fin ℓ → E)),
      toMat (h'.comp ψ) = toMat h' * toMatℓ ψ := fun h' ψ ↦
    LinearMap.toMatrix_comp bℓ bℓ b h' ψ
  have hcancel : ∀ M : Matrix (Fin (Module.finrank F E)) (Fin (ℓ * Module.finrank F E)) F,
      H.1 * ((H⁻¹).1 * M * Φmat) * Φinv = M := fun M ↦ by
    simp only [Matrix.mul_assoc]; rw [hΦΦ, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul]
  have hC_map_eq : C = C_mat''.map
      ({ toFun := fun B ↦ H.1 * B * Φinv_gl.1
         map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c A ↦ by simp } :
        Matrix (Fin (Module.finrank F E)) (Fin (ℓ * Module.finrank F E)) F →ₗ[F]
        Matrix (Fin (Module.finrank F E)) (Fin (ℓ * Module.finrank F E)) F) := by
    ext A; simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk, C_mat'',
      Submodule.restrictScalars_mem]
    constructor
    · intro hAC
      have hAC'_mem : (H⁻¹).1 * A ∈ C'_mat := by rw [hC'_map]; exact ⟨A, hAC, rfl⟩
      rw [hC'_mat_eq] at hAC'_mem; obtain ⟨h', hh', hM'⟩ := hAC'_mem
      refine ⟨toMat (mvPrecompEquiv φ.symm h'), ⟨_, ⟨h', hh', rfl⟩, rfl⟩, ?_⟩
      change H.1 * toMat (mvPrecompEquiv φ.symm h') * Φinv = A
      rw [mvPrecompEquiv_apply, LinearEquiv.symm_symm, hcomp_φ,
        show toMat h' = (H⁻¹).1 * A from hM', hcancel]
    · rintro ⟨_, ⟨h, ⟨h', hh', rfl⟩, rfl⟩, rfl⟩
      have hM' : toMat h' ∈ C'_mat := by rw [hC'_mat_eq]; exact ⟨h', hh', rfl⟩
      rw [hC'_map] at hM'; obtain ⟨A, hAC, hA_eq⟩ := hM'
      change H.1 * toMat (mvPrecompEquiv φ.symm h') * Φinv ∈ C
      rw [mvPrecompEquiv_apply, LinearEquiv.symm_symm, hcomp_φ,
        show toMat h' = (H⁻¹).1 * A from hA_eq.symm, hcancel]
      exact hAC
  rw [hC_map_eq]; exact arisesFromExtensionMatrixCode_mul_equiv H Φinv_gl hC_mat''_ar

/-- **Corollary 4.12** (`\label{cor:matrixmlmFqe}`, `main.tex:714-716`): let `E / F` and `K / F`
be extensions over a finite field `F` with `m = Module.finrank F E`, `e = Module.finrank F K`, and
`1 ≤ ℓ`, and let `C : Submodule F (Matrix (Fin m) (Fin (ℓ * m)) F)` be an `E`-linear matrix rank
metric code whose matrices have trivial common kernel. Then `C` is `e`-divisible if and only if
`C` is equivalent to a matrix code `C'` arising from a rank metric code over `K`. -/
theorem nonSquare_matrixCode_divisible_iff_arisesFromExtension
    {F E K : Type*} [Field F] [Finite F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    {m ℓ e : ℕ} (hm : m = Module.finrank F E) (he : e = Module.finrank F K) (hℓ : 1 ≤ ℓ)
    {C : Submodule F (Matrix (Fin m) (Fin (ℓ * m)) F)}
    (hlin : IsFqMLinearMatrixCode E C)
    (hker : ⨅ A ∈ C, LinearMap.ker (Matrix.mulVecLin A) = ⊥) :
    IsDivisibleMatrixCode e C ↔
      ∃ C' : Submodule F (Matrix (Fin m) (Fin (ℓ * m)) F),
        AreEquivMatrixCodes C C' ∧ ArisesFromExtensionMatrixCode K C' := by
  refine ⟨fun hdiv ↦ ⟨C, areEquivMatrixCodes_refl C,
    (nonSquare_matrixCode_divisible_iff_arisesFromExtension_direct
      hm he hℓ hlin hker).mp hdiv⟩, ?_⟩
  rintro ⟨C', hequiv, har⟩
  exact hequiv.isDivisibleMatrixCode_iff.mpr
    (he ▸ (arisesFromExtensionMatrixCode_dvd_and_divisible har).2.2)

end Corollary412

end Papers.arxiv_2211_08180
