module

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.NumberTheory.Cyclotomic.PrimaryPart
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn

import TauCeti.Probability.Distributions.Uniform.Permutation

/-!
# Cycle Orbits, Total Cycle Count, Uniform Permutation Measure, and Marginals

Foundational algebraic and measure-theoretic API for a uniformly distributed random permutation
$\sigma \in \mathfrak{S}_\alpha = \mathrm{Perm}(\alpha)$ on a finite type $\alpha$:

1. **Cycle-length algebra**: invariance of `Equiv.Perm.cycleLength` under inversion, conjugation,
   application, and `SameCycle`, together with its minimal-period characterization.
2. **Orbit cycles, total cycle count, and Cauchy's reciprocal sum**: canonical definitions
   `Equiv.Perm.cycleOrbit` and `Equiv.Perm.totalCycleCount`, orbit-cardinality and quotient-card
   identities, decomposition `totalCycleCount = cycleType.card + fixedPointCount`, and Cauchy's
   reciprocal cycle-length sum identity over $\mathbb{Q}$ and $\mathbb{R}$.
3. **Uniform permutation measure**: `Equiv.Perm.uniformMeasure` as `uniformOn Set.univ`,
   probability-measure instance, singleton/finset/event real masses, integrability, and Bochner
   integral averaging over `Perm α`.
4. **Group symmetries and tuple marginals**: translation, inversion, and conjugation invariance of
   `Equiv.Perm.uniformMeasure`, finset and single-point pushforwards, and exact $k$-tuple,
   single-point, and distinct-pair marginal laws.

## Main declarations

- `Equiv.Perm.one_le_cycleLength`, `Equiv.Perm.cycleLength_eq_one_iff`,
  `Equiv.Perm.cycleLength_eq_iff`, `Equiv.Perm.SameCycle.cycleLength_eq`.
- `Equiv.Perm.cycleOrbit`, `Equiv.Perm.card_cycleOrbit`, `Equiv.Perm.totalCycleCount`,
  `Equiv.Perm.natCard_quotient_sameCycle`,
  `Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount`,
  `Equiv.Perm.sum_inv_cycleLength_rat_eq_totalCycleCount`,
  `Equiv.Perm.sum_inv_cycleLength_eq_totalCycleCount`.
- `Equiv.Perm.uniformMeasure`, `Equiv.Perm.instIsProbabilityMeasureUniformMeasure`,
  `Equiv.Perm.uniformMeasure_singleton`, `Equiv.Perm.uniformMeasure_real_finset`,
  `Equiv.Perm.uniformMeasure_real_setOf`, `Equiv.Perm.integrable_uniformMeasure`,
  `Equiv.Perm.integral_uniformMeasure`.
- `Equiv.Perm.map_mulRight_uniformMeasure`, `Equiv.Perm.map_mulLeft_uniformMeasure`,
  `Equiv.Perm.map_inv_uniformMeasure`, `Equiv.Perm.map_conj_uniformMeasure`,
  `Equiv.Perm.map_finset_uniformMeasure`, `Equiv.Perm.map_apply_uniformMeasure`,
  `Equiv.Perm.card_filter_eqOn_finset`, `Equiv.Perm.uniformMeasure_real_eqOn_finset`,
  `Equiv.Perm.uniformMeasure_real_eqOn_finset_eq_inv_descFactorial`,
  `Equiv.Perm.uniformMeasure_real_apply_eq`, `Equiv.Perm.uniformMeasure_real_apply_pair_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Equiv.Perm

section CycleLengthAlgebra

variable {α : Type*}

private lemma eq_of_dvd_iff_dvd {a b : ℕ} (h : ∀ m : ℕ, a ∣ m ↔ b ∣ m) : a = b :=
  Nat.dvd_antisymm ((h b).mpr dvd_rfl) ((h a).mp dvd_rfl)

/-- On a finite type $\alpha$, every $x \in \alpha$ has cycle length at least $1$ under $\sigma$. -/
theorem one_le_cycleLength [Finite α] (σ : Perm α) (x : α) : 1 ≤ σ.cycleLength x :=
  σ.cycleLength_pos x

/-- A point $x \in \alpha$ has cycle length $1$ under $\sigma$ if and only if $\sigma(x) = x$. -/
@[simp]
theorem cycleLength_eq_one_iff (σ : Perm α) (x : α) : σ.cycleLength x = 1 ↔ σ x = x := by
  rw [← Nat.dvd_one, ← pow_apply_eq_self_iff_cycleLength_dvd, pow_one]

/-- For $k > 0$, `σ.cycleLength x = k` iff $\sigma^k(x) = x$ and $\sigma^m(x) \ne x$ for all
$0 < m < k$. -/
theorem cycleLength_eq_iff {σ : Perm α} {x : α} {k : ℕ} (hk : 0 < k) :
    σ.cycleLength x = k ↔ (σ ^ k) x = x ∧ ∀ m : ℕ, 0 < m → m < k → (σ ^ m) x ≠ x := by
  refine ⟨fun h ↦ ⟨h ▸ pow_cycleLength_apply σ x, fun m hm hlt heq ↦ ?_⟩, fun ⟨hper, hmin⟩ ↦ ?_⟩
  · exact absurd (Nat.le_of_dvd hm ((pow_apply_eq_self_iff_cycleLength_dvd σ x m).mp heq))
      (by omega)
  · have hdvd : σ.cycleLength x ∣ k := (pow_apply_eq_self_iff_cycleLength_dvd σ x k).mp hper
    rcases lt_or_eq_of_le (Nat.le_of_dvd hk hdvd) with hlt | heq
    · exact (hmin _ (Nat.pos_of_dvd_of_pos hdvd hk) hlt (pow_cycleLength_apply σ x)).elim
    · exact heq

/-- Group inversion preserves cycle length at every point. -/
@[simp]
theorem cycleLength_inv (σ : Perm α) (x : α) : σ⁻¹.cycleLength x = σ.cycleLength x :=
  eq_of_dvd_iff_dvd fun m ↦ by
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd, inv_pow,
      Perm.inv_eq_iff_eq, eq_comm]

/-- Conjugating $\sigma$ by $\tau$ transports the cycle length at $x$ to $\tau(x)$. -/
@[simp]
theorem cycleLength_conj_apply (τ σ : Perm α) (x : α) :
    (τ * σ * τ⁻¹).cycleLength (τ x) = σ.cycleLength x :=
  eq_of_dvd_iff_dvd fun m ↦ by
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd, conj_pow]
    simp [mul_apply, τ.injective.eq_iff]

/-- The cycle length of $\tau \sigma \tau^{-1}$ at $x$ equals that of $\sigma$ at $\tau^{-1}(x)$. -/
theorem cycleLength_conj (τ σ : Perm α) (x : α) :
    (τ * σ * τ⁻¹).cycleLength x = σ.cycleLength (τ⁻¹ x) := by
  simpa using cycleLength_conj_apply τ σ (τ⁻¹ x)

/-- Applying $\sigma$ preserves the cycle length at $x$. -/
@[simp]
theorem cycleLength_apply (σ : Perm α) (x : α) : σ.cycleLength (σ x) = σ.cycleLength x := by
  simpa [mul_assoc] using cycleLength_conj_apply σ σ x

/-- Two points in the same cycle of $\sigma$ have the same cycle length. -/
theorem SameCycle.cycleLength_eq {σ : Perm α} {x y : α} (h : σ.SameCycle x y) :
    σ.cycleLength x = σ.cycleLength y := by
  obtain ⟨k, rfl⟩ := h
  refine (eq_of_dvd_iff_dvd fun m ↦ ?_).symm
  rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd]
  have hcomm : (σ ^ m : Perm α) * σ ^ k = σ ^ k * σ ^ m := by
    rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add, zpow_natCast]
  rw [← mul_apply, hcomm, mul_apply, (σ ^ k).injective.eq_iff]

private lemma pow_inj_of_lt_cycleLength (σ : Perm α) (x : α) :
    Function.Injective (fun i : Fin (σ.cycleLength x) ↦ (σ ^ (i : ℕ)) x) := by
  intro i j hij
  dsimp only at hij
  ext
  by_contra hne
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have heq : (σ ^ ((j : ℕ) - (i : ℕ))) x = x :=
    (σ ^ (i : ℕ)).injective (by rw [← mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, hij])
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
    ((pow_apply_eq_self_iff_cycleLength_dvd σ x _).mp heq)
  omega

end CycleLengthAlgebra

section CycleOrbitAndTotalCount

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite cycle orbit $\{y \in \alpha \mid \sigma.\mathrm{SameCycle}\ x\ y\}$ of $x \in \alpha$
under a permutation $\sigma \in \mathrm{Perm}(\alpha)$. -/
def cycleOrbit (σ : Perm α) (x : α) : Finset α := Finset.univ.filter (σ.SameCycle x)

/-- Definitional unfolding of `Equiv.Perm.cycleOrbit`. -/
theorem cycleOrbit_def (σ : Perm α) (x : α) : σ.cycleOrbit x = Finset.univ.filter (σ.SameCycle x) :=
  rfl

/-- Membership in `σ.cycleOrbit x` is equivalent to `σ.SameCycle x y`. -/
@[simp, grind =]
theorem mem_cycleOrbit_iff {σ : Perm α} {x y : α} : y ∈ σ.cycleOrbit x ↔ σ.SameCycle x y := by
  simp [cycleOrbit_def]

/-- Every element belongs to its own cycle orbit. -/
theorem self_mem_cycleOrbit (σ : Perm α) (x : α) : x ∈ σ.cycleOrbit x :=
  mem_cycleOrbit_iff.mpr (SameCycle.refl σ x)

/-- Any permutation $\sigma \in \mathrm{Perm}(\alpha)$ restricts to a single cycle on
`σ.cycleOrbit x`. -/
theorem isCycleOn_cycleOrbit (σ : Perm α) (x : α) : σ.IsCycleOn (σ.cycleOrbit x) := by
  refine ⟨⟨fun y hy ↦ ?_, σ.injective.injOn, fun y hy ↦ ⟨σ.symm y, ?_, by simp⟩⟩,
    fun y hy z hz ↦ ?_⟩
  · exact mem_cycleOrbit_iff.mpr (sameCycle_apply_right.mpr (mem_cycleOrbit_iff.mp hy))
  · exact mem_cycleOrbit_iff.mpr (sameCycle_symm_apply_right.mpr (mem_cycleOrbit_iff.mp hy))
  · exact (mem_cycleOrbit_iff.mp hy).symm.trans (mem_cycleOrbit_iff.mp hz)

/-- Two points $x, y \in \alpha$ have equal cycle orbits under $\sigma$ iff `σ.SameCycle x y`. -/
theorem cycleOrbit_eq_iff_sameCycle {σ : Perm α} {x y : α} :
    σ.cycleOrbit x = σ.cycleOrbit y ↔ σ.SameCycle x y := by
  refine ⟨fun h ↦ mem_cycleOrbit_iff.mp (h ▸ self_mem_cycleOrbit σ y), fun h ↦ ?_⟩
  ext z
  simp only [mem_cycleOrbit_iff]
  exact ⟨h.symm.trans, h.trans⟩

/-- The cardinality of `σ.cycleOrbit x` equals `σ.cycleLength x`. -/
@[simp, grind =]
theorem card_cycleOrbit (σ : Perm α) (x : α) : #(σ.cycleOrbit x) = σ.cycleLength x := by
  let emb : Fin (σ.cycleLength x) ↪ α := ⟨fun i ↦ (σ ^ (i : ℕ)) x, pow_inj_of_lt_cycleLength σ x⟩
  have heq : σ.cycleOrbit x = Finset.univ.map emb := by
    ext y
    simp only [mem_cycleOrbit_iff, Finset.mem_map, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨(i : ℕ), by simpa using hi⟩⟩
    subst hk
    have hd_pos : (0 : ℤ) < (σ.cycleLength x : ℤ) := Nat.cast_pos.mpr (σ.cycleLength_pos x)
    let r : ℕ := (k % (σ.cycleLength x : ℤ)).toNat
    have hr_lt : r < σ.cycleLength x := by
      have hlt := Int.emod_lt_of_pos k hd_pos
      omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hk_eq : k = (r : ℤ) + (σ.cycleLength x : ℤ) * (k / (σ.cycleLength x : ℤ)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k hd_pos.ne')]
      exact (Int.emod_add_mul_ediv k (σ.cycleLength x : ℤ)).symm
    have hper : (σ ^ ((σ.cycleLength x : ℤ) * (k / (σ.cycleLength x : ℤ)))) x = x := by
      rw [zpow_mul, zpow_natCast]
      exact Function.IsFixedPt.perm_zpow (pow_cycleLength_apply σ x) _
    conv_rhs => rw [hk_eq, zpow_add, mul_apply, hper, zpow_natCast]
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- On a finite type $\alpha$, `σ.cycleLength x` equals `#(σ.cycleOrbit x)`. -/
theorem cycleLength_eq_card_cycleOrbit (σ : Perm α) (x : α) :
    σ.cycleLength x = #(σ.cycleOrbit x) :=
  (card_cycleOrbit σ x).symm

omit [DecidableEq α] in
/-- Every cycle length of $\sigma \in \mathrm{Perm}(\alpha)$ is at most $|\alpha|$. -/
theorem cycleLength_le_card (σ : Perm α) (x : α) : σ.cycleLength x ≤ Fintype.card α := by
  classical
  rw [← card_cycleOrbit]
  exact Finset.card_le_univ _

/-- Under the identity permutation, the cycle orbit of `x` is the singleton `{x}`. -/
@[simp]
theorem cycleOrbit_one (x : α) : (1 : Perm α).cycleOrbit x = {x} := by
  ext y
  simp [eq_comm]

/-- Group inversion preserves every cycle orbit. -/
@[simp]
theorem cycleOrbit_inv (σ : Perm α) (x : α) : σ⁻¹.cycleOrbit x = σ.cycleOrbit x := by
  ext y
  simp

/-- Conjugating $\sigma$ by $\tau$ maps the cycle orbit of $\tau^{-1}(x)$ by $\tau$. -/
theorem cycleOrbit_conj (τ σ : Perm α) (x : α) :
    (τ * σ * τ⁻¹).cycleOrbit x = (σ.cycleOrbit (τ⁻¹ x)).map τ.toEmbedding := by
  ext y
  simp [sameCycle_conj, Finset.mem_map_equiv]

/-- The total number of disjoint cycle orbits of $\sigma \in \mathrm{Perm}(\alpha)$ on $\alpha$,
counting both nontrivial cycles and fixed points ($1$-cycles). -/
def totalCycleCount (σ : Perm α) : ℕ := #(Finset.univ.image σ.cycleOrbit)

/-- Definitional unfolding of `Equiv.Perm.totalCycleCount`. -/
theorem totalCycleCount_def (σ : Perm α) : σ.totalCycleCount = #(Finset.univ.image σ.cycleOrbit) :=
  rfl

/-- `σ.totalCycleCount` equals the cardinality of the quotient of $\alpha$ by `σ.SameCycle`. -/
theorem natCard_quotient_sameCycle (σ : Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) = σ.totalCycleCount := by
  let e : Quotient (SameCycle.setoid σ) ≃ (Finset.univ.image σ.cycleOrbit) :=
    { toFun := Quotient.lift
        (fun x ↦ ⟨σ.cycleOrbit x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
        (fun _ _ h ↦ Subtype.ext (cycleOrbit_eq_iff_sameCycle.mpr h))
      invFun := fun s ↦ Quotient.mk (SameCycle.setoid σ) (Finset.mem_image.mp s.2).choose
      left_inv := Quotient.ind fun x ↦ Quotient.sound (cycleOrbit_eq_iff_sameCycle.mp
        (Finset.mem_image.mp
          (Finset.mem_image_of_mem σ.cycleOrbit (Finset.mem_univ x))).choose_spec.2)
      right_inv := fun s ↦ Subtype.ext (Finset.mem_image.mp s.2).choose_spec.2 }
  rw [totalCycleCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

variable (α) in
/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ has $|\alpha|$ cycle orbits. -/
@[simp]
theorem totalCycleCount_one : (1 : Perm α).totalCycleCount = Fintype.card α := by
  rw [totalCycleCount_def]
  have hinj : _root_.Set.InjOn (1 : Perm α).cycleOrbit _root_.Set.univ := fun _ _ _ _ h ↦ by
    simpa using h
  rw [Finset.card_image_of_injOn (hinj.mono (_root_.Set.subset_univ _)), Finset.card_univ]

/-- Group inversion preserves `totalCycleCount`. -/
@[simp]
theorem totalCycleCount_inv (σ : Perm α) : σ⁻¹.totalCycleCount = σ.totalCycleCount := by
  have heq : σ⁻¹.cycleOrbit = σ.cycleOrbit := funext (cycleOrbit_inv σ)
  rw [totalCycleCount_def, totalCycleCount_def, heq]

/-- Conjugation in $\mathrm{Perm}(\alpha)$ preserves `totalCycleCount`. -/
@[simp]
theorem totalCycleCount_conj (τ σ : Perm α) :
    (τ * σ * τ⁻¹).totalCycleCount = σ.totalCycleCount := by
  rw [← natCard_quotient_sameCycle, ← natCard_quotient_sameCycle]
  refine Nat.card_congr
    { toFun := Quotient.lift (fun x ↦ Quotient.mk (SameCycle.setoid σ) (τ⁻¹ x))
        fun x y h ↦ Quotient.sound (sameCycle_conj.mp h)
      invFun := Quotient.lift (fun x ↦ Quotient.mk (SameCycle.setoid (τ * σ * τ⁻¹)) (τ x))
        fun x y h ↦ Quotient.sound h.conj
      left_inv := Quotient.ind fun x ↦ by simp
      right_inv := Quotient.ind fun x ↦ by simp }

/-- Every permutation $\sigma \in \mathrm{Perm}(\alpha)$ has at most $|\alpha|$ cycle orbits. -/
theorem totalCycleCount_le_card (σ : Perm α) : σ.totalCycleCount ≤ Fintype.card α :=
  Finset.card_image_le.trans (by simp)

/-- Decomposition of `totalCycleCount` into nontrivial cycles (`cycleType.card`) plus fixed
points. -/
theorem totalCycleCount_eq_card_cycleType_add_fixedPointCount (σ : Perm α) :
    σ.totalCycleCount = σ.cycleType.card + σ.fixedPointCount := by
  rw [totalCycleCount_def, cycleType_def, Multiset.card_map, ← Finset.card_def, fixedPointCount_def]
  have huniv : (Finset.univ : Finset α) = σ.support ∪ σ.fixedPointFinset := by
    rw [fixedPointFinset_eq_compl_support, Finset.union_compl]
  have hdisj : _root_.Disjoint (σ.support.image σ.cycleOrbit)
      (σ.fixedPointFinset.image σ.cycleOrbit) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hs2
    exact (mem_support.mp hx) ((cycleOrbit_eq_iff_sameCycle.mp heq).apply_eq_self_iff.mp
      (mem_fixedPointFinset_iff.mp hy))
  have hsupp : #(σ.support.image σ.cycleOrbit) = #(σ.cycleFactorsFinset) := by
    refine Finset.card_bij (fun s hs ↦ σ.cycleOf (Finset.mem_image.mp hs).choose)
      (fun s hs ↦ cycleOf_mem_cycleFactorsFinset_iff.mpr (Finset.mem_image.mp hs).choose_spec.1)
      (fun s₁ hs₁ s₂ hs₂ h ↦ ?_) (fun c hc ↦ ?_)
    · have hx₁ := (Finset.mem_image.mp hs₁).choose_spec
      have hx₂ := (Finset.mem_image.mp hs₂).choose_spec
      rw [← hx₁.2, ← hx₂.2, cycleOrbit_eq_iff_sameCycle.mpr
        ((sameCycle_iff_cycleOf_eq_of_mem_support hx₁.1 hx₂.1).mpr h)]
    · obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have ha_supp : a ∈ σ.support := mem_cycleFactorsFinset_support_le hc ha
      refine ⟨σ.cycleOrbit a, Finset.mem_image_of_mem _ ha_supp, ?_⟩
      have hspec := (Finset.mem_image.mp (Finset.mem_image_of_mem σ.cycleOrbit ha_supp)).choose_spec
      rw [(cycleOrbit_eq_iff_sameCycle.mp hspec.2).cycleOf_eq, ← cycle_is_cycleOf ha hc]
  have hfix : #(σ.fixedPointFinset.image σ.cycleOrbit) = #(σ.fixedPointFinset) :=
    Finset.card_image_of_injOn fun _ hx _ _ hxy ↦ (cycleOrbit_eq_iff_sameCycle.mp hxy).eq_of_left
      (mem_fixedPointFinset_iff.mp (Finset.mem_coe.mp hx))
  rw [huniv, Finset.image_union, Finset.card_union_of_disjoint hdisj, hsupp, hfix]

/-- Cauchy's reciprocal cycle-length sum identity over $\mathbb{Q}$:
$\sum_{x \in \alpha} \mathrm{cycleLength}(\sigma, x)^{-1} = \mathrm{totalCycleCount}(\sigma)$. -/
theorem sum_inv_cycleLength_rat_eq_totalCycleCount (σ : Perm α) :
    ∑ x : α, (σ.cycleLength x : ℚ)⁻¹ = (σ.totalCycleCount : ℚ) := by
  let O : Finset (Finset α) := Finset.univ.image σ.cycleOrbit
  have hmaps : _root_.Set.MapsTo σ.cycleOrbit (Finset.univ : Finset α) O :=
    fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm (c : Finset α) (hc : c ∈ O) :
      ∑ y ∈ Finset.univ.filter (fun y ↦ σ.cycleOrbit y = c), (σ.cycleLength y : ℚ)⁻¹ = 1 := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
    have hfib : Finset.univ.filter (fun y ↦ σ.cycleOrbit y = σ.cycleOrbit x) = σ.cycleOrbit x := by
      ext y
      simp [cycleOrbit_eq_iff_sameCycle, sameCycle_comm]
    have hconst : ∀ y ∈ σ.cycleOrbit x, (σ.cycleLength y : ℚ)⁻¹ = (σ.cycleLength x : ℚ)⁻¹ :=
      fun y hy ↦ by rw [(mem_cycleOrbit_iff.mp hy).cycleLength_eq]
    rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, card_cycleOrbit, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (σ.cycleLength_pos x).ne')
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, ← totalCycleCount_def]

/-- Cauchy's reciprocal cycle-length sum identity over $\mathbb{R}$:
$\sum_{x \in \alpha} \mathrm{cycleLength}(\sigma, x)^{-1} = \mathrm{totalCycleCount}(\sigma)$. -/
theorem sum_inv_cycleLength_eq_totalCycleCount (σ : Perm α) :
    ∑ x : α, (σ.cycleLength x : ℝ)⁻¹ = (σ.totalCycleCount : ℝ) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (sum_inv_cycleLength_rat_eq_totalCycleCount σ)
  simpa [Rat.cast_sum] using h

end CycleOrbitAndTotalCount

section UniformMeasure

/-- The uniform probability measure on $\mathrm{Perm}(\alpha)$, defined as
`ProbabilityTheory.uniformOn Set.univ`. -/
noncomputable def uniformMeasure (α : Type*) [MeasurableSpace (Perm α)] : Measure (Perm α) :=
  ProbabilityTheory.uniformOn (_root_.Set.univ : _root_.Set (Perm α))

/-- Definitional unfolding of `Equiv.Perm.uniformMeasure`. -/
theorem uniformMeasure_def (α : Type*) [MeasurableSpace (Perm α)] :
    uniformMeasure α = ProbabilityTheory.uniformOn (_root_.Set.univ : _root_.Set (Perm α)) :=
  rfl

/-- For any finite type $\alpha$, `Equiv.Perm.uniformMeasure α` is a probability measure. -/
instance instIsProbabilityMeasureUniformMeasure (α : Type*) [Finite α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    IsProbabilityMeasure (uniformMeasure α) := by
  rw [uniformMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn
    (_root_.Set.finite_univ (α := Perm α)) _root_.Set.univ_nonempty

/-- Singleton `ℝ≥0∞` point mass of `Equiv.Perm.uniformMeasure α` at `σ`. -/
@[simp, grind =]
theorem uniformMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (σ : Perm α) :
    uniformMeasure α {σ} = ((Fintype.card α).factorial : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformMeasure_def, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp [Fintype.card_perm]

/-- Singleton real point mass of `Equiv.Perm.uniformMeasure α` at `σ`. -/
@[simp, grind =]
theorem uniformMeasure_real_singleton {α : Type*} [Fintype α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (σ : Perm α) :
    (uniformMeasure α).real {σ} = ((Fintype.card α).factorial : ℝ)⁻¹ := by
  rw [measureReal_def, uniformMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The real mass of any finset $s \subseteq \mathrm{Perm}(\alpha)$ under `uniformMeasure α` equals
$|s| / |\alpha|!$. -/
theorem uniformMeasure_real_finset {α : Type*} [Fintype α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (s : Finset (Perm α)) :
    (uniformMeasure α).real s = (#s : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  classical
  rw [uniformMeasure_def, Finset.uniformOn_univ_real_finset, Fintype.card_perm]

/-- On a finite type $\alpha$, the real mass of `{σ | P σ}` under `uniformMeasure α` equals the
proportion of permutations satisfying `P`. -/
theorem uniformMeasure_real_setOf {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] (P : Perm α → Prop)
    [DecidablePred P] :
    (uniformMeasure α).real {σ : Perm α | P σ} =
      (#(Finset.univ.filter P) : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  have hcoe :
      {σ : Perm α | P σ} = ((Finset.univ.filter P : Finset (Perm α)) : _root_.Set (Perm α)) := by
    ext σ
    simp
  rw [hcoe, uniformMeasure_real_finset]

/-- Every function on `Perm α` for finite $\alpha$ is integrable against `uniformMeasure α`. -/
theorem integrable_uniformMeasure {α E : Type*} [Finite α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] [SeminormedAddGroup E] (f : Perm α → E) :
    Integrable f (uniformMeasure α) := by
  classical
  let _ : Fintype (Perm α) := Fintype.ofFinite (Perm α)
  rw [uniformMeasure_def, ← Finset.coe_univ]
  exact Finset.integrable_uniformOn_finset Finset.univ f

/-- Bochner integration against `Equiv.Perm.uniformMeasure α` is the average over `Perm α`. -/
theorem integral_uniformMeasure {α E : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Perm α → E) :
    ∫ σ, f σ ∂uniformMeasure α =
      (((Fintype.card α).factorial : ℝ)⁻¹) • ∑ σ : Perm α, f σ := by
  rw [uniformMeasure_def, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_perm]

end UniformMeasure

section SymmetriesAndMarginals

/-- Right multiplication by $\tau \in \mathrm{Perm}(\alpha)$ preserves `uniformMeasure α`. -/
theorem map_mulRight_uniformMeasure {α : Type*} [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (τ : Perm α) :
    (uniformMeasure α).map (· * τ) = uniformMeasure α := by
  rw [uniformMeasure_def]
  exact (Equiv.mulRight τ).map_uniformOn_univ

/-- Left multiplication by $\tau \in \mathrm{Perm}(\alpha)$ preserves `uniformMeasure α`. -/
theorem map_mulLeft_uniformMeasure {α : Type*} [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (τ : Perm α) :
    (uniformMeasure α).map (τ * ·) = uniformMeasure α := by
  rw [uniformMeasure_def]
  exact (Equiv.mulLeft τ).map_uniformOn_univ

/-- Group inversion preserves `uniformMeasure α`. -/
theorem map_inv_uniformMeasure {α : Type*} [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).map (·⁻¹) = uniformMeasure α := by
  rw [uniformMeasure_def]
  exact (Equiv.inv (Perm α)).map_uniformOn_univ

/-- Conjugation by $\tau \in \mathrm{Perm}(\alpha)$ preserves `uniformMeasure α`. -/
theorem map_conj_uniformMeasure {α : Type*} [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (τ : Perm α) :
    (uniformMeasure α).map (fun σ ↦ τ * σ * τ⁻¹) = uniformMeasure α := by
  rw [uniformMeasure_def]
  exact (MulAut.conj τ).toEquiv.map_uniformOn_univ

/-- Under `uniformMeasure α`, the image of a fixed finset $s \subseteq \alpha$ is uniform over
`Set.powersetCard α #s`. -/
theorem map_finset_uniformMeasure {α : Type*} [Finite α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] [MeasurableSpace (Finset α)]
    [MeasurableSingletonClass (Finset α)] (s : Finset α) :
    (uniformMeasure α).map (fun σ ↦ s.map σ.toEmbedding) =
      ProbabilityTheory.uniformOn (_root_.Set.powersetCard α #s) := by
  rw [uniformMeasure_def]
  exact s.map_uniformOn_perm

/-- Evaluating a uniform random permutation of $\alpha$ at $x \in \alpha$ pushes forward to
`uniformOn Set.univ`. -/
theorem map_apply_uniformMeasure {α : Type*} [Finite α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) :
    (uniformMeasure α).map (fun σ : Perm α ↦ σ x) =
      ProbabilityTheory.uniformOn (_root_.Set.univ : _root_.Set α) := by
  classical
  let _ : MulAction.IsPretransitive (Perm α) α :=
    ⟨fun a b ↦ ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
  rw [uniformMeasure_def]
  exact TauCeti.Probability.map_smul_uniformOn_univ (G := Perm α) x

private noncomputable def eqOnFinsetEquiv {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hf : _root_.Set.InjOn f s) :
    {σ : Perm α // ∀ x ∈ s, σ x = f x} ≃ ({x : α // x ∉ s} ≃ {y : α // y ∉ s.image f}) where
  toFun σ :=
    { toFun := fun x ↦ ⟨σ.1 x.1, fun hy ↦ by
        obtain ⟨z, hz, hfz⟩ := Finset.mem_image.mp hy
        exact x.2 (σ.1.injective (hfz.symm.trans (σ.2 z hz).symm) ▸ hz)⟩
      invFun := fun y ↦ ⟨σ.1.symm y.1, fun hx ↦
        y.2 (Finset.mem_image.mpr ⟨σ.1.symm y.1, hx, by simp [← σ.2 _ hx]⟩)⟩
      left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) }
  invFun e :=
    ⟨{ toFun := fun x ↦ if hx : x ∈ s then f x else (e ⟨x, hx⟩).1
       invFun := fun y ↦
         if hy : y ∈ s.image f then (Finset.mem_image.mp hy).choose else (e.symm ⟨y, hy⟩).1
       left_inv := fun x ↦ by
         by_cases hx : x ∈ s
         · have hfx : f x ∈ s.image f := Finset.mem_image_of_mem f hx
           simp only [hx, ↓reduceDIte, hfx]
           have hspec := (Finset.mem_image.mp hfx).choose_spec
           exact hf (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr hx) hspec.2
         · simp [hx, (e ⟨x, hx⟩).2]
       right_inv := fun y ↦ by
         by_cases hy : y ∈ s.image f
         · have hspec := (Finset.mem_image.mp hy).choose_spec
           simp [hy, hspec.1, hspec.2]
         · simp [hy, (e.symm ⟨y, hy⟩).2] },
      fun x hx ↦ dite_eq_left hx⟩
  left_inv σ := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx, σ.2 x]
  right_inv e := by
    ext x
    simp [x.2]

/-- For $s \subseteq \alpha$ and $f : \alpha \to \alpha$ injective on $s$, exactly
$(|\alpha| - |s|)!$ permutations agree with $f$ on $s$. -/
theorem card_filter_eqOn_finset {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (f : α → α) (hf : _root_.Set.InjOn f s) :
    #{σ : Perm α | ∀ x ∈ s, σ x = f x} = (Fintype.card α - #s).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (eqOnFinsetEquiv s f hf)]
  have hcard : Fintype.card {x : α // x ∉ s} = Fintype.card {y : α // y ∉ s.image f} := by
    rw [Fintype.card_of_subtype sᶜ (fun _ ↦ Finset.mem_compl),
      Fintype.card_of_subtype (s.image f)ᶜ (fun _ ↦ Finset.mem_compl),
      Finset.card_compl, Finset.card_compl, Finset.card_image_of_injOn hf]
  let eCompl : {x : α // x ∉ s} ≃ {y : α // y ∉ s.image f} := Fintype.equivOfCardEq hcard
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eCompl.symm), Fintype.card_perm,
    Fintype.card_of_subtype sᶜ (fun _ ↦ Finset.mem_compl), Finset.card_compl]

/-- $k$-tuple marginal of `uniformMeasure α`: for $s \subseteq \alpha$ and $f$ injective on $s$,
$\mathbb{P}(\forall x \in s,\, \sigma(x) = f(x)) = (|\alpha| - |s|)! / |\alpha|!$. -/
theorem uniformMeasure_real_eqOn_finset {α : Type*} [Fintype α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (s : Finset α) (f : α → α)
    (hf : _root_.Set.InjOn f s) :
    (uniformMeasure α).real {σ : Perm α | ∀ x ∈ s, σ x = f x} =
      ((Fintype.card α - #s).factorial : ℝ) / ((Fintype.card α).factorial : ℝ) := by
  classical
  rw [uniformMeasure_real_setOf, card_filter_eqOn_finset s f hf]

/-- Descending-factorial form of the $k$-tuple marginal:
$\mathbb{P}(\forall x \in s,\, \sigma(x) = f(x)) = ((|\alpha|)_{|s|})^{-1}$. -/
theorem uniformMeasure_real_eqOn_finset_eq_inv_descFactorial {α : Type*} [Fintype α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] (s : Finset α) (f : α → α)
    (hf : _root_.Set.InjOn f s) :
    (uniformMeasure α).real {σ : Perm α | ∀ x ∈ s, σ x = f x} =
      ((Fintype.card α).descFactorial #s : ℝ)⁻¹ := by
  rw [uniformMeasure_real_eqOn_finset s f hf]
  have hfac : ((Fintype.card α - #s).factorial : ℝ) * ((Fintype.card α).descFactorial #s : ℝ) =
      ((Fintype.card α).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial (Finset.card_le_univ s)
  have hne : ((Fintype.card α - #s).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfac, div_mul_eq_div_div, div_self hne, one_div]

/-- Single-point marginal probability: for any $x, y \in \alpha$ (without measurable-space
assumptions on $\alpha$), $\mathbb{P}(\sigma(x) = y) = |\alpha|^{-1}$. -/
theorem uniformMeasure_real_apply_eq {α : Type*} [Fintype α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] (x y : α) :
    (uniformMeasure α).real {σ : Perm α | σ x = y} = (Fintype.card α : ℝ)⁻¹ := by
  classical
  have hinj : _root_.Set.InjOn (fun _ : α ↦ y) (({x} : Finset α) : _root_.Set α) := by simp
  have heq : {σ : Perm α | σ x = y} =
      {σ : Perm α | ∀ z ∈ ({x} : Finset α), σ z = (fun _ ↦ y) z} := by
    ext σ
    simp
  rw [heq, uniformMeasure_real_eqOn_finset_eq_inv_descFactorial ({x} : Finset α) (fun _ ↦ y) hinj]
  simp

/-- Distinct-pair marginal probability: for $x_1 \ne x_2$ and $y_1 \ne y_2$ in $\alpha$,
$\mathbb{P}(\sigma(x_1) = y_1 \wedge \sigma(x_2) = y_2) = 1 / (|\alpha|(|\alpha| - 1))$. -/
theorem uniformMeasure_real_apply_pair_eq {α : Type*} [Fintype α] [MeasurableSpace (Perm α)]
    [MeasurableSingletonClass (Perm α)] {x₁ x₂ y₁ y₂ : α} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    (uniformMeasure α).real {σ : Perm α | σ x₁ = y₁ ∧ σ x₂ = y₂} =
      1 / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  classical
  let s : Finset α := {x₁, x₂}
  let f : α → α := fun x ↦ if x = x₁ then y₁ else y₂
  have hs : #s = 2 := Finset.card_pair hx
  have hinj : _root_.Set.InjOn f s := fun a ha b hb hab ↦ by
    simp only [s, Finset.coe_insert, Finset.coe_singleton, _root_.Set.mem_insert_iff,
      _root_.Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [f, hx.symm, hy, hy.symm] at hab ⊢
  have heq : {σ : Perm α | σ x₁ = y₁ ∧ σ x₂ = y₂} = {σ : Perm α | ∀ x ∈ s, σ x = f x} := by
    ext σ
    simp [s, f, hx.symm]
  have hn1 : 1 ≤ Fintype.card α := le_trans (by decide : 1 ≤ 2) (hs ▸ Finset.card_le_univ s)
  rw [heq, uniformMeasure_real_eqOn_finset_eq_inv_descFactorial s f hinj, hs]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, tsub_zero, Nat.cast_mul,
    Nat.cast_sub hn1, Nat.cast_one, one_div]
  ring

end SymmetriesAndMarginals

end Equiv.Perm
