module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.List.TFAE

/-!
# Quasi-Ideals of Semigroups and Steinfeld's Regularity Theorem

This module develops the theory of quasi-ideals of an arbitrary semigroup $S$ (Steinfeld 1978,
*Quasi-Ideals in Rings and Semigroups*), bundled quasi-ideals with their meet-semilattice and
subsemigroup structure, regularity of direct products and meet-semilattices, and Steinfeld's
five-way characterization of regular semigroups (`Semigroup.isRegular_tfae`), together with
positive, negative, and separation witnesses under standard Lean axioms.

## Main declarations

- `Semigroup.IsQuasiIdeal`, `Semigroup.isQuasiIdeal_def`, `Semigroup.isQuasiIdeal_iff`,
  `Semigroup.isQuasiIdeal_iff_forall`: predicate $(Q S) \cap (S Q) \subseteq Q$ and its
  elementwise characterization.
- `Semigroup.isQuasiIdeal_empty`, `Semigroup.isQuasiIdeal_univ`,
  `Semigroup.IsLeftIdealSet.isQuasiIdeal`, `Semigroup.IsRightIdealSet.isQuasiIdeal`,
  `Semigroup.IsTwoSidedIdeal.isQuasiIdeal`, `Semigroup.IsQuasiIdeal.inter`,
  `Semigroup.isQuasiIdeal_sInter`, `Semigroup.isQuasiIdeal_iInter`,
  `Semigroup.IsQuasiIdeal.mul_mem`, `Semigroup.IsQuasiIdeal.toSubsemigroup`,
  `Semigroup.IsQuasiIdeal.mul_univ_mul_subset`,
  `Semigroup.IsQuasiIdeal.rightIdeal_inter_leftIdeal_eq`,
  `Semigroup.isQuasiIdeal_iff_exists_rightIdeal_inter_leftIdeal`,
  `Semigroup.IsRightIdealSet.mul_leftIdeal_subset_inter`,
  `Semigroup.IsRightIdealSet.mul_self_subset`, `Semigroup.IsLeftIdealSet.mul_self_subset`,
  `Semigroup.IsRightIdealSet.mul_right`, `Semigroup.IsLeftIdealSet.mul_left`.
- `Semigroup.QuasiIdeal`: bundled quasi-ideals equipped with `SetLike`, `PartialOrder`,
  `OrderTop`, `OrderBot`, `SemilatticeInf`, `MulMemClass`, and `Semigroup.QuasiIdeal.ofSet`.
- `Semigroup.IsRegular.prod`, `Semigroup.InfSemigroup.isRegular`: regularity of direct products
  and meet-semilattices.
- `Semigroup.IsRegular.rightIdeal_inter_leftIdeal_eq_mul`,
  `Semigroup.IsRegular.rightIdeal_mul_self`, `Semigroup.IsRegular.leftIdeal_mul_self`,
  `Semigroup.IsRegular.isQuasiIdeal_rightIdeal_mul_leftIdeal`,
  `Semigroup.IsRegular.isQuasiIdeal_mul`, `Semigroup.IsRegular.quasiIdeal_mul_univ_mul`,
  `Semigroup.IsRegular.quasiIdealSemigroup`, `Semigroup.IsRegular.isRegular_quasiIdeal`,
  `Semigroup.isRegular_tfae`: Steinfeld's characterization of regular semigroups and the regular
  semigroup structure on `Semigroup.QuasiIdeal S`.
- `Semigroup.isRegular_leftZeroSemigroup_bool`, `Semigroup.isRegular_infSemigroup_bool`,
  `Semigroup.isRegular_perm_fin_three`, `Semigroup.isRegular_leftZero_prod_rightZero_bool`,
  `Semigroup.not_isRegular_multiplicative_nat`, `Semigroup.proper_quasiIdeal_rectBand_bool`,
  `Semigroup.proper_quasiIdeal_multiplicative_nat_not_mul_univ_mul`: intended-domain positive,
  negative, and separation witnesses.
-/

public section

namespace Semigroup

/-! ### 1. Quasi-Ideals and One-Sided Ideal Calculus -/

section QuasiIdealBasic

open scoped Pointwise

variable {S : Type*} [Semigroup S]

/-- A subset $Q \subseteq S$ of a semigroup is a *quasi-ideal* if $(Q S) \cap (S Q) \subseteq Q$. -/
def IsQuasiIdeal (Q : Set S) : Prop :=
  (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q

/-- Definitional unfolding of `Semigroup.IsQuasiIdeal`. -/
lemma isQuasiIdeal_def (Q : Set S) :
    IsQuasiIdeal Q = ((Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q) := by rfl

/-- Simp characterization of `Semigroup.IsQuasiIdeal`. -/
@[simp, grind =] theorem isQuasiIdeal_iff {Q : Set S} :
    IsQuasiIdeal Q ↔ (Q * Set.univ) ∩ (Set.univ * Q) ⊆ Q := Iff.rfl

/-- Elementwise characterization of `Semigroup.IsQuasiIdeal`: whenever $a, b \in Q$ and
$s, t \in S$ satisfy $a s = t b$, the common product belongs to $Q$. -/
theorem isQuasiIdeal_iff_forall {Q : Set S} :
    IsQuasiIdeal Q ↔ ∀ ⦃a b s t : S⦄, a ∈ Q → b ∈ Q → a * s = t * b → a * s ∈ Q := by
  refine ⟨fun hQ a b s t ha hb h ↦ ?_, fun h x hx ↦ ?_⟩
  · exact isQuasiIdeal_iff.mp hQ
      ⟨Set.mul_mem_mul ha (Set.mem_univ s), h ▸ Set.mul_mem_mul (Set.mem_univ t) hb⟩
  · rcases Set.mem_mul.mp hx.1 with ⟨a, ha, s, -, rfl⟩
    rcases Set.mem_mul.mp hx.2 with ⟨t, -, b, hb, htb⟩
    exact h ha hb htb.symm

/-- The empty subset of a semigroup is a quasi-ideal. -/
theorem isQuasiIdeal_empty : IsQuasiIdeal (∅ : Set S) := by
  rw [isQuasiIdeal_iff, Set.empty_mul, Set.empty_inter]

/-- The entire semigroup is a quasi-ideal. -/
theorem isQuasiIdeal_univ : IsQuasiIdeal (Set.univ : Set S) :=
  isQuasiIdeal_iff.mpr (Set.subset_univ _)

/-- Every left ideal of a semigroup is a quasi-ideal. -/
theorem IsLeftIdealSet.isQuasiIdeal {L : Set S} (hL : IsLeftIdealSet L) : IsQuasiIdeal L :=
  isQuasiIdeal_iff_forall.mpr fun _ _ _ t _ hb h ↦ h ▸ hL t _ hb

/-- Every right ideal of a semigroup is a quasi-ideal. -/
theorem IsRightIdealSet.isQuasiIdeal {R : Set S} (hR : IsRightIdealSet R) : IsQuasiIdeal R :=
  isQuasiIdeal_iff_forall.mpr fun _ _ s _ ha _ _ ↦ hR _ s ha

/-- Every two-sided ideal of a semigroup is a quasi-ideal. -/
theorem IsTwoSidedIdeal.isQuasiIdeal {I : Set S} (hI : IsTwoSidedIdeal I) : IsQuasiIdeal I :=
  (isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mp hI).1.isQuasiIdeal

/-- The intersection of two quasi-ideals is a quasi-ideal. -/
theorem IsQuasiIdeal.inter {Q₁ Q₂ : Set S} (h₁ : IsQuasiIdeal Q₁) (h₂ : IsQuasiIdeal Q₂) :
    IsQuasiIdeal (Q₁ ∩ Q₂) :=
  isQuasiIdeal_iff_forall.mpr fun _ _ _ _ ha hb h ↦
    ⟨isQuasiIdeal_iff_forall.mp h₁ ha.1 hb.1 h, isQuasiIdeal_iff_forall.mp h₂ ha.2 hb.2 h⟩

/-- An arbitrary intersection of a set of quasi-ideals is a quasi-ideal. -/
theorem isQuasiIdeal_sInter {𝒞 : Set (Set S)} (h𝒞 : ∀ Q ∈ 𝒞, IsQuasiIdeal Q) :
    IsQuasiIdeal (⋂₀ 𝒞) :=
  isQuasiIdeal_iff_forall.mpr fun _ _ _ _ ha hb h Q hQ ↦
    isQuasiIdeal_iff_forall.mp (h𝒞 Q hQ) (ha Q hQ) (hb Q hQ) h

/-- An arbitrary indexed intersection of quasi-ideals is a quasi-ideal. -/
theorem isQuasiIdeal_iInter {ι : Sort*} {Q : ι → Set S} (hQ : ∀ i, IsQuasiIdeal (Q i)) :
    IsQuasiIdeal (⋂ i, Q i) :=
  isQuasiIdeal_iff_forall.mpr fun _ _ _ _ ha hb h ↦
    Set.mem_iInter.mpr fun i ↦
      isQuasiIdeal_iff_forall.mp (hQ i) (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp hb i) h

/-- Every quasi-ideal is closed under semigroup multiplication. -/
theorem IsQuasiIdeal.mul_mem {Q : Set S} (hQ : IsQuasiIdeal Q) {a b : S} (ha : a ∈ Q)
    (hb : b ∈ Q) : a * b ∈ Q :=
  isQuasiIdeal_iff_forall.mp hQ ha hb rfl

/-- The subsemigroup underlying a quasi-ideal subset $Q \subseteq S$. -/
def IsQuasiIdeal.toSubsemigroup {Q : Set S} (hQ : IsQuasiIdeal Q) : Subsemigroup S where
  carrier := Q
  mul_mem' ha hb := hQ.mul_mem ha hb

/-- Carrier of `Semigroup.IsQuasiIdeal.toSubsemigroup`. -/
@[simp, norm_cast] theorem IsQuasiIdeal.coe_toSubsemigroup {Q : Set S} (hQ : IsQuasiIdeal Q) :
    (hQ.toSubsemigroup : Set S) = Q := by rfl

/-- Membership in `Semigroup.IsQuasiIdeal.toSubsemigroup`. -/
@[simp, grind =] theorem IsQuasiIdeal.mem_toSubsemigroup {Q : Set S} (hQ : IsQuasiIdeal Q)
    {x : S} : x ∈ hQ.toSubsemigroup ↔ x ∈ Q := Iff.rfl

/-- Every quasi-ideal satisfies $Q S Q \subseteq Q$ (in particular, every quasi-ideal is a
bi-ideal). -/
theorem IsQuasiIdeal.mul_univ_mul_subset {Q : Set S} (hQ : IsQuasiIdeal Q) :
    Q * Set.univ * Q ⊆ Q := by
  rintro x hx
  rcases Set.mem_mul.mp hx with ⟨y, hy, b, hb, rfl⟩
  rcases Set.mem_mul.mp hy with ⟨a, ha, s, -, rfl⟩
  rw [mul_assoc]
  exact isQuasiIdeal_iff_forall.mp hQ ha hb (mul_assoc a s b).symm

/-- For any subset $A \subseteq S$, $A \cup A S$ is a right ideal of $S$. -/
theorem isRightIdealSet_union_mul_univ (A : Set S) :
    IsRightIdealSet (A ∪ A * Set.univ) := by
  refine isRightIdealSet_iff.mpr fun x s hx ↦ Or.inr ?_
  rcases hx with hx | hx
  · exact Set.mul_mem_mul hx (Set.mem_univ s)
  · rcases Set.mem_mul.mp hx with ⟨a, ha, t, -, rfl⟩
    rw [mul_assoc]
    exact Set.mul_mem_mul ha (Set.mem_univ (t * s))

/-- For any subset $A \subseteq S$, $A \cup S A$ is a left ideal of $S$. -/
theorem isLeftIdealSet_union_univ_mul (A : Set S) :
    IsLeftIdealSet (A ∪ Set.univ * A) := by
  refine isLeftIdealSet_iff.mpr fun s x hx ↦ Or.inr ?_
  rcases hx with hx | hx
  · exact Set.mul_mem_mul (Set.mem_univ s) hx
  · rcases Set.mem_mul.mp hx with ⟨t, -, a, ha, rfl⟩
    rw [← mul_assoc]
    exact Set.mul_mem_mul (Set.mem_univ (s * t)) ha

/-- Every quasi-ideal $Q$ is the intersection of its generated right ideal $Q \cup Q S$ and its
generated left ideal $Q \cup S Q$. -/
theorem IsQuasiIdeal.rightIdeal_inter_leftIdeal_eq {Q : Set S} (hQ : IsQuasiIdeal Q) :
    IsRightIdealSet (Q ∪ Q * Set.univ) ∧
      IsLeftIdealSet (Q ∪ Set.univ * Q) ∧
      (Q ∪ Q * Set.univ) ∩ (Q ∪ Set.univ * Q) = Q := by
  refine ⟨isRightIdealSet_union_mul_univ Q, isLeftIdealSet_union_univ_mul Q, ?_⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_inter Set.subset_union_left
    Set.subset_union_left)
  rcases hx.1 with hxQ | hxR
  · exact hxQ
  · rcases hx.2 with hxQ | hxL
    · exact hxQ
    · exact isQuasiIdeal_iff.mp hQ ⟨hxR, hxL⟩

/-- A subset $Q \subseteq S$ is a quasi-ideal if and only if $Q = R \cap L$ for some right ideal
$R$ and some left ideal $L$ of $S$. -/
theorem isQuasiIdeal_iff_exists_rightIdeal_inter_leftIdeal {Q : Set S} :
    IsQuasiIdeal Q ↔ ∃ R L : Set S, IsRightIdealSet R ∧ IsLeftIdealSet L ∧ Q = R ∩ L := by
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · obtain ⟨hR, hL, hEq⟩ := hQ.rightIdeal_inter_leftIdeal_eq
    exact ⟨Q ∪ Q * Set.univ, Q ∪ Set.univ * Q, hR, hL, hEq.symm⟩
  · rintro ⟨R, L, hR, hL, rfl⟩
    exact hR.isQuasiIdeal.inter hL.isQuasiIdeal

/-- For any right ideal $R$ and left ideal $L$, $R L \subseteq R \cap L$. -/
theorem IsRightIdealSet.mul_leftIdeal_subset_inter {R L : Set S} (hR : IsRightIdealSet R)
    (hL : IsLeftIdealSet L) : R * L ⊆ R ∩ L := by
  rintro x hx
  rcases Set.mem_mul.mp hx with ⟨r, hr, l, hl, rfl⟩
  exact ⟨hR r l hr, hL r l hl⟩

/-- Every right ideal $R$ satisfies $R R \subseteq R$. -/
theorem IsRightIdealSet.mul_self_subset {R : Set S} (hR : IsRightIdealSet R) : R * R ⊆ R := by
  rintro x hx
  rcases Set.mem_mul.mp hx with ⟨r₁, hr₁, r₂, -, rfl⟩
  exact hR r₁ r₂ hr₁

/-- Every left ideal $L$ satisfies $L L \subseteq L$. -/
theorem IsLeftIdealSet.mul_self_subset {L : Set S} (hL : IsLeftIdealSet L) : L * L ⊆ L := by
  rintro x hx
  rcases Set.mem_mul.mp hx with ⟨l₁, -, l₂, hl₂, rfl⟩
  exact hL l₁ l₂ hl₂

/-- For any subset $A \subseteq S$ and right ideal $R \subseteq S$, the product $A R$ is a right
ideal of $S$. -/
theorem IsRightIdealSet.mul_right {R : Set S} (hR : IsRightIdealSet R) (A : Set S) :
    IsRightIdealSet (A * R) := by
  refine isRightIdealSet_iff.mpr fun x s hx ↦ ?_
  rcases Set.mem_mul.mp hx with ⟨a, ha, r, hr, rfl⟩
  rw [mul_assoc]
  exact Set.mul_mem_mul ha (hR r s hr)

/-- For any left ideal $L \subseteq S$ and subset $A \subseteq S$, the product $L A$ is a left
ideal of $S$. -/
theorem IsLeftIdealSet.mul_left {L : Set S} (hL : IsLeftIdealSet L) (A : Set S) :
    IsLeftIdealSet (L * A) := by
  refine isLeftIdealSet_iff.mpr fun s x hx ↦ ?_
  rcases Set.mem_mul.mp hx with ⟨l, hl, a, ha, rfl⟩
  rw [← mul_assoc]
  exact Set.mul_mem_mul (hL s l hl) ha

end QuasiIdealBasic

/-! ### 2. Bundled Quasi-Ideals -/

/-- A bundled *quasi-ideal* of a semigroup $S$: a subset $Q \subseteq S$ satisfying
$(Q S) \cap (S Q) \subseteq Q$. -/
@[ext] structure QuasiIdeal (S : Type*) [Semigroup S] where
  /-- The underlying subset of $S$. -/
  carrier : Set S
  /-- The quasi-ideal property $(Q S) \cap (S Q) \subseteq Q$. -/
  isQuasiIdeal' : IsQuasiIdeal carrier

namespace QuasiIdeal

variable {S : Type*} [Semigroup S]

/-- `SetLike` instance on `Semigroup.QuasiIdeal S`. -/
instance instSetLike : SetLike (QuasiIdeal S) S where
  coe Q := Q.carrier
  coe_injective _ _ h := QuasiIdeal.ext h

/-- The coercion of a bundled quasi-ideal to `Set S` equals its `carrier` field. -/
theorem coe_eq_carrier (Q : QuasiIdeal S) : (Q : Set S) = Q.carrier := by rfl

/-- Membership in `Q.carrier` is membership in `Q`. -/
theorem mem_carrier {Q : QuasiIdeal S} {x : S} : x ∈ Q.carrier ↔ x ∈ Q := Iff.rfl

/-- Coercion of a `QuasiIdeal.mk` value to `Set S`. -/
@[simp, norm_cast] theorem coe_mk (Q : Set S) (hQ : IsQuasiIdeal Q) :
    ((⟨Q, hQ⟩ : QuasiIdeal S) : Set S) = Q := by rfl

/-- Membership in a `QuasiIdeal.mk` value. -/
@[simp, grind =] theorem mem_mk {Q : Set S} {hQ : IsQuasiIdeal Q} {x : S} :
    x ∈ (⟨Q, hQ⟩ : QuasiIdeal S) ↔ x ∈ Q := Iff.rfl

/-- Constructs a bundled `Semigroup.QuasiIdeal S` from a set satisfying `IsQuasiIdeal`. -/
def ofSet (Q : Set S) (hQ : IsQuasiIdeal Q) : QuasiIdeal S :=
  ⟨Q, hQ⟩

/-- Coercion of `Semigroup.QuasiIdeal.ofSet` to `Set S`. -/
@[simp, norm_cast] theorem coe_ofSet (Q : Set S) (hQ : IsQuasiIdeal Q) :
    (ofSet Q hQ : Set S) = Q := by rfl

/-- Membership in `Semigroup.QuasiIdeal.ofSet`. -/
@[simp, grind =] theorem mem_ofSet {Q : Set S} (hQ : IsQuasiIdeal Q) {x : S} :
    x ∈ ofSet Q hQ ↔ x ∈ Q := Iff.rfl

/-- The underlying set of a bundled `QuasiIdeal` satisfies `Semigroup.IsQuasiIdeal`. -/
theorem isQuasiIdeal (Q : QuasiIdeal S) : IsQuasiIdeal (Q : Set S) :=
  Q.isQuasiIdeal'

/-- Partial order on `Semigroup.QuasiIdeal S` by set inclusion. -/
instance instPartialOrder : PartialOrder (QuasiIdeal S) :=
  .ofSetLike (QuasiIdeal S)

/-- Order comparison of bundled quasi-ideals is inclusion of their carriers. -/
theorem le_iff {Q₁ Q₂ : QuasiIdeal S} : Q₁ ≤ Q₂ ↔ (Q₁ : Set S) ⊆ (Q₂ : Set S) := Iff.rfl

/-- `MulMemClass` instance on `Semigroup.QuasiIdeal S`, inducing a `Semigroup Q` structure. -/
instance instMulMemClass : MulMemClass (QuasiIdeal S) S where
  mul_mem {Q _ _} ha hb := Q.isQuasiIdeal.mul_mem ha hb

/-- The underlying subsemigroup of a bundled quasi-ideal. -/
def toSubsemigroup (Q : QuasiIdeal S) : Subsemigroup S :=
  Q.isQuasiIdeal.toSubsemigroup

/-- Carrier of `Semigroup.QuasiIdeal.toSubsemigroup`. -/
@[simp] theorem coe_toSubsemigroup (Q : QuasiIdeal S) :
    (Q.toSubsemigroup : Set S) = Q := by rfl

/-- Membership in `Semigroup.QuasiIdeal.toSubsemigroup`. -/
@[simp, grind =] theorem mem_toSubsemigroup {Q : QuasiIdeal S} {x : S} :
    x ∈ Q.toSubsemigroup ↔ x ∈ Q := Iff.rfl

/-- Top quasi-ideal `Set.univ`. -/
instance instTop : Top (QuasiIdeal S) :=
  ⟨⟨Set.univ, isQuasiIdeal_univ⟩⟩

/-- Bottom quasi-ideal `∅`. -/
instance instBot : Bot (QuasiIdeal S) :=
  ⟨⟨∅, isQuasiIdeal_empty⟩⟩

/-- `OrderTop` instance on `Semigroup.QuasiIdeal S`. -/
instance instOrderTop : OrderTop (QuasiIdeal S) where
  le_top _ _ _ := trivial

/-- `OrderBot` instance on `Semigroup.QuasiIdeal S`. -/
instance instOrderBot : OrderBot (QuasiIdeal S) where
  bot_le _ _ h := False.elim (Set.notMem_empty _ h)

/-- Meet-semilattice structure on `Semigroup.QuasiIdeal S` given by intersection. -/
instance instSemilatticeInf : SemilatticeInf (QuasiIdeal S) where
  inf Q₁ Q₂ := ⟨(Q₁ : Set S) ∩ (Q₂ : Set S), Q₁.isQuasiIdeal.inter Q₂.isQuasiIdeal⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩

/-- Coercion of `⊤ : QuasiIdeal S` to `Set S`. -/
@[simp, norm_cast] theorem coe_top : ((⊤ : QuasiIdeal S) : Set S) = Set.univ := by rfl

/-- Every element of $S$ belongs to `⊤ : QuasiIdeal S`. -/
@[simp] theorem mem_top (x : S) : x ∈ (⊤ : QuasiIdeal S) := trivial

/-- Coercion of `⊥ : QuasiIdeal S` to `Set S`. -/
@[simp, norm_cast] theorem coe_bot : ((⊥ : QuasiIdeal S) : Set S) = ∅ := by rfl

/-- No element of $S$ belongs to `⊥ : QuasiIdeal S`. -/
@[simp] theorem notMem_bot (x : S) : x ∉ (⊥ : QuasiIdeal S) := Set.notMem_empty x

/-- Coercion of `Q₁ ⊓ Q₂` to `Set S`. -/
@[simp, norm_cast] theorem coe_inf (Q₁ Q₂ : QuasiIdeal S) :
    ((Q₁ ⊓ Q₂ : QuasiIdeal S) : Set S) = (Q₁ : Set S) ∩ (Q₂ : Set S) := by rfl

/-- Membership in `Q₁ ⊓ Q₂`. -/
@[simp, grind =] theorem mem_inf {Q₁ Q₂ : QuasiIdeal S} {x : S} :
    x ∈ Q₁ ⊓ Q₂ ↔ x ∈ Q₁ ∧ x ∈ Q₂ := Iff.rfl

end QuasiIdeal

/-! ### 3. Regularity of Direct Products and Meet-Semilattices -/

section ProductAndSemilatticeRegularity

/-- The direct product of two regular semigroups is regular. -/
theorem IsRegular.prod {S T : Type*} [Semigroup S] [Semigroup T] (hS : IsRegular S)
    (hT : IsRegular T) : IsRegular (S × T) := fun p ↦
  isVonNeumannRegularElem_prod_iff.mpr ⟨hS p.1, hT p.2⟩

/-- Every meet-semilattice, regarded as a semigroup via `Semigroup.InfSemigroup`, is regular. -/
theorem InfSemigroup.isRegular (Y : Type*) [SemilatticeInf Y] : IsRegular (InfSemigroup Y) :=
  fun a ↦ a.isIdempotentElem.isVonNeumannRegularElem

end ProductAndSemilatticeRegularity

/-! ### 4. Steinfeld's Characterization of Regular Semigroups -/

section SteinfeldRegularity

open scoped Pointwise

variable {S : Type*} [Semigroup S]

/-- In a regular semigroup $S$, every right ideal $R$ and left ideal $L$ satisfy $R \cap L = R L$.
-/
theorem IsRegular.rightIdeal_inter_leftIdeal_eq_mul {R L : Set S} (hS : IsRegular S)
    (hR : IsRightIdealSet R) (hL : IsLeftIdealSet L) : R ∩ L = R * L := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (hR.mul_leftIdeal_subset_inter hL)
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp (hS a)
  exact hx.eq ▸ Set.mul_mem_mul (hR a x ha.1) ha.2

/-- In a regular semigroup $S$, every right ideal $R$ is idempotent: $R R = R$. -/
theorem IsRegular.rightIdeal_mul_self {R : Set S} (hS : IsRegular S) (hR : IsRightIdealSet R) :
    R * R = R := by
  refine Set.Subset.antisymm hR.mul_self_subset fun a ha ↦ ?_
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp (hS a)
  exact hx.eq ▸ Set.mul_mem_mul (hR a x ha) ha

/-- In a regular semigroup $S$, every left ideal $L$ is idempotent: $L L = L$. -/
theorem IsRegular.leftIdeal_mul_self {L : Set S} (hS : IsRegular S) (hL : IsLeftIdealSet L) :
    L * L = L := by
  refine Set.Subset.antisymm hL.mul_self_subset fun a ha ↦ ?_
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp (hS a)
  have hax : a * (x * a) = a := by rw [← mul_assoc, hx.eq]
  exact hax ▸ Set.mul_mem_mul ha (hL x a ha)

/-- In a regular semigroup $S$, the product $R L$ of a right ideal $R$ and a left ideal $L$ is a
quasi-ideal. -/
theorem IsRegular.isQuasiIdeal_rightIdeal_mul_leftIdeal {R L : Set S} (hS : IsRegular S)
    (hR : IsRightIdealSet R) (hL : IsLeftIdealSet L) : IsQuasiIdeal (R * L) := by
  rw [← hS.rightIdeal_inter_leftIdeal_eq_mul hR hL]
  exact hR.isQuasiIdeal.inter hL.isQuasiIdeal

/-- In a regular semigroup $S$, the product $Q_1 Q_2$ of two quasi-ideals is again a quasi-ideal. -/
theorem IsRegular.isQuasiIdeal_mul {Q₁ Q₂ : Set S} (hS : IsRegular S) (hQ₁ : IsQuasiIdeal Q₁)
    (hQ₂ : IsQuasiIdeal Q₂) : IsQuasiIdeal (Q₁ * Q₂) := by
  obtain ⟨R₁, L₁, hR₁, hL₁, rfl⟩ := isQuasiIdeal_iff_exists_rightIdeal_inter_leftIdeal.mp hQ₁
  obtain ⟨R₂, L₂, hR₂, hL₂, rfl⟩ := isQuasiIdeal_iff_exists_rightIdeal_inter_leftIdeal.mp hQ₂
  rw [hS.rightIdeal_inter_leftIdeal_eq_mul hR₁ hL₁,
    hS.rightIdeal_inter_leftIdeal_eq_mul hR₂ hL₂, ← mul_assoc]
  exact hS.isQuasiIdeal_rightIdeal_mul_leftIdeal (hR₂.mul_right (R₁ * L₁)) hL₂

/-- In a regular semigroup $S$, every quasi-ideal $Q$ satisfies $Q S Q = Q$. -/
theorem IsRegular.quasiIdeal_mul_univ_mul {Q : Set S} (hS : IsRegular S) (hQ : IsQuasiIdeal Q) :
    Q * Set.univ * Q = Q := by
  refine Set.Subset.antisymm hQ.mul_univ_mul_subset fun a ha ↦ ?_
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp (hS a)
  exact hx.eq ▸ Set.mul_mem_mul (Set.mul_mem_mul ha (Set.mem_univ x)) ha

/-- When $S$ is regular, the set `Semigroup.QuasiIdeal S` of all quasi-ideals of $S$ forms a
semigroup under pointwise set multiplication. -/
@[instance_reducible]
def IsRegular.quasiIdealSemigroup (hS : IsRegular S) : Semigroup (QuasiIdeal S) where
  mul Q₁ Q₂ := ⟨(Q₁ : Set S) * (Q₂ : Set S), hS.isQuasiIdeal_mul Q₁.isQuasiIdeal Q₂.isQuasiIdeal⟩
  mul_assoc Q₁ Q₂ Q₃ := QuasiIdeal.ext (mul_assoc (Q₁ : Set S) (Q₂ : Set S) (Q₃ : Set S))

/-- Underlying set of a product in `Semigroup.IsRegular.quasiIdealSemigroup`. -/
theorem IsRegular.quasiIdealSemigroup_mul_coe (hS : IsRegular S) (Q₁ Q₂ : QuasiIdeal S) :
    ((hS.quasiIdealSemigroup.mul Q₁ Q₂ : QuasiIdeal S) : Set S) = (Q₁ : Set S) * (Q₂ : Set S) := by
  rfl

/-- When $S$ is a regular semigroup, its semigroup of quasi-ideals `Semigroup.QuasiIdeal S` is
itself regular (with `⊤` serving as an inner inverse of every quasi-ideal). -/
theorem IsRegular.isRegular_quasiIdeal (hS : IsRegular S) :
    @IsRegular (QuasiIdeal S) hS.quasiIdealSemigroup := by
  let _ : Semigroup (QuasiIdeal S) := hS.quasiIdealSemigroup
  intro Q
  refine isVonNeumannRegularElem_iff.mpr ⟨⊤, isInnerInverse_iff.mpr ?_⟩
  apply QuasiIdeal.ext
  calc
    (((Q * ⊤) * Q : QuasiIdeal S) : Set S)
        = (Q : Set S) * ((⊤ : QuasiIdeal S) : Set S) * (Q : Set S) := by rfl
    _ = (Q : Set S) * Set.univ * (Q : Set S) := by rw [QuasiIdeal.coe_top]
    _ = (Q : Set S) := hS.quasiIdeal_mul_univ_mul Q.isQuasiIdeal

private lemma isVonNeumannRegularElem_of_mem_principal_mul {a : S}
    (ha : a ∈ (({a} : Set S) ∪ ({a} : Set S) * Set.univ) *
      (({a} : Set S) ∪ Set.univ * ({a} : Set S))) :
    IsVonNeumannRegularElem a := by
  rcases Set.mem_mul.mp ha with ⟨r, hr, l, hl, hrl⟩
  rcases hr with rfl | hr
  · rcases hl with rfl | hl
    · exact isVonNeumannRegularElem_iff.mpr ⟨l, isInnerInverse_iff.mpr (by rw [hrl, hrl])⟩
    · rcases Set.mem_mul.mp hl with ⟨t, -, b, rfl, rfl⟩
      exact isVonNeumannRegularElem_iff.mpr ⟨t, isInnerInverse_iff.mpr (by rw [mul_assoc, hrl])⟩
  · rcases Set.mem_mul.mp hr with ⟨b, rfl, s, -, rfl⟩
    rcases hl with rfl | hl
    · exact isVonNeumannRegularElem_iff.mpr ⟨s, isInnerInverse_iff.mpr hrl⟩
    · rcases Set.mem_mul.mp hl with ⟨t, -, c, rfl, rfl⟩
      exact isVonNeumannRegularElem_iff.mpr ⟨s * t, isInnerInverse_iff.mpr <| by
        calc
          c * (s * t) * c = (c * s) * (t * c) := by simp only [mul_assoc]
          _ = c := hrl⟩

end SteinfeldRegularity

section SteinfeldTFAE

open scoped Pointwise

/-- **Steinfeld's regularity theorem** (Steinfeld 1978, Theorem 9.3): for any semigroup $S$, the
following five conditions are equivalent:
1. $S$ is regular;
2. $R \cap L = R L$ for every right ideal $R$ and left ideal $L$ of $S$;
3. $R^2 = R$, $L^2 = L$, and $R L$ is a quasi-ideal for every right ideal $R$ and left ideal $L$;
4. the quasi-ideals of $S$ are closed under set multiplication and form a regular semigroup;
5. $Q S Q = Q$ for every quasi-ideal $Q$ of $S$. -/
theorem isRegular_tfae (S : Type*) [Semigroup S] :
    List.TFAE [
      IsRegular S,
      ∀ R L : Set S, IsRightIdealSet R → IsLeftIdealSet L → R ∩ L = R * L,
      ∀ R L : Set S, IsRightIdealSet R → IsLeftIdealSet L →
        R * R = R ∧ L * L = L ∧ IsQuasiIdeal (R * L),
      (∀ Q₁ Q₂ : Set S, IsQuasiIdeal Q₁ → IsQuasiIdeal Q₂ → IsQuasiIdeal (Q₁ * Q₂)) ∧
        ∀ Q : Set S, IsQuasiIdeal Q → ∃ Q' : Set S, IsQuasiIdeal Q' ∧ Q * Q' * Q = Q,
      ∀ Q : Set S, IsQuasiIdeal Q → Q * Set.univ * Q = Q
    ] := by
  tfae_have 1 → 2 := fun hS _ _ hR hL ↦ hS.rightIdeal_inter_leftIdeal_eq_mul hR hL
  tfae_have 2 → 3 := fun h2 R L hR hL ↦ by
    refine ⟨Set.Subset.antisymm hR.mul_self_subset fun a ha ↦ ?_,
      Set.Subset.antisymm hL.mul_self_subset fun a ha ↦ ?_, ?_⟩
    · have hLa : IsLeftIdealSet ({a} ∪ Set.univ * {a}) := isLeftIdealSet_union_univ_mul {a}
      have haRL : a ∈ R * ({a} ∪ Set.univ * {a}) := by
        rw [← h2 R _ hR hLa]
        exact ⟨ha, Or.inl rfl⟩
      rcases Set.mem_mul.mp haRL with ⟨r, hr, l, hl, hrl⟩
      rcases hl with rfl | hl
      · exact hrl ▸ Set.mul_mem_mul hr ha
      · rcases Set.mem_mul.mp hl with ⟨s, -, b, rfl, rfl⟩
        rw [← mul_assoc] at hrl
        exact hrl ▸ Set.mul_mem_mul (hR r s hr) ha
    · have hRa : IsRightIdealSet ({a} ∪ {a} * Set.univ) := isRightIdealSet_union_mul_univ {a}
      have haRL : a ∈ ({a} ∪ {a} * Set.univ) * L := by
        rw [← h2 _ L hRa hL]
        exact ⟨Or.inl rfl, ha⟩
      rcases Set.mem_mul.mp haRL with ⟨r, hr, l, hl, hrl⟩
      rcases hr with rfl | hr
      · exact hrl ▸ Set.mul_mem_mul ha hl
      · rcases Set.mem_mul.mp hr with ⟨b, rfl, s, -, rfl⟩
        rw [mul_assoc] at hrl
        exact hrl ▸ Set.mul_mem_mul ha (hL s l hl)
    · rw [← h2 R L hR hL]
      exact hR.isQuasiIdeal.inter hL.isQuasiIdeal
  tfae_have 3 → 1 := fun h3 a ↦ by
    let R : Set S := {a} ∪ {a} * Set.univ
    let L : Set S := {a} ∪ Set.univ * {a}
    have hR : IsRightIdealSet R := isRightIdealSet_union_mul_univ {a}
    have hL : IsLeftIdealSet L := isLeftIdealSet_union_univ_mul {a}
    obtain ⟨hRR, hLL, hQ⟩ := h3 R L hR hL
    have haR : a ∈ R := Or.inl rfl
    have haL : a ∈ L := Or.inl rfl
    have ha_mul : a ∈ R * L := by
      have haRR : a ∈ R * R := hRR.symm ▸ haR
      have haLL : a ∈ L * L := hLL.symm ▸ haL
      rcases Set.mem_mul.mp haRR with ⟨r₁, hr₁, r₂, hr₂, hr12⟩
      rcases hr₂ with rfl | hr₂
      · exact hr12 ▸ Set.mul_mem_mul hr₁ haL
      · rcases Set.mem_mul.mp hr₂ with ⟨b, rfl, s, -, rfl⟩
        rcases Set.mem_mul.mp haLL with ⟨l₁, hl₁, l₂, hl₂, hl12⟩
        rcases hl₁ with rfl | hl₁
        · exact hl12 ▸ Set.mul_mem_mul haR hl₂
        · rcases Set.mem_mul.mp hl₁ with ⟨t, -, c, rfl, rfl⟩
          have hmemR : c ∈ (R * L) * Set.univ := by
            rw [← mul_assoc] at hr12
            exact hr12 ▸ Set.mul_mem_mul (Set.mul_mem_mul hr₁ haL) (Set.mem_univ s)
          have hmemL : c ∈ Set.univ * (R * L) := by
            rw [mul_assoc] at hl12
            exact hl12 ▸ Set.mul_mem_mul (Set.mem_univ t) (Set.mul_mem_mul haR hl₂)
          exact isQuasiIdeal_iff.mp hQ ⟨hmemR, hmemL⟩
    exact isVonNeumannRegularElem_of_mem_principal_mul ha_mul
  tfae_have 1 → 4 := fun hS ↦
    ⟨fun _ _ h₁ h₂ ↦ hS.isQuasiIdeal_mul h₁ h₂,
      fun Q hQ ↦ ⟨Set.univ, isQuasiIdeal_univ, hS.quasiIdeal_mul_univ_mul hQ⟩⟩
  tfae_have 4 → 5 := fun h4 Q hQ ↦ by
    obtain ⟨Q', -, hQQ'⟩ := h4.2 Q hQ
    refine Set.Subset.antisymm hQ.mul_univ_mul_subset ?_
    calc
      Q = Q * Q' * Q := hQQ'.symm
      _ ⊆ Q * Set.univ * Q :=
        Set.mul_subset_mul (Set.mul_subset_mul_left (Set.subset_univ Q')) Set.Subset.rfl
  tfae_have 5 → 1 := fun h5 a ↦ by
    let R : Set S := {a} ∪ {a} * Set.univ
    let L : Set S := {a} ∪ Set.univ * {a}
    have hR : IsRightIdealSet R := isRightIdealSet_union_mul_univ {a}
    have hL : IsLeftIdealSet L := isLeftIdealSet_union_univ_mul {a}
    have hQ : IsQuasiIdeal (R ∩ L) := hR.isQuasiIdeal.inter hL.isQuasiIdeal
    have haQ : a ∈ (R ∩ L) * Set.univ * (R ∩ L) := (h5 (R ∩ L) hQ).symm ▸ ⟨Or.inl rfl, Or.inl rfl⟩
    rcases Set.mem_mul.mp haQ with ⟨y, hy, q₂, hq₂, hya⟩
    rcases Set.mem_mul.mp hy with ⟨q₁, hq₁, s, -, rfl⟩
    have haRL : a ∈ R * L := by
      rw [← hya]
      exact Set.mul_mem_mul (hR q₁ s hq₁.1) hq₂.2
    exact isVonNeumannRegularElem_of_mem_principal_mul haRL
  tfae_finish

end SteinfeldTFAE

/-! ### 5. Positive, Negative, and Separation Witnesses -/

section Witnesses

open scoped Pointwise

/-- `LeftZeroSemigroup Bool` is a nontrivial regular semigroup. -/
theorem isRegular_leftZeroSemigroup_bool : IsRegular (LeftZeroSemigroup Bool) := fun a ↦
  isVonNeumannRegularElem_iff.mpr
    ⟨a, isInnerInverse_iff.mpr (by simp only [LeftZeroSemigroup.mul_eq])⟩

/-- `RightZeroSemigroup Bool` is a nontrivial regular semigroup. -/
theorem isRegular_rightZeroSemigroup_bool : IsRegular (RightZeroSemigroup Bool) := fun a ↦
  isVonNeumannRegularElem_iff.mpr
    ⟨a, isInnerInverse_iff.mpr (by simp only [RightZeroSemigroup.mul_eq])⟩

/-- `InfSemigroup Bool` is a nontrivial regular meet-semilattice semigroup. -/
theorem isRegular_infSemigroup_bool : IsRegular (InfSemigroup Bool) :=
  InfSemigroup.isRegular Bool

/-- The rectangular band `LeftZeroSemigroup Bool × RightZeroSemigroup Bool` is regular. -/
theorem isRegular_leftZero_prod_rightZero_bool :
    IsRegular (LeftZeroSemigroup Bool × RightZeroSemigroup Bool) :=
  isRegular_leftZeroSemigroup_bool.prod isRegular_rightZeroSemigroup_bool

/-- The symmetric group `Equiv.Perm (Fin 3)` is a nontrivial non-abelian regular semigroup. -/
theorem isRegular_perm_fin_three : IsRegular (Equiv.Perm (Fin 3)) :=
  Group.isRegular (Equiv.Perm (Fin 3))

/-- `Multiplicative ℕ` is not a regular semigroup: `Multiplicative.ofAdd 1` has no inner inverse. -/
theorem not_isRegular_multiplicative_nat : ¬ IsRegular (Multiplicative ℕ) := by
  intro h
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff.mp (h (Multiplicative.ofAdd 1))
  have hadd := congrArg Multiplicative.toAdd hx.eq
  simp only [toAdd_mul, toAdd_ofAdd] at hadd
  omega

/-- In the regular rectangular band `LeftZeroSemigroup Bool × RightZeroSemigroup Bool`, the
singleton `{(⟨true⟩, ⟨true⟩)}` is a proper nonempty quasi-ideal satisfying $Q S Q = Q$ that is
neither a left ideal nor a right ideal. -/
theorem proper_quasiIdeal_rectBand_bool :
    let S := LeftZeroSemigroup Bool × RightZeroSemigroup Bool
    let Q : Set S := {(⟨true⟩, ⟨true⟩)}
    Q.Nonempty ∧ Q ≠ Set.univ ∧ IsQuasiIdeal Q ∧ ¬ IsLeftIdealSet Q ∧ ¬ IsRightIdealSet Q ∧
      Q * Set.univ * Q = Q := by
  let S := LeftZeroSemigroup Bool × RightZeroSemigroup Bool
  let t : S := (⟨true⟩, ⟨true⟩)
  let Q : Set S := {t}
  have hQ : IsQuasiIdeal Q := by
    refine isQuasiIdeal_iff_forall.mpr fun a b s t' ha hb h ↦ ?_
    rcases ha with rfl
    rcases hb with rfl
    have h2 : s.2.val = true := congrArg (fun p : S ↦ p.2.val) h
    exact Prod.ext rfl (RightZeroSemigroup.ext h2)
  refine ⟨⟨t, rfl⟩, fun hEq ↦ ?_, hQ, fun hL ↦ ?_, fun hR ↦ ?_,
    isRegular_leftZero_prod_rightZero_bool.quasiIdeal_mul_univ_mul hQ⟩
  · have hmem := (Set.ext_iff.mp hEq (⟨false⟩, ⟨false⟩)).mpr trivial
    exact absurd (congrArg (fun p : S ↦ p.1.val) hmem) (by decide)
  · have hmem : ((⟨false⟩, ⟨true⟩) : S) * t ∈ Q := hL (⟨false⟩, ⟨true⟩) t rfl
    exact absurd (congrArg (fun p : S ↦ p.1.val) hmem) (by decide)
  · have hmem : t * ((⟨true⟩, ⟨false⟩) : S) ∈ Q := hR t (⟨true⟩, ⟨false⟩) rfl
    exact absurd (congrArg (fun p : S ↦ p.2.val) hmem) (by decide)

/-- In the non-regular semigroup `Multiplicative ℕ`, the set of elements with additive value at
least $1$ is a proper nonempty quasi-ideal violating Steinfeld's identity $Q S Q = Q$. -/
theorem proper_quasiIdeal_multiplicative_nat_not_mul_univ_mul :
    let Q : Set (Multiplicative ℕ) := {x | 1 ≤ Multiplicative.toAdd x}
    Q.Nonempty ∧ Q ≠ Set.univ ∧ IsQuasiIdeal Q ∧ Q * Set.univ * Q ≠ Q := by
  let Q : Set (Multiplicative ℕ) := {x | 1 ≤ Multiplicative.toAdd x}
  have hR : IsRightIdealSet Q := isRightIdealSet_iff.mpr fun x s hx ↦ by
    change 1 ≤ Multiplicative.toAdd (x * s)
    simp only [toAdd_mul]
    have hx' : 1 ≤ Multiplicative.toAdd x := hx
    omega
  refine ⟨⟨Multiplicative.ofAdd 1, by simp⟩, fun hEq ↦ ?_, hR.isQuasiIdeal, fun hEq ↦ ?_⟩
  · have hmem := (Set.ext_iff.mp hEq (Multiplicative.ofAdd 0)).mpr trivial
    change 1 ≤ Multiplicative.toAdd (Multiplicative.ofAdd 0) at hmem
    simp only [toAdd_ofAdd] at hmem
    omega
  · have hmem : Multiplicative.ofAdd 1 ∈ Q * Set.univ * Q := by
      rw [hEq]
      simp
    rcases Set.mem_mul.mp hmem with ⟨y, hy, b, hb, hEq1⟩
    rcases Set.mem_mul.mp hy with ⟨a, ha, s, -, rfl⟩
    have hadd := congrArg Multiplicative.toAdd hEq1
    simp only [toAdd_mul, toAdd_ofAdd] at hadd
    have ha' : 1 ≤ Multiplicative.toAdd a := ha
    have hb' : 1 ≤ Multiplicative.toAdd b := hb
    omega

end Witnesses

end Semigroup
