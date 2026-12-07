module

public import PaperLib.RingTheory.Derivation.RingDerivation.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Defs
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Posner's Commuting Theorem and the Bell–Martindale Central-Ideal Theorem

This module develops elementwise sandwich and two-torsion criteria for prime and semiprime
two-sided ideals of possibly non-unital associative rings, the characteristic-free
Almahdi–Mamouni–Tamekkante prime-ideal commuting dichotomy and Posner's commuting derivation
theorem, and semiprime ideal-commuting centrality together with the Bell–Martindale central-ideal
theorem and sharpness counterexamples:

1. **Non-unital elementwise sandwich criteria and prime `2`-torsion dichotomy**: McCoy's sandwich
   criteria `∀ r, a * r * b ∈ P` and `∀ r, a * r * a ∈ T` for `TwoSidedIdeal.IsPrime` and
   `TwoSidedIdeal.IsSemiprime` without unitality, ideal-restricted semiprime sandwiches
   `a * I * a ⊆ T → a ∈ T`, direct-product semiprimality, the prime `2`-torsion dichotomy between
   `2R ⊆ P` and `2`-torsion-freeness of `R / P`, unital `ringChar (R ⧸ P) ≠ 2` characterizations,
   and the semiprime separation witness `Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ`.
2. **Prime-ideal commuting dichotomy and Posner's commuting theorem**: for any prime two-sided
   ideal `P` (not assumed `d`-differential) and `d : RingDerivation R` that is `P`-commuting on `R`
   (`Ring.IsIdealCommutingOn d P Set.univ`, i.e., `∀ x, ⁅d x, x⁆ ∈ P`), either `∀ x, d x ∈ P` or
   `R / P` is commutative; specializing to `P = ⊥` yields Posner's commuting derivation theorem on
   `[IsPrimeRing R]`.
3. **Semiprime ideal-commuting centrality and the Bell–Martindale theorem**: on a possibly
   non-unital `[IsSemiprimeRing R]`, any derivation `d` commuting on a two-sided ideal `I` maps `I`
   into `Set.center R`, and whenever `∃ x ∈ I, d x ≠ 0`, `R` admits an explicit nonzero central
   two-sided ideal `{x * d u₀ | x ∈ I}`, with sharpness witnesses on `ℚ × M₂(ℚ)` and
   `M₂(ℚ) × M₂(ℚ)`.

## Main declarations

- `TwoSidedIdeal.IsPrime.mem_or_mem_of_forall_mul_mul_mem_nonUnital`,
  `TwoSidedIdeal.isPrime_iff_forall_mul_mul_mem_nonUnital`.
- `TwoSidedIdeal.IsSemiprime.mem_of_forall_mul_mul_mem`,
  `TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem_nonUnital`,
  `TwoSidedIdeal.IsSemiprime.mem_of_forall_mem_mul_mul_mem`,
  `IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero`,
  `IsSemiprimeRing.eq_zero_of_forall_mem_mul_mul_eq_zero`,
  `IsSemiprimeRing.iff_forall_mul_mul_eq_zero_nonUnital`,
  `IsSemiprimeRing.prod_iff`, `IsSemiprimeRing.instProd`.
- `TwoSidedIdeal.IsPrime.forall_two_nsmul_mem_or_imp_mem`,
  `TwoSidedIdeal.IsPrime.mem_of_two_nsmul_mem_of_exists`,
  `IsPrimeRing.eq_zero_of_two_nsmul_eq_zero_of_exists`,
  `TwoSidedIdeal.IsPrime.ringChar_quotient_ne_two_iff`, `IsPrimeRing.ringChar_ne_two_iff`.
- `RingDerivation.forall_apply_mem_or_lie_mem_of_isPrime`,
  `RingDerivation.forall_apply_mem_or_mul_comm_quotient_of_isPrime`,
  `RingDerivation.forall_apply_mem_or_mul_comm_quotient_of_isIdealCommutingOn`,
  `RingDerivation.eq_zero_or_mul_comm_of_isCommutingOn_univ`,
  `RingDerivation.eq_zero_of_isCommutingOn_univ`.
- `RingDerivation.apply_mem_center_of_isCommutingOn_ideal`,
  `RingDerivation.apply_mem_center_of_isCommutingOn_univ`,
  `RingDerivation.exists_twoSidedIdeal_eq_image_mul_ne_bot_subset_center`,
  `RingDerivation.exists_central_twoSidedIdeal_ne_bot_of_isCommutingOn_ideal`.
- `TwoSidedIdeal.isSemiprimeRing_matrix_zmod_two_prod_rat`,
  `RingDerivation.exists_isCommutingOn_ideal_not_apply_mem_center_rat_prod_matrix`,
  `RingDerivation.exists_isCommutingOn_ideal_ne_zero_no_central_ideal_matrix_prod`.
-/

public section

/-! ### 1. Non-unital elementwise sandwich criteria and prime two-torsion dichotomy -/

namespace TwoSidedIdeal

section NonUnitalRing

variable {R : Type*} [NonUnitalRing R]

private lemma span_mul_top_mul_span_le {K : TwoSidedIdeal R} {a b : R}
    (hab : ∀ r : R, a * r * b ∈ K) :
    span {a} * ⊤ * span {b} ≤ K := by
  let V : TwoSidedIdeal R := TwoSidedIdeal.mk' {y : R | ∀ r : R, a * r * y ∈ K}
    (fun r ↦ by rw [mul_zero]; exact K.zero_mem)
    (fun h₁ h₂ r ↦ by rw [mul_add]; exact K.add_mem (h₁ r) (h₂ r))
    (fun h r ↦ by rw [mul_neg]; exact K.neg_mem (h r))
    (fun {c _} h r ↦ by rw [← _root_.mul_assoc, _root_.mul_assoc a r c]; exact h (r * c))
    (fun {_ c} h r ↦ by rw [← _root_.mul_assoc]; exact K.mul_mem_right _ c (h r))
  have hbV : span {b} ≤ V :=
    span_le.mpr (Set.singleton_subset_iff.mpr ((TwoSidedIdeal.mem_mk' ..).mpr hab))
  let U : TwoSidedIdeal R := TwoSidedIdeal.mk' {x : R | ∀ r : R, ∀ y ∈ span {b}, x * r * y ∈ K}
    (fun r y _ ↦ by rw [zero_mul, zero_mul]; exact K.zero_mem)
    (fun h₁ h₂ r y hy ↦ by rw [add_mul, add_mul]; exact K.add_mem (h₁ r y hy) (h₂ r y hy))
    (fun h r y hy ↦ by rw [neg_mul, neg_mul]; exact K.neg_mem (h r y hy))
    (fun {c _} h r y hy ↦ by
      rw [_root_.mul_assoc c, _root_.mul_assoc c]; exact K.mul_mem_left c _ (h r y hy))
    (fun {x c} h r y hy ↦ by rw [_root_.mul_assoc x c r]; exact h (c * r) y hy)
  have haU : span {a} ≤ U := span_le.mpr <| Set.singleton_subset_iff.mpr <|
    (TwoSidedIdeal.mem_mk' ..).mpr fun r _ hy ↦ (TwoSidedIdeal.mem_mk' ..).mp (hbV hy) r
  refine mul_le.mpr fun w hw y hy ↦ mul_induction_on hw
    (fun x hx r _ ↦ (TwoSidedIdeal.mem_mk' ..).mp (haU hx) r y hy)
    (by rw [zero_mul]; exact K.zero_mem)
    (fun _ _ h₁ h₂ ↦ by rw [add_mul]; exact K.add_mem h₁ h₂)
    (fun _ h₁ ↦ by rw [neg_mul]; exact K.neg_mem h₁)

/-- Elementwise McCoy sandwich elimination for a prime two-sided ideal $P$ of a possibly
non-unital associative ring $R$: if $a r b \in P$ for all $r \in R$, then $a \in P$ or $b \in P$. -/
theorem IsPrime.mem_or_mem_of_forall_mul_mul_mem_nonUnital {P : TwoSidedIdeal R} (hP : P.IsPrime)
    {a b : R} (h : ∀ r : R, a * r * b ∈ P) : a ∈ P ∨ b ∈ P := by
  rcases hP.le_or_le (span_mul_top_mul_span_le h) with haTop | hb
  · refine Or.inl <| ((hP.le_or_le haTop).resolve_right fun htop ↦
      hP.ne_top (top_le_iff.mp htop)) (subset_span rfl)
  · exact Or.inr (hb (subset_span rfl))

/-- Non-unital McCoy elementwise sandwich characterization of prime two-sided ideals: $P$ is prime
if and only if $P \ne \top$ and $(\forall r,\; a r b \in P) \implies a \in P \lor b \in P$. -/
theorem isPrime_iff_forall_mul_mul_mem_nonUnital {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P := by
  refine ⟨fun hP ↦ ⟨hP.ne_top, fun a b h ↦ hP.mem_or_mem_of_forall_mul_mul_mem_nonUnital h⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun {I J} hIJ ↦ ?_⟩⟩
  by_cases hI : I ≤ P
  · exact Or.inl hI
  · obtain ⟨a, haI, haP⟩ : ∃ a ∈ I, a ∉ P := by by_contra! hle; exact hI hle
    exact Or.inr fun b hbJ ↦
      (h a b fun r ↦ hIJ (mul_mem_mul (I.mul_mem_right a r haI) hbJ)).resolve_left haP

/-- Elementwise sandwich elimination for a semiprime two-sided ideal $T$ of a possibly non-unital
associative ring $R$: if $a r a \in T$ for all $r \in R$, then $a \in T$. -/
theorem IsSemiprime.mem_of_forall_mul_mul_mem {T : TwoSidedIdeal R} (hT : T.IsSemiprime) {a : R}
    (ha : ∀ r : R, a * r * a ∈ T) : a ∈ T := by
  let A : TwoSidedIdeal R := span {a}
  have h4 : (A * A) * (A * A) ≤ T := calc
    (A * A) * (A * A) = A * (A * A * A) := by rw [mul_assoc A A (A * A), ← mul_assoc A A A]
    _ ≤ A * A * A := mul_le_right
    _ ≤ A * ⊤ * A := mul_le_mul_right (mul_le_mul_left le_top A) A
    _ ≤ T := span_mul_top_mul_span_le ha
  exact hT.le_of_mul_self_le (hT.le_of_mul_self_le h4) (subset_span rfl)

/-- Non-unital elementwise sandwich characterization of semiprime two-sided ideals: $T$ is
semiprime if and only if $(\forall r,\; a r a \in T) \implies a \in T$ for all $a \in R$. -/
theorem isSemiprime_iff_forall_mul_mul_mem_nonUnital {T : TwoSidedIdeal R} :
    T.IsSemiprime ↔ ∀ a : R, (∀ r : R, a * r * a ∈ T) → a ∈ T :=
  ⟨fun hT _ ha ↦ hT.mem_of_forall_mul_mul_mem ha,
    fun h ↦ ⟨fun {J} hJ a haJ ↦ h a fun r ↦ hJ (mul_mem_mul (J.mul_mem_right a r haJ) haJ)⟩⟩

/-- Ideal-restricted sandwich elimination for a semiprime two-sided ideal $T$: if $a \in I$ and
$a y a \in T$ for every $y \in I$, then $a \in T$. -/
theorem IsSemiprime.mem_of_forall_mem_mul_mul_mem {T I : TwoSidedIdeal R} (hT : T.IsSemiprime)
    {a : R} (haI : a ∈ I) (h : ∀ y ∈ I, a * y * a ∈ T) : a ∈ T := by
  refine hT.mem_of_forall_mul_mul_mem fun r ↦ hT.mem_of_forall_mul_mul_mem fun s ↦ ?_
  have hmem : r * a * s * a * r ∈ I :=
    I.mul_mem_right (r * a * s * a) r (I.mul_mem_left (r * a * s) a haI)
  simpa only [_root_.mul_assoc] using h (r * a * s * a * r) hmem

/-- If a prime two-sided ideal $P$ of a possibly non-unital associative ring $R$ does not contain
$2R$, then $R / P$ is $2$-torsion-free: $(2 : \mathbb{N}) \bullet x \in P \implies x \in P$. -/
theorem IsPrime.mem_of_two_nsmul_mem_of_exists {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (h2 : ∃ y : R, (2 : ℕ) • y ∉ P) {x : R} (hx : (2 : ℕ) • x ∈ P) : x ∈ P := by
  obtain ⟨y, hy⟩ := h2
  refine (hP.mem_or_mem_of_forall_mul_mul_mem_nonUnital (a := (2 : ℕ) • y) (b := x)
    fun r ↦ ?_).resolve_left hy
  have heq : ((2 : ℕ) • y) * r * x = y * r * ((2 : ℕ) • x) := by
    rw [two_nsmul, two_nsmul, add_mul, add_mul, mul_add]
  rw [heq]
  exact P.mul_mem_left (y * r) ((2 : ℕ) • x) hx

/-- Prime `2`-torsion dichotomy over a possibly non-unital associative ring $R$: for any prime
two-sided ideal $P$, either $2R \subseteq P$ or $R / P$ is $2$-torsion-free. -/
theorem IsPrime.forall_two_nsmul_mem_or_imp_mem {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    (∀ x : R, (2 : ℕ) • x ∈ P) ∨ ∀ x : R, (2 : ℕ) • x ∈ P → x ∈ P := by
  by_cases h2 : ∃ y : R, (2 : ℕ) • y ∉ P
  · exact Or.inr fun _ hx ↦ hP.mem_of_two_nsmul_mem_of_exists h2 hx
  · push Not at h2
    exact Or.inl h2

/-- The two alternatives in `TwoSidedIdeal.IsPrime.forall_two_nsmul_mem_or_imp_mem` are mutually
exclusive because $P \ne \top$. -/
theorem IsPrime.not_forall_two_nsmul_mem_and_imp_mem {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    ¬ ((∀ x : R, (2 : ℕ) • x ∈ P) ∧ ∀ x : R, (2 : ℕ) • x ∈ P → x ∈ P) := by
  rintro ⟨hall, himp⟩
  exact hP.ne_top (eq_top_iff.mpr fun x _ ↦ himp x (hall x))

end NonUnitalRing

end TwoSidedIdeal

section SemiprimeAndPrimeRingsNonUnital

variable {R : Type*} [NonUnitalRing R]

namespace IsSemiprimeRing

/-- Non-unital elementwise characterization of semiprime associative rings: $R$ is semiprime if
and only if $(\forall r,\; a r a = 0) \implies a = 0$ for all $a \in R$. -/
theorem iff_forall_mul_mul_eq_zero_nonUnital :
    IsSemiprimeRing R ↔ ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by
  simp only [isSemiprimeRing_iff_isSemiprime_bot,
    TwoSidedIdeal.isSemiprime_iff_forall_mul_mul_mem_nonUnital, TwoSidedIdeal.mem_bot R]

/-- A direct product $R \times S$ of possibly non-unital associative rings is semiprime if and
only if both $R$ and $S$ are semiprime. -/
theorem prod_iff {S : Type*} [NonUnitalRing S] :
    IsSemiprimeRing (R × S) ↔ IsSemiprimeRing R ∧ IsSemiprimeRing S := by
  simp only [iff_forall_mul_mul_eq_zero_nonUnital]
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨hR, hS⟩ ⟨a, b⟩ hab ↦ ?_⟩
  · exact congrArg Prod.fst <| h (a, 0) fun ⟨r, _⟩ ↦ Prod.ext (ha r) (by simp)
  · exact congrArg Prod.snd <| h (0, b) fun ⟨_, s⟩ ↦ Prod.ext (by simp) (hb s)
  · exact Prod.ext (hR a fun r ↦ congrArg Prod.fst (hab (r, 0)))
      (hS b fun s ↦ congrArg Prod.snd (hab (0, s)))

/-- In a possibly non-unital semiprime ring $R$, if $a r a = 0$ for all $r \in R$, then $a = 0$. -/
theorem eq_zero_of_forall_mul_mul_eq_zero [IsSemiprimeRing R] {a : R}
    (ha : ∀ r : R, a * r * a = 0) : a = 0 :=
  (TwoSidedIdeal.mem_bot R).mp <|
    isSemiprime_bot.mem_of_forall_mul_mul_mem fun r ↦ (TwoSidedIdeal.mem_bot R).mpr (ha r)

/-- Ideal-restricted sandwich vanishing in a possibly non-unital semiprime ring $R$: for any
two-sided ideal $I$, if $a \in I$ and $a y a = 0$ for all $y \in I$, then $a = 0$. -/
theorem eq_zero_of_forall_mem_mul_mul_eq_zero [IsSemiprimeRing R] {I : TwoSidedIdeal R} {a : R}
    (haI : a ∈ I) (h : ∀ y ∈ I, a * y * a = 0) : a = 0 :=
  (TwoSidedIdeal.mem_bot R).mp <|
    isSemiprime_bot.mem_of_forall_mem_mul_mul_mem haI fun y hy ↦
      (TwoSidedIdeal.mem_bot R).mpr (h y hy)

/-- The direct product of two possibly non-unital semiprime associative rings is semiprime. -/
instance instProd {S : Type*} [NonUnitalRing S] [IsSemiprimeRing R] [IsSemiprimeRing S] :
    IsSemiprimeRing (R × S) :=
  prod_iff.mpr ⟨inferInstance, inferInstance⟩

end IsSemiprimeRing

namespace IsPrimeRing

/-- In a possibly non-unital prime ring $R$ with $2R \ne \{0\}$, $(2 : \mathbb{N}) \bullet x = 0$
forces $x = 0$. -/
theorem eq_zero_of_two_nsmul_eq_zero_of_exists [IsPrimeRing R] (h2 : ∃ y : R, (2 : ℕ) • y ≠ 0)
    {x : R} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  obtain ⟨y, hy⟩ := h2
  exact (TwoSidedIdeal.mem_bot R).mp <|
    IsPrimeRing.isPrime_bot.mem_of_two_nsmul_mem_of_exists
      ⟨y, fun hmem ↦ hy ((TwoSidedIdeal.mem_bot R).mp hmem)⟩ ((TwoSidedIdeal.mem_bot R).mpr hx)

/-- Prime `2`-torsion dichotomy for a possibly non-unital prime ring $R$: either $2R = \{0\}$ or
$R$ is $2$-torsion-free. -/
theorem forall_two_nsmul_eq_zero_or_imp_eq_zero [IsPrimeRing R] :
    (∀ x : R, (2 : ℕ) • x = 0) ∨ ∀ x : R, (2 : ℕ) • x = 0 → x = 0 := by
  simpa only [TwoSidedIdeal.mem_bot R] using
    (IsPrimeRing.isPrime_bot (R := R)).forall_two_nsmul_mem_or_imp_mem

end IsPrimeRing

end SemiprimeAndPrimeRingsNonUnital

section UnitalRingChar

variable {R : Type*} [Ring R]

namespace IsPrimeRing

/-- In a unital prime ring $R$, $\mathrm{ringChar}(R) \ne 2$ if and only if $(2 : R) \ne 0$. -/
theorem ringChar_ne_two_iff_two_ne_zero [IsPrimeRing R] :
    ringChar R ≠ 2 ↔ (2 : R) ≠ 0 := by
  refine not_congr ⟨fun h ↦ ?_, fun h2 ↦ ?_⟩
  · have hcast : ((2 : ℕ) : R) = 0 := (ringChar.spec R 2).mpr (by rw [h])
    simpa using hcast
  · have hdvd : ringChar R ∣ 2 := (ringChar.spec R 2).mp (by simpa using h2)
    exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left CharP.ringChar_ne_one

/-- In a unital prime ring $R$, $\mathrm{ringChar}(R) \ne 2$ if and only if $R$ is
$2$-torsion-free ($\forall x,\; (2 : \mathbb{N}) \bullet x = 0 \implies x = 0$). -/
theorem ringChar_ne_two_iff [IsPrimeRing R] :
    ringChar R ≠ 2 ↔ ∀ x : R, (2 : ℕ) • x = 0 → x = 0 := by
  rw [ringChar_ne_two_iff_two_ne_zero]
  have h2one : (2 : ℕ) • (1 : R) = 2 := by rw [two_nsmul, one_add_one_eq_two]
  refine ⟨fun h2 _ hx ↦ eq_zero_of_two_nsmul_eq_zero_of_exists ⟨1, h2one.symm ▸ h2⟩ hx,
    fun hall h2 ↦ one_ne_zero (hall 1 (h2one.trans h2))⟩

end IsPrimeRing

namespace TwoSidedIdeal

/-- For a prime two-sided ideal $P$ of a unital associative ring $R$,
$\mathrm{ringChar}(R / P) \ne 2$ if and only if $(2 : R) \notin P$. -/
theorem IsPrime.ringChar_quotient_ne_two_iff_two_notMem {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    ringChar (R ⧸ P) ≠ 2 ↔ (2 : R) ∉ P := by
  have : P.IsPrime := hP
  rw [IsPrimeRing.ringChar_ne_two_iff_two_ne_zero]
  have hmk : Quotient.mk P (2 : R) = (2 : R ⧸ P) := by rw [← Quotient.coe_mkRingHom, map_ofNat]
  rw [← hmk, ne_eq, Quotient.eq_zero_iff_mem]

/-- For a prime two-sided ideal $P$ of a unital associative ring $R$,
$\mathrm{ringChar}(R / P) \ne 2$ if and only if $R / P$ is $2$-torsion-free. -/
theorem IsPrime.ringChar_quotient_ne_two_iff_quotient {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    ringChar (R ⧸ P) ≠ 2 ↔ ∀ x : R ⧸ P, (2 : ℕ) • x = 0 → x = 0 := by
  have : P.IsPrime := hP; exact IsPrimeRing.ringChar_ne_two_iff

/-- For a prime two-sided ideal $P$ of a unital associative ring $R$,
$\mathrm{ringChar}(R / P) \ne 2$ if and only if $(2 : \mathbb{N}) \bullet x \in P \implies x \in P$
for every $x \in R$. -/
theorem IsPrime.ringChar_quotient_ne_two_iff {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    ringChar (R ⧸ P) ≠ 2 ↔ ∀ x : R, (2 : ℕ) • x ∈ P → x ∈ P := by
  rw [hP.ringChar_quotient_ne_two_iff_quotient]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · refine Quotient.eq_zero_iff_mem.mp (h (Quotient.mk P x) ?_)
    rwa [← map_nsmul, Quotient.eq_zero_iff_mem]
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective P y
    rw [← map_nsmul, Quotient.eq_zero_iff_mem] at hy
    exact Quotient.eq_zero_iff_mem.mpr (h x hy)

end TwoSidedIdeal

end UnitalRingChar

/-! ### 2. Almahdi–Mamouni–Tamekkante prime-ideal dichotomy and Posner's commuting theorem -/

namespace RingDerivation

section Posner

variable {R : Type*} [NonUnitalRing R]

private lemma lie_apply_sub_lie_apply_eq (d : RingDerivation R) (x y : R) :
    ⁅d x, y⁆ - ⁅x, d y⁆ = ⁅d (x + y), x + y⁆ - ⁅d x, x⁆ - ⁅d y, y⁆ := by
  simp only [map_add, Ring.lie_def, add_mul, mul_add]; abel

private lemma lie_mul_apply_eq (d : RingDerivation R) (x y : R) :
    ⁅x, y⁆ * d x =
      (⁅d x, y⁆ - ⁅x, d y⁆) * x + (y * ⁅d x, x⁆ + y * ⁅d x, x⁆) -
        (⁅d x, y * x⁆ - ⁅x, d (y * x)⁆) := by
  simp only [d.leibniz, Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]; abel

private lemma lie_mul_mul_eq (x r y z : R) :
    ⁅x, r⁆ * y * z = ⁅x, r * y⁆ * z - r * (⁅x, y⁆ * z) := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]; abel

/-- **Almahdi–Mamouni–Tamekkante prime-ideal commuting dichotomy** (characteristic-free, possibly
non-unital, without assuming $P$ is $d$-differential): if $P$ is a prime two-sided ideal of $R$
and $\lbrack d(x), x \rbrack \in P$ for all $x \in R$, then either $d(R) \subseteq P$ or
$\lbrack x, y \rbrack \in P$ for all $x, y \in R$. -/
theorem forall_apply_mem_or_lie_mem_of_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (d : RingDerivation R) (h : ∀ x : R, ⁅d x, x⁆ ∈ P) :
    (∀ x : R, d x ∈ P) ∨ ∀ x y : R, ⁅x, y⁆ ∈ P := by
  have hpolar : ∀ x y : R, ⁅d x, y⁆ - ⁅x, d y⁆ ∈ P := fun x y ↦ by
    rw [lie_apply_sub_lie_apply_eq]
    exact P.sub_mem (P.sub_mem (h (x + y)) (h x)) (h y)
  have hstep1 : ∀ x y : R, ⁅x, y⁆ * d x ∈ P := fun x y ↦ by
    rw [lie_mul_apply_eq]
    have hyx : y * ⁅d x, x⁆ ∈ P := P.mul_mem_left y _ (h x)
    exact P.sub_mem (P.add_mem (P.mul_mem_right _ x (hpolar x y)) (P.add_mem hyx hyx))
      (hpolar x (y * x))
  have hsand : ∀ x r y : R, ⁅x, r⁆ * y * d x ∈ P := fun x r y ↦ by
    rw [lie_mul_mul_eq]
    exact P.sub_mem (hstep1 x (r * y)) (P.mul_mem_left r _ (hstep1 x y))
  have hpt : ∀ x : R, d x ∈ P ∨ ∀ r : R, ⁅x, r⁆ ∈ P := fun x ↦ by
    by_cases hdx : d x ∈ P
    · exact Or.inl hdx
    · exact Or.inr fun r ↦
        (hP.mem_or_mem_of_forall_mul_mul_mem_nonUnital (hsand x r)).resolve_right hdx
  by_contra! hnot
  obtain ⟨⟨a, ha⟩, ⟨b, r₀, hb⟩⟩ := hnot
  have haB : ∀ r : R, ⁅a, r⁆ ∈ P := (hpt a).resolve_left ha
  have hbA : d b ∈ P := (hpt b).resolve_right fun hbB ↦ hb (hbB r₀)
  rcases hpt (a + b) with habA | habB
  · have hda : d a = d (a + b) - d b := by rw [map_add, add_sub_cancel_right]
    exact ha (hda ▸ P.sub_mem habA hbA)
  · have hbr₀ : ⁅b, r₀⁆ = ⁅a + b, r₀⁆ - ⁅a, r₀⁆ := by
      simp only [Ring.lie_def, add_mul, mul_add]; abel
    exact hb (hbr₀ ▸ P.sub_mem (habB r₀) (haB r₀))

/-- Quotient-commutativity form of the Almahdi–Mamouni–Tamekkante prime-ideal dichotomy: if $P$ is
a prime two-sided ideal of $R$ and $\lbrack d(x), x \rbrack \in P$ for all $x \in R$, then either
$d(R) \subseteq P$ or the quotient ring $R / P$ is commutative. -/
theorem forall_apply_mem_or_mul_comm_quotient_of_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime)
    (d : RingDerivation R) (h : ∀ x : R, ⁅d x, x⁆ ∈ P) :
    (∀ x : R, d x ∈ P) ∨ ∀ x y : R ⧸ P, x * y = y * x := by
  refine (forall_apply_mem_or_lie_mem_of_isPrime hP d h).imp_right fun hcomm x y ↦ ?_
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P x
  obtain ⟨b, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective P y
  refine sub_eq_zero.mp ?_
  rw [← map_mul, ← map_mul, ← map_sub, TwoSidedIdeal.Quotient.eq_zero_iff_mem]; exact hcomm a b

/-- `Ring.IsIdealCommutingOn` formulation of the Almahdi–Mamouni–Tamekkante prime-ideal commuting
dichotomy: if $P$ is a prime two-sided ideal of $R$ and $d$ is $P$-commuting on $R$
(`Ring.IsIdealCommutingOn d P Set.univ`), then either $d(R) \subseteq P$ or the quotient ring
$R / P$ is commutative. -/
theorem forall_apply_mem_or_mul_comm_quotient_of_isIdealCommutingOn {P : TwoSidedIdeal R}
    (hP : P.IsPrime) (d : RingDerivation R) (h : Ring.IsIdealCommutingOn d P Set.univ) :
    (∀ x : R, d x ∈ P) ∨ ∀ x y : R ⧸ P, x * y = y * x :=
  forall_apply_mem_or_mul_comm_quotient_of_isPrime hP d fun x ↦
    Ring.isIdealCommutingOn_iff.mp h x (Set.mem_univ x)

/-- **Posner's commuting derivation theorem** (characteristic-free, possibly non-unital): if $R$ is
a prime associative ring and $d : \mathrm{RingDerivation}\;R$ is commuting on $R$, then either
$d = 0$ or $R$ is commutative. -/
theorem eq_zero_or_mul_comm_of_isCommutingOn_univ [IsPrimeRing R] (d : RingDerivation R)
    (h : Ring.IsCommutingOn d Set.univ) : d = 0 ∨ ∀ x y : R, x * y = y * x := by
  have hbot : ∀ x : R, ⁅d x, x⁆ ∈ (⊥ : TwoSidedIdeal R) := fun x ↦
    (TwoSidedIdeal.mem_bot R).mpr (Ring.isCommutingOn_iff.mp h x (Set.mem_univ x))
  rcases forall_apply_mem_or_lie_mem_of_isPrime IsPrimeRing.isPrime_bot d hbot with hd | hcomm
  · exact Or.inl (ext fun x ↦ (TwoSidedIdeal.mem_bot R).mp (hd x))
  · exact Or.inr fun x y ↦ sub_eq_zero.mp ((TwoSidedIdeal.mem_bot R).mp (hcomm x y))

/-- On a noncommutative prime associative ring $R$, every ring derivation commuting on $R$ is the
zero derivation. -/
theorem eq_zero_of_isCommutingOn_univ [IsPrimeRing R] (hnc : ∃ x y : R, x * y ≠ y * x)
    (d : RingDerivation R) (h : Ring.IsCommutingOn d Set.univ) : d = 0 :=
  (eq_zero_or_mul_comm_of_isCommutingOn_univ d h).resolve_right fun hcomm ↦ by
    obtain ⟨x, y, hne⟩ := hnc; exact hne (hcomm x y)

end Posner

/-! ### 3. Semiprime ideal-commuting centrality and the Bell–Martindale central-ideal theorem -/

section BellMartindale

variable {R : Type*} [NonUnitalRing R] [IsSemiprimeRing R]

private lemma lie_mul_apply_eq_zero_of_isCommutingOn_ideal {I : TwoSidedIdeal R}
    (d : RingDerivation R) (h : Ring.IsCommutingOn d I) {x y : R} (hx : x ∈ I) (hy : y ∈ I)
    (r s : R) :
    ⁅x, r⁆ * s * d y = 0 := by
  have hc : ∀ z ∈ I, ⁅d z, z⁆ = 0 := Ring.isCommutingOn_iff.mp h
  have hpolar : ∀ u ∈ I, ∀ v ∈ I, ⁅d u, v⁆ - ⁅u, d v⁆ = 0 := fun u hu v hv ↦ by
    rw [lie_apply_sub_lie_apply_eq, hc (u + v) (I.add_mem hu hv), hc u hu, hc v hv, sub_zero,
      sub_zero]
  have hstep1 : ∀ u ∈ I, ∀ v ∈ I, ⁅u, v⁆ * d u = 0 := fun u hu v hv ↦ by
    rw [lie_mul_apply_eq, hpolar u hu v hv, hc u hu, hpolar u hu (v * u) (I.mul_mem_right v u hv),
      zero_mul, mul_zero, add_zero, add_zero, sub_self]
  have hIsand : ∀ u ∈ I, ∀ v ∈ I, ∀ q : R, ⁅u, q⁆ * v * d u = 0 := fun u hu v hv q ↦ by
    rw [lie_mul_mul_eq, hstep1 u hu (q * v) (I.mul_mem_left q v hv), hstep1 u hu v hv, mul_zero,
      sub_zero]
  have hRsand : ∀ u ∈ I, ∀ q m : R, ⁅u, q⁆ * m * d u = 0 := fun u hu q m ↦ by
    refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun t ↦ ?_
    have hlieI : ⁅u, q⁆ ∈ I := I.sub_mem (I.mul_mem_right u q hu) (I.mul_mem_left q u hu)
    have hmid : m * d u * t * ⁅u, q⁆ * m ∈ I :=
      I.mul_mem_right _ m (I.mul_mem_left (m * d u * t) ⁅u, q⁆ hlieI)
    simpa only [mul_assoc] using hIsand u hu _ hmid q
  have hlin : ∀ m : R, ⁅x, r⁆ * m * d y = -(⁅y, r⁆ * m * d x) := fun m ↦ by
    have hsum := hRsand (x + y) (I.add_mem hx hy) r m
    have hexp : ⁅x + y, r⁆ * m * d (x + y) =
        ⁅x, r⁆ * m * d x + ⁅x, r⁆ * m * d y + ⁅y, r⁆ * m * d x + ⁅y, r⁆ * m * d y := by
      simp only [map_add, Ring.lie_def, add_mul, mul_add, sub_mul]; abel
    rw [hexp, hRsand x hx r m, hRsand y hy r m, zero_add, add_zero] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun t ↦ ?_
  have h1 : (⁅x, r⁆ * s * d y) * t * (⁅x, r⁆ * s * d y) =
      ⁅x, r⁆ * (s * d y * t * ⁅x, r⁆ * s) * d y := by simp only [mul_assoc]
  have h2 : ⁅y, r⁆ * (s * d y * t * ⁅x, r⁆ * s) * d x =
      ⁅y, r⁆ * s * d y * t * (⁅x, r⁆ * s * d x) := by simp only [mul_assoc]
  rw [h1, hlin (s * d y * t * ⁅x, r⁆ * s), h2, hRsand x hx r s, mul_zero, neg_zero]

/-- **Semiprime ideal-commuting centrality** (characteristic-free, possibly non-unital): if $R$ is
a semiprime associative ring and $d : \mathrm{RingDerivation}\;R$ is commuting on a two-sided ideal
$I \subseteq R$, then $d(I) \subseteq \mathrm{Set.center}\;R$. -/
theorem apply_mem_center_of_isCommutingOn_ideal {I : TwoSidedIdeal R} (d : RingDerivation R)
    (h : Ring.IsCommutingOn d I) {x : R} (hx : x ∈ I) :
    d x ∈ Set.center R := by
  have hcommI : ∀ z ∈ I, ⁅d x, z⁆ = 0 := fun z hz ↦ by
    refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun s ↦ ?_
    have heq : ⁅d x, z⁆ * s * ⁅d x, z⁆ =
        ⁅z, d x⁆ * (s * z) * d x - (⁅z, d x⁆ * s * d x) * z := by
      simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]; abel
    rw [heq, lie_mul_apply_eq_zero_of_isCommutingOn_ideal d h hz hx (d x) (s * z),
      lie_mul_apply_eq_zero_of_isCommutingOn_ideal d h hz hx (d x) s, zero_mul, sub_self]
  rw [Semigroup.mem_center_iff]
  intro r
  suffices hu : ⁅d x, r⁆ = 0 by exact (sub_eq_zero.mp hu).symm
  let u : R := ⁅d x, r⁆
  have hux : ∀ z ∈ I, u * z = 0 := fun z hz ↦ by
    have heq : u * z = ⁅d x, r * z⁆ - r * ⁅d x, z⁆ := by
      simp only [u, Ring.lie_def, sub_mul, mul_sub, mul_assoc]; abel
    rw [heq, hcommI (r * z) (I.mul_mem_left r z hz), hcommI z hz, mul_zero, sub_self]
  have hxu : ∀ z ∈ I, z * u = 0 := fun z hz ↦ by
    have heq : z * u = ⁅d x, z * r⁆ - ⁅d x, z⁆ * r := by
      simp only [u, Ring.lie_def, sub_mul, mul_sub, mul_assoc]; abel
    rw [heq, hcommI (z * r) (I.mul_mem_right z r hz), hcommI z hz, zero_mul, sub_self]
  have husdwu : ∀ s w : R, u * s * d x * w * u = 0 := fun s w ↦ by
    have h0 : u * s * x = 0 := by
      rw [mul_assoc u s x]; exact hux (s * x) (I.mul_mem_left s x hx)
    have hd0 := congrArg (fun q ↦ q * (w * u)) (congrArg d h0)
    rw [map_zero, zero_mul, d.leibniz, add_mul] at hd0
    have h1 : d (u * s) * x * (w * u) = d (u * s) * ((x * w) * u) := by simp only [mul_assoc]
    have h2 : u * s * d x * (w * u) = u * s * d x * w * u := by simp only [mul_assoc]
    rw [h1, hxu (x * w) (I.mul_mem_right x w hx), mul_zero, zero_add, h2] at hd0
    exact hd0
  have hutu : ∀ t : R, u * t * u = 0 := fun t ↦ by
    refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun z ↦ ?_
    have heq : (u * t * u) * z * (u * t * u) =
        u * t * d x * (r * z * u * t) * u - u * (t * r) * d x * (z * u * t) * u := by
      change (u * t * (d x * r - r * d x)) * z * (u * t * u) = _
      simp only [mul_sub, sub_mul, mul_assoc]
    rw [heq, husdwu t (r * z * u * t), husdwu (t * r) (z * u * t), sub_self]
  exact IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero hutu

/-- Every ring derivation commuting on a possibly non-unital semiprime associative ring $R$ maps
$R$ into its multiplicative center $\mathrm{Set.center}\;R$. -/
theorem apply_mem_center_of_isCommutingOn_univ (d : RingDerivation R)
    (h : Ring.IsCommutingOn d Set.univ) (x : R) :
    d x ∈ Set.center R :=
  apply_mem_center_of_isCommutingOn_ideal (I := ⊤) d
    (h.mono (Set.subset_univ _)) (TwoSidedIdeal.mem_top R)

/-- Explicit carrier form of the **Bell–Martindale central-ideal theorem**: if $R$ is a possibly
non-unital semiprime associative ring, $d : \mathrm{RingDerivation}\;R$ commutes on a two-sided
ideal $I$, and $u_0 \in I$ satisfies $d(u_0) \ne 0$, then $\{x \cdot d(u_0) \mid x \in I\}$ is the
carrier of a nonzero two-sided ideal $J$ of $R$ contained in $\mathrm{Set.center}\;R$. -/
theorem exists_twoSidedIdeal_eq_image_mul_ne_bot_subset_center {I : TwoSidedIdeal R}
    (d : RingDerivation R) (h : Ring.IsCommutingOn d I) {u₀ : R} (hu₀ : u₀ ∈ I)
    (hdu₀ : d u₀ ≠ 0) :
    ∃ J : TwoSidedIdeal R,
      (J : Set R) = (· * d u₀) '' (I : Set R) ∧ J ≠ ⊥ ∧ (J : Set R) ⊆ Set.center R := by
  let c : R := d u₀
  have hc : c ∈ Set.center R := apply_mem_center_of_isCommutingOn_ideal d h hu₀
  have hc_comm : ∀ r : R, r * c = c * r := Semigroup.mem_center_iff.mp hc
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' ((· * c) '' (I : Set R))
    ⟨0, I.zero_mem, zero_mul c⟩
    (by rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁ + x₂, I.add_mem hx₁ hx₂, add_mul x₁ x₂ c⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, I.neg_mem hx, neg_mul x c⟩)
    (by rintro r _ ⟨x, hx, rfl⟩
        exact ⟨r * x, I.mul_mem_left r x hx, mul_assoc r x c⟩)
    (by rintro _ r ⟨x, hx, rfl⟩
        refine ⟨x * r, I.mul_mem_right x r hx, ?_⟩
        dsimp only; rw [mul_assoc x r c, hc_comm r, ← mul_assoc])
  have hJ_coe : (J : Set R) = (· * c) '' (I : Set R) := TwoSidedIdeal.coe_mk' ..
  have hJ_center : (J : Set R) ⊆ Set.center R := by
    rw [hJ_coe]
    rintro _ ⟨x, hx, rfl⟩
    rw [Semigroup.mem_center_iff]
    intro r
    have hlie_c : ⁅x, r⁆ * c = 0 := by
      refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun t ↦ ?_
      have heq : (⁅x, r⁆ * c) * t * (⁅x, r⁆ * c) = ⁅x, r⁆ * (c * t * ⁅x, r⁆) * d u₀ := by
        simp only [c, mul_assoc]
      rw [heq, lie_mul_apply_eq_zero_of_isCommutingOn_ideal d h hx hu₀ r (c * t * ⁅x, r⁆)]
    have hxrc : x * r * c = r * x * c := sub_eq_zero.mp (by simpa only [Ring.lie_def, sub_mul]
      using hlie_c)
    rw [← mul_assoc r x c, ← hxrc, mul_assoc x r c, hc_comm r, ← mul_assoc]
  have hJ_ne : J ≠ ⊥ := by
    intro hJ_bot
    have hxc : ∀ x ∈ I, x * c = 0 := fun x hx ↦
      (TwoSidedIdeal.mem_bot R).mp <| hJ_bot ▸ (TwoSidedIdeal.mem_mk' ..).mpr ⟨x, hx, rfl⟩
    have hcs : ∀ s w : R, c * s * c * w * c = 0 := fun s w ↦ by
      have h0 : c * s * u₀ = 0 := by
        rw [mul_assoc c s u₀, ← hc_comm (s * u₀)]
        exact hxc (s * u₀) (I.mul_mem_left s u₀ hu₀)
      have hd0 := congrArg (fun q ↦ q * (w * c)) (congrArg d h0)
      rw [map_zero, zero_mul, d.leibniz, add_mul] at hd0
      have h1 : d (c * s) * u₀ * (w * c) = d (c * s) * ((u₀ * w) * c) := by simp only [mul_assoc]
      have h2 : c * s * d u₀ * (w * c) = c * s * c * w * c := by simp only [c, mul_assoc]
      rw [h1, hxc (u₀ * w) (I.mul_mem_right u₀ w hu₀), mul_zero, zero_add, h2] at hd0
      exact hd0
    have hcsc : ∀ s : R, c * s * c = 0 := fun s ↦ by
      refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun t ↦ ?_
      simpa only [mul_assoc] using hcs s (t * c * s)
    exact hdu₀ (IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero hcsc)
  exact ⟨J, hJ_coe, hJ_ne, hJ_center⟩

/-- **Bell–Martindale central-ideal theorem** (characteristic-free, possibly non-unital): if $R$ is
a semiprime associative ring and $d : \mathrm{RingDerivation}\;R$ commutes on a two-sided ideal $I$
with $d(I) \ne \{0\}$, then $R$ possesses a nonzero central two-sided ideal. -/
theorem exists_central_twoSidedIdeal_ne_bot_of_isCommutingOn_ideal {I : TwoSidedIdeal R}
    (d : RingDerivation R) (h : Ring.IsCommutingOn d I) (hdI : ∃ x ∈ I, d x ≠ 0) :
    ∃ J : TwoSidedIdeal R, J ≠ ⊥ ∧ (J : Set R) ⊆ Set.center R := by
  obtain ⟨u₀, hu₀, hdu₀⟩ := hdI
  obtain ⟨J, -, hJ_ne, hJ_center⟩ :=
    exists_twoSidedIdeal_eq_image_mul_ne_bot_subset_center d h hu₀ hdu₀
  exact ⟨J, hJ_ne, hJ_center⟩

end BellMartindale

end RingDerivation

/-! ### 4. Concrete benchmark and sharpness witnesses -/

namespace TwoSidedIdeal

/-- Semiprime `2`-torsion separation witness: the unital ring
$M_2(\mathbb{Z} / 2\mathbb{Z}) \times \mathbb{Q}$ is semiprime of characteristic $0 \ne 2$, yet
possesses a nonzero element $x$ satisfying $(2 : \mathbb{N}) \bullet x = 0$. -/
theorem isSemiprimeRing_matrix_zmod_two_prod_rat :
    IsSemiprimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) ∧
      ringChar (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) = 0 ∧
      ringChar (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) ≠ 2 ∧
      ∃ x : Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ, x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM : IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    matrix_isPrimeRing_iff.mpr inferInstance
  have hsp : IsSemiprimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) := inferInstance
  have hcz : CharZero (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) :=
    ⟨fun m n hmn ↦ Nat.cast_injective (R := ℚ) (congrArg Prod.snd hmn)⟩
  have hchar : ringChar (Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ) = 0 := ringChar.eq_zero
  refine ⟨hsp, hchar, by rw [hchar]; decide, (1, 0), ?_, Prod.ext ?_ (nsmul_zero 2)⟩
  · intro h0
    exact one_ne_zero (congrArg (fun z : Matrix (Fin 2) (Fin 2) (ZMod 2) × ℚ ↦ z.1 0 0) h0)
  · change (2 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0
    ext i j; simp only [two_nsmul, Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs
    · rw [one_add_one_eq_two]; exact CharP.cast_eq_zero (ZMod 2) 2
    · rfl

end TwoSidedIdeal

namespace RingDerivation

private lemma single_ten_lie_single_zero_one_rat :
    Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) *
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) -
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) *
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) =
      Matrix.single 1 1 1 - Matrix.single 0 0 1 := by simp

private lemma single_zero_one_not_commute_diag_diff_rat
    (hcomm : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) *
        (Matrix.single 1 1 1 - Matrix.single 0 0 1) =
      (Matrix.single 1 1 1 - Matrix.single 0 0 1) *
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) : False := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hlhs : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) *
      (Matrix.single 1 1 1 - Matrix.single 0 0 1) = Matrix.single 0 1 1 := by
    rw [mul_sub]; simp [h01.symm]
  have hrhs : (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℚ) - Matrix.single 0 0 1) *
      Matrix.single 0 1 1 = -Matrix.single 0 1 1 := by
    rw [sub_mul]; simp [h01.symm]
  rw [hlhs, hrhs] at hcomm
  have hentry := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X 0 1) hcomm
  simp only [Matrix.neg_apply, Matrix.single_apply_same] at hentry
  norm_num at hentry

private lemma eq_zero_of_forall_mul_comm_mul_matrix_rat {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : ∀ U V : Matrix (Fin 2) (Fin 2) ℚ, U * (A * V) = (A * V) * U) : A = 0 := by
  ext i j; let k : Fin 2 := i + 1
  have heq := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ ↦ X i k)
    (hA (Matrix.single k k 1) (Matrix.single j k 1))
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.zero_apply] at heq ⊢
  fin_cases i <;> fin_cases j <;> simp [k] at heq <;> exact heq.symm

/-- Sharpness witness for `RingDerivation.apply_mem_center_of_isCommutingOn_ideal` on
$\mathbb{Q} \times M_2(\mathbb{Q})$: a derivation commuting on a proper nonzero two-sided ideal
$I \subsetneq R$ of a semiprime ring need not map all of $R$ into $\mathrm{Set.center}\;R$. -/
theorem exists_isCommutingOn_ideal_not_apply_mem_center_rat_prod_matrix :
    IsSemiprimeRing (ℚ × Matrix (Fin 2) (Fin 2) ℚ) ∧
      ∃ (I : TwoSidedIdeal (ℚ × Matrix (Fin 2) (Fin 2) ℚ))
        (d : RingDerivation (ℚ × Matrix (Fin 2) (Fin 2) ℚ)),
        I ≠ ⊥ ∧ I ≠ ⊤ ∧ Ring.IsCommutingOn d I ∧
        ∃ x : ℚ × Matrix (Fin 2) (Fin 2) ℚ,
          d x ∉ Set.center (ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  have hM : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) := matrix_isPrimeRing_iff.mpr inferInstance
  let I : TwoSidedIdeal (ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
    TwoSidedIdeal.ker (NonUnitalRingHom.snd ℚ (Matrix (Fin 2) (Fin 2) ℚ))
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let d : RingDerivation (ℚ × Matrix (Fin 2) (Fin 2) ℚ) := inner (0, e₀₁)
  have hdI : ∀ z ∈ I, d z = 0 := fun z hz ↦ by
    have hz2 : z.2 = 0 := (TwoSidedIdeal.mem_ker _).mp hz
    refine Prod.ext (by change z.1 * 0 - 0 * z.1 = 0; simp)
      (by change z.2 * e₀₁ - e₀₁ * z.2 = 0; simp [hz2])
  refine ⟨inferInstance, I, d, ?_, ?_, ?_, (0, e₁₀), ?_⟩
  · intro hbot
    have h0 : ((1 : ℚ), (0 : Matrix (Fin 2) (Fin 2) ℚ)) = 0 :=
      (TwoSidedIdeal.mem_bot _).mp (hbot ▸ (TwoSidedIdeal.mem_ker _).mpr rfl)
    exact one_ne_zero (congrArg Prod.fst h0)
  · intro htop
    have hmem : ((0 : ℚ), (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∈ I := htop ▸ TwoSidedIdeal.mem_top _
    exact one_ne_zero (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ ↦ A 0 0)
      ((TwoSidedIdeal.mem_ker _).mp hmem))
  · refine Ring.isCommutingOn_iff.mpr fun z hz ↦ ?_; rw [hdI z hz]; simp [Ring.lie_def]
  · intro hcent
    have hcomm := congrArg Prod.snd ((Semigroup.mem_center_iff.mp hcent) (0, e₀₁))
    change e₀₁ * (e₁₀ * e₀₁ - e₀₁ * e₁₀) = (e₁₀ * e₀₁ - e₀₁ * e₁₀) * e₀₁ at hcomm
    rw [single_ten_lie_single_zero_one_rat] at hcomm
    exact single_zero_one_not_commute_diag_diff_rat hcomm

/-- Sharpness witness for
`RingDerivation.exists_central_twoSidedIdeal_ne_bot_of_isCommutingOn_ideal` on
$M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$: the hypothesis $d(I) \ne \{0\}$ cannot be weakened to
$I \ne \bot$ and $d \ne 0$, since $M_2(\mathbb{Q}) \times M_2(\mathbb{Q})$ is semiprime, admits a
nonzero derivation vanishing on $I = M_2(\mathbb{Q}) \times \{0\} \ne \bot$, and contains no
nonzero central two-sided ideal. -/
theorem exists_isCommutingOn_ideal_ne_zero_no_central_ideal_matrix_prod :
    IsSemiprimeRing (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) ∧
      (∃ (I : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ))
         (d : RingDerivation (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)),
         I ≠ ⊥ ∧ d ≠ 0 ∧ Ring.IsCommutingOn d I ∧ ∀ z ∈ I, d z = 0) ∧
      ¬ ∃ J : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ),
          J ≠ ⊥ ∧
          (J : Set (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)) ⊆
            Set.center (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) := by
  have hM : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) := matrix_isPrimeRing_iff.mpr inferInstance
  let I : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) :=
    TwoSidedIdeal.ker (NonUnitalRingHom.snd (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ))
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let d : RingDerivation (Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ) := inner (0, e₀₁)
  have hdI : ∀ z ∈ I, d z = 0 := fun z hz ↦ by
    have hz2 : z.2 = 0 := (TwoSidedIdeal.mem_ker _).mp hz
    refine Prod.ext (by change z.1 * 0 - 0 * z.1 = 0; simp)
      (by change z.2 * e₀₁ - e₀₁ * z.2 = 0; simp [hz2])
  refine ⟨inferInstance, ⟨I, d, ?_, ?_, ?_, hdI⟩, ?_⟩
  · intro hbot
    have h0 : ((1 : Matrix (Fin 2) (Fin 2) ℚ), (0 : Matrix (Fin 2) (Fin 2) ℚ)) = 0 :=
      (TwoSidedIdeal.mem_bot _).mp (hbot ▸ (TwoSidedIdeal.mem_ker _).mpr rfl)
    exact one_ne_zero (congrArg (fun z : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ ↦
      z.1 0 0) h0)
  · intro hd0
    have hval := congrArg (fun z : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ ↦ z.2 1 1)
      (congr_fun hd0 (0, e₁₀))
    change (e₁₀ * e₀₁ - e₀₁ * e₁₀) 1 1 = 0 at hval
    rw [single_ten_lie_single_zero_one_rat] at hval
    simp only [Matrix.sub_apply, Matrix.single_apply] at hval
    norm_num at hval
  · refine Ring.isCommutingOn_iff.mpr fun z hz ↦ ?_; rw [hdI z hz]; simp [Ring.lie_def]
  · rintro ⟨J, hJ_ne, hJ_cent⟩
    refine hJ_ne (le_bot_iff.mp fun z hz ↦ (TwoSidedIdeal.mem_bot _).mpr ?_)
    have hfst : ∀ U V : Matrix (Fin 2) (Fin 2) ℚ, U * (z.1 * V) = (z.1 * V) * U := fun U V ↦
      congrArg Prod.fst ((Semigroup.mem_center_iff.mp (hJ_cent (J.mul_mem_right z (V, 0) hz)))
        (U, 0))
    have hsnd : ∀ U V : Matrix (Fin 2) (Fin 2) ℚ, U * (z.2 * V) = (z.2 * V) * U := fun U V ↦
      congrArg Prod.snd ((Semigroup.mem_center_iff.mp (hJ_cent (J.mul_mem_right z (0, V) hz)))
        (0, U))
    exact Prod.ext (eq_zero_of_forall_mul_comm_mul_matrix_rat hfst)
      (eq_zero_of_forall_mul_comm_mul_matrix_rat hsnd)

end RingDerivation
