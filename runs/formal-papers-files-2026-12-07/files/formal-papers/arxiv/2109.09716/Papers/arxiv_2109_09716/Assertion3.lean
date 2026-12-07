module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09716.ProductSpaces

/-!
# Partial Stone–Čech Extensions of $m$-$\beta$-Extendable Functions (Assertion 3 and Corollary 2)

Formalizes Section 3 Assertion 3 (``) and Corollary 2 (``) of Evgenii
Reznichenko, *Functions on products of pseudocompact spaces* (`arXiv:2109.09716`):

1. **Uniqueness of separately continuous maps on finite products from dense product subsets**
   (`eq_of_isSeparatelyContinuousPi_of_finite_of_dense`).
2. **Partial Stone–Čech factor replacement $Y_\alpha$** (`betaFactor`, `toBetaFactor`,
   `stoneCechBetaFactorHomeomorph`): replacing $X_\alpha$ by $\beta X_\alpha$ on a subset
   $B \subseteq A$ preserves $\beta X_\alpha$ up to canonical homeomorphism.
3. **Assertion 3 (``, lines 435–481)**: for a finite subset $B \subseteq A$ with
   $|B| < m$, any $m$-$\beta$-extendable function
   $\Phi : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ extends to an
   $(m - |B|)$-$\beta$-extendable function $\Psi : \prod_{\alpha \in A} Y_\alpha \to \mathbb{R}$
   (`assertion_a3`).
4. **Corollary 2 (``, lines 484–501)**: replacing a single coordinate $\gamma \in A$
   by $\beta X_\gamma$ extends any $3$-$\beta$-extendable function to a $2$-$\beta$-extendable
   function (`corollary_c2`).

## Main declarations

- `Papers.arxiv_2109_09716.eq_of_isSeparatelyContinuousPi_of_finite_of_dense`: uniqueness of
  separately continuous extensions from dense product sets on finite products.
- `Papers.arxiv_2109_09716.betaFactor`, `Papers.arxiv_2109_09716.toBetaFactor`,
  `Papers.arxiv_2109_09716.stoneCechBetaFactorHomeomorph`: modified factor spaces $Y_\alpha$
  and their Stone–Čech homeomorphisms.
- `Papers.arxiv_2109_09716.assertion_a3`: Section 3 Assertion 3 (``).
- `Papers.arxiv_2109_09716.corollary_c2`: Section 3 Corollary 2 (``).

## Source correspondence

- `scfps.tex`:
  - Section 3 Assertion 3 (``, lines 435–481): `betaFactor`, `toBetaFactor`,
    `stoneCechBetaFactorHomeomorph`, `assertion_a3`.
  - Section 3 Corollary 2 (``, lines 484–501): `corollary_c2`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section AssertionA3AndCorollaryC2

universe u in
/-- Two separately continuous real-valued functions on a finite product $\prod_{b \in B} Z_b$
that agree on a dense product subset $\prod_{b \in B} D_b$ are identical everywhere. -/
theorem eq_of_isSeparatelyContinuousPi_of_finite_of_dense {A : Type*} {B : Set A} (hB : B.Finite)
    {Z : B → Type u} [∀ b, TopologicalSpace (Z b)]
    {D : ∀ b : B, Set (Z b)} (hD : ∀ b, Dense (D b))
    {f g : (∀ b : B, Z b) → ℝ}
    (hf : IsSeparatelyContinuousPi f) (hg : IsSeparatelyContinuousPi g)
    (heq : ∀ u : ∀ b : B, Z b, (∀ b, u b ∈ D b) → f u = g u) :
    f = g := by
  classical
  revert Z
  refine Set.Finite.induction_on B hB
    (motive := fun S _ ↦ ∀ {Z : S → Type u} [∀ b, TopologicalSpace (Z b)]
      {D : ∀ b : S, Set (Z b)}, (∀ b, Dense (D b)) →
      ∀ {f g : (∀ b : S, Z b) → ℝ},
      IsSeparatelyContinuousPi f → IsSeparatelyContinuousPi g →
      (∀ u : ∀ b : S, Z b, (∀ b, u b ∈ D b) → f u = g u) → f = g) ?_ ?_
  · intro Z _ D _ f g _ _ heq
    ext u
    have hu : ∀ b : (∅ : Set A), u b ∈ D b := fun b ↦ False.elim b.2
    exact heq u hu
  · intro α₀ B' hα₀ hB' ih Z _ D hD f g hf hg heq
    let b₀ : (insert α₀ B' : Set A) := ⟨α₀, Set.mem_insert α₀ B'⟩
    let emb : B' → (insert α₀ B' : Set A) := fun b ↦ ⟨b.1, Set.mem_insert_of_mem α₀ b.2⟩
    let split : (∀ b : (insert α₀ B' : Set A), Z b) → Z b₀ × (∀ b' : B', Z (emb b')) :=
      fun u ↦ (u b₀, fun b' ↦ u (emb b'))
    let join : Z b₀ → (∀ b' : B', Z (emb b')) → (∀ b : (insert α₀ B' : Set A), Z b) :=
      fun x₀ u' b ↦
        if h : b.1 = α₀ then
          Eq.rec (motive := fun γ (hγ : α₀ = γ) ↦ Z ⟨γ, by subst hγ; exact Set.mem_insert α₀ B'⟩)
            x₀ h.symm
        else
          u' ⟨b.1, Or.resolve_left b.2 h⟩
    have hjoin_b₀ : ∀ x₀ u', join x₀ u' b₀ = x₀ := fun x₀ u' ↦ by
      simp [join, b₀]
    have hjoin_emb : ∀ x₀ u' (b' : B'), join x₀ u' (emb b') = u' b' := fun x₀ u' b' ↦ by
      have hne : b'.1 ≠ α₀ := fun h ↦ hα₀ (h ▸ b'.2)
      simp [join, emb, hne]
    have hjoin_split : ∀ u, join (split u).1 (split u).2 = u := fun u ↦ by
      ext ⟨β, hβ⟩
      by_cases hβα : β = α₀
      · subst hβα
        simpa [split] using hjoin_b₀ (u b₀) (fun b' ↦ u (emb b'))
      · have hβB' : β ∈ B' := Or.resolve_left hβ hβα
        simpa [split, emb] using hjoin_emb (u b₀) (fun b' ↦ u (emb b')) ⟨β, hβB'⟩
    have hjoin_var0 : ∀ (x₀ y₀ : Z b₀) (u' : ∀ b' : B', Z (emb b')),
        join y₀ u' = singleUpdate (join x₀ u') b₀ y₀ := fun x₀ y₀ u' ↦ by
      ext ⟨β, hβ⟩
      by_cases hβα : β = α₀
      · subst hβα
        have hb : (⟨β, hβ⟩ : (insert β B' : Set A)) = b₀ := rfl
        rw [hb, hjoin_b₀, singleUpdate_self]
      · have hne : (⟨β, hβ⟩ : (insert α₀ B' : Set A)) ≠ b₀ :=
          fun h ↦ hβα (congrArg Subtype.val h)
        simp [join, hβα, hne]
    have hjoin_varB' : ∀ (x₀ : Z b₀) (u' : ∀ b' : B', Z (emb b')) (b' : B') (v : Z (emb b')),
        join x₀ (singleUpdate u' b' v) = singleUpdate (join x₀ u') (emb b') v := by
      intro x₀ u' b' v
      ext ⟨β, hβ⟩
      by_cases hβα : β = α₀
      · subst hβα
        have hne : (⟨β, hβ⟩ : (insert β B' : Set A)) ≠ emb b' := by
          intro h
          have hv : β = b'.1 := congrArg Subtype.val h
          rw [hv] at hα₀
          exact hα₀ b'.2
        simp [join, hne]
      · have hβB' : β ∈ B' := Or.resolve_left hβ hβα
        by_cases hβb' : β = b'.1
        · subst hβb'
          have heq_emb : (⟨b'.1, hβ⟩ : (insert α₀ B' : Set A)) = emb b' := rfl
          rw [heq_emb, hjoin_emb, singleUpdate_self, singleUpdate_self]
        · have hne1 : (⟨β, hβB'⟩ : B') ≠ b' := fun h ↦ hβb' (congrArg Subtype.val h)
          have hne2 : (⟨β, hβ⟩ : (insert α₀ B' : Set A)) ≠ emb b' :=
            fun h ↦ hβb' (congrArg Subtype.val h)
          simp [join, hβα, hne1, hne2]
    have hslice : ∀ (x₀ : Z b₀), x₀ ∈ D b₀ → ∀ u' : ∀ b' : B', Z (emb b'),
        f (join x₀ u') = g (join x₀ u') := fun x₀ hx₀ ↦ by
      have hfg' : (fun u' : ∀ b' : B', Z (emb b') ↦ f (join x₀ u')) =
          (fun u' : ∀ b' : B', Z (emb b') ↦ g (join x₀ u')) := by
        refine ih (Z := fun b' : B' ↦ Z (emb b')) (D := fun b' : B' ↦ D (emb b'))
          (fun b' ↦ hD (emb b')) ?_ ?_ ?_
        · intro b' u'
          have hcont := hf (emb b') (join x₀ u')
          simpa [hjoin_varB'] using hcont
        · intro b' u'
          have hcont := hg (emb b') (join x₀ u')
          simpa [hjoin_varB'] using hcont
        · intro u' hu'
          refine heq (join x₀ u') fun ⟨β, hβ⟩ ↦ ?_
          by_cases hβα : β = α₀
          · subst hβα
            have hb : (⟨β, hβ⟩ : (insert β B' : Set A)) = b₀ := rfl
            rw [hb, hjoin_b₀]
            exact hx₀
          · have hβB' : β ∈ B' := Or.resolve_left hβ hβα
            have hemb_eq : (⟨β, hβ⟩ : (insert α₀ B' : Set A)) = emb ⟨β, hβB'⟩ := rfl
            rw [hemb_eq, hjoin_emb]
            exact hu' ⟨β, hβB'⟩
      exact congrFun hfg'
    ext u
    rw [← hjoin_split u]
    let u' := (split u).2
    by_cases hne0 : Nonempty (Z b₀)
    · have : Nonempty (Z b₀) := hne0
      let base0 : Z b₀ := Classical.arbitrary (Z b₀)
      have hf0 : Continuous fun y₀ : Z b₀ ↦ f (join y₀ u') := by
        have heq0 : (fun y₀ : Z b₀ ↦ f (join y₀ u')) =
            fun y₀ : Z b₀ ↦ f (singleUpdate (join base0 u') b₀ y₀) :=
          funext fun y₀ ↦ by rw [hjoin_var0 base0 y₀ u']
        rw [heq0]
        exact hf b₀ (join base0 u')
      have hg0 : Continuous fun y₀ : Z b₀ ↦ g (join y₀ u') := by
        have heq0 : (fun y₀ : Z b₀ ↦ g (join y₀ u')) =
            fun y₀ : Z b₀ ↦ g (singleUpdate (join base0 u') b₀ y₀) :=
          funext fun y₀ ↦ by rw [hjoin_var0 base0 y₀ u']
        rw [heq0]
        exact hg b₀ (join base0 u')
      exact congrFun (hf0.ext_on (hD b₀) hg0 fun y₀ hy₀ ↦ hslice y₀ hy₀ u') (split u).1
    · exact False.elim (hne0 ⟨(split u).1⟩)

/-- Modified factor space $Y_\alpha = \beta X_\alpha$ for $\alpha \in B$ and $Y_\alpha = X_\alpha$
for $\alpha \notin B$, as in Assertion 3 (``, lines 439–445). -/
@[expose] noncomputable def betaFactor {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] (B : Set A) (α : A) : Type _ := by
  classical
  exact if α ∈ B then StoneCech (X α) else X α

/-- Topology on `betaFactor X B α`. -/
noncomputable instance instTopologicalSpaceBetaFactor {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] (B : Set A) (α : A) :
    TopologicalSpace (betaFactor X B α) := by
  classical
  exact if h : α ∈ B then
    (by simp [betaFactor, h] : betaFactor X B α = StoneCech (X α)) ▸ inferInstance
  else
    (by simp [betaFactor, h] : betaFactor X B α = X α) ▸ inferInstance

/-- Canonical continuous embedding $X_\alpha \to Y_\alpha$ (`stoneCechUnit` on `B`, `id` off `B`).
-/
@[expose] noncomputable def toBetaFactor {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] (B : Set A) (α : A) (x : X α) : betaFactor X B α := by
  classical
  exact if h : α ∈ B then
    cast (by simp [betaFactor, h] : StoneCech (X α) = betaFactor X B α) (stoneCechUnit x)
  else
    cast (by simp [betaFactor, h] : X α = betaFactor X B α) x

private lemma continuous_cast_of_eq {α : Type*} {β : _} [tα : TopologicalSpace α]
    [tβ : TopologicalSpace β] (h : α = β) (ht : tα = h ▸ tβ) : Continuous (cast h) := by
  cases h
  cases ht
  exact continuous_id

private lemma continuous_cast_symm_of_eq {α : Type*} {β : _} [tα : TopologicalSpace α]
    [tβ : TopologicalSpace β] (h : α = β) (ht : tα = h ▸ tβ) : Continuous (cast h.symm) := by
  cases h
  cases ht
  exact continuous_id

/-- Homeomorphism `betaFactor X B α ≃ₜ StoneCech (X α)` when `α ∈ B`. -/
noncomputable def betaFactorHomeomorphOfMem {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] {B : Set A} {α : A} (h : α ∈ B) :
    betaFactor X B α ≃ₜ StoneCech (X α) := by
  classical
  have hty : betaFactor X B α = StoneCech (X α) := by simp [betaFactor, h]
  have htop : instTopologicalSpaceBetaFactor X B α = hty ▸ inferInstance := by
    dsimp only [instTopologicalSpaceBetaFactor]
    simp only [h, ↓reduceDIte]
  exact
    { toFun := cast hty
      invFun := cast hty.symm
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      continuous_toFun := continuous_cast_of_eq hty htop
      continuous_invFun := continuous_cast_symm_of_eq hty htop }

/-- Evaluating `betaFactorHomeomorphOfMem` on `toBetaFactor B α x`. -/
@[simp, grind =]
theorem betaFactorHomeomorphOfMem_toBetaFactor {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] {B : Set A} {α : A} (h : α ∈ B) (x : X α) :
    betaFactorHomeomorphOfMem X h (toBetaFactor (X := X) B α x) = stoneCechUnit x := by
  classical
  dsimp only [betaFactorHomeomorphOfMem, toBetaFactor]
  simp [h]

/-- Homeomorphism `betaFactor X B α ≃ₜ X α` when `α ∉ B`. -/
noncomputable def betaFactorHomeomorphOfNotMem {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] {B : Set A} {α : A} (h : α ∉ B) :
    betaFactor X B α ≃ₜ X α := by
  classical
  have hty : betaFactor X B α = X α := by simp [betaFactor, h]
  have htop : instTopologicalSpaceBetaFactor X B α = hty ▸ inferInstance := by
    dsimp only [instTopologicalSpaceBetaFactor]
    simp only [h, ↓reduceDIte]
  exact
    { toFun := cast hty
      invFun := cast hty.symm
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      continuous_toFun := continuous_cast_of_eq hty htop
      continuous_invFun := continuous_cast_symm_of_eq hty htop }

/-- Evaluating `betaFactorHomeomorphOfNotMem` on `toBetaFactor B α x`. -/
@[simp, grind =]
theorem betaFactorHomeomorphOfNotMem_toBetaFactor {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] {B : Set A} {α : A} (h : α ∉ B) (x : X α) :
    betaFactorHomeomorphOfNotMem X h (toBetaFactor (X := X) B α x) = x := by
  classical
  dsimp only [betaFactorHomeomorphOfNotMem, toBetaFactor]
  simp [h]

/-- Right inverse of `betaFactorHomeomorphOfNotMem` via `toBetaFactor`. -/
@[simp]
theorem toBetaFactor_betaFactorHomeomorphOfNotMem {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] {B : Set A} {α : A} (h : α ∉ B) (y : betaFactor X B α) :
    toBetaFactor (X := X) B α (betaFactorHomeomorphOfNotMem X h y) = y := by
  classical
  dsimp only [betaFactorHomeomorphOfNotMem, toBetaFactor]
  simp [h]

/-- `toBetaFactor B α` is continuous. -/
theorem continuous_toBetaFactor {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    (B : Set A) (α : A) : Continuous (toBetaFactor (X := X) B α) := by
  classical
  by_cases h : α ∈ B
  · have h2 : (fun x : X α ↦ toBetaFactor (X := X) B α x) =
        fun x ↦ (betaFactorHomeomorphOfMem X h).symm (stoneCechUnit x) := by
      ext x
      apply (betaFactorHomeomorphOfMem X h).injective
      rw [(betaFactorHomeomorphOfMem X h).apply_symm_apply]
      exact betaFactorHomeomorphOfMem_toBetaFactor h x
    change Continuous (fun x : X α ↦ toBetaFactor (X := X) B α x)
    rw [h2]
    exact (betaFactorHomeomorphOfMem X h).symm.continuous.comp continuous_stoneCechUnit
  · have h2 : (fun x : X α ↦ toBetaFactor (X := X) B α x) =
        fun x ↦ (betaFactorHomeomorphOfNotMem X h).symm x := by
      ext x
      apply (betaFactorHomeomorphOfNotMem X h).injective
      rw [(betaFactorHomeomorphOfNotMem X h).apply_symm_apply]
      exact betaFactorHomeomorphOfNotMem_toBetaFactor h x
    change Continuous (fun x : X α ↦ toBetaFactor (X := X) B α x)
    rw [h2]
    exact (betaFactorHomeomorphOfNotMem X h).symm.continuous

/-- `toBetaFactor B α` has dense range. -/
theorem denseRange_toBetaFactor {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    (B : Set A) (α : A) : DenseRange (toBetaFactor (X := X) B α) := by
  classical
  by_cases h : α ∈ B
  · have h2 : (fun x : X α ↦ toBetaFactor (X := X) B α x) =
        (betaFactorHomeomorphOfMem X h).symm ∘ stoneCechUnit := by
      ext x
      apply (betaFactorHomeomorphOfMem X h).injective
      rw [Function.comp_apply, (betaFactorHomeomorphOfMem X h).apply_symm_apply]
      exact betaFactorHomeomorphOfMem_toBetaFactor h x
    change DenseRange (fun x : X α ↦ toBetaFactor (X := X) B α x)
    rw [h2]
    exact (betaFactorHomeomorphOfMem X h).symm.surjective.denseRange.comp
      denseRange_stoneCechUnit (betaFactorHomeomorphOfMem X h).symm.continuous
  · have h2 : (fun x : X α ↦ toBetaFactor (X := X) B α x) =
        (betaFactorHomeomorphOfNotMem X h).symm := by
      ext x
      apply (betaFactorHomeomorphOfNotMem X h).injective
      rw [(betaFactorHomeomorphOfNotMem X h).apply_symm_apply]
      exact betaFactorHomeomorphOfNotMem_toBetaFactor h x
    change DenseRange (fun x : X α ↦ toBetaFactor (X := X) B α x)
    rw [h2]
    exact (betaFactorHomeomorphOfNotMem X h).symm.surjective.denseRange

/-- Homeomorphism $\beta Y_\alpha \simeq_t \beta X_\alpha$ for every $\alpha \in A$. -/
noncomputable def stoneCechBetaFactorHomeomorph {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] (B : Set A) (α : A) :
    StoneCech (betaFactor X B α) ≃ₜ StoneCech (X α) := by
  classical
  by_cases h : α ∈ B
  · exact (TopologicalSpace.stoneCechCongr (betaFactorHomeomorphOfMem X h)).trans
      (stoneCechStoneCechHomeomorph (X α))
  · exact TopologicalSpace.stoneCechCongr (betaFactorHomeomorphOfNotMem X h)

/-- `stoneCechBetaFactorHomeomorph` sends `stoneCechUnit (toBetaFactor B α x)` to
`stoneCechUnit x`. -/
@[simp, grind =]
theorem stoneCechBetaFactorHomeomorph_toBetaFactor {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] (B : Set A) (α : A) (x : X α) :
    stoneCechBetaFactorHomeomorph X B α (stoneCechUnit (toBetaFactor (X := X) B α x)) =
      stoneCechUnit x := by
  classical
  by_cases h : α ∈ B
  · simp [stoneCechBetaFactorHomeomorph, h]
  · simp [stoneCechBetaFactorHomeomorph, h]

/-- **Assertion 3 (``, lines 435–481)**: given a set $A$, spaces $X_\alpha$ for
$\alpha \in A$, a positive integer $m$, and a finite subset $B \subseteq A$ with $|B| < m$, any
$m$-$\beta$-extendable function $\Phi : \prod_{\alpha \in A} X_\alpha \to \mathbb{R}$ extends to
an $(m - |B|)$-$\beta$-extendable function $\Psi : \prod_{\alpha \in A} Y_\alpha \to \mathbb{R}$,
where $Y_\alpha = \beta X_\alpha$ for $\alpha \in B$ and $Y_\alpha = X_\alpha$ otherwise. -/
theorem assertion_a3 {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    {m : ℕ} {B : Set A} (hBfin : B.Finite) (hBcard : B.ncard < m)
    {Φ : (∀ α, X α) → ℝ} (hΦ : IsNBetaExtendable m Φ) :
    ∃ Ψ : (∀ α, betaFactor X B α) → ℝ,
      IsNBetaExtendable (m - B.ncard) Ψ ∧
        ∀ x : ∀ α, X α, Ψ (fun α ↦ toBetaFactor (X := X) B α (x α)) = Φ x := by
  classical
  have hext_B : ∀ v : ∀ c : (Bᶜ : Set A), X c.1,
      ExtendsSeparatelyContinuousPi (fiberRestrict B Φ v) :=
    fun v ↦ hΦ B hBfin hBcard.le v
  let hat_f : (∀ c : (Bᶜ : Set A), X c.1) → (∀ b : B, StoneCech (X b.1)) → ℝ :=
    fun v ↦ Classical.choose (hext_B v)
  have hhat_f_sc : ∀ v, IsSeparatelyContinuousPi (hat_f v) :=
    fun v ↦ (Classical.choose_spec (hext_B v)).1
  have hhat_f_ext : ∀ v (x : ∀ b : B, X b.1),
      hat_f v (fun b ↦ stoneCechUnit (x b)) = fiberRestrict B Φ v x :=
    fun v x ↦ (Classical.choose_spec (hext_B v)).2 x
  let castB : ∀ b : B, betaFactor X B b.1 → StoneCech (X b.1) :=
    fun b y ↦ betaFactorHomeomorphOfMem X b.2 y
  let castBc : ∀ c : (Bᶜ : Set A), betaFactor X B c.1 → X c.1 :=
    fun c y ↦ betaFactorHomeomorphOfNotMem X c.2 y
  have hcastB_to : ∀ (b : B) (x : X b.1),
      castB b (toBetaFactor (X := X) B b.1 x) = stoneCechUnit x :=
    fun b x ↦ betaFactorHomeomorphOfMem_toBetaFactor b.2 x
  have hcastBc_to : ∀ (c : (Bᶜ : Set A)) (x : X c.1),
      castBc c (toBetaFactor (X := X) B c.1 x) = x :=
    fun c x ↦ betaFactorHomeomorphOfNotMem_toBetaFactor c.2 x
  let Ψ : (∀ α, betaFactor X B α) → ℝ := fun y ↦
    hat_f (fun c : (Bᶜ : Set A) ↦ castBc c (y c.1)) (fun b : B ↦ castB b (y b.1))
  have hΨ_ext : ∀ x : ∀ α, X α, Ψ (fun α ↦ toBetaFactor (X := X) B α (x α)) = Φ x := by
    intro x
    simp only [Ψ, hcastB_to, hcastBc_to, hhat_f_ext]
    exact fiberRestrict_projSet B Φ x
  refine ⟨Ψ, fun C hCfin hCcard z ↦ ?_, hΨ_ext⟩
  let D : Set A := B ∪ C
  have hDfin : D.Finite := hBfin.union hCfin
  have hDcard : D.ncard ≤ m := by
    have hle := Set.ncard_union_le B C
    change (B ∪ C).ncard ≤ m
    omega
  let y' : ∀ d : (Dᶜ : Set A), X d.1 := fun d ↦ by
    have hnotB : d.1 ∉ B := fun hB ↦ d.2 (Set.mem_union_left C hB)
    have hnotC : d.1 ∉ C := fun hC ↦ d.2 (Set.mem_union_right B hC)
    exact castBc ⟨d.1, hnotB⟩ (z ⟨d.1, hnotC⟩)
  obtain ⟨hat_h, hhat_h_sc, hhat_h_ext⟩ := hΦ D hDfin hDcard y'
  let spliceD : (∀ c : C, StoneCech (X c.1)) → (∀ d : D, StoneCech (X d.1)) :=
    fun w d ↦
      if hC : d.1 ∈ C then w ⟨d.1, hC⟩
      else
        have hB : d.1 ∈ B := Or.resolve_right d.2 hC
        castB ⟨d.1, hB⟩ (z ⟨d.1, hC⟩)
  let q : (∀ c : C, StoneCech (betaFactor X B c.1)) → ℝ := fun uC ↦
    hat_h (spliceD fun c : C ↦ stoneCechBetaFactorHomeomorph X B c.1 (uC c))
  have hq_sc : IsSeparatelyContinuousPi q := by
    intro c uC
    have hslice := hhat_h_sc ⟨c.1, Set.mem_union_right B c.2⟩
      (spliceD fun c' : C ↦ stoneCechBetaFactorHomeomorph X B c'.1 (uC c'))
    have hcomp : Continuous (fun u : StoneCech (betaFactor X B c.1) ↦
        hat_h (singleUpdate
          (spliceD fun c' : C ↦ stoneCechBetaFactorHomeomorph X B c'.1 (uC c'))
          ⟨c.1, Set.mem_union_right B c.2⟩
          (stoneCechBetaFactorHomeomorph X B c.1 u))) :=
      hslice.comp (stoneCechBetaFactorHomeomorph X B c.1).continuous
    have heq : (fun u : StoneCech (betaFactor X B c.1) ↦ q (singleUpdate uC c u)) =
        (fun u : StoneCech (betaFactor X B c.1) ↦
          hat_h (singleUpdate
            (spliceD fun c' : C ↦ stoneCechBetaFactorHomeomorph X B c'.1 (uC c'))
            ⟨c.1, Set.mem_union_right B c.2⟩
            (stoneCechBetaFactorHomeomorph X B c.1 u))) := by
      ext u
      simp only [q]
      congr 1
      ext ⟨α, hαD⟩
      by_cases hαC : α ∈ C
      · by_cases hαc : α = c.1
        · subst hαc
          simp [spliceD, hαC]
        · have hne1 : (⟨α, hαC⟩ : C) ≠ c := fun h ↦ hαc (congrArg Subtype.val h)
          have hne2 : (⟨α, hαD⟩ : D) ≠ ⟨c.1, Set.mem_union_right B c.2⟩ :=
            fun h ↦ hαc (congrArg Subtype.val h)
          simp [spliceD, hαC, hne1, hne2]
      · have hne : (⟨α, hαD⟩ : D) ≠ ⟨c.1, Set.mem_union_right B c.2⟩ := by
          intro h
          have hv : α = c.1 := congrArg Subtype.val h
          rw [hv] at hαC
          exact hαC c.2
        simp [spliceD, hαC, hne]
    change Continuous (fun u : StoneCech (betaFactor X B c.1) ↦ q (singleUpdate uC c u))
    rw [heq]
    exact hcomp
  refine ⟨q, hq_sc, fun xC ↦ ?_⟩
  let y_full : ∀ α, betaFactor X B α := spliceSet (X := betaFactor X B) C z xC
  change q (fun c ↦ stoneCechUnit (xC c)) = Ψ y_full
  let liftB : (∀ b : B, StoneCech (X b.1)) → (∀ α, betaFactor X B α) := fun uB α ↦
    if hB : α ∈ B then (betaFactorHomeomorphOfMem X hB).symm (uB ⟨α, hB⟩) else y_full α
  have hcastB_liftB : ∀ (uB : ∀ b : B, StoneCech (X b.1)) (b : B),
      castB b (liftB uB b.1) = uB b := fun uB b ↦ by
    simp [castB, liftB, b.2]
  have hcastBc_liftB : ∀ (uB : ∀ b : B, StoneCech (X b.1)) (c : (Bᶜ : Set A)),
      castBc c (liftB uB c.1) = castBc c (y_full c.1) := fun uB c ↦ by
    have hnot : c.1 ∉ B := c.2
    simp [liftB, hnot]
  have hliftB_y_full : liftB (fun b : B ↦ castB b (y_full b.1)) = y_full := by
    ext α
    by_cases hB : α ∈ B
    · simp [liftB, castB, hB]
    · simp [liftB, hB]
  let lhsB : (∀ b : B, StoneCech (X b.1)) → ℝ := fun uB ↦
    hat_h fun d : D ↦
      if hB : d.1 ∈ B then uB ⟨d.1, hB⟩
      else
        have hC : d.1 ∈ C := Or.resolve_left d.2 hB
        stoneCechBetaFactorHomeomorph X B d.1 (stoneCechUnit (xC ⟨d.1, hC⟩))
  let rhsB : (∀ b : B, StoneCech (X b.1)) → ℝ := fun uB ↦
    Ψ (liftB uB)
  have hlhsB_at : lhsB (fun b : B ↦ castB b (y_full b.1)) =
      q (fun c ↦ stoneCechUnit (xC c)) := by
    simp only [lhsB, q]
    congr 1
    ext ⟨α, hαD⟩
    by_cases hαC : α ∈ C
    · by_cases hαB : α ∈ B
      · have h1 : castB ⟨α, hαB⟩ (y_full α) =
            stoneCechBetaFactorHomeomorph X B α (stoneCechUnit (xC ⟨α, hαC⟩)) := by
          dsimp only [y_full, castB, stoneCechBetaFactorHomeomorph]
          rw [spliceSet_apply_of_mem hαC]
          simp [hαB]
        simp [spliceD, hαC, hαB, h1]
      · simp [spliceD, hαC, hαB]
    · have hαB : α ∈ B := Or.resolve_right hαD hαC
      simp [spliceD, y_full, hαC, hαB]
  have hrhsB_at : rhsB (fun b : B ↦ castB b (y_full b.1)) = Ψ y_full := by
    simp only [rhsB, hliftB_y_full]
  have hlhsB_sc : IsSeparatelyContinuousPi lhsB := by
    intro b uB
    have hslice := hhat_h_sc ⟨b.1, Set.mem_union_left C b.2⟩ fun d : D ↦
      if hB : d.1 ∈ B then uB ⟨d.1, hB⟩
      else
        have hC : d.1 ∈ C := Or.resolve_left d.2 hB
        stoneCechBetaFactorHomeomorph X B d.1 (stoneCechUnit (xC ⟨d.1, hC⟩))
    have heq : (fun u : StoneCech (X b.1) ↦ lhsB (singleUpdate uB b u)) =
        (fun u : StoneCech (X b.1) ↦
          hat_h (singleUpdate (fun d : D ↦
            if hB : d.1 ∈ B then uB ⟨d.1, hB⟩
            else
              have hC : d.1 ∈ C := Or.resolve_left d.2 hB
              stoneCechBetaFactorHomeomorph X B d.1 (stoneCechUnit (xC ⟨d.1, hC⟩)))
            ⟨b.1, Set.mem_union_left C b.2⟩ u)) := by
      ext u
      simp only [lhsB]
      congr 1
      ext ⟨α, hαD⟩
      by_cases hαB : α ∈ B
      · by_cases hαb : α = b.1
        · subst hαb
          simp [hαB]
        · have hne1 : (⟨α, hαB⟩ : B) ≠ b := fun h ↦ hαb (congrArg Subtype.val h)
          have hne2 : (⟨α, hαD⟩ : D) ≠ ⟨b.1, Set.mem_union_left C b.2⟩ :=
            fun h ↦ hαb (congrArg Subtype.val h)
          simp [hαB, hne1, hne2]
      · have hne : (⟨α, hαD⟩ : D) ≠ ⟨b.1, Set.mem_union_left C b.2⟩ := by
          intro h
          have hv : α = b.1 := congrArg Subtype.val h
          rw [hv] at hαB
          exact hαB b.2
        simp [hαB, hne]
    change Continuous (fun u : StoneCech (X b.1) ↦ lhsB (singleUpdate uB b u))
    rw [heq]
    exact hslice
  have hrhsB_sc : IsSeparatelyContinuousPi rhsB := by
    intro b uB
    have heq : (fun u : StoneCech (X b.1) ↦ rhsB (singleUpdate uB b u)) =
        (fun u : StoneCech (X b.1) ↦
          hat_f (fun c : (Bᶜ : Set A) ↦ castBc c (y_full c.1)) (singleUpdate uB b u)) := by
      ext u
      simp only [rhsB, Ψ, hcastB_liftB, hcastBc_liftB]
    change Continuous (fun u : StoneCech (X b.1) ↦ rhsB (singleUpdate uB b u))
    rw [heq]
    exact hhat_f_sc (fun c : (Bᶜ : Set A) ↦ castBc c (y_full c.1)) b uB
  have hagree_dense : ∀ uB : ∀ b : B, StoneCech (X b.1),
      (∀ b, uB b ∈ Set.range (stoneCechUnit : X b.1 → StoneCech (X b.1))) →
      lhsB uB = rhsB uB := by
    intro uB huB
    choose xB hxB using huB
    let xD : ∀ d : D, X d.1 := fun d ↦
      if hB : d.1 ∈ B then xB ⟨d.1, hB⟩
      else
        have hC : d.1 ∈ C := Or.resolve_left d.2 hB
        have hnotB : d.1 ∉ B := hB
        castBc ⟨d.1, hnotB⟩ (xC ⟨d.1, hC⟩)
    have hlhs_val : lhsB uB = fiberRestrict D Φ y' xD := by
      rw [← hhat_h_ext xD]
      simp only [lhsB]
      congr 1
      ext ⟨α, hαD⟩
      by_cases hαB : α ∈ B
      · simp [hαB, hxB ⟨α, hαB⟩, xD]
      · have hαC : α ∈ C := Or.resolve_left hαD hαB
        have hnotB : α ∉ B := hαB
        have hto : xC ⟨α, hαC⟩ =
            toBetaFactor (X := X) B α (castBc ⟨α, hnotB⟩ (xC ⟨α, hαC⟩)) :=
          (toBetaFactor_betaFactorHomeomorphOfNotMem hnotB (xC ⟨α, hαC⟩)).symm
        dsimp only [xD]
        simp only [hαB, ↓reduceDIte]
        rw [hto]
        simp [hcastBc_to]
    have hrhs_val : rhsB uB =
        fiberRestrict B Φ (fun c : (Bᶜ : Set A) ↦ castBc c (y_full c.1)) xB := by
      have huB_eq : uB = fun b : B ↦ stoneCechUnit (xB b) := by
        ext b
        exact (hxB b).symm
      simp only [rhsB, Ψ, hcastB_liftB, hcastBc_liftB, huB_eq]
      exact hhat_f_ext (fun c : (Bᶜ : Set A) ↦ castBc c (y_full c.1)) xB
    rw [hlhs_val, hrhs_val]
    simp only [fiberRestrict_apply]
    congr 1
    ext α
    by_cases hB : α ∈ B
    · have hD : α ∈ D := Set.mem_union_left C hB
      simp [hB, hD, xD]
    · by_cases hC : α ∈ C
      · have hD : α ∈ D := Set.mem_union_right B hC
        simp [y_full, hB, hC, hD, xD]
      · have hnotD : α ∉ D := fun hD ↦ Or.elim hD hB hC
        simp [y_full, y', hB, hC, hnotD]
  have hB_eq := eq_of_isSeparatelyContinuousPi_of_finite_of_dense hBfin
    (fun b ↦ denseRange_stoneCechUnit) hlhsB_sc hrhsB_sc hagree_dense
  rw [← hlhsB_at, ← hrhsB_at, hB_eq]

/-- **Corollary 2 (``, lines 484–501)**: replacing a single coordinate $\gamma \in A$
by $\beta X_\gamma$ extends any $3$-$\beta$-extendable function to a $2$-$\beta$-extendable
function. -/
theorem corollary_c2 {A : Type*} {X : A → Type*} [∀ α, TopologicalSpace (X α)]
    (γ : A) {Φ : (∀ α, X α) → ℝ} (hΦ : IsNBetaExtendable 3 Φ) :
    ∃ Ψ : (∀ α, betaFactor X {γ} α) → ℝ,
      IsNBetaExtendable 2 Ψ ∧
        ∀ x : ∀ α, X α, Ψ (fun α ↦ toBetaFactor (X := X) {γ} α (x α)) = Φ x := by
  have hcard : ({γ} : Set A).ncard = 1 := Set.ncard_singleton γ
  have hlt : ({γ} : Set A).ncard < 3 := by omega
  obtain ⟨Ψ, hΨ_ext, hΨ_eq⟩ := assertion_a3 (Set.finite_singleton γ) hlt hΦ
  have hsub : 3 - ({γ} : Set A).ncard = 2 := by omega
  rw [hsub] at hΨ_ext
  exact ⟨Ψ, hΨ_ext, hΨ_eq⟩

end AssertionA3AndCorollaryC2

section BetaFactorSplitHelpers

/-- If `X` is empty, then `StoneCech X` is empty. -/
theorem isEmpty_stoneCech {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    IsEmpty (StoneCech X) := by
  rw [← not_nonempty_iff]
  rintro ⟨y⟩
  have hcl : closure (Set.range (stoneCechUnit : X → StoneCech X)) = Set.univ :=
    denseRange_stoneCechUnit.closure_range
  rw [Set.range_eq_empty, closure_empty] at hcl
  exact (hcl ▸ Set.mem_univ y : y ∈ (∅ : Set (StoneCech X)))

/-- Homeomorphism splitting a single coordinate `k₀` off a dependent product `(∀ α, Y α)`. -/
@[expose] noncomputable def splitCoordHomeomorph {A : Type*} (Y : A → Type*)
    [∀ α, TopologicalSpace (Y α)] (k₀ : A) :
    (∀ α, Y α) ≃ₜ Y k₀ × (∀ j : {j : A // j ≠ k₀}, Y j.1) := by
  classical
  refine
    { toFun := fun y ↦ (y k₀, fun j ↦ y j.1)
      invFun := fun p α ↦ if h : α = k₀ then h ▸ p.1 else p.2 ⟨α, h⟩
      left_inv := fun y ↦ by
        ext α
        by_cases h : α = k₀
        · subst h
          simp
        · simp [h]
      right_inv := fun ⟨y₀, y'⟩ ↦ by
        refine Prod.ext (by simp) (funext fun j ↦ ?_)
        simp [j.2]
      continuous_toFun :=
        (continuous_apply k₀).prodMk (continuous_pi fun j ↦ continuous_apply j.1)
      continuous_invFun := continuous_pi fun α ↦ by
        by_cases h : α = k₀
        · subst h
          simpa using continuous_fst
        · simp only [h, ↓reduceDIte]
          exact (continuous_apply (⟨α, h⟩ : {j : A // j ≠ k₀})).comp continuous_snd }

/-- First projection of `splitCoordHomeomorph Y k₀ y`. -/
@[simp, grind =]
theorem splitCoordHomeomorph_apply_fst {A : Type*} (Y : A → Type*)
    [∀ α, TopologicalSpace (Y α)] (k₀ : A) (y : ∀ α, Y α) :
    (splitCoordHomeomorph Y k₀ y).1 = y k₀ :=
  rfl

/-- Second projection of `splitCoordHomeomorph Y k₀ y`. -/
@[simp, grind =]
theorem splitCoordHomeomorph_apply_snd {A : Type*} (Y : A → Type*)
    [∀ α, TopologicalSpace (Y α)] (k₀ : A) (y : ∀ α, Y α) (j : {j : A // j ≠ k₀}) :
    (splitCoordHomeomorph Y k₀ y).2 j = y j.1 :=
  rfl

/-- Factorwise homeomorphism identifying `betaFactor (betaFactor X B) {k₀} α` with
`betaFactor X (insert k₀ B) α` when `k₀ ∉ B`. -/
noncomputable def betaFactorInsertHomeomorph {A : Type*} (X : A → Type*)
    [∀ α, TopologicalSpace (X α)] {B : Set A} {k₀ : A} (hk₀ : k₀ ∉ B) (α : A) :
    betaFactor (betaFactor X B) {k₀} α ≃ₜ betaFactor X (insert k₀ B) α := by
  classical
  by_cases hαk : α = k₀
  · subst hαk
    exact (betaFactorHomeomorphOfMem (betaFactor X B) (Set.mem_singleton α)).trans
      ((TopologicalSpace.stoneCechCongr (betaFactorHomeomorphOfNotMem X hk₀)).trans
        (betaFactorHomeomorphOfMem X (Set.mem_insert α B)).symm)
  · have hmem_iff : α ∈ insert k₀ B ↔ α ∈ B := by
      simp [Set.mem_insert_iff, hαk]
    have hnot : α ∉ ({k₀} : Set A) := by
      simpa [Set.mem_singleton_iff] using hαk
    refine (betaFactorHomeomorphOfNotMem (betaFactor X B) hnot).trans ?_
    by_cases hαB : α ∈ B
    · exact (betaFactorHomeomorphOfMem X hαB).trans
        (betaFactorHomeomorphOfMem X (hmem_iff.mpr hαB)).symm
    · exact (betaFactorHomeomorphOfNotMem X hαB).trans
        (betaFactorHomeomorphOfNotMem X (fun h ↦ hαB (hmem_iff.mp h))).symm

/-- `betaFactorInsertHomeomorph` intertwines the canonical `toBetaFactor` embeddings. -/
theorem betaFactorInsertHomeomorph_toBetaFactor {A : Type*} {X : A → Type*}
    [∀ α, TopologicalSpace (X α)] {B : Set A} {k₀ : A} (hk₀ : k₀ ∉ B) (α : A) (x : X α) :
    betaFactorInsertHomeomorph X hk₀ α
        (toBetaFactor (X := betaFactor X B) {k₀} α (toBetaFactor (X := X) B α x)) =
      toBetaFactor (X := X) (insert k₀ B) α x := by
  classical
  by_cases hαk : α = k₀
  · subst hαk
    simp only [betaFactorInsertHomeomorph, ↓reduceDIte, Homeomorph.trans_apply,
      betaFactorHomeomorphOfMem_toBetaFactor, TopologicalSpace.stoneCechCongr_stoneCechUnit,
      betaFactorHomeomorphOfNotMem_toBetaFactor]
    apply (betaFactorHomeomorphOfMem X (Set.mem_insert α B)).injective
    rw [Homeomorph.apply_symm_apply]
    exact (betaFactorHomeomorphOfMem_toBetaFactor (Set.mem_insert α B) x).symm
  · have hmem_iff : α ∈ insert k₀ B ↔ α ∈ B := by
      simp [Set.mem_insert_iff, hαk]
    have hnot : α ∉ ({k₀} : Set A) := by
      simpa [Set.mem_singleton_iff] using hαk
    simp only [betaFactorInsertHomeomorph, hαk, ↓reduceDIte, Homeomorph.trans_apply,
      betaFactorHomeomorphOfNotMem_toBetaFactor]
    by_cases hαB : α ∈ B
    · simp only [hαB, ↓reduceDIte, Homeomorph.trans_apply,
        betaFactorHomeomorphOfMem_toBetaFactor]
      apply (betaFactorHomeomorphOfMem X (hmem_iff.mpr hαB)).injective
      rw [Homeomorph.apply_symm_apply]
      exact (betaFactorHomeomorphOfMem_toBetaFactor (hmem_iff.mpr hαB) x).symm
    · simp only [hαB, ↓reduceDIte, Homeomorph.trans_apply,
        betaFactorHomeomorphOfNotMem_toBetaFactor]
      apply (betaFactorHomeomorphOfNotMem X (fun h ↦ hαB (hmem_iff.mp h))).injective
      rw [Homeomorph.apply_symm_apply]
      exact (betaFactorHomeomorphOfNotMem_toBetaFactor (fun h ↦ hαB (hmem_iff.mp h)) x).symm

end BetaFactorSplitHelpers

end Papers.arxiv_2109_09716
