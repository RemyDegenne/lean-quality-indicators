public section

open scoped Finset

open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V : Type*}

theorem isListSwappable_const_three_of_hasDiamond [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4))) {u v x y : V}
    (huv : u ≠ v) (hxy : G.Adj x y) (hux : G.Adj u x) (huy : G.Adj u y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  have hnuv : ¬ G.Adj u v := not_adj_of_diamond_not_k4 hconn hreg hk4 huv hxy hux huy hvx hvy
  have hNx : G.neighborFinset x = {u, v, y} :=
    neighborFinset_eq_triple hreg hux.symm hvx.symm hxy huv huy.ne hvy.ne
  have hNy : G.neighborFinset y = {u, v, x} :=
    neighborFinset_eq_triple hreg huy.symm hvy.symm hxy.symm huv hux.ne hvx.ne
  let W := {z : V // z ≠ x ∧ z ≠ y ∧ z ≠ v}
  let w₀ : W := ⟨u, hux.ne, huy.ne, huv⟩
  let H : SimpleGraph W :=
    { Adj := fun p q ↦ p ≠ q ∧
        ((p ≠ w₀ ∧ q ≠ w₀ ∧ G.Adj p.1 q.1) ∨
         (p = w₀ ∧ (G.Adj u q.1 ∨ G.Adj v q.1)) ∨
         (q = w₀ ∧ (G.Adj u p.1 ∨ G.Adj v p.1)))
      symm := ⟨fun p q ⟨hne, h⟩ ↦ ⟨hne.symm, by
        rcases h with ⟨hp, hq, ha⟩ | ⟨hp, ha⟩ | ⟨hq, ha⟩
        · exact Or.inl ⟨hq, hp, ha.symm⟩
        · exact Or.inr (Or.inr ⟨hp, ha⟩)
        · exact Or.inr (Or.inl ⟨hq, ha⟩)⟩⟩
      loopless := ⟨fun p ⟨hne, _⟩ ↦ hne rfl⟩ }
  let proj : V → W := fun z ↦
    if h : z ≠ x ∧ z ≠ y ∧ z ≠ v then ⟨z, h⟩ else w₀
  have hproj_W : ∀ p : W, proj p.1 = p := fun ⟨z, hz⟩ ↦ by simp [proj, hz]
  have hproj_adj : ∀ a₁ b₁ : V, G.Adj a₁ b₁ → proj a₁ = proj b₁ ∨ H.Adj (proj a₁) (proj b₁) := by
    intro a₁ b₁ hab
    by_cases hEq : proj a₁ = proj b₁
    · exact Or.inl hEq
    · right; refine ⟨hEq, ?_⟩
      by_cases ha : a₁ ≠ x ∧ a₁ ≠ y ∧ a₁ ≠ v <;> by_cases hb : b₁ ≠ x ∧ b₁ ≠ y ∧ b₁ ≠ v
      · by_cases hau : a₁ = u
        · subst hau; right; left
          exact ⟨by simp [proj, w₀, ha], Or.inl (by simpa [proj, hb] using hab)⟩
        · by_cases hbu : b₁ = u
          · subst hbu; right; right
            exact ⟨by simp [proj, w₀, hb], Or.inl (by simpa [proj, ha] using hab.symm)⟩
          · left; refine ⟨fun h ↦ hau (by simpa [proj, ha, w₀] using congrArg Subtype.val h),
              fun h ↦ hbu (by simpa [proj, hb, w₀] using congrArg Subtype.val h),
              by simpa [proj, ha, hb] using hab⟩
      · have hbv : b₁ = v := by
          by_cases hbx : b₁ = x
          · have hm := hNx ▸ (mem_neighborFinset G x a₁).mpr (hbx ▸ hab.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1
            · exact (hEq (by simp [proj, w₀, h1, hbx, hux.ne, huy.ne, huv])).elim
            · exact (ha.2.2 h1).elim
            · exact (ha.2.1 h1).elim
          · by_cases hby : b₁ = y
            · have hm := hNy ▸ (mem_neighborFinset G y a₁).mpr (hby ▸ hab.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact (hEq (by simp [proj, w₀, h1, hby, hux.ne, huy.ne, huv])).elim
              · exact (ha.2.2 h1).elim
              · exact (ha.1 h1).elim
            · tauto
        subst hbv; right; right
        exact ⟨by simp [proj, w₀], Or.inr (by simpa [proj, ha] using hab.symm)⟩
      · have hav : a₁ = v := by
          by_cases hax : a₁ = x
          · have hm := hNx ▸ (mem_neighborFinset G x b₁).mpr (hax ▸ hab)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1
            · exact (hEq (by simp [proj, w₀, h1, hax, hux.ne, huy.ne, huv])).elim
            · exact (hb.2.2 h1).elim
            · exact (hb.2.1 h1).elim
          · by_cases hay : a₁ = y
            · have hm := hNy ▸ (mem_neighborFinset G y b₁).mpr (hay ▸ hab)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact (hEq (by simp [proj, w₀, h1, hay, hux.ne, huy.ne, huv])).elim
              · exact (hb.2.2 h1).elim
              · exact (hb.1 h1).elim
            · tauto
        subst hav; right; left
        exact ⟨by simp [proj, w₀], Or.inr (by simpa [proj, hb] using hab)⟩
      · exact (hEq (by simp [proj, ha, hb])).elim
  have hH_conn : H.Connected := by
    have : Nonempty W := ⟨w₀⟩
    refine Connected.mk fun p q ↦ ?_
    obtain ⟨walk⟩ := hconn p.1 q.1
    suffices ∀ {a b : V}, G.Walk a b → H.Reachable (proj a) (proj b) by
      simpa [hproj_W] using this walk
    intro a b walk; induction walk with
    | nil => exact Reachable.refl _
    | @cons a₁ b₁ _ hab _ ih =>
      exact (hproj_adj a₁ b₁ hab).elim (fun h ↦ h ▸ ih) (fun h ↦ h.reachable.trans ih)
  have hH_deg_w0 : H.degree w₀ ≤ 2 := by
    let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : (H.neighborFinset w₀).map emb ⊆
        ((G.neighborFinset u).erase x).erase y ∪ ((G.neighborFinset v).erase x).erase y := by
      intro z hz; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hz
      have hadj := (mem_neighborFinset H w₀ q).mp hq
      have hqne : q ≠ w₀ := hadj.1.symm
      have hor : G.Adj u q.1 ∨ G.Adj v q.1 := by
        rcases hadj.2 with ⟨hp, _, _⟩ | ⟨_, h⟩ | ⟨hq0, _⟩
        · exact (hp rfl).elim
        · exact h
        · exact (hqne hq0).elim
      rcases hor with huq | hvq
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨q.2.2.1,
          Finset.mem_erase.mpr ⟨q.2.1, (mem_neighborFinset G _ _).mpr huq⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨q.2.2.1,
          Finset.mem_erase.mpr ⟨q.2.1, (mem_neighborFinset G _ _).mpr hvq⟩⟩)
    have hc1 : (((G.neighborFinset u).erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hxy.ne', (mem_neighborFinset G _ _).mpr huy⟩),
        Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hux),
        card_neighborFinset_eq_degree, hreg u]
    have hc2 : (((G.neighborFinset v).erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hxy.ne', (mem_neighborFinset G _ _).mpr hvy⟩),
        Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hvx),
        card_neighborFinset_eq_degree, hreg v]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_map, card_neighborFinset_eq_degree, hc1, hc2] at hle; exact hle
  have hH_deg : ∀ p : W, H.degree p ≤ 3 := fun p ↦ by
    by_cases hp : p = w₀
    · subst hp; exact hH_deg_w0.trans (by omega)
    · let f : W → V := fun q ↦ if q = w₀ then (if G.Adj p.1 u then u else v) else q.1
      have hinj : Set.InjOn f (H.neighborFinset p : Set W) := by
        intro q₁ _ q₂ _ hEq; dsimp only [f] at hEq
        by_cases h1 : q₁ = w₀ <;> by_cases h2 : q₂ = w₀
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at hEq
          split_ifs at hEq with hpu
          · exact (h2 (Subtype.ext hEq.symm)).elim
          · exact (q₂.2.2.2 hEq.symm).elim
        · simp only [h1, h2, ↓reduceIte] at hEq
          split_ifs at hEq with hpu
          · exact (h1 (Subtype.ext hEq)).elim
          · exact (q₁.2.2.2 hEq).elim
        · simp only [h1, h2, ↓reduceIte] at hEq; exact Subtype.ext hEq
      have hsub : (H.neighborFinset p).image f ⊆ G.neighborFinset p.1 := by
        intro z hz; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
        have hadj := (mem_neighborFinset H p q).mp hq
        dsimp only [f]
        by_cases hq0 : q = w₀
        · simp only [hq0, ↓reduceIte]
          split_ifs with hpu
          · exact (mem_neighborFinset G _ _).mpr hpu
          · rcases hadj.2 with ⟨_, hq', _⟩ | ⟨hp', _⟩ | ⟨_, ha⟩
            · exact (hq' hq0).elim
            · exact (hp hp').elim
            · exact (mem_neighborFinset G _ _).mpr (ha.resolve_left (fun h ↦ hpu h.symm)).symm
        · simp only [hq0, ↓reduceIte]
          rcases hadj.2 with ⟨_, _, ha⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
          · exact (mem_neighborFinset G _ _).mpr ha
          · exact (hp hp').elim
          · exact (hq0 hq').elim
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hreg p.1] at hle
      exact hle
  have hH_swap : H.IsListSwappable listThree :=
    isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hH_conn
      (fun p ↦ (hH_deg p).trans (by simp [listThree]))
      ⟨w₀, lt_of_le_of_lt hH_deg_w0 (by simp [listThree])⟩
  have hcol_uv : ∀ {c : G.Coloring ℕ}, c.RespectsList listThree → c u = c v := fun {c} hc ↦ by
    have hu3 := hc u; have hv3 := hc v; have hx3 := hc x; have hy3 := hc y
    have h1 := c.valid hux; have h2 := c.valid huy; have h3 := c.valid hvx
    have h4 := c.valid hvy; have h5 := c.valid hxy
    simp only [mem_three_iff] at hu3 hv3 hx3 hy3; omega
  let pCol : ∀ (c : G.Coloring ℕ), c.RespectsList listThree → H.Coloring ℕ := fun c hc ↦
    Coloring.mk (fun p ↦ c p.1) fun {p q} ⟨_, hpq⟩ ↦ by
      rcases hpq with ⟨_, _, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact c.valid ha
      · exact ha.elim (c.valid ·) (fun h ↦ hcol_uv hc ▸ c.valid h)
      · exact ha.elim (fun h ↦ (c.valid h).symm) (fun h ↦ hcol_uv hc ▸ (c.valid h).symm)
  have hcomp_iff : ∀ {c : G.Coloring ℕ} (hc : c.RespectsList listThree) {a b : ℕ}
      (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b)
      (z p : W),
      p.1 ∈ c.kempeComponent a b z.1 ↔ p ∈ (pCol c hc).kempeComponent a b z := by
    intro c hc a b ha hb hab z p
    have huv_eq := hcol_uv hc
    constructor
    · intro hp
      obtain ⟨hz, hp', ⟨walk⟩⟩ := Coloring.mem_kempeComponent_iff.mp hp
      refine ⟨hz, hp', ?_⟩
      change (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Reachable ⟨z, hz⟩ ⟨p, hp'⟩
      by_cases hcu : c u = a ∨ c u = b
      · have hpc : ∀ s : V, (c s = a ∨ c s = b) → c (proj s).1 = a ∨ c (proj s).1 = b := by
          intro s hs; dsimp only [proj]; split_ifs
          · exact hs
          · exact hcu
        suffices ∀ {s₁ s₂ : {s : V | c s = a ∨ c s = b}}
            (q : (G.induce {s : V | c s = a ∨ c s = b}).Walk s₁ s₂),
            (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Reachable
              ⟨proj s₁.1, hpc s₁.1 s₁.2⟩ ⟨proj s₂.1, hpc s₂.1 s₂.2⟩ by
          simpa [hproj_W] using this walk
        intro s₁ s₂ q; induction q with
        | nil => exact Reachable.refl _
        | @cons r₁ r₂ _ hr _ ih =>
          rcases hproj_adj r₁.1 r₂.1 hr with heq | hadj
          · exact (Subtype.ext heq : (⟨proj r₁.1, _⟩ : {s : W | c s.1 = a ∨ c s.1 = b}) =
              ⟨proj r₂.1, _⟩) ▸ ih
          · exact (Adj.reachable (show (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Adj
              ⟨proj r₁.1, _⟩ ⟨proj r₂.1, _⟩ from hadj)).trans ih
      · push Not at hcu
        have hcv : c v ≠ a ∧ c v ≠ b := huv_eq ▸ hcu
        suffices ∀ {s₁ s₂ : {s : V | c s = a ∨ c s = b}}
            (q : (G.induce {s : V | c s = a ∨ c s = b}).Walk s₁ s₂),
            (h₁ : s₁.1 ≠ x ∧ s₁.1 ≠ y ∧ s₁.1 ≠ v) →
            ∃ h₂ : s₂.1 ≠ x ∧ s₂.1 ≠ y ∧ s₂.1 ≠ v,
              (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Reachable
                ⟨⟨s₁.1, h₁⟩, s₁.2⟩ ⟨⟨s₂.1, h₂⟩, s₂.2⟩ by
          obtain ⟨_, hr⟩ := this walk z.2; exact hr
        intro s₁ s₂ q; induction q with
        | nil => intro h₁; exact ⟨h₁, Reachable.refl _⟩
        | @cons r₁ r₂ _ hr _ ih =>
          intro h₁
          have h₂ : r₂.1 ≠ x ∧ r₂.1 ≠ y ∧ r₂.1 ≠ v := by
            refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ r₂.2.elim (heq ▸ hcv.1) (heq ▸ hcv.2)⟩
            · have hm := hNx ▸ (mem_neighborFinset G x r₁.1).mpr (heq ▸ hr.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact r₁.2.elim (h1 ▸ hcu.1) (h1 ▸ hcu.2)
              · exact h₁.2.2 h1
              · exact h₁.2.1 h1
            · have hm := hNy ▸ (mem_neighborFinset G y r₁.1).mpr (heq ▸ hr.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact r₁.2.elim (h1 ▸ hcu.1) (h1 ▸ hcu.2)
              · exact h₁.2.2 h1
              · exact h₁.1 h1
          have hr₁_ne : (⟨r₁.1, h₁⟩ : W) ≠ w₀ := fun h ↦
            r₁.2.elim (congrArg Subtype.val h ▸ hcu.1) (congrArg Subtype.val h ▸ hcu.2)
          have hr₂_ne : (⟨r₂.1, h₂⟩ : W) ≠ w₀ := fun h ↦
            r₂.2.elim (congrArg Subtype.val h ▸ hcu.1) (congrArg Subtype.val h ▸ hcu.2)
          have hstep : (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Adj
              ⟨⟨r₁.1, h₁⟩, r₁.2⟩ ⟨⟨r₂.1, h₂⟩, r₂.2⟩ :=
            ⟨fun h ↦ hr.ne (Subtype.ext (congrArg (fun t : W ↦ t.1) h)),
              Or.inl ⟨hr₁_ne, hr₂_ne, hr⟩⟩
          obtain ⟨h₃, hr'⟩ := ih h₂
          exact ⟨h₃, hstep.reachable.trans hr'⟩
    · intro hp
      obtain ⟨hz, hp', ⟨walk⟩⟩ := Coloring.mem_kempeComponent_iff.mp hp
      refine ⟨hz, hp', ?_⟩
      have huv_reach : ∀ (hu : c u = a ∨ c u = b),
          (G.induce {s : V | c s = a ∨ c s = b}).Reachable ⟨u, hu⟩
            ⟨v, by change c v = a ∨ c v = b; rwa [← huv_eq]⟩ :=
        fun hu ↦ by
        have hv : c v = a ∨ c v = b := by rwa [← huv_eq]
        have hxy_ab : (c x = a ∨ c x = b) ∨ (c y = a ∨ c y = b) := by
          have hu3 := hc u; have hx3 := hc x; have hy3 := hc y
          have h1 := c.valid hux; have h2 := c.valid huy; have h3 := c.valid hxy
          simp only [mem_three_iff] at ha hb hu3 hx3 hy3; omega
        rcases hxy_ab with hxab | hyab
        · exact (Adj.reachable (show (G.induce _).Adj ⟨u, hu⟩ ⟨x, hxab⟩ from hux)).trans
            (Adj.reachable (show (G.induce _).Adj ⟨x, hxab⟩ ⟨v, hv⟩ from hvx.symm))
        · exact (Adj.reachable (show (G.induce _).Adj ⟨u, hu⟩ ⟨y, hyab⟩ from huy)).trans
            (Adj.reachable (show (G.induce _).Adj ⟨y, hyab⟩ ⟨v, hv⟩ from hvy.symm))
      suffices ∀ {s₁ s₂ : {s : W | c s.1 = a ∨ c s.1 = b}}
          (q : (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Walk s₁ s₂),
          (G.induce {s : V | c s = a ∨ c s = b}).Reachable ⟨s₁.1.1, s₁.2⟩ ⟨s₂.1.1, s₂.2⟩ from
        this walk
      intro s₁ s₂ q; induction q with
      | nil => exact Reachable.refl _
      | @cons r₁ r₂ _ hr _ ih =>
        refine Reachable.trans ?_ ih
        rcases hr.2 with ⟨_, _, hadj⟩ | ⟨hr1, hadj⟩ | ⟨hr2, hadj⟩
        · exact Adj.reachable hadj
        · have hr1u : r₁.1.1 = u := congrArg Subtype.val hr1
          have hu : c u = a ∨ c u = b := hr1u ▸ r₁.2
          have h1 : (⟨r₁.1.1, r₁.2⟩ : {s : V | c s = a ∨ c s = b}) = ⟨u, hu⟩ := Subtype.ext hr1u
          rw [h1]
          exact hadj.elim (fun h ↦ Adj.reachable h)
            (fun h ↦ (huv_reach hu).trans
              (Adj.reachable (show (G.induce {s : V | c s = a ∨ c s = b}).Adj
                ⟨v, by change c v = a ∨ c v = b; rwa [← huv_eq]⟩ ⟨r₂.1.1, r₂.2⟩ from h)))
        · have hr2u : r₂.1.1 = u := congrArg Subtype.val hr2
          have hu : c u = a ∨ c u = b := hr2u ▸ r₂.2
          have h2 : (⟨r₂.1.1, r₂.2⟩ : {s : V | c s = a ∨ c s = b}) = ⟨u, hu⟩ := Subtype.ext hr2u
          rw [h2]
          exact hadj.elim (fun h ↦ Adj.reachable h.symm)
            (fun h ↦ (Adj.reachable (show (G.induce {s : V | c s = a ∨ c s = b}).Adj
              ⟨r₁.1.1, r₁.2⟩ ⟨v, by change c v = a ∨ c v = b; rwa [← huv_eq]⟩ from h.symm)).trans
              (huv_reach hu).symm)
  refine isListSwappable_iff.mpr ⟨hasListColoring_const_three_of_cubic hconn hreg hk4,
    fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  have hlift : ∀ d : H.Coloring ℕ, H.ListKempeEquiv listThree (pCol c₁ hc₁) d →
      ∃ ψ : G.Coloring ℕ, ∃ hψ : ψ.RespectsList listThree,
        pCol ψ hψ = d ∧ G.ListKempeEquiv listThree c₁ ψ := by
    intro d hd; rw [listKempeEquiv_iff] at hd; induction hd with
    | refl => exact ⟨c₁, hc₁, rfl, ListKempeEquiv.refl c₁⟩
    | @tail d₀ _ _ hstep ih =>
      obtain ⟨ψ, hψ, rfl, hc₁ψ⟩ := ih
      obtain ⟨_, a, b, z, rfl, hval⟩ := listKempeStep_iff.mp hstep
      by_cases hab : a = b
      · subst hab; exact ⟨ψ, hψ, by simp, hc₁ψ⟩
      · by_cases hz : ψ z.1 = a ∨ ψ z.1 = b
        · have habL : a ∈ ({0, 1, 2} : Finset ℕ) ∧ b ∈ ({0, 1, 2} : Finset ℕ) := by
            have hzself : z ∈ (pCol ψ hψ).kempeComponent a b z :=
              Coloring.mem_kempeComponent_self_iff.mpr hz
            have hzx := hval z; rw [(pCol ψ hψ).kempeSwap_apply_of_mem_swap hzself] at hzx
            have hzx' : Equiv.swap a b (ψ z.1) ∈ ({0, 1, 2} : Finset ℕ) := hzx
            rcases hz with h1 | h2
            · exact ⟨h1 ▸ hψ z.1, by simpa [h1] using hzx'⟩
            · exact ⟨by simpa [h2] using hzx', h2 ▸ hψ z.1⟩
          have hvalG : G.IsListValidKempeSwap listThree ψ a b z.1 :=
            isListValidKempeSwap_of_const_list hψ habL.1 habL.2 z.1
          refine ⟨ψ.kempeSwap a b z.1, hvalG, ?_,
            hc₁ψ.trans (ListKempeEquiv.of_kempeSwap hψ hvalG)⟩
          ext p; change ψ.kempeSwap a b z.1 p.1 = (pCol ψ hψ).kempeSwap a b z p
          by_cases hpm : p ∈ (pCol ψ hψ).kempeComponent a b z
          · rw [ψ.kempeSwap_apply_of_mem_swap ((hcomp_iff hψ habL.1 habL.2 hab z p).mpr hpm),
              (pCol ψ hψ).kempeSwap_apply_of_mem_swap hpm]; rfl
          · rw [ψ.kempeSwap_apply_of_notMem (mt (hcomp_iff hψ habL.1 habL.2 hab z p).mp hpm),
              (pCol ψ hψ).kempeSwap_apply_of_notMem hpm]; rfl
        · have hce : (pCol ψ hψ).kempeComponent a b z = ∅ :=
            Coloring.kempeComponent_eq_empty_of_notMem (fun h ↦ hz (Or.inl h))
              (fun h ↦ hz (Or.inr h))
          refine ⟨ψ, hψ, ?_, hc₁ψ⟩
          ext p; rw [(pCol ψ hψ).kempeSwap_apply_of_notMem (by rw [hce]; exact id)]
  obtain ⟨ψ, hψ, hψ_eq, hc₁ψ⟩ := hlift (pCol c₂ hc₂)
    (hH_swap.2 _ _ (fun p ↦ hc₁ p.1) (fun p ↦ hc₂ p.1))
  have hψW : ∀ p : W, ψ p.1 = c₂ p.1 := fun p ↦ DFunLike.congr_fun hψ_eq p
  have hψu : ψ u = c₂ u := hψW w₀
  have hψv : ψ v = c₂ v := (hcol_uv hψ).symm.trans (hψu.trans (hcol_uv hc₂))
  by_cases hψx : ψ x = c₂ x
  · have hψy : ψ y = c₂ y := by
      have hu3 := hc₂ u; have hx3 := hc₂ x; have hy3 := hc₂ y; have hψy3 := hψ y
      have h1 := ψ.valid huy; have h2 := ψ.valid hxy; have h3 := c₂.valid huy
      have h4 := c₂.valid hxy; have h5 := c₂.valid hux
      rw [hψu] at h1; rw [hψx] at h2
      simp only [mem_three_iff] at hu3 hx3 hy3 hψy3; omega
    have hEq : ψ = c₂ := by
      ext z; by_cases hz : z ≠ x ∧ z ≠ y ∧ z ≠ v
      · exact hψW ⟨z, hz⟩
      · rcases (by tauto : z = x ∨ z = y ∨ z = v) with rfl | rfl | rfl <;> assumption
    exact hEq ▸ hc₁ψ
  · have hxy_sw : ψ x = c₂ y ∧ ψ y = c₂ x := by
      have hu3 := hc₂ u; have hx3 := hc₂ x; have hy3 := hc₂ y
      have hψx3 := hψ x; have hψy3 := hψ y
      have h1 := ψ.valid hux; have h2 := ψ.valid huy; have h3 := ψ.valid hxy
      have h4 := c₂.valid hux; have h5 := c₂.valid huy; have h6 := c₂.valid hxy
      rw [hψu] at h1 h2; simp only [mem_three_iff] at hu3 hx3 hy3 hψx3 hψy3; omega
    have hcomp_xy : ψ.kempeComponent (ψ x) (ψ y) x = {x, y} := by
      ext t; constructor
      · intro ht; obtain ⟨_, _, ⟨walk⟩⟩ := Coloring.mem_kempeComponent_iff.mp ht
        suffices ∀ {s₁ s₂ : {s : V | ψ s = ψ x ∨ ψ s = ψ y}}
            (q : (G.induce {s : V | ψ s = ψ x ∨ ψ s = ψ y}).Walk s₁ s₂),
            (s₁.1 = x ∨ s₁.1 = y) → (s₂.1 = x ∨ s₂.1 = y) from this walk (Or.inl rfl)
        intro s₁ s₂ q; induction q with
        | nil => exact id
        | @cons r₁ r₂ _ hr _ ih =>
          intro h1; apply ih
          have hru : ψ u ≠ ψ x ∧ ψ u ≠ ψ y := ⟨ψ.valid hux, ψ.valid huy⟩
          have hrv : ψ v ≠ ψ x ∧ ψ v ≠ ψ y := ⟨ψ.valid hvx, ψ.valid hvy⟩
          have hr' : G.Adj r₁.1 r₂.1 := hr
          rcases h1 with hrx | hry
          · rw [hrx] at hr'
            have hm : r₂.1 ∈ ({u, v, y} : Finset V) := hNx ▸ (mem_neighborFinset G x r₂.1).mpr hr'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h2 | h2 | h2
            · exact (r₂.2.elim (h2 ▸ hru.1) (h2 ▸ hru.2)).elim
            · exact (r₂.2.elim (h2 ▸ hrv.1) (h2 ▸ hrv.2)).elim
            · exact Or.inr h2
          · rw [hry] at hr'
            have hm : r₂.1 ∈ ({u, v, x} : Finset V) := hNy ▸ (mem_neighborFinset G y r₂.1).mpr hr'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h2 | h2 | h2
            · exact (r₂.2.elim (h2 ▸ hru.1) (h2 ▸ hru.2)).elim
            · exact (r₂.2.elim (h2 ▸ hrv.1) (h2 ▸ hrv.2)).elim
            · exact Or.inl h2
      · rintro (rfl | rfl)
        · exact Coloring.mem_kempeComponent_self_iff.mpr (Or.inl rfl)
        · exact ψ.kempeComponent_adj_mem (Coloring.mem_kempeComponent_self_iff.mpr (Or.inl rfl))
            hxy (Or.inr rfl)
    have hval : G.IsListValidKempeSwap listThree ψ (ψ x) (ψ y) x :=
      isListValidKempeSwap_of_const_list hψ (hψ x) (hψ y) x
    have hEq : ψ.kempeSwap (ψ x) (ψ y) x = c₂ := by
      ext z; by_cases hz : z = x ∨ z = y
      · rcases hz with rfl | rfl
        · rw [ψ.kempeSwap_apply_of_mem_left (by rw [hcomp_xy]; exact Or.inl rfl) rfl]
          exact hxy_sw.2
        · rw [ψ.kempeSwap_apply_of_mem_right (by rw [hcomp_xy]; exact Or.inr rfl) rfl]
          exact hxy_sw.1
      · push Not at hz
        rw [ψ.kempeSwap_apply_of_notMem (by rw [hcomp_xy]; rintro (rfl | rfl) <;> tauto)]
        by_cases hzv : z = v
        · exact hzv ▸ hψv
        · exact hψW ⟨z, hz.1, hz.2, hzv⟩
    exact hc₁ψ.trans (hEq ▸ ListKempeEquiv.of_kempeSwap hψ hval)

end PaperLib.SimpleGraph.Kempe
end
