namespace Papers.arxiv_2605_23805

open FirstOrder FirstOrder.Language

public section

theorem termGraph_props {pm : Option ℕ} {k : ℕ} (E : ExtDefSpec pm k)
    (t : (extTacLang k E.ar).Term ℕ) :
    IsEsb tac0Spec (termGraphCore E t) ∧
    Derives tac0Spec [] [bdEx (t.varFinset.sup id + 1) (boundTerm E t) (termGraphCore E t)] ∧
    (∀ s₁ s₂ : L_TAC0.Term ℕ,
      Derives tac0Spec [termGraph E t s₁, termGraph E t s₂] [eqF s₁ s₂]) := by
  induction t with
  | var v =>
    refine ⟨IsEsb.equal _ _, ?_, fun s₁ s₂ => ?_⟩
    · have hsup : (eVarT v : (extTacLang k E.ar).Term ℕ).varFinset.sup id + 1 = v + 1 := by
        simp [Term.varFinset]
      have hbody : subst1 (v + 1) (varT v)
          (leF (varT (v + 1)) (boundTerm E (eVarT v)) ⊓ eqF (varT (v + 1)) (varT v)) =
          leF (varT v) (varT v) ⊓ eqF (varT v) (varT v) := by
        change (leF _ _).subst _ ⊓ (eqF _ _).subst _ = _
        rw [subst_leF, subst_eqF]
        have hne : v ≠ v + 1 := by omega
        simp only [Term.subst, ↓reduceIte, hne, boundTerm_var]
      refine cast_head_cg (by rw [termGraphCore_var, hsup]; rfl)
        (Derives.exR (T := tac0Spec) (v + 1) (varT v) _
          (cast_head_cg hbody.symm (Derives.andR (derives_leRefl (varT v))
            (.eqRefl (T := tac0Spec) (varT v)))))
    · exact cast_Γ_cg (Γ₁ := [eqF s₁ (varT v), eqF s₂ (varT v)])
        (by rw [termGraph_var, termGraph_var]; rfl)
        (Derives.eqTrans _ (varT v) _
          (of_mem_cg List.mem_cons_self List.mem_cons_self)
          (.permL (List.Perm.swap _ _ _) (Derives.eqSymm (T := tac0Spec) s₂ (varT v))))
  | @func m f ts ih =>
    let out0 := (Term.func f ts).varFinset.sup id + 1
    let baseIdx := out0 + 1
    have hts_lt : ∀ j : Fin m, ∀ v ∈ (ts j).varFinset, v < out0 := fun j v hv => by
      have hm : v ∈ (Term.func f ts).varFinset := by
        simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hv⟩
      have hle : v ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm; omega
    have hts_ex : ∀ j : Fin m, ∀ out ∉ (ts j).varFinset,
        Derives tac0Spec [] [bdEx out (boundTerm E (ts j)) (termGraph E (ts j) (varT out))] := by
      intro j out hout
      have hcore := (ih j).2.1
      set o0 := (ts j).varFinset.sup id + 1
      have hsub : subst1 o0 (varT out) (leF (varT o0) (boundTerm E (ts j)) ⊓
          termGraphCore E (ts j)) =
          leF (varT out) (boundTerm E (ts j)) ⊓ termGraph E (ts j) (varT out) := by
        change (leF _ _).subst _ ⊓ _ = _
        rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
        rw [subst_notMem_cg (fun h => by
          have hle : o0 ≤ (ts j).varFinset.sup id := Finset.le_sup (f := id)
            (boundTerm_varFinset E (ts j) h); omega)]
        rfl
      have hout_not : out ∉ (leF (varT o0) (boundTerm E (ts j)) ⊓
          termGraphCore E (ts j)).freeVarFinset.erase o0 := fun hm => by
        have hs := Finset.mem_erase.mp hm
        rw [fv_inf_cg, Finset.mem_union] at hs
        rcases hs.2 with hle | hc
        · rcases fv_leF_cg hle with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
          · exact hout (boundTerm_varFinset E (ts j) h2)
        · rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E (ts j) hc) with rfl | ht
          · exact absurd rfl hs.1
          · exact hout ht
      have halpha : bdEx o0 (boundTerm E (ts j)) (termGraphCore E (ts j)) =
          bdEx out (boundTerm E (ts j)) (termGraph E (ts j) (varT out)) := by
        rw [bdEx_eq_exVar, bdEx_eq_exVar, ← hsub]; exact exVar_alpha_cg o0 out _ hout_not
      exact cast_head_cg halpha hcore
    have hts_exU : ∀ j : Fin m, ∀ out ∉ (ts j).varFinset,
        Derives tac0Spec []
          [bdExUnique out (boundTerm E (ts j)) (termGraph E (ts j) (varT out))] := by
      intro j out hout
      refine derives_bdExUnique_of_uniq (hts_ex j out hout) fun z _ _ _ => ?_
      exact cast_Γ_cg (by rw [← termGraph_subst1_out E (ts j) out (varT z) hout]; rfl)
        ((ih j).2.2 (varT out) (varT z))
    let gs : Fin m → ℕ × L_TAC0.Term ℕ × L_TAC0.Formula ℕ := fun j =>
      (baseIdx + j.val, boundTerm E (ts j), termGraph E (ts j) (varT (baseIdx + j.val)))
    have hdist_gs : Function.Injective (fun j => (gs j).1) := fun j₁ j₂ h => by
      simp only [gs] at h; exact Fin.ext (by omega)
    have hgs_b : ∀ j₁ j₂ : Fin m, (gs j₁).1 ∉ (gs j₂).2.1.varFinset := fun j₁ j₂ hm => by
      have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm); simp only [gs, baseIdx] at *; omega
    have hgs_g : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → (gs j₁).1 ∉ (gs j₂).2.2.freeVarFinset := by
      intro j₁ j₂ hne hm
      rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
      · simp only [gs, Term.varFinset, Finset.mem_singleton] at hv
        exact hne (Fin.ext (by omega))
      · have := hts_lt j₂ _ ht; simp only [gs, baseIdx] at *; omega
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: `IsEsb tac0Spec (termGraphCore E (Term.func f ts))`
      refine foldBdEx_isEsb gs _ (fun j => hgs_b j j)
        (fun j => IsEsb.subst1 _ _ (ih j).1)
        (fun j => hts_exU j (baseIdx + j.val) fun hm => by
          have := hts_lt j _ hm; simp only [baseIdx] at *; omega) ?_
      cases f with
      | base fb => exact IsEsb.equal _ _
      | ext i => exact ((tac0Family_esb_iff pm).mp (E.isEsb i)).subst _
    · -- Part 2: `Derives tac0Spec [] [bdEx out0 (boundTerm E _) (termGraphCore _)]`
      let us : Fin m → ℕ := fun j => baseIdx + m + 1 + j.val
      have hdist_us : Function.Injective us := fun j₁ j₂ h => by
        simp only [us] at h; exact Fin.ext (by omega)
      refine derives_foldBdEx_witness gs us hdist_us (fun j => hgs_b j j)
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [us, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [us, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · have := hts_lt j₂ _ ht; simp only [us, baseIdx] at *; omega)
        (fun _ _ h => nomatch h)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset out0 _ hm)
          have hinf : us j ∈ (leF (varT out0) (boundTerm E (Term.func f ts))).freeVarFinset ∪
              (termGraphCore E (Term.func f ts)).freeVarFinset := by
            rw [← fv_inf_cg]; exact hs.2
          rcases Finset.mem_union.mp hinf with hle | hc
          · rcases fv_leF_cg hle with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
            · have hmem := boundTerm_varFinset E (Term.func f ts) h2
              have hle' : us j ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hmem
              simp only [us, baseIdx, out0] at *; omega
          · rcases Finset.mem_insert.mp (termGraphCore_freeVarFinset E (Term.func f ts) hc) with
                heq | ht
            · exact absurd heq hs.1
            · have hle' : us j ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) ht
              simp only [us, baseIdx, out0] at *; omega)
        (fun j => hts_ex j (baseIdx + j.val) fun hm => by
          have := hts_lt j _ hm; simp only [baseIdx] at *; omega) ?_
      set Γ : List (L_TAC0.Formula ℕ) := (List.ofFn fun j => leF (varT (us j)) (gs j).2.1) ++
        (List.ofFn fun j => subst1 (gs j).1 (varT (us j)) (gs j).2.2) ++ []
      have hle_us : ∀ j : Fin m, Derives tac0Spec Γ [leF (varT (us j)) (boundTerm E (ts j))] :=
        fun j => of_mem_cg
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
          List.mem_cons_self
      have hgr_us : ∀ j : Fin m, Derives tac0Spec Γ [subst1 (gs j).1 (varT (us j)) (gs j).2.2] :=
        fun j => of_mem_cg
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
          List.mem_cons_self
      cases f with
      | base fb =>
        let w : L_TAC0.Term ℕ := Term.func fb (fun j => varT (us j))
        have hw_le : Derives tac0Spec Γ
            [leF w (boundTerm E (Term.func (ExtTacFunc.base fb) ts))] := by
          let t0 : L_TAC0.Term ℕ := Term.func fb (fun j => varT j.val)
          let σ₁ : ℕ → L_TAC0.Term ℕ := fun v => if h : v < m then varT (us ⟨v, h⟩) else zeroT
          let σ₂ : ℕ → L_TAC0.Term ℕ :=
            fun v => if h : v < m then boundTerm E (ts ⟨v, h⟩) else zeroT
          have h1 : t0.subst σ₁ = w := by
            simp only [t0, w, Term.subst]; congr 1; funext j; simp [σ₁, j.isLt]
          have h2 : boundBaseTerm t0 σ₂ = boundTerm E (Term.func (ExtTacFunc.base fb) ts) := by
            cases fb with
            | cmod h => nomatch h
            | _ => simp [t0, σ₂, boundBaseTerm_func, boundBaseTerm_var, boundTerm_func_base]
          refine cast_head_cg (by rw [h1, h2]) (derives_boundBaseTerm_mono t0 σ₁ σ₂ fun v hv => ?_)
          simp only [t0, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hv
          obtain ⟨j, rfl⟩ := hv
          exact cast_head_cg (by simp [σ₁, σ₂, j.isLt]; rfl) (hle_us j)
        have hbody_b : subst1 out0 w
            (leF (varT out0) (boundTerm E (Term.func (ExtTacFunc.base fb) ts)) ⊓
            termGraphCore E (Term.func (ExtTacFunc.base fb) ts)) =
            leF w (boundTerm E (Term.func (ExtTacFunc.base fb) ts)) ⊓
              termGraph E (Term.func (ExtTacFunc.base fb) ts) w := by
          change (leF _ _).subst _ ⊓ termGraph E (Term.func (ExtTacFunc.base fb) ts) w = _
          rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_cg (fun h => by
            have hle' : out0 ≤ (Term.func (ExtTacFunc.base fb) ts).varFinset.sup id :=
              Finset.le_sup (f := id) (boundTerm_varFinset E (Term.func (ExtTacFunc.base fb) ts) h)
            simp only [out0] at *; omega)]
        refine Derives.exR (T := tac0Spec) out0 w _
          (cast_head_cg hbody_b.symm (Derives.andR hw_le ?_))
        have htg_eq := termGraph_func_eq E (ExtTacFunc.base fb) ts w (fun j hm => by
          have hw_fv : w.varFinset = Finset.univ.biUnion (fun i : Fin m => {us i}) := by
            simp [w, Term.varFinset]
          rw [hw_fv, Finset.mem_biUnion] at hm
          obtain ⟨j', _, hj'⟩ := hm
          rw [Finset.mem_singleton] at hj'
          have := j.isLt; dsimp only [us, baseIdx, out0] at hj'; omega)
        refine cast_head_cg htg_eq.symm (derives_foldBdEx_intro gs _ (fun j => varT (us j))
          hdist_gs hgs_b hgs_g (fun j₁ j₂ hm => by
            simp only [gs, us, baseIdx, Term.varFinset, Finset.mem_singleton] at hm
            have := j₁.isLt; omega) hle_us hgr_us ?_)
        have hl : w.subst (finSubst (fun j => (gs j).1) (fun j => varT (us j))) = w := by
          refine (term_subst_congr (σ₂ := Term.var) fun v hv => ?_).trans (term_subst_var w)
          simp only [w, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hv
          obtain ⟨j', rfl⟩ := hv
          refine finSubst_apply_ne fun j heq => by
            simp only [gs, us, baseIdx] at heq; have := j.isLt; omega
        have hr : (Term.func fb (fun j => varT (baseIdx + j.val))).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (us j))) = w := by
          simp only [w, Term.subst]; congr 1; funext j
          exact finSubst_apply_eq hdist_gs j
        exact cast_head_cg (by rw [subst_eqF, hl, hr]; rfl) (weakL0_cg (.eqRefl (T := tac0Spec) w))
      | ext i =>
        let wOut := baseIdx + 2 * E.ar i + 2
        let σ₁ : ℕ → L_TAC0.Term ℕ := fun v => if h : v < E.ar i then varT (us ⟨v, h⟩) else varT v
        let σ₂ : ℕ → L_TAC0.Term ℕ :=
          fun v => if h : v < E.ar i then boundTerm E (ts ⟨v, h⟩) else zeroT
        have hex0 : Derives tac0Spec [] [(bdEx (E.ar i) (E.defB i) (E.defF i)).subst σ₁] := by
          have hex_raw : Derives tac0Spec [] [bdEx (E.ar i) (E.defB i) (E.defF i)] :=
            cut1_cg _ ((tac0Family_derives_iff pm).mp (E.exUnique i))
              (Derives.andL (of_mem_cg List.mem_cons_self List.mem_cons_self))
          exact subst_d_cg σ₁ hex_raw
        have hbd_sub : (bdEx (E.ar i) (E.defB i) (E.defF i)).subst σ₁ =
            bdEx (E.ar i) ((E.defB i).subst σ₁)
              ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) := by
          simp only [bdEx_eq_exVar]
          rw [exVar_subst (E.ar i) (E.ar i) _ σ₁ (fun y hy => by
            have hyne : y ≠ E.ar i := (Finset.mem_erase.mp hy).1
            by_cases hlt : y < E.ar i
            · simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton]
              simp only [us, baseIdx, out0]; omega
            · simp [σ₁, hlt, Term.varFinset, hyne.symm])]
          congr 1
          change (leF (varT (E.ar i)) (E.defB i)).subst _ ⊓ _ = _
          rw [subst_leF]
          have hbe : (E.defB i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i))) =
              (E.defB i).subst σ₁ :=
            term_subst_congr fun v hv => by
              have hlt : v < E.ar i := E.fvB i v hv
              simp [Function.update, hlt.ne]
          simp only [Term.subst, Function.update_self, hbe]; rfl
        refine cut1_cg _ (weakL0_cg (cast_head_cg hbd_sub hex0)) ?_
        have hwOut_Γ : FreshForList wOut Γ := fun φ hφ hm => by
          simp only [Γ, List.append_nil, List.mem_append, List.mem_ofFn] at hφ
          rcases hφ with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rcases fv_leF_cg hm with h1 | h2
            · simp [Term.varFinset, wOut, us] at h1; have := j.isLt; omega
            · have := hts_lt j _ (boundTerm_varFinset E (ts j) h2)
              simp only [wOut, baseIdx] at *; omega
          · rw [termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (us j)) (fun h => by
              have := hts_lt j _ h; simp only [baseIdx] at *; omega)] at hm
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j) _ hm) with hv | ht
            · simp [Term.varFinset, wOut, us] at hv; have := j.isLt; omega
            · have := hts_lt j _ ht; simp only [wOut, baseIdx] at *; omega
        have hwOut_Δ : FreshForList wOut [bdEx out0 (boundTerm E (Term.func (ExtTacFunc.ext i) ts))
            (termGraphCore E (Term.func (ExtTacFunc.ext i) ts))] := fun φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset out0 _ hm)
          rw [fv_inf_cg, Finset.mem_union] at hs
          rcases hs.2 with hle | hc
          · rcases fv_leF_cg hle with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
            · have hle' : wOut ≤ (Term.func (ExtTacFunc.ext i) ts).varFinset.sup id :=
                Finset.le_sup (f := id)
                  (boundTerm_varFinset E (Term.func (ExtTacFunc.ext i) ts) h2)
              simp only [wOut, baseIdx, out0] at *; omega
          · rcases Finset.mem_insert.mp
                (termGraphCore_freeVarFinset E (Term.func (ExtTacFunc.ext i) ts) hc) with heq | ht
            · exact absurd heq hs.1
            · have hle' : wOut ≤ (Term.func (ExtTacFunc.ext i) ts).varFinset.sup id :=
                Finset.le_sup (f := id) ht
              simp only [wOut, baseIdx, out0] at *; omega
        have hwOut_ex : wOut ∉ (bdEx (E.ar i) ((E.defB i).subst σ₁)
            ((E.defF i).subst
              (Function.update σ₁ (E.ar i) (varT (E.ar i))))).freeVarFinset := fun hm => by
          have hs := Finset.mem_erase.mp (freeVarFinset_exVar_subset (E.ar i) _ hm)
          rw [fv_inf_cg, Finset.mem_union] at hs
          rcases hs.2 with hle | hf
          · rcases fv_leF_cg hle with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton] at h1; exact absurd h1 hs.1
            · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ h2)
              have hlt := E.fvB i v hv
              simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hvw
              simp only [wOut, us] at hvw; omega
          · obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hf)
            have hle := E.fvF i v hv
            by_cases hlt : v < E.ar i
            · rw [Function.update_of_ne hlt.ne] at hvw
              simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hvw
              simp only [wOut, us] at hvw; omega
            · have heq : v = E.ar i := by omega
              subst heq; rw [Function.update_self] at hvw
              simp only [Term.varFinset, Finset.mem_singleton] at hvw
              exact absurd hvw hs.1
        refine exL_cg (E.ar i) wOut _ hwOut_Γ hwOut_Δ hwOut_ex ?_
        have hbody_e : subst1 (E.ar i) (varT wOut)
            (leF (varT (E.ar i)) ((E.defB i).subst σ₁) ⊓
              (E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) =
            leF (varT wOut) ((E.defB i).subst σ₁) ⊓
              subst1 (E.ar i) (varT wOut)
                ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) := by
          change (leF (varT (E.ar i)) ((E.defB i).subst σ₁)).subst _ ⊓ _ = _
          rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_cg (fun hm => by
            obtain ⟨v, hv, hv_ar⟩ := Finset.mem_biUnion.mp (varFinset_subst_subset _ _ hm)
            have hlt := E.fvB i v hv
            simp only [σ₁, hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hv_ar
            simp only [us, baseIdx, out0] at hv_ar; omega)]
          rfl
        refine cast_l0_cg hbody_e.symm (Derives.andL ?_)
        set Γ' : List (L_TAC0.Formula ℕ) := leF (varT wOut) ((E.defB i).subst σ₁) ::
          subst1 (E.ar i) (varT wOut)
            ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) :: Γ
        have hle_b : Derives tac0Spec Γ'
            [leF (varT wOut) (boundTerm E (Term.func (ExtTacFunc.ext i) ts))] := by
          refine derives_leTrans _ ((E.defB i).subst σ₁) _
            (of_mem_cg List.mem_cons_self List.mem_cons_self) ?_
          refine derives_boundBaseTerm_mono (E.defB i) σ₁ σ₂ fun v hv => ?_
          have hlt := E.fvB i v hv
          exact cast_head_cg (by simp [σ₁, σ₂, hlt]; rfl)
            (weakL_sub_cg (fun _ hφ => by simp [Γ', hφ]) (hle_us ⟨v, hlt⟩))
        have hdef_w : Derives tac0Spec Γ' [(E.defF i).subst (fun v =>
            if h : v < E.ar i then varT (us ⟨v, h⟩)
            else if v = E.ar i then varT wOut else varT v)] := by
          have hrew : subst1 (E.ar i) (varT wOut)
              ((E.defF i).subst (Function.update σ₁ (E.ar i) (varT (E.ar i)))) =
              (E.defF i).subst (fun v => if h : v < E.ar i then varT (us ⟨v, h⟩)
                else if v = E.ar i then varT wOut else varT v) := by
            simp only [subst1, formula_subst_subst]
            refine formula_subst_congr fun v hv => ?_
            have hle := E.fvF i v hv
            by_cases hlt : v < E.ar i
            · have hne : us ⟨v, hlt⟩ ≠ E.ar i := by simp only [us, baseIdx, out0]; omega
              simp [Function.update, hlt.ne, σ₁, hlt, Term.subst, hne]
            · have heq : v = E.ar i := by omega
              subst heq; simp [Function.update, Term.subst]
          exact cast_head_cg hrew
            (of_mem_cg (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
        have hbody_e2 : subst1 out0 (varT wOut)
            (leF (varT out0) (boundTerm E (Term.func (ExtTacFunc.ext i) ts)) ⊓
              termGraphCore E (Term.func (ExtTacFunc.ext i) ts)) =
            leF (varT wOut) (boundTerm E (Term.func (ExtTacFunc.ext i) ts)) ⊓
              termGraph E (Term.func (ExtTacFunc.ext i) ts) (varT wOut) := by
          change (leF _ _).subst _ ⊓ termGraph E (Term.func (ExtTacFunc.ext i) ts) (varT wOut) = _
          rw [subst_leF]; simp only [Term.subst, ↓reduceIte]
          rw [subst_notMem_cg (fun h => by
            have hle' : out0 ≤ (Term.func (ExtTacFunc.ext i) ts).varFinset.sup id :=
              Finset.le_sup (f := id) (boundTerm_varFinset E (Term.func (ExtTacFunc.ext i) ts) h)
            simp only [out0] at *; omega)]
        refine Derives.exR (T := tac0Spec) out0 (varT wOut) _
          (cast_head_cg hbody_e2.symm (Derives.andR hle_b ?_))
        have htg_e := termGraph_func_eq E (ExtTacFunc.ext i) ts (varT wOut) (fun j hm => by
          simp only [Term.varFinset, Finset.mem_singleton, wOut, baseIdx, out0] at hm
          have := j.isLt; omega)
        refine cast_head_cg htg_e.symm (derives_foldBdEx_intro gs _ (fun j => varT (us j))
          hdist_gs hgs_b hgs_g (fun j₁ j₂ hm => by
            simp only [gs, us, baseIdx, Term.varFinset, Finset.mem_singleton] at hm
            have := j₁.isLt; omega)
          (fun j => weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
            (hle_us j))
          (fun j => weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
            (hgr_us j)) ?_)
        have hcomp : ((E.defF i).subst fun v =>
            if h : v < E.ar i then varT (baseIdx + v)
            else if v = E.ar i then varT wOut else varT v).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (us j))) =
            (E.defF i).subst (fun v =>
              if h : v < E.ar i then varT (us ⟨v, h⟩)
              else if v = E.ar i then varT wOut else varT v) := by
          rw [formula_subst_subst]
          refine formula_subst_congr fun v hv => ?_
          have hle := E.fvF i v hv
          by_cases hlt : v < E.ar i
          · simp only [hlt, ↓reduceDIte, Term.subst]
            exact finSubst_apply_eq hdist_gs ⟨v, hlt⟩
          · have heq : v = E.ar i := by omega
            subst heq
            simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst]
            exact finSubst_apply_ne fun j h => by
              simp only [gs, wOut, baseIdx] at h; have := j.isLt; omega
        exact cast_head_cg hcomp.symm hdef_w
    · -- Part 3: Unbounded uniqueness
      let p₁ := baseIdx + m
      let p₂ := baseIdx + m + 1
      refine derives_termGraph_uniq_of_fresh E (Term.func f ts) p₁ p₂ (by omega)
        (fun hm => by
          have hle' : p₁ ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm
          simp only [p₁, baseIdx, out0] at *; omega)
        (fun hm => by
          have hle' : p₂ ≤ (Term.func f ts).varFinset.sup id := Finset.le_sup (f := id) hm
          simp only [p₂, baseIdx, out0] at *; omega) ?_
      have htg1 := termGraph_func_eq E f ts (varT p₁) (fun j hm => by
        simp only [Term.varFinset, Finset.mem_singleton, p₁, baseIdx, out0] at hm
        have := j.isLt; omega)
      have htg2 := termGraph_func_eq E f ts (varT p₂) (fun j hm => by
        simp only [Term.varFinset, Finset.mem_singleton, p₂, baseIdx, out0] at hm
        have := j.isLt; omega)
      refine cast_Γ_cg (Γ₁ := [foldBdEx m gs (match f with
          | .base fb => eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))
          | .ext i => (E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₁ else varT w),
        foldBdEx m gs (match f with
          | .base fb => eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))
          | .ext i => (E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₂ else varT w)])
        (by rw [htg1, htg2]; cases f <;> rfl) ?_
      let u₁ : Fin m → ℕ := fun j => baseIdx + m + 2 + j.val
      let u₂ : Fin m → ℕ := fun j => baseIdx + 2 * m + 2 + j.val
      have hu₁_inj : Function.Injective u₁ := fun a b h => Fin.ext (by simp only [u₁] at h; omega)
      have hu₂_inj : Function.Injective u₂ := fun a b h => Fin.ext (by simp only [u₂] at h; omega)
      have hinner_fv : ∀ (p : ℕ) (hp : p = p₁ ∨ p = p₂) (v : ℕ),
          v ∈ (match f with
            | .base fb => eqF (varT p) (Term.func fb fun j => varT (baseIdx + j.val))
            | .ext i => (E.defF i).subst fun w =>
                if h : w < E.ar i then varT (baseIdx + w)
                else if w = E.ar i then varT p else varT w).freeVarFinset →
          v < baseIdx + m + 2 := by
        intro p hp v hv
        cases f with
        | base fb =>
          rcases fv_eqF_cg hv with h1 | h2
          · simp only [Term.varFinset, Finset.mem_singleton] at h1; subst h1
            rcases hp with rfl | rfl <;> simp only [p₁, p₂] <;> omega
          · simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
              Finset.mem_singleton] at h2
            obtain ⟨j, rfl⟩ := h2; have := j.isLt; omega
        | ext i =>
          obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hv)
          have hle := E.fvF i w hw
          by_cases hlt : w < E.ar i
          · simp only [hlt, ↓reduceDIte, Term.varFinset, Finset.mem_singleton] at hvw
            subst hvw; omega
          · have heq : w = E.ar i := by omega
            subst heq
            simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.varFinset,
              Finset.mem_singleton] at hvw
            subst hvw; rcases hp with rfl | rfl <;> simp only [p₁, p₂] <;> omega
      refine derives_foldBdEx_elim gs _ u₁ hdist_gs hu₁_inj hgs_b hgs_g
        (fun j₁ j₂ h => by simp only [u₁, gs] at h; have := j₂.isLt; omega)
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [u₁, gs, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [u₁, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · have := hts_lt j₂ _ ht; simp only [u₁, baseIdx] at *; omega)
        (fun j hm => by have := hinner_fv p₁ (Or.inl rfl) _ hm; simp only [u₁] at *; omega)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          rcases foldBdEx_freeVarFinset _ _ hm with ⟨hin, _⟩ | ⟨j', _, hb | hg⟩
          · have := hinner_fv p₂ (Or.inr rfl) _ hin; simp only [u₁] at *; omega
          · have := hts_lt j' _ (boundTerm_varFinset E (ts j') hb)
            simp only [u₁, gs, baseIdx] at *; omega
          · rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j') _ hg) with hv | ht
            · simp only [u₁, Term.varFinset, Finset.mem_singleton] at hv
              have := j'.isLt; omega
            · have := hts_lt j' _ ht; simp only [u₁, baseIdx] at *; omega)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          rcases fv_eqF_cg hm with h | h <;>
            (simp only [Term.varFinset, Finset.mem_singleton, u₁, p₁, p₂] at h; omega)) ?_
      -- Bring the second `foldBdEx` to the head and eliminate with `u₂`.
      refine weakL_sub_cg (Γ₁ := foldBdEx m gs (match f with
            | .base fb => eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))
            | .ext i => (E.defF i).subst fun w =>
                if h : w < E.ar i then varT (baseIdx + w)
                else if w = E.ar i then varT p₂ else varT w) ::
          ((List.ofFn fun j => leF (varT (u₁ j)) (gs j).2.1) ++
            (List.ofFn fun j => subst1 (gs j).1 (varT (u₁ j)) (gs j).2.2) ++
            [(match f with
              | .base fb => eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))
              | .ext i => (E.defF i).subst fun w =>
                  if h : w < E.ar i then varT (baseIdx + w)
                  else if w = E.ar i then varT p₁ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j)))]))
        (fun φ hφ => by simp only [List.mem_append, List.mem_cons] at hφ ⊢; tauto) ?_
      refine derives_foldBdEx_elim gs _ u₂ hdist_gs hu₂_inj hgs_b hgs_g
        (fun j₁ j₂ h => by simp only [u₂, gs] at h; have := j₂.isLt; omega)
        (fun j₁ j₂ hm => by
          have := hts_lt j₂ _ (boundTerm_varFinset E (ts j₂) hm)
          simp only [u₂, gs, baseIdx] at *; omega)
        (fun j₁ j₂ hm => by
          rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j₂) _ hm) with hv | ht
          · simp only [u₂, Term.varFinset, Finset.mem_singleton] at hv
            have := j₂.isLt; omega
          · have := hts_lt j₂ _ ht; simp only [u₂, baseIdx] at *; omega)
        (fun j hm => by have := hinner_fv p₂ (Or.inr rfl) _ hm; simp only [u₂] at *; omega)
        (fun j φ hφ hm => by
          simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hφ
          rcases hφ with (⟨j', rfl⟩ | ⟨j', rfl⟩) | rfl | hnil
          · rcases fv_leF_cg hm with h1 | h2
            · simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁] at h1
              have := j'.isLt; omega
            · have := hts_lt j' _ (boundTerm_varFinset E (ts j') h2)
              simp only [u₂, baseIdx] at *; omega
          · rw [termGraph_subst1_out E (ts j') (baseIdx + j'.val) (varT (u₁ j')) (fun h => by
              have := hts_lt j' _ h; simp only [baseIdx] at *; omega)] at hm
            rcases Finset.mem_union.mp (termGraph_freeVarFinset E (ts j') _ hm) with hv | ht
            · simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁] at hv
              have := j'.isLt; omega
            · have := hts_lt j' _ ht; simp only [u₂, baseIdx] at *; omega
          · obtain ⟨v, hv, hvu⟩ := Finset.mem_biUnion.mp (freeVarFinset_subst_subset _ _ hm)
            have hvlt := hinner_fv p₁ (Or.inl rfl) v hv
            by_cases hex : ∃ j' : Fin m, v = (gs j').1
            · obtain ⟨j', rfl⟩ := hex
              rw [finSubst_apply_eq hdist_gs j'] at hvu
              simp only [Term.varFinset, Finset.mem_singleton, u₂, u₁] at hvu
              have := j'.isLt; omega
            · rw [finSubst_apply_ne (fun j' h => hex ⟨j', h⟩)] at hvu
              simp only [Term.varFinset, Finset.mem_singleton, u₂] at hvu; omega
          · exact nomatch hnil)
        (fun j φ hφ hm => by
          rcases List.mem_singleton.mp hφ with rfl
          rcases fv_eqF_cg hm with h | h <;>
            (simp only [Term.varFinset, Finset.mem_singleton, u₂, p₁, p₂] at h; omega)) ?_
      set Γ' : List (L_TAC0.Formula ℕ) := ((List.ofFn fun j => leF (varT (u₂ j)) (gs j).2.1) ++
          (List.ofFn fun j => subst1 (gs j).1 (varT (u₂ j)) (gs j).2.2) ++
          (match f with
            | .base fb => eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))
            | .ext i => (E.defF i).subst fun w =>
                if h : w < E.ar i then varT (baseIdx + w)
                else if w = E.ar i then varT p₂ else varT w).subst
            (finSubst (fun j => (gs j).1) (fun j => varT (u₂ j))) ::
          ((List.ofFn fun j => leF (varT (u₁ j)) (gs j).2.1) ++
            (List.ofFn fun j => subst1 (gs j).1 (varT (u₁ j)) (gs j).2.2) ++
            [(match f with
              | .base fb => eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))
              | .ext i => (E.defF i).subst fun w =>
                  if h : w < E.ar i then varT (baseIdx + w)
                  else if w = E.ar i then varT p₁ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j)))]))
      have hu_eq : ∀ j : Fin m, Derives tac0Spec Γ' [eqF (varT (u₁ j)) (varT (u₂ j))] := fun j => by
        have h1 : Derives tac0Spec Γ' [termGraph E (ts j) (varT (u₁ j))] :=
          cast_head_cg (termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (u₁ j))
            (fun h => by have := hts_lt j _ h; simp only [baseIdx] at *; omega))
            (of_mem_cg (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))))
              List.mem_cons_self)
        have h2 : Derives tac0Spec Γ' [termGraph E (ts j) (varT (u₂ j))] :=
          cast_head_cg (termGraph_subst1_out E (ts j) (baseIdx + j.val) (varT (u₂ j))
            (fun h => by have := hts_lt j _ h; simp only [baseIdx] at *; omega))
            (of_mem_cg (List.mem_append_left _
              (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))) List.mem_cons_self)
        exact cut1_cg (termGraph E (ts j) (varT (u₁ j))) h1
          (cut1_cg (termGraph E (ts j) (varT (u₂ j)))
            (weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ hφ) h2)
            (weakL_sub_cg (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
              ((ih j).2.2 (varT (u₁ j)) (varT (u₂ j)))))
      cases f with
      | base fb =>
        have heq1 : Derives tac0Spec Γ' [eqF (varT p₁) (Term.func fb fun j => varT (u₁ j))] := by
          have hrew : (eqF (varT p₁) (Term.func fb fun j => varT (baseIdx + j.val))).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j))) =
              eqF (varT p₁) (Term.func fb fun j => varT (u₁ j)) := by
            rw [subst_eqF]; congr 1
            · exact finSubst_apply_ne fun j h => by simp only [gs, p₁] at h; have := j.isLt; omega
            · simp only [Term.subst]; congr 1; funext j; exact finSubst_apply_eq hdist_gs j
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))) List.mem_cons_self)
        have heq2 : Derives tac0Spec Γ' [eqF (varT p₂) (Term.func fb fun j => varT (u₂ j))] := by
          have hrew : (eqF (varT p₂) (Term.func fb fun j => varT (baseIdx + j.val))).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₂ j))) =
              eqF (varT p₂) (Term.func fb fun j => varT (u₂ j)) := by
            rw [subst_eqF]; congr 1
            · exact finSubst_apply_ne fun j h => by simp only [gs, p₂] at h; have := j.isLt; omega
            · simp only [Term.subst]; congr 1; funext j; exact finSubst_apply_eq hdist_gs j
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ List.mem_cons_self)
            List.mem_cons_self)
        exact Derives.eqTrans _ (Term.func fb fun j => varT (u₁ j)) _ heq1
          (Derives.eqTrans _ (Term.func fb fun j => varT (u₂ j)) _
            (derives_tacFunc_congr fb _ _ hu_eq)
            (cut1_cg _ heq2 (Derives.eqSymm (T := tac0Spec) (varT p₂) _)))
      | ext i =>
        let σ₁ : ℕ → L_TAC0.Term ℕ := fun w =>
          if h : w < E.ar i then varT (u₁ ⟨w, h⟩) else if w = E.ar i then varT p₁ else varT w
        let σ₂ : ℕ → L_TAC0.Term ℕ := fun w =>
          if h : w < E.ar i then varT (u₂ ⟨w, h⟩) else if w = E.ar i then varT p₂ else varT w
        let σ₁' : ℕ → L_TAC0.Term ℕ := fun w =>
          if h : w < E.ar i then varT (u₂ ⟨w, h⟩) else if w = E.ar i then varT p₁ else varT w
        have hA1 : Derives tac0Spec Γ' [(E.defF i).subst σ₁] := by
          have hrew : ((E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₁ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₁ j))) =
              (E.defF i).subst σ₁ := by
            rw [formula_subst_subst]
            refine formula_subst_congr fun w hw => ?_
            have hle := E.fvF i w hw
            by_cases hlt : w < E.ar i
            · simp only [hlt, ↓reduceDIte, Term.subst, σ₁]
              exact finSubst_apply_eq hdist_gs ⟨w, hlt⟩
            · have heq : w = E.ar i := by omega
              subst heq; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst, σ₁]
              exact finSubst_apply_ne fun j h => by simp only [gs, p₁] at h; have := j.isLt; omega
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ List.mem_cons_self))) List.mem_cons_self)
        have hA2 : Derives tac0Spec Γ' [(E.defF i).subst σ₂] := by
          have hrew : ((E.defF i).subst fun w =>
              if h : w < E.ar i then varT (baseIdx + w)
              else if w = E.ar i then varT p₂ else varT w).subst
              (finSubst (fun j => (gs j).1) (fun j => varT (u₂ j))) =
              (E.defF i).subst σ₂ := by
            rw [formula_subst_subst]
            refine formula_subst_congr fun w hw => ?_
            have hle := E.fvF i w hw
            by_cases hlt : w < E.ar i
            · simp only [hlt, ↓reduceDIte, Term.subst, σ₂]
              exact finSubst_apply_eq hdist_gs ⟨w, hlt⟩
            · have heq : w = E.ar i := by omega
              subst heq; simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, Term.subst, σ₂]
              exact finSubst_apply_ne fun j h => by simp only [gs, p₂] at h; have := j.isLt; omega
          exact cast_head_cg hrew (of_mem_cg (List.mem_append_right _ List.mem_cons_self)
            List.mem_cons_self)
        have hA1' : Derives tac0Spec Γ' [(E.defF i).subst σ₁'] :=
          derives_subst_congr_fin (E.defF i) σ₁ σ₁'
            (fun w _ => by
              by_cases hlt : w < E.ar i
              · exact Or.inl hlt
              · exact Or.inr (by simp only [σ₁, σ₁', hlt, ↓reduceDIte]; rfl))
            (fun j => cast_head_cg (by simp [σ₁, σ₁', j.isLt]; rfl) (hu_eq j)) hA1
        exact cut1_cg ((E.defF i).subst σ₁') hA1'
          (cut1_cg ((E.defF i).subst σ₂)
            (weakL_sub_cg (fun _ hφ => List.mem_cons_of_mem _ hφ) hA2)
            (weakL_sub_cg (fun _ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_singleton.mp hφ with rfl; exact List.mem_cons_self)
              (derives_ext_uniq E i (fun j => varT (u₂ j)) (varT p₁) (varT p₂))))

end
end Papers.arxiv_2605_23805
