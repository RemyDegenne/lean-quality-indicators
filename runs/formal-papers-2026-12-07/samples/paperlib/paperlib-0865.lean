public section

namespace LambdaCalculus

theorem partrecCode_scott_definable (c : Nat.Partrec.Code) :
    ∃ t : Term, t.Closed ∧
      (∀ M : Term, M.Closed → M.NoWhnf → (Term.app t M).NoWhnf) ∧
      (∀ (M : Term) (n : ℕ), M.Closed → IsScottWhnf M n →
        (∀ y ∈ c.eval n, IsScottWhnf (.app t M) y) ∧
        (¬ (c.eval n).Dom → (Term.app t M).NoWhnf)) := by
  induction c with
  | zero =>
    let t : Term := .lam (.app (.app (.var 0) scottZero) (.lam scottZero))
    have hhead (M : Term) : WhnfSteps (.app t M) (.app (.app M scottZero) (.lam scottZero)) :=
      whnfSteps_beta_eq (by simp [su scottZero_closed])
    refine ⟨t, by simp [t, scottZero_closed.closedAt],
      fun M _ hMn => ((hMn.app_left scottZero).app_left _).of_whnfSteps (hhead M),
      fun M n _ hMn => ⟨fun y hy => ?_, fun h => False.elim (h (by
        simp [Nat.Partrec.Code.eval, pure, PFun.pure]))⟩⟩
    obtain rfl : y = 0 := by simpa [Nat.Partrec.Code.eval, pure, PFun.pure] using hy
    cases n with
    | zero =>
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hMn.elim_zero scottZero _))
        (isScottWhnf_scott 0)
    | succ n =>
      obtain ⟨_, _, _, hE⟩ := hMn.elim_succ scottZero (.lam scottZero)
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hE.trans (whnfSteps_beta_eq
        (by simp [su scottZero_closed])))) (isScottWhnf_scott 0)
  | succ =>
    let t : Term := .lam (.app (.app (.var 0) (.app scottSucc scottZero))
      (.lam (.app scottSucc (.app scottSucc (.var 0)))))
    have hhead (M : Term) : WhnfSteps (.app t M) (.app (.app M (.app scottSucc scottZero))
        (.lam (.app scottSucc (.app scottSucc (.var 0))))) :=
      whnfSteps_beta_eq (by simp [su scottSucc_closed, su scottZero_closed])
    refine ⟨t, by simp [t, scottSucc_closed.closedAt, scottZero_closed.closedAt],
      fun M _ hMn => ((hMn.app_left _).app_left _).of_whnfSteps (hhead M),
      fun M n _ hMn => ⟨fun y hy => ?_, fun h => False.elim (h (by simp [Nat.Partrec.Code.eval]))⟩⟩
    obtain rfl : y = n + 1 := by simpa [Nat.Partrec.Code.eval] using hy
    cases n with
    | zero =>
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hMn.elim_zero (.app scottSucc scottZero) _))
        (isScottWhnf_scottSucc scottZero_closed (isScottWhnf_scott 0))
    | succ n =>
      obtain ⟨P, hPc, hP, hE⟩ := hMn.elim_succ (.app scottSucc scottZero) _
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hE.trans (whnfSteps_beta_eq
        (by simp [su scottSucc_closed]))))
        (isScottWhnf_scottSucc (app_closed scottSucc_closed hPc) (isScottWhnf_scottSucc hPc hP))
  | left =>
    refine ⟨unpairLeftScott, unpairLeftScott_closed, fun _ _ h => noWhnf_unpairLeftScott h,
      fun M n _ hMn => ⟨fun y hy => (by simpa [Nat.Partrec.Code.eval] using hy :
        y = (Nat.unpair n).1) ▸ isScottWhnf_unpairLeftScott hMn,
      fun h => False.elim (h (by simp [Nat.Partrec.Code.eval]))⟩⟩
  | right =>
    refine ⟨unpairRightScott, unpairRightScott_closed, fun _ _ h => noWhnf_unpairRightScott h,
      fun M n _ hMn => ⟨fun y hy => (by simpa [Nat.Partrec.Code.eval] using hy :
        y = (Nat.unpair n).2) ▸ isScottWhnf_unpairRightScott hMn,
      fun h => False.elim (h (by simp [Nat.Partrec.Code.eval]))⟩⟩
  | pair cf cg ihf ihg =>
    obtain ⟨tcf, hfc, hfstrict, hfeval⟩ := ihf; obtain ⟨tcg, hgc, hgstrict, hgeval⟩ := ihg
    let t : Term := .lam (.app (.app natPairScott (.app tcf (.var 0))) (.app tcg (.var 0)))
    have hhead (M : Term) :
        WhnfSteps (.app t M) (.app (.app natPairScott (.app tcf M)) (.app tcg M)) :=
      whnfSteps_beta_eq (by simp [su natPairScott_closed, su hfc, su hgc])
    refine ⟨t, by simp [t, natPairScott_closed.closedAt, hfc.closedAt, hgc.closedAt],
      fun M hMc hMn => (noWhnf_natPairScott_left (app_closed hgc hMc)
        (hfstrict M hMc hMn)).of_whnfSteps (hhead M), fun M n hMc hMn => ?_⟩
    have htcgMc := app_closed hgc hMc
    obtain ⟨hf1, hf2⟩ := hfeval M n hMc hMn; obtain ⟨hg1, hg2⟩ := hgeval M n hMc hMn
    refine ⟨fun y hy => ?_, fun hnd => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_pair_eval.mp hy
      exact IsScottWhnf.of_whnfSteps (hhead M)
        (isScottWhnf_natPairScott htcgMc (hf1 a ha) (hg1 b hb))
    · by_cases hdomf : (cf.eval n).Dom
      · obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hdomf
        have hdomg : ¬ (cg.eval n).Dom := fun hgdom => let ⟨b, hb⟩ := Part.dom_iff_mem.mp hgdom
          hnd (Part.dom_iff_mem.mpr ⟨Nat.pair a b, mem_pair_eval.mpr ⟨a, ha, b, hb, rfl⟩⟩)
        exact (noWhnf_natPairScott_right htcgMc (hf1 a ha) (hg2 hdomg)).of_whnfSteps (hhead M)
      · exact (noWhnf_natPairScott_left htcgMc (hf2 hdomf)).of_whnfSteps (hhead M)
  | comp cf cg ihf ihg =>
    obtain ⟨tcf, hfc, hfstrict, hfeval⟩ := ihf; obtain ⟨tcg, hgc, hgstrict, hgeval⟩ := ihg
    let t : Term := .lam (.app tcf (.app tcg (.var 0)))
    have hhead (M : Term) : WhnfSteps (.app t M) (.app tcf (.app tcg M)) :=
      whnfSteps_beta_eq (by simp [su hfc, su hgc])
    refine ⟨t, by simp [t, hfc.closedAt, hgc.closedAt],
      fun M hMc hMn => (hfstrict _ (app_closed hgc hMc)
        (hgstrict M hMc hMn)).of_whnfSteps (hhead M), fun M n hMc hMn => ?_⟩
    have htcgMc := app_closed hgc hMc; obtain ⟨hg1, hg2⟩ := hgeval M n hMc hMn
    refine ⟨fun y hy => ?_, fun hnd => ?_⟩
    · obtain ⟨a, ha, hy'⟩ := mem_comp_eval.mp hy
      exact IsScottWhnf.of_whnfSteps (hhead M) ((hfeval _ a htcgMc (hg1 a ha)).1 y hy')
    · by_cases hdomg : (cg.eval n).Dom
      · obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hdomg
        have hdomf : ¬ (cf.eval a).Dom := fun hfdom => let ⟨y, hy⟩ := Part.dom_iff_mem.mp hfdom
          hnd (Part.dom_iff_mem.mpr ⟨y, mem_comp_eval.mpr ⟨a, ha, hy⟩⟩)
        exact ((hfeval _ a htcgMc (hg1 a ha)).2 hdomf).of_whnfSteps (hhead M)
      · exact (hfstrict _ htcgMc (hg2 hdomg)).of_whnfSteps (hhead M)
  | prec cf cg ihf ihg =>
    obtain ⟨tcf, hfc, _, hfeval⟩ := ihf; obtain ⟨tcg, hgc, hgstrict, hgeval⟩ := ihg
    have hloopc := precLoop_closed hfc hgc
    refine ⟨unpairPairApp (precLoop tcf tcg),
      strictScott1_closed (unpairPairApp_body_closed hloopc),
      fun _ _ hMn => noWhnf_strictScott1 (unpairPairApp_body_closed hloopc) hMn,
      fun M n _ hMn => ?_⟩
    have hhead := unpairPairApp_head hloopc hMn
    obtain ⟨he1, he2⟩ := precLoop_eval hfc hgc hfeval hgeval hgstrict
      (app_closed unpairLeftScott_closed (scott_closed n))
      (isScottWhnf_unpairLeftScott (isScottWhnf_scott n)) n.unpair.2 _
      (app_closed unpairRightScott_closed (scott_closed n))
      (isScottWhnf_unpairRightScott (isScottWhnf_scott n))
    rw [Nat.pair_unpair] at he1 he2
    exact ⟨fun y hy => IsScottWhnf.of_whnfSteps hhead (he1 y hy),
      fun h => (he2 h).of_whnfSteps hhead⟩
  | rfind' cf ihf =>
    obtain ⟨tcf, hfc, _, hfeval⟩ := ihf; have hloopc := rfindLoop_closed hfc
    refine ⟨unpairPairApp (rfindLoop tcf),
      strictScott1_closed (unpairPairApp_body_closed hloopc),
      fun _ _ hMn => noWhnf_strictScott1 (unpairPairApp_body_closed hloopc) hMn,
      fun M n _ hMn => ?_⟩
    have hAc := app_closed unpairLeftScott_closed (scott_closed n)
    have hKc := app_closed unpairRightScott_closed (scott_closed n)
    have hAa := isScottWhnf_unpairLeftScott (isScottWhnf_scott n)
    have hKk := isScottWhnf_unpairRightScott (isScottWhnf_scott n)
    have hhead := unpairPairApp_head hloopc hMn
    refine ⟨fun y hy => ?_, fun hnd => ?_⟩
    · rw [← Nat.pair_unpair n] at hy; obtain ⟨k, hk, hyk⟩ := mem_rfind_eval_iff.mp hy
      exact IsScottWhnf.of_whnfSteps hhead
        (rfindLoop_conv hfc hfeval hAc hAa k n.unpair.2 y _ hKc hKk hk hyk)
    · rw [← Nat.pair_unpair n] at hnd
      have hno : (Term.app (.app (rfindLoop tcf) (.app unpairLeftScott (scott n)))
          (.app unpairRightScott (scott n))).NoWhnf := by
        rw [Term.noWhnf_iff]; intro b hwn; obtain ⟨N, hwnN⟩ := WhnfN.of_whnfSteps hwn
        exact rfindLoop_div_aux hfc hfeval hAc hAa N n.unpair.2 _ hKc hKk hnd b hwnN
      exact hno.of_whnfSteps hhead

end LambdaCalculus
end
