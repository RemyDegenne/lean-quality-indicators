module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Taikun Zhu, Kai Jin, "Sum-of-Max
   Chain Partition of a Tree", arXiv:2503.11526, https://arxiv.org/abs/2503.11526. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11526.AlgorithmFinalize

/-!
# Sum-of-Max Chain Partition: Algorithm 1 (`compute_F`) and Propositions 1–4

This module implements and verifies **Algorithm 1 (`compute_F(v)`)** (`main.tex:505-526`) of
Ruixi Luo, Taikun Zhu, and Kai Jin, *Sum-of-Max Chain Partition of a Tree* (`arXiv:2503.11526`),
proving **Propositions 1–4** (`prop:cor-W`, `prop:cor-S`, `prop:cor-H`, `prop:cor-bH`), exact
dynamic programming correctness `dp v = F[v]` via Lemma 2 (`dpVal_eq_min_bucket_mins`), and exact
additive phase-time and Tarjan amortized disjoint-set potential bounds (`SubtreeTimeBounds`).

## Main definitions

* `runOnList`, `sumChildrenDP`, `computeFFuel`, `computeF`: executable implementation of
  Algorithm 1 (`compute_F(v)`).

## Main results

* `computeFFuel_spec`, `computeF_spec`: full subtree inductive specification on any vertex `v`
  from any clean state.
* `computeF_root_spec`: full specification from `AlgState.init` at the root `r`.
* `proposition_cor_W` (`prop:cor-W`), `proposition_cor_S` (`prop:cor-S`),
  `proposition_cor_H` (`prop:cor-H`), `proposition_cor_bH` (`prop:cor-bH`): the four heap
  maintenance invariants of Appendix C.
* `computeF_dp_eq_dpVal`: exact root DP correctness `dp r = F[r]`.

## References

* Ruixi Luo, Taikun Zhu, Kai Jin, *Sum-of-Max Chain Partition of a Tree*, `arXiv:2503.11526`.
-/

public section

namespace Papers.arxiv_2503_11526

open Cslib.Algorithms.Lean
open Cslib.DataStructure.DisjointSet
open BinomialHeap DisjointSetRep

/-! ### Executable Algorithm 1 (`compute_F`) -/

/-- Sequentially apply a timed state transformer to every element of a list, summing breakdowns. -/
def runOnList {n : ℕ} {W C R : Type*}
    (step : Fin n → AlgState n W C R → TimeM ℕ (AlgState n W C R × TimeBreakdown)) :
    List (Fin n) → AlgState n W C R → TimeM ℕ (AlgState n W C R × TimeBreakdown)
  | [], st => mkAlgRes st 0
  | c :: cs, st =>
      let r₁ := step c st
      let r₂ := runOnList step cs r₁.ret.1
      mkAlgRes r₂.ret.1 (r₁.ret.2 + r₂.ret.2)

/-- Sum `dp c` over a list of children `cs`, recording `cs.length + 1` steps. -/
def sumChildrenDP {n : ℕ} {C : Type*} [AddCommMonoid C] (dp : Fin n → C) :
    List (Fin n) → C × ℕ
  | [] => (0, 1)
  | c :: cs =>
      let r := sumChildrenDP dp cs
      (dp c + r.1, r.2 + 1)

/-- Correctness and step count of `sumChildrenDP`. -/
theorem sumChildrenDP_spec {n : ℕ} {C : Type*} [AddCommMonoid C] (dp : Fin n → C)
    {cs : List (Fin n)} (hnd : cs.Nodup) :
    (sumChildrenDP dp cs).1 = ∑ c ∈ cs.toFinset, dp c ∧
      (sumChildrenDP dp cs).2 = cs.length + 1 := by
  induction cs with
  | nil => simp [sumChildrenDP]
  | cons c cs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hsum, hlen⟩ := ih hnd.2
    simp only [sumChildrenDP, List.toFinset_cons, List.length_cons]
    rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1), hsum, hlen]
    exact ⟨rfl, rfl⟩

section Algorithm1

variable {n : ℕ} {W C R : Type*}
  [AddCommGroup W] [LinearOrder W]
  [AddCommGroup C] [LinearOrder C]
  [AddCommGroup R] [LinearOrder R]

/-- Fuel-bounded execution of **Algorithm 1 (`compute_F(v)`)** (`main.tex:505-526`). -/
def computeFFuel (w : Fin n → W) (w₀ : W) (s : Fin n → C) (rk : Fin n → R)
    (repr : RootedTreeRepr n) :
    ℕ → Fin n → AlgState n W C R → TimeM ℕ (AlgState n W C R × TimeBreakdown)
  | 0, _, st => mkAlgRes st { main := 1 }
  | fuel + 1, v, st =>
      let cs := repr.children v
      let rRec := runOnList (computeFFuel w w₀ s rk repr fuel) cs st
      let st₁ := rRec.ret.1
      let sumRes := sumChildrenDP st₁.dp cs
      let a := sumRes.1
      let tSum := sumRes.2
      let rInsH := BinomialHeap.insert st₁.heapH v v (s v + a)
      let st₂ : AlgState n W C R := { st₁ with heapH := rInsH.ret }
      let rProc := processChildren w w₀ rk repr v a cs st₂
      let st₃ := rProc.ret.1
      let rUM := updateMaximal s rk v st₃
      let st₄ := rUM.ret.1
      let rInsW := st₄.heapW.insert v v (w v)
      let rMinH := BinomialHeap.findMin st₄.heapH v
      let bhStep : AlgState n W C R × ℕ :=
        match rMinH.ret with
        | none => ({ st₄ with heapW := rInsW.ret }, rMinH.time + 1)
        | some z =>
            let rKz := BinomialHeap.keyValue st₄.heapH z
            let rInsBH := BinomialHeap.insert st₄.heapBH v z rKz.ret
            ({ st₄ with
                heapW := rInsW.ret
                heapBH := rInsBH.ret
                repBH := fun u ↦ if u = v then some z else st₄.repBH u },
              rMinH.time + rKz.time + rInsBH.time + 1)
      let st₅ := bhStep.1
      let tBH := bhStep.2
      let rMinBH := BinomialHeap.findMin st₅.heapBH v
      let retStep : C × ℕ :=
        match rMinBH.ret with
        | none => (0, rMinBH.time + 1)
        | some u =>
            let rKu := BinomialHeap.keyValue st₅.heapBH u
            (rKu.ret, rMinBH.time + rKu.time + 1)
      let fv := retStep.1
      let tRet := retStep.2
      let st₆ : AlgState n W C R := { st₅ with dp := fun u ↦ if u = v then fv else st₅.dp u }
      let selfBd : TimeBreakdown :=
        { main := tSum + rInsH.time + rInsW.time + tBH + tRet + 1 }
      mkAlgRes st₆ (rRec.ret.2 + rProc.ret.2 + rUM.ret.2 + selfBd)

/-- **Algorithm 1 (`compute_F(v)`)** (`main.tex:505-526`), invoked with fuel `n`. -/
def computeF (w : Fin n → W) (w₀ : W) (s : Fin n → C) (rk : Fin n → R)
    (repr : RootedTreeRepr n) (v : Fin n) (st : AlgState n W C R) :
    TimeM ℕ (AlgState n W C R × TimeBreakdown) :=
  computeFFuel w w₀ s rk repr n v st

/-- The recorded `TimeM` step count of `computeF` equals `bd.total`. -/
theorem computeF_time_eq_total (w : Fin n → W) (w₀ : W) (s : Fin n → C) (rk : Fin n → R)
    (repr : RootedTreeRepr n) (v : Fin n) (st : AlgState n W C R) :
    (computeF w w₀ s rk repr v st).time = (computeF w w₀ s rk repr v st).ret.2.total := by
  unfold computeF
  cases n with
  | zero => exact Fin.elim0 v
  | succ m => simp only [computeFFuel, mkAlgRes_time, mkAlgRes_ret]

/-! ### Private recursion and setup lemmas -/

private theorem ite_congr_iff''' {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : α} (h : p ↔ q) : (@ite _ p dp a b) = (@ite _ q dq a b) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, show ¬q from fun hq ↦ hp (h.mpr hq)]

private theorem ite_eq_right''' {α : Type*} {p : Prop} {dp : Decidable p} {a b : α} (h : ¬p) :
    (@ite _ p dp a b) = b := by simp [h]

/-- Intermediate invariant while recursing over `todo ⊆ Child(v)` in step 1 of Algorithm 1. -/
private structure RecChildrenInv {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    (w : Fin n → W) (w₀ : W) (hw : ∀ u, w u ≤ w₀) (s : Fin n → C) (rk : Fin n → R)
    (v : Fin n) (done todo : Finset (Fin n))
    (st₀ st : AlgState n W C R) (sp₀ sp : StateSpec n W C R) : Prop where
  matches_st : st.Matches sp
  done_sub : done ⊆ childrenOf hT r v
  todo_sub : todo ⊆ childrenOf hT r v
  disj : Disjoint done todo
  done_post : ∀ c ∈ done, SubtreePost hT r w w₀ hw s rk c st sp
  todo_clean : ∀ c ∈ todo, SubtreeClean hT r c sp
  todo_repBH_none : ∀ c ∈ todo, ∀ u ∈ subtreeFinset hT r c, st.repBH u = none
  v_heaps_empty : ∀ h u, (h = v ∨ u = v) →
    sp.mW h u = none ∧ sp.mS h u = none ∧ sp.mH h u = none ∧ sp.mBH h u = none
  v_repBH_none : st.repBH v = none
  v_owner : sp.ownerDS v = v
  owner_outside : ∀ u ∉ subtreeFinset hT r v, sp.ownerDS u ∉ subtreeFinset hT r v
  frame : FramePreserved hT r v st₀ st sp₀ sp

/-- Inductive specification for running a verified subtree solver over a list of children `cs`. -/
private theorem runOnList_children_spec
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (w₀ : W) (hw : ∀ u, w u ≤ w₀) (s : Fin n → C) (rk : Fin n → R)
    (step : Fin n → AlgState n W C R → TimeM ℕ (AlgState n W C R × TimeBreakdown))
    (hstep : ∀ c ∈ childrenOf hT r v, ∀ (st : AlgState n W C R) (sp : StateSpec n W C R),
      st.Matches sp → SubtreeClean hT r c sp →
      (∀ u ∈ subtreeFinset hT r c, st.repBH u = none) →
      let res := step c st
      ∃ sp' : StateSpec n W C R,
        res.ret.1.Matches sp' ∧
        SubtreePost hT r w w₀ hw s rk c res.ret.1 sp' ∧
        FramePreserved hT r c st res.ret.1 sp sp' ∧
        SubtreeTimeBounds hT r w w₀ rk c st.ds res.ret.1.ds sp.pDS sp'.pDS res.ret.2)
    (st₀ : AlgState n W C R) (sp₀ : StateSpec n W C R) :
    ∀ (cs : List (Fin n)) (done : Finset (Fin n))
      (st : AlgState n W C R) (sp : StateSpec n W C R),
      cs.Nodup →
      RecChildrenInv hT r w w₀ hw s rk v done cs.toFinset st₀ st sp₀ sp →
      let res := runOnList step cs st
      ∃ sp' : StateSpec n W C R,
        RecChildrenInv hT r w w₀ hw s rk v (done ∪ cs.toFinset) ∅ st₀ res.ret.1 sp₀ sp' ∧
        res.ret.2.owHeap ≤
          80 * (∑ c ∈ cs.toFinset, subtreeOWCount hT r w w₀ c) * (Nat.log 2 n + 1) +
            4 * (∑ c ∈ cs.toFinset, subtreeEdgeCount hT r c) * (Nat.log 2 n + 1) ∧
        res.ret.2.owDs ≤
          8 * (∑ c ∈ cs.toFinset, subtreeOWCount hT r w w₀ c) * (Nat.log 2 n + 1) ∧
        res.ret.2.umHeap ≤
          56 * (∑ c ∈ cs.toFinset, subtreeUMCount hT r w w₀ rk c) * (Nat.log 2 n + 1) +
            4 * (∑ c ∈ cs.toFinset, (subtreeFinset hT r c).card) * (Nat.log 2 n + 1) ∧
        res.ret.2.umDs ≤
          4 * (∑ c ∈ cs.toFinset, subtreeUMCount hT r w w₀ rk c) * (Nat.log 2 n + 1) ∧
        res.ret.2.main ≤
          28 * (∑ c ∈ cs.toFinset, subtreeEdgeCount hT r c) * (Nat.log 2 n + 1) +
            28 * (∑ c ∈ cs.toFinset, (subtreeFinset hT r c).card) * (Nat.log 2 n + 1) ∧
        res.ret.2.owDs + res.ret.2.umDs + res.ret.1.ds.potential sp'.pDS ≤
          st.ds.potential sp.pDS +
            (∑ c ∈ cs.toFinset, subtreeOWCount hT r w w₀ c) *
              (10 * Nat.inverseAckermann n + 6) +
            (∑ c ∈ cs.toFinset, subtreeUMCount hT r w w₀ rk c) *
              (5 * Nat.inverseAckermann n + 3) := by
  classical
  intro cs
  induction cs with
  | nil =>
    intro done st sp _ hinv
    simp only [runOnList, mkAlgRes_ret, List.toFinset_nil, Finset.union_empty, Finset.sum_empty]
    refine ⟨sp, hinv, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | cons c cs ih =>
    intro done st sp hnd hinv
    rw [List.nodup_cons] at hnd
    obtain ⟨hc_not_cs, hnd_cs⟩ := hnd
    have hc_todo : c ∈ (c :: cs).toFinset := by simp
    have hc_ch_mem : c ∈ childrenOf hT r v := hinv.todo_sub hc_todo
    have hc_child : hT.IsChild r v c := mem_childrenOf.mp hc_ch_mem
    have hc_not_done : c ∉ done := Finset.disjoint_right.mp hinv.disj hc_todo
    have hv_not_Tc : v ∉ subtreeFinset hT r c := notMem_subtreeFinset_child hc_child
    obtain ⟨sp₁, hm₁, hc_post, hfr₁, htb₁⟩ :=
      hstep c hc_ch_mem st sp hinv.matches_st (hinv.todo_clean c hc_todo)
        (hinv.todo_repBH_none c hc_todo)
    set r₁ := step c st
    set st₁ := r₁.ret.1
    -- Helper: any heap entry with one index outside T_c and the other in T_c is none in sp₁
    have hsp₁_cross_none : ∀ h' u', (h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c) →
        (h' ∉ subtreeFinset hT r c ∨ u' ∉ subtreeFinset hT r c) →
        sp₁.mW h' u' = none ∧ sp₁.mS h' u' = none ∧
        sp₁.mH h' u' = none ∧ sp₁.mBH h' u' = none := by
      intro h' u' hin hout
      have hc_Tc : c ∈ subtreeFinset hT r c := mem_subtreeFinset.mpr (hT.isAncestor_refl r c)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc_post.mW_eq h' u' hin]
        refine ite_eq_right''' fun h ↦ ?_
        rcases hout with hh' | hu'
        · exact hh' (h.1 ▸ hc_Tc)
        · exact hu' (mem_subtreeFinset.mpr (mem_window.mp h.2).1)
      · rw [hc_post.mS_eq h' u' hin]
        refine ite_eq_right''' fun h ↦ ?_
        rcases hout with hh' | hu'
        · exact hh' (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp h.1).1).1)
        · exact hu' (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp h.2.1).1).1)
      · rw [hc_post.mH_eq h' u' hin]
        refine ite_eq_right''' fun h ↦ ?_
        rcases hout with hh' | hu'
        · exact hh'
            (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp (inBucket_iff.mp h).1).1).1)
        · exact hu' (mem_subtreeFinset.mpr
            (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp h).2.1).1)
      · rw [hc_post.mBH_eq h' u' hin]
        refine ite_eq_right''' fun h ↦ ?_
        rcases hout with hh' | hu'
        · exact hh' (h.1 ▸ hc_Tc)
        · obtain ⟨_, x, hx, hrep⟩ := h
          obtain ⟨z, hz_r, hz_B, _⟩ := hc_post.repBH_mem x hx
          have hzu : z = u' := Option.some.inj (hz_r.symm.trans hrep)
          exact hu' (hzu ▸ mem_subtreeFinset.mpr
            (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1)
    -- Establish RecChildrenInv for (insert c done, cs.toFinset, st₁, sp₁)
    set done' := insert c done
    have hinv₁ : RecChildrenInv hT r w w₀ hw s rk v done' cs.toFinset st₀ st₁ sp₀ sp₁ := by
      refine ⟨hm₁, Finset.insert_subset hc_ch_mem hinv.done_sub,
        fun c' hc' ↦ hinv.todo_sub (by simp [List.mem_toFinset.mp hc']),
        Finset.disjoint_insert_left.mpr ⟨by simpa [List.mem_toFinset] using hc_not_cs,
          Finset.disjoint_of_subset_right (fun x hx ↦ by simp [List.mem_toFinset.mp hx]) hinv.disj⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- done_post
        intro c' hc'
        rcases Finset.mem_insert.mp hc' with hcc' | hc'_d
        · subst c'; exact hc_post
        · have hc'_ne : c' ≠ c := fun h ↦ hc_not_done (h ▸ hc'_d)
          have hdisj := disjoint_subtreeFinset_of_isChild_ne
            (mem_childrenOf.mp (hinv.done_sub hc'_d)) hc_child hc'_ne
          have hTc'_not_Tc : ∀ x ∈ subtreeFinset hT r c', x ∉ subtreeFinset hT r c :=
            fun x hx ↦ Finset.disjoint_left.mp hdisj hx
          have hc'_post := hinv.done_post c' hc'_d
          have hnot_Tc' : ∀ h' u', (h' ∈ subtreeFinset hT r c' ∨ u' ∈ subtreeFinset hT r c') →
              (h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c) →
              h' ∉ subtreeFinset hT r c ∨ u' ∉ subtreeFinset hT r c := by
            intro h' u' h1 _
            rcases h1 with hh' | hu'
            · exact Or.inl (hTc'_not_Tc h' hh')
            · exact Or.inr (hTc'_not_Tc u' hu')
          have hc'_Tc' : c' ∈ subtreeFinset hT r c' :=
            mem_subtreeFinset.mpr (hT.isAncestor_refl r c')
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h' u' hmem
            by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
            · rw [(hsp₁_cross_none h' u' hTc (hnot_Tc' h' u' hmem hTc)).1]
              refine (ite_eq_right''' fun h ↦ ?_).symm
              rcases hTc with hh' | hu'
              · exact hTc'_not_Tc c' hc'_Tc' (h.1 ▸ hh')
              · exact hTc'_not_Tc u' (mem_subtreeFinset.mpr (mem_window.mp h.2).1) hu'
            · push Not at hTc
              rw [(hfr₁.heaps_eq h' u' hTc.1 hTc.2).1]
              exact hc'_post.mW_eq h' u' hmem
          · intro h' u' hmem
            by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
            · rw [(hsp₁_cross_none h' u' hTc (hnot_Tc' h' u' hmem hTc)).2.1]
              refine (ite_eq_right''' fun h ↦ ?_).symm
              rcases hTc with hh' | hu'
              · exact hTc'_not_Tc h'
                  (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp h.1).1).1) hh'
              · exact hTc'_not_Tc u'
                  (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp h.2.1).1).1) hu'
            · push Not at hTc
              rw [(hfr₁.heaps_eq h' u' hTc.1 hTc.2).2.1]
              exact hc'_post.mS_eq h' u' hmem
          · intro h' u' hmem
            by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
            · rw [(hsp₁_cross_none h' u' hTc (hnot_Tc' h' u' hmem hTc)).2.2.1]
              refine (ite_eq_right''' fun h ↦ ?_).symm
              rcases hTc with hh' | hu'
              · exact hTc'_not_Tc h'
                  (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp (inBucket_iff.mp h).1).1).1)
                  hh'
              · exact hTc'_not_Tc u' (mem_subtreeFinset.mpr
                  (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp h).2.1).1) hu'
            · push Not at hTc
              rw [(hfr₁.heaps_eq h' u' hTc.1 hTc.2).2.2.1]
              exact hc'_post.mH_eq h' u' hmem
          · intro x hx
            have hx_not_Tc : x ∉ subtreeFinset hT r c :=
              hTc'_not_Tc x (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1)
            obtain ⟨z, hz_r, hz_B, hz_m⟩ := hc'_post.repBH_mem x hx
            exact ⟨z, (hfr₁.outside_eq x hx_not_Tc).2.2.trans hz_r, hz_B, hz_m⟩
          · intro x hx hx_not
            exact (hfr₁.outside_eq x (hTc'_not_Tc x hx)).2.2.trans
              (hc'_post.repBH_none x hx hx_not)
          · intro h' u' hmem
            by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
            · rw [(hsp₁_cross_none h' u' hTc (hnot_Tc' h' u' hmem hTc)).2.2.2]
              refine (ite_eq_right''' fun h ↦ ?_).symm
              rcases hTc with hh' | hu'
              · exact hTc'_not_Tc c' hc'_Tc' (h.1 ▸ hh')
              · obtain ⟨_, x, hx, hrep⟩ := h
                obtain ⟨z, hz_r, hz_B, _⟩ := hc'_post.repBH_mem x hx
                have hx_not_Tc : x ∉ subtreeFinset hT r c :=
                  hTc'_not_Tc x (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1)
                have hzu : z = u' := Option.some.inj
                  (((hfr₁.outside_eq x hx_not_Tc).2.2.trans hz_r).symm.trans hrep)
                exact hTc'_not_Tc u' (hzu ▸ mem_subtreeFinset.mpr
                  (mem_window.mp ((inBucket_iff_bucketOwner hT w w₀ rk).mp hz_B).2.1).1) hu'
            · push Not at hTc
              rw [(hfr₁.heaps_eq h' u' hTc.1 hTc.2).2.2.2, hc'_post.mBH_eq h' u' hmem]
              refine ite_congr_iff''' ?_
              constructor
              · rintro ⟨rfl, x, hx, hrep⟩
                have hx_not_Tc : x ∉ subtreeFinset hT r c :=
                  hTc'_not_Tc x (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1)
                exact ⟨rfl, x, hx, (hfr₁.outside_eq x hx_not_Tc).2.2.trans hrep⟩
              · rintro ⟨rfl, x, hx, hrep⟩
                have hx_not_Tc : x ∉ subtreeFinset hT r c :=
                  hTc'_not_Tc x (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hx).1).1)
                exact ⟨rfl, x, hx, (hfr₁.outside_eq x hx_not_Tc).2.2.symm.trans hrep⟩
          · intro u hu
            rw [(hfr₁.outside_eq u (hTc'_not_Tc u hu)).1]
            exact hc'_post.ownerDS_mem u hu
          · intro u hu
            rw [(hfr₁.outside_eq u (hTc'_not_Tc u (mem_subtreeFinset.mpr (mem_window.mp hu).1))).1]
            exact hc'_post.ownerDS_win u hu
          · rw [(hfr₁.outside_eq c' (hTc'_not_Tc c' hc'_Tc')).2.1]
            exact hc'_post.dp_eq
      · -- todo_clean
        intro c' hc'
        have hc'_old : c' ∈ (c :: cs).toFinset := by simp [List.mem_toFinset.mp hc']
        have hc'_ne : c' ≠ c := fun h ↦ hc_not_cs (h ▸ List.mem_toFinset.mp hc')
        have hdisj := disjoint_subtreeFinset_of_isChild_ne
          (mem_childrenOf.mp (hinv.todo_sub hc'_old)) hc_child hc'_ne
        have hTc'_not_Tc : ∀ x ∈ subtreeFinset hT r c', x ∉ subtreeFinset hT r c :=
          fun x hx ↦ Finset.disjoint_left.mp hdisj hx
        have hc'_cl := hinv.todo_clean c' hc'_old
        refine ⟨?_, ?_, ?_⟩
        · intro h' u' hmem
          by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
          · refine hsp₁_cross_none h' u' hTc ?_
            rcases hmem with hh' | hu'
            · exact Or.inl (hTc'_not_Tc h' hh')
            · exact Or.inr (hTc'_not_Tc u' hu')
          · push Not at hTc
            have hfr := hfr₁.heaps_eq h' u' hTc.1 hTc.2
            have hcl := hc'_cl.heaps_empty h' u' hmem
            exact ⟨hfr.1.trans hcl.1, hfr.2.1.trans hcl.2.1,
              hfr.2.2.1.trans hcl.2.2.1, hfr.2.2.2.trans hcl.2.2.2⟩
        · intro u hu
          rw [(hfr₁.outside_eq u (hTc'_not_Tc u hu)).1]
          exact hc'_cl.owner_self u hu
        · intro u hu
          by_cases hu_Tc : u ∈ subtreeFinset hT r c
          · exact Finset.disjoint_right.mp hdisj (hc_post.ownerDS_mem u hu_Tc)
          · rw [(hfr₁.outside_eq u hu_Tc).1]
            exact hc'_cl.owner_outside u hu
      · -- todo_repBH_none
        intro c' hc' u hu
        have hc'_old : c' ∈ (c :: cs).toFinset := by simp [List.mem_toFinset.mp hc']
        have hc'_ne : c' ≠ c := fun h ↦ hc_not_cs (h ▸ List.mem_toFinset.mp hc')
        have hdisj := disjoint_subtreeFinset_of_isChild_ne
          (mem_childrenOf.mp (hinv.todo_sub hc'_old)) hc_child hc'_ne
        exact (hfr₁.outside_eq u (Finset.disjoint_left.mp hdisj hu)).2.2.trans
          (hinv.todo_repBH_none c' hc'_old u hu)
      · -- v_heaps_empty
        intro h' u' hmem
        by_cases hTc : h' ∈ subtreeFinset hT r c ∨ u' ∈ subtreeFinset hT r c
        · refine hsp₁_cross_none h' u' hTc ?_
          rcases hmem with rfl | rfl
          · exact Or.inl hv_not_Tc
          · exact Or.inr hv_not_Tc
        · push Not at hTc
          have hfr := hfr₁.heaps_eq h' u' hTc.1 hTc.2
          have hv0 := hinv.v_heaps_empty h' u' hmem
          exact ⟨hfr.1.trans hv0.1, hfr.2.1.trans hv0.2.1,
            hfr.2.2.1.trans hv0.2.2.1, hfr.2.2.2.trans hv0.2.2.2⟩
      · -- v_repBH_none
        exact (hfr₁.outside_eq v hv_not_Tc).2.2.trans hinv.v_repBH_none
      · -- v_owner
        exact (hfr₁.outside_eq v hv_not_Tc).1.trans hinv.v_owner
      · -- owner_outside
        intro u hu
        have hu_not_Tc : u ∉ subtreeFinset hT r c := fun h ↦
          hu (subtreeFinset_child_subset hc_child h)
        rw [(hfr₁.outside_eq u hu_not_Tc).1]
        exact hinv.owner_outside u hu
      · -- frame
        refine ⟨fun h' u' hh' hu' ↦ ?_, fun u' hu' ↦ ?_⟩
        · have hh'_not_Tc : h' ∉ subtreeFinset hT r c := fun h ↦
            hh' (subtreeFinset_child_subset hc_child h)
          have hu'_not_Tc : u' ∉ subtreeFinset hT r c := fun h ↦
            hu' (subtreeFinset_child_subset hc_child h)
          have h1 := hfr₁.heaps_eq h' u' hh'_not_Tc hu'_not_Tc
          have h0 := hinv.frame.heaps_eq h' u' hh' hu'
          exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1,
            h1.2.2.1.trans h0.2.2.1, h1.2.2.2.trans h0.2.2.2⟩
        · have hu'_not_Tc : u' ∉ subtreeFinset hT r c := fun h ↦
            hu' (subtreeFinset_child_subset hc_child h)
          have h1 := hfr₁.outside_eq u' hu'_not_Tc
          have h0 := hinv.frame.outside_eq u' hu'
          exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩
    -- Apply induction hypothesis to tail cs
    obtain ⟨sp', hinv', howH', howD', humH', humD', hmain', htar'⟩ :=
      ih done' st₁ sp₁ hnd_cs hinv₁
    have hunion : done' ∪ cs.toFinset = done ∪ insert c cs.toFinset := by
      ext x; simp only [done', Finset.mem_union, Finset.mem_insert]; tauto
    have hc_not_toFin : c ∉ cs.toFinset := by simpa [List.mem_toFinset] using hc_not_cs
    simp only [runOnList, mkAlgRes_ret, TimeBreakdown.owHeap_add, TimeBreakdown.owDs_add,
      TimeBreakdown.umHeap_add, TimeBreakdown.umDs_add, TimeBreakdown.main_add,
      List.toFinset_cons, Finset.sum_insert hc_not_toFin]
    refine ⟨sp', hunion ▸ hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := htb₁.owHeap_le
      simp only [Nat.mul_add, Nat.add_mul] at h1 howH' ⊢
      dsimp only [r₁, st₁] at h1 howH' ⊢; omega
    · have h1 := htb₁.owDs_le
      simp only [Nat.mul_add, Nat.add_mul] at h1 howD' ⊢
      dsimp only [r₁, st₁] at h1 howD' ⊢; omega
    · have h1 := htb₁.umHeap_le
      simp only [Nat.mul_add, Nat.add_mul] at h1 humH' ⊢
      dsimp only [r₁, st₁] at h1 humH' ⊢; omega
    · have h1 := htb₁.umDs_le
      simp only [Nat.mul_add, Nat.add_mul] at h1 humD' ⊢
      dsimp only [r₁, st₁] at h1 humD' ⊢; omega
    · have h1 := htb₁.main_le
      simp only [Nat.mul_add, Nat.add_mul] at h1 hmain' ⊢
      dsimp only [r₁, st₁] at h1 hmain' ⊢; omega
    · have h1 := htb₁.ds_tarjan_le
      simp only [Nat.add_mul] at h1 htar' ⊢
      dsimp only [r₁, st₁] at h1 htar' ⊢; omega

/-- Bridge from Step 1 completion (`RecChildrenInv` with `todo = ∅`) + inserting `(v, s_v + a)`
into `H_v` (Step 2) to the initial `ProcChildrenInv` (`done = ∅, todo = Child(v)`). -/
private theorem recDone_to_procChildrenInv [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r v : Fin n}
    {w : Fin n → W} (w₀ : W) (hw : ∀ u, w u ≤ w₀) (s : Fin n → C) (rk : Fin n → R)
    {st₀ st₁ : AlgState n W C R} {sp₀ sp₁ : StateSpec n W C R}
    (hinv : RecChildrenInv hT r w w₀ hw s rk v (childrenOf hT r v) ∅ st₀ st₁ sp₀ sp₁)
    (a : C) (ha : a = chainsum hT r w w₀ hw s rk v v) :
    let rInsH := BinomialHeap.insert st₁.heapH v v (s v + a)
    let st₂ : AlgState n W C R := { st₁ with heapH := rInsH.ret }
    ∃ sp₂ : StateSpec n W C R,
      sp₂.pDS = sp₁.pDS ∧
      ProcChildrenInv hT r w w₀ hw s rk v ∅ (childrenOf hT r v) st₀ st₂ sp₀ sp₂ ∧
      rInsH.time ≤ 3 * (Nat.log 2 n + 1) + 3 := by
  classical
  have hv_fresh : ∀ h', sp₁.mH h' v = none := fun h' ↦ (hinv.v_heaps_empty h' v (Or.inr rfl)).2.2.1
  obtain ⟨hinsH_val, hinsH_t⟩ :=
    BinomialHeap.insert_spec hinv.matches_st.validH v v (s v + a) hv_fresh
  have hcost_vv : s v + a = dpCost hT r w w₀ hw s rk v v := by
    rw [ha, chainsum_self_eq_sum_children, dpCost_self, add_comm]
  set sp₂ : StateSpec n W C R :=
    { sp₁ with mH := fun h' u' ↦ if h' = v ∧ u' = v then some (s v + a) else sp₁.mH h' u' }
  refine ⟨sp₂, rfl, ?_, hinsH_t⟩
  refine ⟨⟨hinv.matches_st.validW, hinv.matches_st.validS, hinsH_val,
      hinv.matches_st.validBH, hinv.matches_st.validDS, hinv.matches_st.faithful⟩,
    Finset.empty_subset _, Finset.Subset.refl _, Finset.disjoint_empty_left _, Finset.empty_union _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.v_repBH_none, ?_, ?_, ?_, hinv.v_owner,
    ?_, ?_, hinv.owner_outside, ?_⟩
  · -- todo_post
    intro c hc
    have hc_post := hinv.done_post c hc
    have hv_not_Tc : v ∉ subtreeFinset hT r c := notMem_subtreeFinset_child (mem_childrenOf.mp hc)
    refine ⟨hc_post.mW_eq, hc_post.mS_eq, ?_, hc_post.repBH_mem, hc_post.repBH_none,
      hc_post.mBH_eq, hc_post.ownerDS_mem, hc_post.ownerDS_win, hc_post.dp_eq⟩
    intro h' u' hmem
    dsimp only [sp₂]
    have hnot_vv : ¬(h' = v ∧ u' = v) := by
      rintro ⟨rfl, rfl⟩; rcases hmem with h | h <;> exact hv_not_Tc h
    simp only [hnot_vv, ↓reduceIte]
    exact hc_post.mH_eq h' u' hmem
  · -- dp_children
    intro c hc; exact (hinv.done_post c hc).dp_eq
  · -- mW_v
    intro u; simp [(hinv.v_heaps_empty v u (Or.inl rfl)).1, sp₂]
  · -- mW_done
    intro _ h; cases h
  · -- mS_v
    intro u; simp [(hinv.v_heaps_empty v u (Or.inl rfl)).2.1, sp₂]
  · -- mS_done
    intro _ h; cases h
  · -- mH_v
    intro u
    dsimp only [sp₂]
    by_cases huv : u = v
    · subst u; simp [hcost_vv]
    · simp [huv, (hinv.v_heaps_empty v u (Or.inl rfl)).2.2.1]
  · -- mH_done
    intro _ h; cases h
  · -- repBH_done_some
    intro _ h; cases h
  · -- repBH_done_none
    intro _ h; cases h
  · -- mBH_v
    intro u; simp [(hinv.v_heaps_empty v u (Or.inl rfl)).2.2.2, sp₂]
  · -- mBH_done
    intro _ h; cases h
  · -- v_as_u_empty
    intro h' hh'v
    have hv0 := hinv.v_heaps_empty h' v (Or.inr rfl)
    exact ⟨hv0.1, hv0.2.1, by simp [sp₂, hh'v, hv0.2.2.1], hv0.2.2.2⟩
  · -- owner_done_mem
    intro _ h; cases h
  · -- owner_done_win
    intro _ h; cases h
  · -- frame
    refine ⟨fun h' u' hh' hu' ↦ ?_, hinv.frame.outside_eq⟩
    have hh'v : h' ≠ v := fun h ↦ hh' (h.symm ▸ mem_subtreeFinset.mpr (hT.isAncestor_refl r v))
    have hfr := hinv.frame.heaps_eq h' u' hh' hu'
    exact ⟨hfr.1, hfr.2.1, by simp [sp₂, hh'v, hfr.2.2.1], hfr.2.2.2⟩

/-! ### Main inductive specification of Algorithm 1 (`compute_F`) -/

/-- Full subtree inductive specification of `computeFFuel` whenever `|T_v| ≤ fuel`. -/
theorem computeFFuel_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    ∀ (fuel : ℕ) (v : Fin n) (st : AlgState n W C R) (sp : StateSpec n W C R),
      (subtreeFinset hT r v).card ≤ fuel →
      st.Matches sp →
      SubtreeClean hT r v sp →
      (∀ u ∈ subtreeFinset hT r v, st.repBH u = none) →
      let res := computeFFuel w w₀ s rk repr fuel v st
      ∃ sp' : StateSpec n W C R,
        res.ret.1.Matches sp' ∧
        SubtreePost hT r w w₀ hw s rk v res.ret.1 sp' ∧
        FramePreserved hT r v st res.ret.1 sp sp' ∧
        SubtreeTimeBounds hT r w w₀ rk v st.ds res.ret.1.ds sp.pDS sp'.pDS res.ret.2 := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro v _ _ hcard
    have hpos : 0 < (subtreeFinset hT r v).card :=
      Finset.card_pos.mpr ⟨v, mem_subtreeFinset.mpr (hT.isAncestor_refl r v)⟩
    omega
  | succ fuel ih =>
    intro v st sp hcard hmatch hclean hrep_clean
    have hcs_nd : (repr.children v).Nodup := hrepr.nodup_children v
    have hcs_fin : (repr.children v).toFinset = childrenOf hT r v := hrepr.toFinset_children v
    have hcs_len : (repr.children v).length = (childrenOf hT r v).card := hrepr.length_children v
    have hv_Tv : v ∈ subtreeFinset hT r v := mem_subtreeFinset.mpr (hT.isAncestor_refl r v)
    -- Step 1: recurse on children
    have hrec_init :
        RecChildrenInv hT r w w₀ hw s rk v ∅ (repr.children v).toFinset st st sp sp := by
      refine ⟨hmatch, Finset.empty_subset _, hcs_fin.subset, Finset.disjoint_empty_left _,
        (fun _ h ↦ (Finset.notMem_empty _ h).elim), ?_, ?_, ?_, hrep_clean v hv_Tv,
        hclean.owner_self v hv_Tv, hclean.owner_outside,
        ⟨fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩⟩
      · intro c hc
        have hc_ch : hT.IsChild r v c := mem_childrenOf.mp (hcs_fin ▸ hc)
        refine ⟨fun h' u' hmem ↦ hclean.heaps_empty h' u' (by
            rcases hmem with h | h
            · exact Or.inl (subtreeFinset_child_subset hc_ch h)
            · exact Or.inr (subtreeFinset_child_subset hc_ch h)),
          fun u hu ↦ hclean.owner_self u (subtreeFinset_child_subset hc_ch hu),
          fun u hu ↦ ?_⟩
        by_cases hu_Tv : u ∈ subtreeFinset hT r v
        · rw [hclean.owner_self u hu_Tv]; exact hu
        · exact fun h ↦ hclean.owner_outside u hu_Tv (subtreeFinset_child_subset hc_ch h)
      · intro c hc u hu
        exact hrep_clean u (subtreeFinset_child_subset (mem_childrenOf.mp (hcs_fin ▸ hc)) hu)
      · intro h' u' hmem
        refine hclean.heaps_empty h' u' ?_
        rcases hmem with rfl | rfl
        · exact Or.inl hv_Tv
        · exact Or.inr hv_Tv
    obtain ⟨sp₁, hrec_done, hrec_owH, hrec_owD, hrec_umH, hrec_umD, hrec_main, hrec_tar⟩ :=
      runOnList_children_spec hT w₀ hw s rk (computeFFuel w w₀ s rk repr fuel)
        (fun c hc st' sp' hm' hcl' hrep' ↦ ih c st' sp'
          (by have := subtreeFinset_child_card_lt (mem_childrenOf.mp hc); omega) hm' hcl' hrep')
        st sp (repr.children v) ∅ st sp hcs_nd hrec_init
    rw [Finset.empty_union, hcs_fin] at hrec_done
    rw [hcs_fin] at hrec_owH hrec_owD hrec_umH hrec_umD hrec_main hrec_tar
    set rRec := runOnList (computeFFuel w w₀ s rk repr fuel) (repr.children v) st
    set st₁ := rRec.ret.1
    -- Step 2: sum children DP & insert (v, s v + a) into H_v
    obtain ⟨ha_sum, htSum⟩ := sumChildrenDP_spec st₁.dp hcs_nd
    set a := (sumChildrenDP st₁.dp (repr.children v)).1
    have ha_eq : a = chainsum hT r w w₀ hw s rk v v := by
      rw [ha_sum, hcs_fin, chainsum_self_eq_sum_children]
      exact Finset.sum_congr rfl fun c hc ↦ (hrec_done.done_post c hc).dp_eq
    obtain ⟨sp₂, hp₂_eq, hproc_init, hinsH_t⟩ :=
      recDone_to_procChildrenInv hT w₀ hw s rk hrec_done a ha_eq
    set st₂ : AlgState n W C R :=
      { st₁ with heapH := (BinomialHeap.insert st₁.heapH v v (s v + a)).ret }
    -- Step 3: processChildren
    obtain ⟨sp₃, hproc_done, hproc_owH, hproc_owD, hproc_umH, hproc_umD, hproc_main, hproc_tar⟩ :=
      processChildren_spec hT hw0 w₀ hw s rk hrepr st sp a ha_eq (repr.children v) ∅ st₂ sp₂ hcs_nd
        (hcs_fin.symm ▸ hproc_init)
    rw [hcs_fin] at hproc_owH hproc_owD hproc_tar
    rw [hcs_len] at hproc_owH hproc_main
    set rProc := processChildren w w₀ rk repr v a (repr.children v) st₂
    set st₃ := rProc.ret.1
    -- Step 4: updateMaximal
    have hum_init := procDone_to_updateMaximalInv hT hw0 w₀ hw s rk hproc_done
    obtain ⟨sp₄, hum_done, hum_fr, hum_umH, hum_umD, hum_owH, hum_owD, hum_main, hum_tar⟩ :=
      updateMaximal_spec hT hw0 w₀ hw s rk hum_init
    set rUM := updateMaximal s rk v st₃
    set st₄ := rUM.ret.1
    -- Steps 5–7: insert W, findMin H -> insert bH, findMin bH -> dp v
    obtain ⟨sp₆, hp₆_eq, hm₆, hpost₆, hfr₆, hinsW_t, htBH, htRet⟩ :=
      updateMaximalDone_to_subtreePost hT hw0 w₀ hw s rk hproc_done hum_done hum_fr
    -- Assemble SubtreeTimeBounds
    simp only [computeFFuel, mkAlgRes_ret]
    refine ⟨sp₆, hm₆, hpost₆, hfr₆, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [TimeBreakdown.owHeap_add]
      set L := Nat.log 2 n + 1
      have h1 : 80 * subtreeOWCount hT r w w₀ v * L =
          80 * (∑ c ∈ childrenOf hT r v, (window hT r w w₀ c \ window hT r w w₀ v).card) * L +
          80 * (∑ c ∈ childrenOf hT r v, subtreeOWCount hT r w w₀ c) * L := by
        rw [subtreeOWCount_eq hT r w w₀ v]; simp only [Nat.mul_add, Nat.add_mul]
      have h2 : 4 * subtreeEdgeCount hT r v * L =
          4 * (childrenOf hT r v).card * L +
          4 * (∑ c ∈ childrenOf hT r v, subtreeEdgeCount hT r c) * L := by
        rw [subtreeEdgeCount_eq hT r v]; simp only [Nat.mul_add, Nat.add_mul]
      dsimp only [rRec, rProc, rUM, st₁, st₂, st₃, st₄, a] at hrec_owH hproc_owH hum_owH
      omega
    · simp only [TimeBreakdown.owDs_add]
      set L := Nat.log 2 n + 1
      have h1 : 8 * subtreeOWCount hT r w w₀ v * L =
          8 * (∑ c ∈ childrenOf hT r v, (window hT r w w₀ c \ window hT r w w₀ v).card) * L +
          8 * (∑ c ∈ childrenOf hT r v, subtreeOWCount hT r w w₀ c) * L := by
        rw [subtreeOWCount_eq hT r w w₀ v]; simp only [Nat.mul_add, Nat.add_mul]
      dsimp only [rRec, rProc, rUM, st₁, st₂, st₃, st₄, a] at hrec_owD hproc_owD hum_owD
      omega
    · simp only [TimeBreakdown.umHeap_add]
      set L := Nat.log 2 n + 1
      have h1 : 56 * subtreeUMCount hT r w w₀ rk v * L =
          56 * (lostMaxSet hT r w w₀ rk v).card * L +
          56 * (∑ c ∈ childrenOf hT r v, subtreeUMCount hT r w w₀ rk c) * L := by
        rw [subtreeUMCount_eq hT r w w₀ rk v, ← card_lostMaxSet hT w w₀ rk]
        simp only [Nat.mul_add, Nat.add_mul]
      have h2 : 4 * (subtreeFinset hT r v).card * L =
          4 * L + 4 * (∑ c ∈ childrenOf hT r v, (subtreeFinset hT r c).card) * L := by
        rw [subtreeFinset_card_eq hT r v]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      dsimp only [rRec, rProc, rUM, st₁, st₂, st₃, st₄, a] at hrec_umH hproc_umH hum_umH
      omega
    · simp only [TimeBreakdown.umDs_add]
      set L := Nat.log 2 n + 1
      have h1 : 4 * subtreeUMCount hT r w w₀ rk v * L =
          4 * (lostMaxSet hT r w w₀ rk v).card * L +
          4 * (∑ c ∈ childrenOf hT r v, subtreeUMCount hT r w w₀ rk c) * L := by
        rw [subtreeUMCount_eq hT r w w₀ rk v, ← card_lostMaxSet hT w w₀ rk]
        simp only [Nat.mul_add, Nat.add_mul]
      dsimp only [rRec, rProc, rUM, st₁, st₂, st₃, st₄, a] at hrec_umD hproc_umD hum_umD
      omega
    · set L := Nat.log 2 n + 1
      have hL : 1 ≤ L := by omega
      have hcs_mul : (childrenOf hT r v).card ≤ (childrenOf hT r v).card * L :=
        Nat.le_mul_of_pos_right _ hL
      have htSum' : (sumChildrenDP st₁.dp (repr.children v)).2 = (childrenOf hT r v).card + 1 :=
        htSum.trans (by rw [hcs_len])
      have h1 : 28 * subtreeEdgeCount hT r v * L =
          27 * (childrenOf hT r v).card * L + (childrenOf hT r v).card * L +
          28 * (∑ c ∈ childrenOf hT r v, subtreeEdgeCount hT r c) * L := by
        rw [subtreeEdgeCount_eq hT r v, Nat.mul_add 28, Nat.add_mul,
          show 28 * (childrenOf hT r v).card =
            27 * (childrenOf hT r v).card + (childrenOf hT r v).card by omega, Nat.add_mul]
      have h2 : 28 * (subtreeFinset hT r v).card * L =
          28 * L + 28 * (∑ c ∈ childrenOf hT r v, (subtreeFinset hT r c).card) * L := by
        rw [subtreeFinset_card_eq hT r v]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      simp only [TimeBreakdown.main_add]
      have hstep := Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (le_of_eq htSum') hinsH_t) hinsW_t) htBH) htRet) 1
      have htot := Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hrec_main hproc_main) (le_of_eq hum_main)) hstep
      exact htot.trans (by omega)
    · simp only [TimeBreakdown.owDs_add, TimeBreakdown.umDs_add]
      have hds₆_eq : (let rInsW := st₄.heapW.insert v v (w v)
          let rMinH := BinomialHeap.findMin st₄.heapH v
          let bhStep : AlgState n W C R × ℕ :=
            match rMinH.ret with
            | none => ({ st₄ with heapW := rInsW.ret }, rMinH.time + 1)
            | some z =>
                let rKz := BinomialHeap.keyValue st₄.heapH z
                let rInsBH := BinomialHeap.insert st₄.heapBH v z rKz.ret
                ({ st₄ with
                    heapW := rInsW.ret
                    heapBH := rInsBH.ret
                    repBH := fun u ↦ if u = v then some z else st₄.repBH u },
                  rMinH.time + rKz.time + rInsBH.time + 1)
          bhStep.1.ds) = st₄.ds := by
        dsimp only
        cases h : (BinomialHeap.findMin st₄.heapH v).ret <;> simp
      dsimp only [rRec, rProc, rUM, st₁, st₂, st₃, st₄, a] at hds₆_eq
      rw [hds₆_eq, hp₆_eq]
      have hds₂_eq : st₂.ds = st₁.ds := rfl
      rw [hp₂_eq, hds₂_eq] at hproc_tar
      have h1 : subtreeOWCount hT r w w₀ v * (10 * Nat.inverseAckermann n + 6) =
          (∑ c ∈ childrenOf hT r v, (window hT r w w₀ c \ window hT r w w₀ v).card) *
            (10 * Nat.inverseAckermann n + 6) +
          (∑ c ∈ childrenOf hT r v, subtreeOWCount hT r w w₀ c) *
            (10 * Nat.inverseAckermann n + 6) := by
        rw [subtreeOWCount_eq hT r w w₀ v, Nat.add_mul]
      have h2 : subtreeUMCount hT r w w₀ rk v * (5 * Nat.inverseAckermann n + 3) =
          (lostMaxSet hT r w w₀ rk v).card * (5 * Nat.inverseAckermann n + 3) +
          (∑ c ∈ childrenOf hT r v, subtreeUMCount hT r w w₀ rk c) *
            (5 * Nat.inverseAckermann n + 3) := by
        rw [subtreeUMCount_eq hT r w w₀ rk v, ← card_lostMaxSet hT w w₀ rk, Nat.add_mul]
      dsimp only [rRec, rProc, rUM, st₁, st₂, st₃, st₄, a] at hrec_tar hproc_tar hum_tar
      dsimp only [rRec, rProc, rUM, st₁, st₂, st₃, st₄, a] at hproc_umD hum_owD
      omega

/-- **Full subtree specification of Algorithm 1 (`computeF`)** (`main.tex:505-526`). -/
theorem computeF_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (v : Fin n) {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hmatch : st.Matches sp) (hclean : SubtreeClean hT r v sp)
    (hrep_clean : ∀ u ∈ subtreeFinset hT r v, st.repBH u = none) :
    let res := computeF w w₀ s rk repr v st
    ∃ sp' : StateSpec n W C R,
      res.ret.1.Matches sp' ∧
      SubtreePost hT r w w₀ hw s rk v res.ret.1 sp' ∧
      FramePreserved hT r v st res.ret.1 sp sp' ∧
      SubtreeTimeBounds hT r w w₀ rk v st.ds res.ret.1.ds sp.pDS sp'.pDS res.ret.2 := by
  unfold computeF
  exact computeFFuel_spec hT hw0 w₀ hw s rk hrepr n v st sp
    (by simpa using Finset.card_le_univ (subtreeFinset hT r v)) hmatch hclean hrep_clean

/-- **Full root specification of Algorithm 1 (`computeF`)** starting from `AlgState.init`. -/
theorem computeF_root_spec [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    let st₀ := AlgState.init (Fin.pos r) W C R
    let res := computeF w w₀ s rk repr r st₀
    ∃ sp' : StateSpec n W C R,
      res.ret.1.Matches sp' ∧
      SubtreePost hT r w w₀ hw s rk r res.ret.1 sp' ∧
      SubtreeTimeBounds hT r w w₀ rk r st₀.ds res.ret.1.ds
        (Partition.discrete n) sp'.pDS res.ret.2 := by
  obtain ⟨sp', hm, hpost, _, htb⟩ :=
    computeF_spec hT hw0 w₀ hw s rk hrepr r
      (AlgState.matches_init (Fin.pos r) W C R)
      (subtreeClean_init hT r r W C R)
      (fun u _ ↦ AlgState.repBH_init (Fin.pos r) W C R u)
  rw [StateSpec.pDS_init] at htb
  exact ⟨sp', hm, hpost, htb⟩

/-! ### Propositions 1–4 (`prop:cor-W`, `prop:cor-S`, `prop:cor-H`, `prop:cor-bH`) -/

/-- **Proposition 1 (`prop:cor-W`, `main.tex:827-829`)**: after `compute_F(v)` returns from a clean
state, the max-heap `W^{(v)}` holds exactly the vertices `u ∈ win_v` with key `chainWeight v u`,
and every node in `T_v \ win_v` is deleted from all heaps (`W`, `S`, `H`, `\overline{H}`). -/
theorem proposition_cor_W [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (v : Fin n) {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hmatch : st.Matches sp) (hclean : SubtreeClean hT r v sp)
    (hrep_clean : ∀ u ∈ subtreeFinset hT r v, st.repBH u = none) :
    let res := computeF w w₀ s rk repr v st
    ∃ (mW : Fin n → Fin n → Option W) (mS : Fin n → Fin n → Option R)
      (mH : Fin n → Fin n → Option C) (mBH : Fin n → Fin n → Option C),
      res.ret.1.heapW.IsValid mW ∧
      IsValidForest res.ret.1.heapS mS ∧
      IsValidForest res.ret.1.heapH mH ∧
      IsValidForest res.ret.1.heapBH mBH ∧
      (∀ u, mW v u =
        @ite _ (u ∈ window hT r w w₀ v) (Classical.propDecidable _)
          (some (chainWeight hT r w v u)) none) ∧
      (∀ h, ∀ u ∈ subtreeFinset hT r v, u ∉ window hT r w w₀ v →
        mW h u = none ∧ mS h u = none ∧ mH h u = none ∧ mBH h u = none) := by
  classical
  obtain ⟨sp', hm, hpost, _, _⟩ :=
    computeF_spec hT hw0 w₀ hw s rk hrepr v hmatch hclean hrep_clean
  refine ⟨sp'.mW, sp'.mS, sp'.mH, sp'.mBH, hm.validW, hm.validS, hm.validH, hm.validBH, ?_, ?_⟩
  · intro u
    rw [hpost.mW_eq v u (Or.inl (mem_subtreeFinset.mpr (hT.isAncestor_refl r v)))]
    simp
  · intro h u hu_sub hu_not
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpost.mW_eq h u (Or.inr hu_sub)]
      simp [hu_not]
    · rw [hpost.mS_eq h u (Or.inr hu_sub)]
      have hu_ns : u ∉ winStar hT r w w₀ rk v := fun hs ↦ hu_not (mem_winStar.mp hs).1
      simp [hu_ns]
    · rw [hpost.mH_eq h u (Or.inr hu_sub)]
      have hu_nb : ¬InBucket hT r w w₀ rk v h u := fun hb ↦
        hu_not ((inBucket_iff_bucketOwner hT w w₀ rk).mp hb).2.1
      simp [hu_nb]
    · rw [hpost.mBH_eq h u (Or.inr hu_sub)]
      have hu_nr : ¬∃ x ∈ winStar hT r w w₀ rk v,
          (computeF w w₀ s rk repr v st).ret.1.repBH x = some u := by
        rintro ⟨x, hx, hrep⟩
        obtain ⟨z, hz_eq, hz_b, _⟩ := hpost.repBH_mem x hx
        have hzu : z = u := Option.some.inj (hz_eq.symm.trans hrep)
        exact hu_not ((inBucket_iff_bucketOwner hT w w₀ rk).mp (hzu ▸ hz_b)).2.1
      exact ite_eq_right''' fun hcon ↦ hu_nr hcon.2

/-- **Proposition 2 (`prop:cor-S`, `main.tex:835-837`)**: after `compute_F(v)` returns from a clean
state, for every `h ∈ win*_v`, the min-heap `S_h^{(v)}` holds exactly `{u ∈ win*_v \ {v} |
next_v(u) = h}` with key `rk u`. -/
theorem proposition_cor_S [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (v : Fin n) {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hmatch : st.Matches sp) (hclean : SubtreeClean hT r v sp)
    (hrep_clean : ∀ u ∈ subtreeFinset hT r v, st.repBH u = none) :
    let res := computeF w w₀ s rk repr v st
    ∃ mS : Fin n → Fin n → Option R,
      IsValidForest res.ret.1.heapS mS ∧
      ∀ h ∈ winStar hT r w w₀ rk v, ∀ u,
        mS h u =
          @ite _ (u ∈ winStar hT r w w₀ rk v ∧ u ≠ v ∧ nextRankMax hT r rk v u = h)
            (Classical.propDecidable _) (some (rk u)) none := by
  classical
  obtain ⟨sp', hm, hpost, _, _⟩ :=
    computeF_spec hT hw0 w₀ hw s rk hrepr v hmatch hclean hrep_clean
  refine ⟨sp'.mS, hm.validS, fun h hh u ↦ ?_⟩
  rw [hpost.mS_eq h u (Or.inl (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hh).1).1))]
  simp [hh]

/-- **Proposition 3 (`prop:cor-H`, `main.tex:851-853`)**: after `compute_F(v)` returns from a clean
state, for every `h ∈ win*_v`, the min-heap `H_h^{(v)}` holds exactly the bucket
`{u | InBucket v h u}` with key `cost(h, u)`. -/
theorem proposition_cor_H [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (v : Fin n) {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hmatch : st.Matches sp) (hclean : SubtreeClean hT r v sp)
    (hrep_clean : ∀ u ∈ subtreeFinset hT r v, st.repBH u = none) :
    let res := computeF w w₀ s rk repr v st
    ∃ mH : Fin n → Fin n → Option C,
      IsValidForest res.ret.1.heapH mH ∧
      ∀ h ∈ winStar hT r w w₀ rk v, ∀ u,
        mH h u =
          @ite _ (InBucket hT r w w₀ rk v h u) (Classical.propDecidable _)
            (some (dpCost hT r w w₀ hw s rk h u)) none := by
  classical
  obtain ⟨sp', hm, hpost, _, _⟩ :=
    computeF_spec hT hw0 w₀ hw s rk hrepr v hmatch hclean hrep_clean
  refine ⟨sp'.mH, hm.validH, fun h hh u ↦ ?_⟩
  exact hpost.mH_eq h u (Or.inl (mem_subtreeFinset.mpr (mem_window.mp (mem_winStar.mp hh).1).1))

/-- **Proposition 4 (`prop:cor-bH`, `main.tex:869-871`)**: after `compute_F(v)` returns from a clean
state, `\overline{H}^{(v)}` holds one bucket-minimizing representative `repBH x` for each
`x ∈ win*_v`, with key `cost(v, u)`. -/
theorem proposition_cor_bH [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) {r : Fin n}
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr)
    (v : Fin n) {st : AlgState n W C R} {sp : StateSpec n W C R}
    (hmatch : st.Matches sp) (hclean : SubtreeClean hT r v sp)
    (hrep_clean : ∀ u ∈ subtreeFinset hT r v, st.repBH u = none) :
    let res := computeF w w₀ s rk repr v st
    ∃ mBH : Fin n → Fin n → Option C,
      IsValidForest res.ret.1.heapBH mBH ∧
      (∀ x ∈ winStar hT r w w₀ rk v, ∃ z,
        res.ret.1.repBH x = some z ∧ InBucket hT r w w₀ rk v x z ∧
        ∀ i, InBucket hT r w w₀ rk v x i →
          dpCost hT r w w₀ hw s rk x z ≤ dpCost hT r w w₀ hw s rk x i) ∧
      ∀ u, mBH v u =
        @ite _ (∃ x ∈ winStar hT r w w₀ rk v, res.ret.1.repBH x = some u)
          (Classical.propDecidable _) (some (dpCost hT r w w₀ hw s rk v u)) none := by
  classical
  obtain ⟨sp', hm, hpost, _, _⟩ :=
    computeF_spec hT hw0 w₀ hw s rk hrepr v hmatch hclean hrep_clean
  refine ⟨sp'.mBH, hm.validBH, hpost.repBH_mem, fun u ↦ ?_⟩
  rw [hpost.mBH_eq v u (Or.inl (mem_subtreeFinset.mpr (hT.isAncestor_refl r v)))]
  simp

/-- Exact DP correctness at root `r`: `computeF` from `AlgState.init` computes `F[r]`. -/
theorem computeF_dp_eq_dpVal [IsOrderedAddMonoid W] [IsOrderedAddMonoid C]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n)
    {w : Fin n → W} (hw0 : ∀ j, 0 ≤ w j) (w₀ : W) (hw : ∀ u, w u ≤ w₀)
    (s : Fin n → C) (rk : Fin n → R)
    {repr : RootedTreeRepr n} (hrepr : IsRootedTreeRepr hT r repr) :
    (computeF w w₀ s rk repr r (AlgState.init (Fin.pos r) W C R)).ret.1.dp r =
      dpVal hT r w w₀ hw s rk r := by
  obtain ⟨_, _, hpost, _⟩ := computeF_root_spec hT r hw0 w₀ hw s rk hrepr
  exact hpost.dp_eq

end Algorithm1

end Papers.arxiv_2503_11526
