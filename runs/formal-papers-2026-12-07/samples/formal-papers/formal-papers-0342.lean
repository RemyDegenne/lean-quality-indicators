public section

open Filter Function MeasureTheory ProbabilityTheory Set

open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

section CalculusAndStieltjes

theorem measureOfCdf_eq_withDensity (G g : ℝ → ℝ) (hmono : Monotone G)
    (hcont : Continuous G) (hbot : Tendsto G atBot (𝓝 0)) (htop : Tendsto G atTop (𝓝 1))
    (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_zero : ∀ x ∉ {y : ℝ | 0 < G y ∧ G y < 1}, g x = 0)
    (hg_cont : ContinuousOn g {y : ℝ | 0 < G y ∧ G y < 1})
    (hg_deriv : ∀ x ∈ {y : ℝ | 0 < G y ∧ G y < 1}, HasDerivAt G (g x) x) :
    measureOfCdf G hmono (fun _ ↦ hcont.continuousAt.continuousWithinAt) =
      volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  let S : StieltjesFunction ℝ :=
    { toFun := G
      mono' := hmono
      right_continuous' := fun _ ↦ hcont.continuousAt.continuousWithinAt }
  change S.measure = volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have : IsProbabilityMeasure S.measure :=
    isProbabilityMeasure_measureOfCdf G hmono _ hbot htop
  set ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  set U : Set ℝ := {y : ℝ | 0 < G y ∧ G y < 1}
  have hU_open : IsOpen U :=
    (isOpen_Ioi.preimage hcont).inter (isOpen_Iio.preimage hcont)
  have hU_ord : U.OrdConnected := ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le (hmono hz.1), (hmono hz.2).trans_lt hy.2⟩⟩
  have hIoc_eq : ∀ a b : ℝ, a ∈ U → b ∈ U → a ≤ b →
      ν (Set.Ioc a b) = ENNReal.ofReal (G b - G a) := by
    intro a b ha hb hab
    have hsub : Set.uIcc a b ⊆ U := by
      rw [Set.uIcc_of_le hab]
      exact fun x hx ↦ hU_ord.out ha hb hx
    have hint : IntervalIntegrable g volume a b :=
      (hg_cont.mono hsub).intervalIntegrable
    have hftc : ∫ x in a..b, g x = G b - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hg_deriv x (hsub hx)) hint
    rw [withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_of_all _ hg_nn),
      ← intervalIntegral.integral_of_le hab, hftc]
  have hν_U_compl : ν Uᶜ = 0 := by
    rw [withDensity_apply _ hU_open.isClosed_compl.measurableSet]
    exact MeasureTheory.setLIntegral_eq_zero hU_open.isClosed_compl.measurableSet
      fun x hx ↦ by simp [hg_zero x hx]
  have hν_eq_inter : ∀ A : Set ℝ, ν A = ν (A ∩ U) := by
    intro A
    have hA_sub : A ⊆ (A ∩ U) ∪ Uᶜ := fun x hx ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr hxU
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    exact (measure_mono hA_sub).trans ((measure_union_le _ _).trans (by rw [hν_U_compl, add_zero]))
  have hG_range : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x : ℝ, G x = t := by
    intro t ht
    obtain ⟨a, ha⟩ := eventually_atBot.mp (hbot.eventually (eventually_lt_nhds ht.1))
    obtain ⟨b, hb⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_nhds ht.2))
    have hab : a ≤ b := by
      by_contra hba
      have h1 := hmono (not_le.mp hba).le
      linarith [ha a le_rfl, hb b le_rfl]
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc hab hcont.continuousOn ⟨(ha a le_rfl).le, (hb b le_rfl).le⟩
    exact ⟨x, hx⟩
  have hν_Iic_U : ∀ y ∈ U, ν (Set.Iic y) = ENNReal.ofReal (G y) := by
    intro y hy
    rw [hν_eq_inter]
    let Q : Type := {q : ℚ // (q : ℝ) ∈ U ∧ (q : ℝ) < y}
    have hdir : Directed (· ⊆ ·) (fun q : Q ↦ Set.Ioc (q.1 : ℝ) y) := by
      intro q₁ q₂
      refine ⟨⟨min q₁.1 q₂.1, ?_⟩, ?_, ?_⟩
      · cases le_total q₁.1 q₂.1 with
        | inl h => simpa [min_eq_left h] using q₁.2
        | inr h => simpa [min_eq_right h] using q₂.2
      · exact Set.Ioc_subset_Ioc_left (by exact_mod_cast min_le_left q₁.1 q₂.1)
      · exact Set.Ioc_subset_Ioc_left (by exact_mod_cast min_le_right q₁.1 q₂.1)
    have hunion : Set.Iic y ∩ U = ⋃ q : Q, Set.Ioc (q.1 : ℝ) y := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun ⟨hxy, hxU⟩ ↦ ?_,
        fun ⟨q, hqx, hxy⟩ ↦ ⟨hxy, hU_ord.out q.2.1 hy ⟨hqx.le, hxy⟩⟩⟩
      have hne_left : (U ∩ Set.Iio x).Nonempty := by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
        have hxδ : x - δ / 2 ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
          linarith
        exact ⟨x - δ / 2, hball hxδ, sub_lt_self x (half_pos hδ)⟩
      obtain ⟨w, hw⟩ := hne_left
      obtain ⟨q, hqw, hqx⟩ := exists_rat_btwn hw.2
      exact ⟨⟨q, hU_ord.out hw.1 hxU ⟨hqw.le, hqx.le⟩, hqx.trans_le hxy⟩, hqx, hxy⟩
    rw [hunion, hdir.measure_iUnion]
    refine le_antisymm ?_ (ofReal_le_of_forall_lt fun t _ htG ↦ ?_)
    · refine iSup_le fun q ↦ ?_
      rw [hIoc_eq _ y q.2.1 hy q.2.2.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [q.2.1.1])
    · set r : ℝ := G y - t
      have hr0 : 0 < r := sub_pos.mpr htG
      obtain ⟨a, ha_eq⟩ := hG_range (r / 2) ⟨by positivity, by linarith [hy.2]⟩
      have haU : a ∈ U := ⟨by linarith, by linarith [hy.2]⟩
      have hay : a < y := by
        by_contra hya
        have h1 := hmono (not_lt.mp hya)
        linarith
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont) a
        (show G a < r by linarith)
      obtain ⟨q, hqa, hq_lt⟩ := exists_rat_btwn (show a < min y (a + δ) by
        exact lt_min hay (by linarith))
      have hqy : (q : ℝ) < y := hq_lt.trans_le (min_le_left _ _)
      have hqU : (q : ℝ) ∈ U := hU_ord.out haU hy ⟨hqa.le, hqy.le⟩
      have hq_lt_r : G (q : ℝ) < r := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hqa)]
        linarith [hq_lt.trans_le (min_le_right y (a + δ))])
      refine le_trans (ENNReal.ofReal_le_ofReal (show t ≤ G y - G (q : ℝ) by linarith)) ?_
      rw [← hIoc_eq _ y hqU hy hqy.le]
      exact le_iSup (fun q' : Q ↦ ν (Set.Ioc (q'.1 : ℝ) y)) ⟨q, hqU, hqy⟩
  refine Measure.ext_of_Iic S.measure ν fun y ↦ ?_
  rw [S.measure_Iic hbot y]
  have hSy : (S y : ℝ) = G y := rfl
  rw [hSy, sub_zero]
  by_cases hyU : y ∈ U
  · exact (hν_Iic_U y hyU).symm
  · rw [hν_eq_inter]
    rcases (Set.Iic y ∩ U).eq_empty_or_nonempty with hemp | ⟨z, hzy, hzU⟩
    · rw [hemp, measure_empty]
      have hGy0 : G y = 0 := by
        have hnonneg : 0 ≤ G y := by
          refine le_of_tendsto_of_tendsto hbot tendsto_const_nhds ?_
          filter_upwards [eventually_le_atBot y] with u huy
          exact hmono huy
        by_contra hne
        have hpos : 0 < G y := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hge1 : 1 ≤ G y := by
          by_contra hlt
          exact hyU ⟨hpos, not_le.mp hlt⟩
        obtain ⟨x₀, hx₀⟩ := hG_range (1 / 2) ⟨by norm_num, by norm_num⟩
        have hx₀U : x₀ ∈ U := ⟨by linarith, by linarith⟩
        have hx₀y : x₀ ≤ y := by
          by_contra hyx
          have hyx' : y < x₀ := not_le.mp hyx
          have h1 := hmono hyx'.le
          linarith
        exact Set.notMem_empty x₀ (hemp ▸ ⟨hx₀y, hx₀U⟩)
      rw [hGy0, ENNReal.ofReal_zero]
    · have hGy1 : G y = 1 := by
        have hle1 : G y ≤ 1 := by
          refine le_of_tendsto_of_tendsto tendsto_const_nhds htop ?_
          filter_upwards [eventually_ge_atTop y] with u hyu
          exact hmono hyu
        by_contra hne
        exact hyU ⟨hzU.1.trans_le (hmono hzy), lt_of_le_of_ne hle1 hne⟩
      have hsub_U : Set.Iic y ∩ U = U := by
        refine Set.inter_eq_right.mpr fun u hu ↦ ?_
        by_contra hyu
        have h1 := hmono (not_le.mp hyu).le
        linarith [hu.2]
      rw [hsub_U, hGy1, ENNReal.ofReal_one]
      let P : Type := {p : ℚ × ℚ // (p.1 : ℝ) ∈ U ∧ (p.2 : ℝ) ∈ U ∧ p.1 ≤ p.2}
      have hdirP : Directed (· ⊆ ·) (fun p : P ↦ Set.Ioc (p.1.1 : ℝ) (p.1.2 : ℝ)) := by
        intro p₁ p₂
        refine ⟨⟨(min p₁.1.1 p₂.1.1, max p₁.1.2 p₂.1.2), ?_, ?_, ?_⟩, ?_, ?_⟩
        · cases le_total p₁.1.1 p₂.1.1 with
          | inl h => simpa [min_eq_left h] using p₁.2.1
          | inr h => simpa [min_eq_right h] using p₂.2.1
        · cases le_total p₁.1.2 p₂.1.2 with
          | inl h => simpa [max_eq_right h] using p₂.2.2.1
          | inr h => simpa [max_eq_left h] using p₁.2.2.1
        · exact (min_le_left _ _).trans (p₁.2.2.2.trans (le_max_left _ _))
        · exact Set.Ioc_subset_Ioc (by exact_mod_cast min_le_left _ _)
            (by exact_mod_cast le_max_left _ _)
        · exact Set.Ioc_subset_Ioc (by exact_mod_cast min_le_right _ _)
            (by exact_mod_cast le_max_right _ _)
      have hunionP : U = ⋃ p : P, Set.Ioc (p.1.1 : ℝ) (p.1.2 : ℝ) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Ioc]
        refine ⟨fun hxU ↦ ?_, fun ⟨p, hqx, hxr⟩ ↦
          hU_ord.out p.2.1 p.2.2.1 ⟨hqx.le, hxr⟩⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
        obtain ⟨q, hqx, hqx_lt⟩ := exists_rat_btwn (show x - δ < x by linarith)
        obtain ⟨r, hxr_gt, hxr⟩ := exists_rat_btwn (show x < x + δ by linarith)
        have hqU : (q : ℝ) ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        have hrU : (r : ℝ) ∈ U := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        exact ⟨⟨(q, r), hqU, hrU, by exact_mod_cast (hqx_lt.trans hxr_gt).le⟩, hqx_lt, hxr_gt.le⟩
      rw [hunionP, hdirP.measure_iUnion, ← ENNReal.ofReal_one]
      refine (le_antisymm ?_ (ofReal_le_of_forall_lt fun t _ ht1 ↦ ?_)).symm
      · refine iSup_le fun p ↦ ?_
        rw [hIoc_eq _ _ p.2.1 p.2.2.1 (by exact_mod_cast p.2.2.2)]
        exact ENNReal.ofReal_le_ofReal (by linarith [p.2.1.1, p.2.2.1.2])
      · set r : ℝ := 1 - t
        have hr0 : 0 < r := sub_pos.mpr ht1
        have hr1 : r < 1 := by linarith
        obtain ⟨a, ha_eq⟩ := hG_range (r / 4) ⟨by positivity, by linarith⟩
        obtain ⟨b, hb_eq⟩ := hG_range (1 - r / 4) ⟨by linarith, by linarith⟩
        have haU : a ∈ U := ⟨by linarith, by linarith⟩
        have hbU : b ∈ U := ⟨by linarith, by linarith⟩
        have hab : a < b := by
          by_contra hba
          have h1 := hmono (not_lt.mp hba)
          linarith
        obtain ⟨δa, hδa, hballa⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont) a
          (show G a < r / 2 by linarith)
        obtain ⟨δb, hδb, hballb⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hcont) b
          (show 1 - r / 2 < G b by linarith)
        obtain ⟨q, haq, haq_lt⟩ := exists_rat_btwn (show a < min b (a + δa) by
          exact lt_min hab (by linarith))
        have hqb : (q : ℝ) < b := haq_lt.trans_le (min_le_left _ _)
        obtain ⟨s, hqs, hsb⟩ := exists_rat_btwn (show max (q : ℝ) (b - δb) < b by
          exact max_lt hqb (by linarith))
        have hqU : (q : ℝ) ∈ U := hU_ord.out haU hbU ⟨haq.le, hqb.le⟩
        have hsU : (s : ℝ) ∈ U :=
          hU_ord.out hqU hbU ⟨(le_max_left _ _).trans hqs.le, hsb.le⟩
        have hqs_le : q ≤ s := by exact_mod_cast (le_max_left (q : ℝ) (b - δb)).trans hqs.le
        have hGq : G (q : ℝ) < r / 2 := hballa (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr haq)]
          linarith [haq_lt.trans_le (min_le_right b (a + δa))])
        have hGs : 1 - r / 2 < G (s : ℝ) := hballb (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)]
          linarith [le_max_right (q : ℝ) (b - δb)])
        refine le_trans
          (ENNReal.ofReal_le_ofReal (show t ≤ G (s : ℝ) - G (q : ℝ) by linarith)) ?_
        rw [← hIoc_eq _ _ hqU hsU (by exact_mod_cast hqs_le)]
        exact le_iSup (fun p : P ↦ ν (Set.Ioc (p.1.1 : ℝ) (p.1.2 : ℝ))) ⟨(q, s), hqU, hsU, hqs_le⟩

end CalculusAndStieltjes
end Papers.arxiv_2411_03828
end
