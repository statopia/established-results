import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_763875904_7f04b18c_24ff4020

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_support_density_and_taylor_35831992 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p) (x : ℝ)
    (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) ∧
      ContDiffOn ℝ (p + 1) (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)))
    (hf_pos : 0 < densityAt ν x),
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      (∀ h : ℝ, 0 < h → h < δ →
        Statlib.StatFoundation.Convergence.populationCDF ν (x + h) -
          Statlib.StatFoundation.Convergence.populationCDF ν (x - h) ≤ C * h) ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < δ ∧
        ∀ h : ℝ, 0 < h → h < η → ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
          x + h * u ∈ MeasureTheory.Measure.support ν →
          |Statlib.StatFoundation.Convergence.populationCDF ν (x + h * u) -
            Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
              (h * u) ^ ℓ *
                iteratedDerivWithin ℓ
                  (Statlib.StatFoundation.Convergence.populationCDF ν)
                  (MeasureTheory.Measure.support ν) x /
                (Nat.factorial ℓ : ℝ)) -
            (h * u) ^ (p + 1) * cdfHigherDeriv ν p x /
              (Nat.factorial (p + 1) : ℝ)|
            ≤ ε * h ^ (p + 1)) := by
  /- @proof-region region.target-node.session.503a636d7d61796f begin -/
  classical
  intro ν hν p hp x hx_support hF_cont h_support_smooth hf_pos
  obtain ⟨δ₀, hδ₀, hord, hsm⟩ := h_support_smooth
  have hx : x ∈ (MeasureTheory.Measure.support ν : Set ℝ) := hx_support
  have hp_pos : 0 < p + 1 := Nat.succ_pos p
  have hF_mono : Monotone (Statlib.StatFoundation.Convergence.populationCDF ν) :=
    Statlib.StatFoundation.Convergence.populationCDF_mono ν
  have h_one_le : 1 ≤ p + 1 := le_trans hp (Nat.le_succ p)
  have hF_mono_apply {a b : ℝ} (hab : a ≤ b) :
      Statlib.StatFoundation.Convergence.populationCDF ν a ≤
        Statlib.StatFoundation.Convergence.populationCDF ν b :=
    hF_mono hab
  have hp_succ : p + 1 = Nat.succ p := rfl
  have hF_apply (t : ℝ) :
      Statlib.StatFoundation.Convergence.populationCDF ν t =
        (ν (Set.Iic t)).toReal := rfl
  have hF_diff (a b : ℝ) (hab : a ≤ b) :
      Statlib.StatFoundation.Convergence.populationCDF ν b -
          Statlib.StatFoundation.Convergence.populationCDF ν a =
        (ν (Set.Ioc a b)).toReal := by
    rw [hF_apply, hF_apply]
    have hset : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
      ext t
      constructor
      · intro ht
        by_cases hta : t ≤ a
        · exact Or.inl hta
        · exact Or.inr ⟨lt_of_not_ge hta, ht⟩
      · rintro (ht | ⟨hat, htb⟩)
        · exact ht.trans hab
        · exact htb
    rw [hset, MeasureTheory.measure_union]
    · rw [ENNReal.toReal_add]
      · ring
      · exact (MeasureTheory.measure_ne_top ν _)
      · exact (MeasureTheory.measure_ne_top ν _)
    · apply Set.disjoint_left.mpr
      intro t ht1 ht2
      exact (not_lt_of_ge ht1) ht2.1
    · exact measurableSet_Ioc
  have h_noatom (a : ℝ) : ν {a} = 0 := by
    have hc_lt : ∀ ε : ℝ, 0 < ε → (ν {a}).toReal < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ :=
        Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := a)) ε hε
      let y : ℝ := a - δ / 2
      have hy_lt : y < a := by
        dsimp [y]
        linarith
      have hy_le : y ≤ a := le_of_lt hy_lt
      have hdy : dist y a < δ := by
        rw [Real.dist_eq]
        have hsub : y - a = -(δ / 2) := by
          dsimp [y]
          ring
        rw [hsub, abs_neg, abs_of_pos (half_pos hδ)]
        linarith
      have hdist := hclose hdy
      rw [Real.dist_eq] at hdist
      have hnonpos :
          Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν a ≤ 0 :=
        sub_nonpos.mpr (hF_mono hy_le)
      rw [abs_of_nonpos hnonpos] at hdist
      have hdiff_lt :
          Statlib.StatFoundation.Convergence.populationCDF ν a -
              Statlib.StatFoundation.Convergence.populationCDF ν y < ε := by
        linarith
      have hrepr : (ν (Set.Ioc y a)).toReal ≤
          Statlib.StatFoundation.Convergence.populationCDF ν a -
            Statlib.StatFoundation.Convergence.populationCDF ν y := by
        rw [hF_diff y a hy_le]
      have hmeas_le : ν ({a} : Set ℝ) ≤ ν (Set.Ioc y a) := by
        apply MeasureTheory.measure_mono
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨hy_lt, le_rfl⟩
      have hle_real : (ν ({a} : Set ℝ)).toReal ≤ (ν (Set.Ioc y a)).toReal :=
        ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) hmeas_le
      linarith
    have hc_nonpos : (ν ({a} : Set ℝ)).toReal ≤ 0 := by
      by_contra h
      have hpos : 0 < (ν ({a} : Set ℝ)).toReal := lt_of_not_ge h
      exact (lt_irrefl _) (hc_lt _ hpos)
    have hc_eq : (ν ({a} : Set ℝ)).toReal = 0 :=
      le_antisymm hc_nonpos ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).mp hc_eq with hzero | htop
    · exact hzero
    · exact absurd htop (MeasureTheory.measure_ne_top ν {a})
  have hxIoo : x ∈ Set.Ioo (x - δ₀) (x + δ₀) := by
    constructor <;> linarith
  have hxT : x ∈ MeasureTheory.Measure.support ν ∩
      Set.Ioo (x - δ₀) (x + δ₀) := ⟨hx, hxIoo⟩
  have hsm_x : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) x :=
    hsm.contDiffWithinAt hxT
  have hdiffT : DifferentiableWithinAt ℝ
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) x :=
    hsm_x.differentiableWithinAt (by simp)
  have hIoo_nhds : Set.Ioo (x - δ₀) (x + δ₀) ∈ nhds x :=
    Ioo_mem_nhds (sub_lt_self x hδ₀) (lt_add_of_pos_right x hδ₀)
  have hset_eq :
      (MeasureTheory.Measure.support ν : Set ℝ) =ᶠ[nhds x]
        (fun y : ℝ => y ∈ MeasureTheory.Measure.support ν ∧
          y ∈ Set.Ioo (x - δ₀) (x + δ₀)) := by
    filter_upwards [hIoo_nhds] with y hy
    apply propext
    constructor
    · intro h
      exact ⟨h, hy⟩
    · rintro ⟨h, -⟩
      exact h
  have hdiffS : DifferentiableWithinAt ℝ
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x :=
    (differentiableWithinAt_congr_set hset_eq).mpr hdiffT
  have hderivS : HasDerivWithinAt
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν) x)
      (MeasureTheory.Measure.support ν) x :=
    hdiffS.hasDerivWithinAt
  have hdensity_eq : densityAt ν x =
      derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν) x := by
    unfold densityAt
    rw [iteratedDerivWithin_one]
  have hderivS' : HasDerivWithinAt
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (densityAt ν x) (MeasureTheory.Measure.support ν) x := by
    rw [hdensity_eq]
    exact hderivS
  have hlocal_bound : ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ (MeasureTheory.Measure.support ν : Set ℝ), y ≠ x → |y - x| < r →
        |Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x| ≤
          (3 * densityAt ν x / 2) * |y - x| := by
    have htend := hasDerivWithinAt_iff_tendsto.mp hderivS'
    obtain ⟨r, hr, hrall⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp htend) (densityAt ν x / 2) (half_pos hf_pos)
    refine ⟨r, hr, ?_⟩
    intro y hyS hne hyr
    have hdist_yx : dist y x < r := by
      rw [Real.dist_eq]
      exact hyr
    have hmem := hrall hyS hdist_yx
    have hzlt :
        |y - x|⁻¹ *
            |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x -
              (y - x) * densityAt ν x| < densityAt ν x / 2 := by
      rw [Real.dist_eq, sub_zero] at hmem
      simpa [Real.norm_eq_abs, smul_eq_mul] using hmem
    have habs_pos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hmul :
        |Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x -
            (y - x) * densityAt ν x| <
          (densityAt ν x / 2) * |y - x| := by
      have hmul0 := mul_lt_mul_of_pos_right hzlt habs_pos
      have hleft :
          (|y - x|⁻¹ *
              |Statlib.StatFoundation.Convergence.populationCDF ν y -
                Statlib.StatFoundation.Convergence.populationCDF ν x -
                (y - x) * densityAt ν x|) * |y - x| =
            |Statlib.StatFoundation.Convergence.populationCDF ν y -
                Statlib.StatFoundation.Convergence.populationCDF ν x -
                (y - x) * densityAt ν x| := by
        rw [mul_right_comm, inv_mul_cancel₀ (ne_of_gt habs_pos), one_mul]
      simpa [hleft] using hmul0
    have htri :
        |Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x| ≤
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x -
              (y - x) * densityAt ν x| +
            |(y - x) * densityAt ν x| := by
      simpa [sub_add_cancel] using
        abs_add_le
          (Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x -
            (y - x) * densityAt ν x)
          ((y - x) * densityAt ν x)
    exact (calc
      |Statlib.StatFoundation.Convergence.populationCDF ν y -
          Statlib.StatFoundation.Convergence.populationCDF ν x|
          ≤ |Statlib.StatFoundation.Convergence.populationCDF ν y -
                Statlib.StatFoundation.Convergence.populationCDF ν x -
                (y - x) * densityAt ν x| +
              |(y - x) * densityAt ν x| := htri
      _ = |Statlib.StatFoundation.Convergence.populationCDF ν y -
                Statlib.StatFoundation.Convergence.populationCDF ν x -
                (y - x) * densityAt ν x| +
              |y - x| * densityAt ν x := by
            rw [abs_mul, abs_of_pos hf_pos]
      _ < (densityAt ν x / 2) * |y - x| + |y - x| * densityAt ν x := by
            linarith [hmul]
      _ = (3 * densityAt ν x / 2) * |y - x| := by ring).le
  obtain ⟨r₀, hr₀, hloc⟩ := hlocal_bound
  let C : ℝ := 3 * densityAt ν x
  have hC_pos : 0 < C := by
    dsimp [C]
    linarith [hf_pos]
  let δ : ℝ := min δ₀ (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos hr₀)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_r₀half : δ ≤ r₀ / 2 := min_le_right _ _
  have hsupport_compl :
      ν (MeasureTheory.Measure.support ν)ᶜ = 0 :=
    MeasureTheory.Measure.measure_compl_support
  have hmass : ∀ h : ℝ, 0 < h → h < δ →
      Statlib.StatFoundation.Convergence.populationCDF ν (x + h) -
          Statlib.StatFoundation.Convergence.populationCDF ν (x - h) ≤ C * h := by
    intro h hh hhδ
    have hh_r : h < r₀ := by
      have : h < r₀ / 2 := lt_of_lt_of_le hhδ hδ_le_r₀half
      linarith
    have hRne :
        ((MeasureTheory.Measure.support ν : Set ℝ) ∩
          Set.Icc x (x + h)).Nonempty := by
      refine ⟨x, hx, ?_⟩
      exact ⟨le_rfl, by linarith⟩
    have hRcompact : IsCompact
        ((MeasureTheory.Measure.support ν : Set ℝ) ∩
          Set.Icc x (x + h)) := by
      have hcompIcc : IsCompact (Set.Icc x (x + h)) :=
        CompactIccSpace.isCompact_Icc
      have hclosed : IsClosed (MeasureTheory.Measure.support ν : Set ℝ) :=
        MeasureTheory.Measure.isClosed_support
      simpa [Set.inter_comm] using hcompIcc.inter_right hclosed
    obtain ⟨y, hyR, hyMax⟩ :=
      hRcompact.exists_isMaxOn hRne (f := id) continuousOn_id
    have hyS : y ∈ (MeasureTheory.Measure.support ν : Set ℝ) := hyR.1
    have hyIcc : y ∈ Set.Icc x (x + h) := hyR.2
    have hxy : x ≤ y := hyIcc.1
    have hyb : y ≤ x + h := hyIcc.2
    have hmeasR0 : ν (Set.Ioc y (x + h)) = 0 := by
      apply MeasureTheory.measure_mono_null _ hsupport_compl
      intro z hz hzS
      have hzge : x ≤ z := le_trans hxy (le_of_lt hz.1)
      have hzmem : z ∈ (MeasureTheory.Measure.support ν : Set ℝ) ∩
          Set.Icc x (x + h) := ⟨hzS, hzge, hz.2⟩
      have hzy : z ≤ y := by simpa using hyMax hzmem
      exact (not_le_of_gt hz.1) hzy
    have hF_yb :
        Statlib.StatFoundation.Convergence.populationCDF ν (x + h) -
            Statlib.StatFoundation.Convergence.populationCDF ν y = 0 := by
      rw [hF_diff y (x + h) hyb, hmeasR0]
      simp
    have hF_y_eq :
        Statlib.StatFoundation.Convergence.populationCDF ν (x + h) =
          Statlib.StatFoundation.Convergence.populationCDF ν y :=
      sub_eq_zero.mp hF_yb
    have hy_close : |y - x| < r₀ := by
      have hyx_nonneg : 0 ≤ y - x := sub_nonneg.mpr hxy
      rw [abs_of_nonneg hyx_nonneg]
      have hyx_le : y - x ≤ h := by linarith
      linarith
    have hFy_bound :
        |Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x| ≤
          (3 * densityAt ν x / 2) * |y - x| := by
      by_cases hyx : y = x
      · subst y
        simp
      · exact hloc y hyS hyx hy_close
    have hyx_abs_le : |y - x| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      linarith
    have hcoef_nonneg : 0 ≤ 3 * densityAt ν x / 2 := by linarith [hf_pos]
    have hright :
        Statlib.StatFoundation.Convergence.populationCDF ν (x + h) -
            Statlib.StatFoundation.Convergence.populationCDF ν x ≤
          (3 * densityAt ν x / 2) * h := by
      rw [hF_y_eq]
      calc
        Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x
            ≤ |Statlib.StatFoundation.Convergence.populationCDF ν y -
                Statlib.StatFoundation.Convergence.populationCDF ν x| :=
              le_abs_self _
        _ ≤ (3 * densityAt ν x / 2) * |y - x| := hFy_bound
        _ ≤ (3 * densityAt ν x / 2) * h :=
              mul_le_mul_of_nonneg_left hyx_abs_le hcoef_nonneg
    have hLne :
        ((MeasureTheory.Measure.support ν : Set ℝ) ∩
          Set.Icc (x - h) x).Nonempty := by
      refine ⟨x, hx, ?_⟩
      exact ⟨by linarith, le_rfl⟩
    have hLcompact : IsCompact
        ((MeasureTheory.Measure.support ν : Set ℝ) ∩
          Set.Icc (x - h) x) := by
      have hcompIcc : IsCompact (Set.Icc (x - h) x) :=
        CompactIccSpace.isCompact_Icc
      have hclosed : IsClosed (MeasureTheory.Measure.support ν : Set ℝ) :=
        MeasureTheory.Measure.isClosed_support
      simpa [Set.inter_comm] using hcompIcc.inter_right hclosed
    obtain ⟨w, hwL, hwMin⟩ :=
      hLcompact.exists_isMinOn hLne (f := id) continuousOn_id
    have hwS : w ∈ (MeasureTheory.Measure.support ν : Set ℝ) := hwL.1
    have hwIcc : w ∈ Set.Icc (x - h) x := hwL.2
    have hwx : w ≤ x := hwIcc.2
    have hminusw : x - h ≤ w := hwIcc.1
    have hmeasL0 : ν (Set.Ioc (x - h) w) = 0 := by
      have hsub : Set.Ioc (x - h) w ⊆
          (MeasureTheory.Measure.support ν)ᶜ ∪ ({w} : Set ℝ) := by
        intro z hz
        by_cases hzw : z = w
        · exact Or.inr hzw
        · left
          intro hzS
          have hz_lt : z < w := lt_of_le_of_ne hz.2 hzw
          have hzmem : z ∈ (MeasureTheory.Measure.support ν : Set ℝ) ∩
              Set.Icc (x - h) x := ⟨hzS, le_of_lt hz.1, le_trans hz.2 hwx⟩
          have hwz : w ≤ z := by simpa using hwMin hzmem
          exact (not_le_of_gt hz_lt) hwz
      have hunion0 : ν ((MeasureTheory.Measure.support ν)ᶜ ∪ ({w} : Set ℝ)) = 0 :=
        MeasureTheory.measure_union_null hsupport_compl (h_noatom w)
      exact MeasureTheory.measure_mono_null hsub hunion0
    have hF_wminus :
        Statlib.StatFoundation.Convergence.populationCDF ν w -
            Statlib.StatFoundation.Convergence.populationCDF ν (x - h) = 0 := by
      rw [hF_diff (x - h) w hminusw, hmeasL0]
      simp
    have hF_w_eq :
        Statlib.StatFoundation.Convergence.populationCDF ν (x - h) =
          Statlib.StatFoundation.Convergence.populationCDF ν w :=
      (sub_eq_zero.mp hF_wminus).symm
    have hw_close : |w - x| < r₀ := by
      have hxw_nonpos : w - x ≤ 0 := sub_nonpos.mpr hwx
      rw [abs_of_nonpos hxw_nonpos, neg_sub]
      have hxw_le : x - w ≤ h := by linarith
      linarith
    have hFw_bound :
        |Statlib.StatFoundation.Convergence.populationCDF ν w -
            Statlib.StatFoundation.Convergence.populationCDF ν x| ≤
          (3 * densityAt ν x / 2) * |w - x| := by
      by_cases hwx_eq : w = x
      · subst w
        simp
      · exact hloc w hwS hwx_eq hw_close
    have hwx_abs_le : |w - x| ≤ h := by
      rw [abs_of_nonpos (sub_nonpos.mpr hwx), neg_sub]
      linarith
    have hleft :
        Statlib.StatFoundation.Convergence.populationCDF ν x -
            Statlib.StatFoundation.Convergence.populationCDF ν (x - h) ≤
          (3 * densityAt ν x / 2) * h := by
      rw [hF_w_eq]
      calc
        Statlib.StatFoundation.Convergence.populationCDF ν x -
            Statlib.StatFoundation.Convergence.populationCDF ν w
            ≤ |Statlib.StatFoundation.Convergence.populationCDF ν w -
                Statlib.StatFoundation.Convergence.populationCDF ν x| := by
              rw [abs_sub_comm]
              exact le_abs_self _
        _ ≤ (3 * densityAt ν x / 2) * |w - x| := hFw_bound
        _ ≤ (3 * densityAt ν x / 2) * h :=
              mul_le_mul_of_nonneg_left hwx_abs_le hcoef_nonneg
    dsimp [C]
    linarith
  have hconvT : Convex ℝ
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) := by
    exact hord.convex
  have hδ_half_pos : 0 < δ / 2 := half_pos hδ_pos
  have hx_not_isolated :
      ∃ z : ℝ, z ∈ (MeasureTheory.Measure.support ν : Set ℝ) ∧
        z ≠ x ∧ z ∈ Set.Ioo (x - δ₀) (x + δ₀) := by
    let U : Set ℝ := Metric.ball x (δ₀ / 2)
    have hsub_mem : {u : Set ℝ | u ⊆ U} ∈ (nhds x).smallSets := by
      rw [(Metric.nhds_basis_ball (x := x)).smallSets.mem_iff]
      refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
      intro u hu
      exact hu
    have hpos_freq : ∃ᶠ u : Set ℝ in (nhds x).smallSets, 0 < ν u :=
      MeasureTheory.Measure.mem_support_iff.mp hx
    have hfreq_both : ∃ᶠ u : Set ℝ in (nhds x).smallSets,
        0 < ν u ∧ u ⊆ U := hpos_freq.and_eventually hsub_mem
    obtain ⟨u, hposu, hsubU⟩ := hfreq_both.exists
    have hUpos : 0 < ν U := lt_of_lt_of_le hposu (MeasureTheory.measure_mono hsubU)
    have hnonempty : ∃ z : ℝ, z ∈ U ∧
        z ∈ (MeasureTheory.Measure.support ν : Set ℝ) ∧ z ≠ x := by
      by_contra hnex
      have hsubset : U ⊆
          (MeasureTheory.Measure.support ν)ᶜ ∪ ({x} : Set ℝ) := by
        intro z hzU
        by_cases hzS : z ∈ (MeasureTheory.Measure.support ν : Set ℝ)
        · right
          by_contra hzx
          exact hnex ⟨z, hzU, hzS, hzx⟩
        · exact Or.inl hzS
      have hzeroU : ν U = 0 :=
        MeasureTheory.measure_mono_null hsubset
          (MeasureTheory.measure_union_null hsupport_compl (h_noatom x))
      exact (ne_of_gt hUpos) hzeroU
    obtain ⟨z, hzU, hzS, hzx⟩ := hnonempty
    have hzIoo : z ∈ Set.Ioo (x - δ₀) (x + δ₀) := by
      have hdist : dist z x < δ₀ / 2 := by
        simpa [U, Metric.mem_ball] using hzU
      rw [Real.dist_eq] at hdist
      have hz_abs : |z - x| < δ₀ := by linarith
      rw [abs_lt] at hz_abs
      constructor <;> linarith
    exact ⟨z, hzS, hzx, hzIoo⟩
  have hUniqueT : UniqueDiffOn ℝ
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)) := by
    intro t htT
    obtain ⟨z, hzS, hzx, hzIoo⟩ := hx_not_isolated
    have hzT : z ∈ (MeasureTheory.Measure.support ν : Set ℝ) ∩
        Set.Ioo (x - δ₀) (x + δ₀) := ⟨hzS, hzIoo⟩
    have hxT_local : x ∈ (MeasureTheory.Measure.support ν : Set ℝ) ∩
        Set.Ioo (x - δ₀) (x + δ₀) := hxT
    have hother : ∃ q, q ∈ (MeasureTheory.Measure.support ν : Set ℝ) ∩
        Set.Ioo (x - δ₀) (x + δ₀) ∧ q ≠ t := by
      by_cases htx : t = x
      · refine ⟨z, hzT, ?_⟩
        intro hzt
        exact hzx (hzt.trans htx)
      · exact ⟨x, hxT_local, Ne.symm htx⟩
    obtain ⟨q, hqT, hqt⟩ := hother
    rcases le_total t q with hle | hle
    · have hlt : t < q := lt_of_le_of_ne hle (Ne.symm hqt)
      have hsubset : Set.Icc t q ⊆
          (MeasureTheory.Measure.support ν : Set ℝ) ∩
            Set.Ioo (x - δ₀) (x + δ₀) := by
        have := hord.uIcc_subset htT hqT
        simpa [Set.uIcc_of_le hle] using this
      have hIcc : UniqueDiffWithinAt ℝ (Set.Icc t q) t :=
        (uniqueDiffOn_Icc hlt).uniqueDiffWithinAt ⟨le_rfl, hle⟩
      exact hIcc.mono hsubset
    · have hlt : q < t := lt_of_le_of_ne hle hqt
      have hsubset : Set.Icc q t ⊆
          (MeasureTheory.Measure.support ν : Set ℝ) ∩
            Set.Ioo (x - δ₀) (x + δ₀) := by
        have := hord.uIcc_subset hqT htT
        simpa [Set.uIcc_of_le hle] using this
      have htIcc : t ∈ Set.Icc q t := by
        exact ⟨hle, le_rfl⟩
      have hIcc : UniqueDiffWithinAt ℝ (Set.Icc q t) t :=
        (uniqueDiffOn_Icc hlt).uniqueDiffWithinAt htIcc
      exact hIcc.mono hsubset
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let T : Set ℝ := (MeasureTheory.Measure.support ν : Set ℝ) ∩
    Set.Ioo (x - δ₀) (x + δ₀)
  have hset_eq_T : (MeasureTheory.Measure.support ν : Set ℝ) =ᶠ[nhds x] T :=
    hset_eq
  have hiter_eq (l : ℕ) :
      iteratedDerivWithin l F T x =
        iteratedDerivWithin l (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) x := by
    calc
      iteratedDerivWithin l F T x
          = (iteratedFDerivWithin ℝ l F T x) (fun _ : Fin l => (1 : ℝ)) := by
              rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
      _ = (iteratedFDerivWithin ℝ l F
              (MeasureTheory.Measure.support ν) x) (fun _ : Fin l => (1 : ℝ)) := by
              rw [← iteratedFDerivWithin_congr_set hset_eq_T l]
      _ = iteratedDerivWithin l (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) x := by
              rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
  have htaylor : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∀ h : ℝ, 0 < h → h < η → ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
        x + h * u ∈ MeasureTheory.Measure.support ν →
        |Statlib.StatFoundation.Convergence.populationCDF ν (x + h * u) -
          Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
            (h * u) ^ ℓ *
              iteratedDerivWithin ℓ
                (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) x /
              (Nat.factorial ℓ : ℝ)) -
          (h * u) ^ (p + 1) * cdfHigherDeriv ν p x /
            (Nat.factorial (p + 1) : ℝ)|
          ≤ ε * h ^ (p + 1) := by
    intro ε hε
    obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
      within_peano_taylor_convex_7f04b18c p F T hconvT x hxT hUniqueT hsm ε hε
    let η : ℝ := min η₀ (δ / 2)
    have hη_pos : 0 < η := lt_min hη₀_pos hδ_half_pos
    have hη_lt_δ : η < δ :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    refine ⟨η, hη_pos, hη_lt_δ, ?_⟩
    intro h hh hhη u hu_neg hu_pos hyS
    have hsub : (x + h * u) - x = h * u := by ring
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h_abs_le : |(x + h * u) - x| ≤ h := by
      rw [hsub, abs_mul, abs_of_pos hh]
      exact mul_le_of_le_one_right hh.le hu_abs
    have hh_lt_eta0 : h < η₀ :=
      lt_of_lt_of_le hhη (min_le_left _ _)
    have hyx_lt_eta0 : |(x + h * u) - x| < η₀ :=
      lt_of_le_of_lt h_abs_le hh_lt_eta0
    have h_lt_delta0 : h < δ₀ :=
      lt_of_lt_of_le (lt_trans hhη hη_lt_δ) hδ_le_δ₀
    have hyx_lt_delta0 : |(x + h * u) - x| < δ₀ :=
      lt_of_le_of_lt h_abs_le h_lt_delta0
    have hyIoo : x + h * u ∈ Set.Ioo (x - δ₀) (x + δ₀) := by
      have hlt := hyx_lt_delta0
      rw [abs_lt] at hlt
      constructor <;> linarith
    have hyT : x + h * u ∈ T := ⟨hyS, hyIoo⟩
    have hb := hη₀ (x + h * u) hyT hyx_lt_eta0
    have hb' := hb
    rw [hsub] at hb'
    simp only [hiter_eq] at hb'
    have hb'' :
        |Statlib.StatFoundation.Convergence.populationCDF ν (x + h * u) -
          Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
            (h * u) ^ ℓ *
              iteratedDerivWithin ℓ
                (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) x /
              (Nat.factorial ℓ : ℝ)) -
          (h * u) ^ (p + 1) * cdfHigherDeriv ν p x /
            (Nat.factorial (p + 1) : ℝ)|
          ≤ ε * |h * u| ^ (p + 1) := by
      simpa [F, cdfHigherDeriv] using hb'
    have hhu_abs_le : |h * u| ≤ h := by
      simpa [hsub] using h_abs_le
    have hpow_le : |h * u| ^ (p + 1) ≤ h ^ (p + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hhu_abs_le (p + 1)
    exact le_trans hb'' (mul_le_mul_of_nonneg_left hpow_le hε.le)
  exact ⟨δ, hδ_pos, C, hC_pos, hmass, htaylor⟩
  /- @proof-region region.target-node.session.503a636d7d61796f end -/

end Statlib.Imported

