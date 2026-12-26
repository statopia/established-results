import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_748822103_14023424_908f64b1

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
theorem left_missing_support_volume_ratio_zero_from_4051a884 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hF_smooth : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x)
    (hf_pos : 0 < densityAt ν x)
    (hleft_acc : ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ MeasureTheory.Measure.support ν, x - ε < y ∧ y < x),
    Filter.Tendsto
      (fun r : ℝ =>
        (volume (Set.Icc (x - r) x \ MeasureTheory.Measure.support ν)).toReal / r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (0 : ℝ)) := by
  /- @proof-region region.target-node.session.97b19b2881ed9f6c begin -/
  intro ν hν p hp x hx_support hF_cont hF_smooth hf_pos hleft_acc
  have hp2 : 2 ≤ p + 1 := by omega
  obtain ⟨U, hUopen, hxU, hF2U⟩ :=
    ContDiffWithinAt.contDiffOn' (m := (2 : WithTop ℕ∞))
      (n := ((p + 1 : ℕ) : WithTop ℕ∞)) (by exact_mod_cast hp2) (by simp) hF_smooth
  have hF2 : ContDiffOn ℝ (2 : WithTop ℕ∞)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ U) := by
    simpa [Set.insert_eq_of_mem hx_support] using hF2U
  have hxSU : x ∈ MeasureTheory.Measure.support ν ∩ U := ⟨hx_support, hxU⟩
  have hU_nhds : U ∈ nhds x := hUopen.mem_nhds hxU
  have hS_closed : IsClosed (MeasureTheory.Measure.support ν) :=
    MeasureTheory.Measure.isClosed_support (μ := ν)
  have hpop_apply : Statlib.StatFoundation.Convergence.populationCDF ν x =
      (ν (Set.Iic x)).toReal := rfl
  have hpeano : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℝ, y ∈ MeasureTheory.Measure.support ν → |y - x| < δ →
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x -
              densityAt ν x * (y - x)| ≤ ε * |y - x| := by
    intro ε hε
    have hdiff : DifferentiableWithinAt ℝ
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν) x :=
      hF_smooth.differentiableWithinAt (by simp)
    have hderiv : HasDerivWithinAt
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) x)
        (MeasureTheory.Measure.support ν) x :=
      hdiff.hasDerivWithinAt
    have hdensity : densityAt ν x =
        derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) x := by
      simp [densityAt, iteratedDerivWithin_one]
    have htend : Filter.Tendsto
        (fun y : ℝ => |y - x|⁻¹ *
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x -
            (y - x) * derivWithin
              (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) x|)
        (nhdsWithin x (MeasureTheory.Measure.support ν)) (nhds 0) := by
      simpa [Real.norm_eq_abs, smul_eq_mul] using
        (hasDerivWithinAt_iff_tendsto).mp hderiv
    have hmetric := (Metric.tendsto_nhdsWithin_nhds).mp htend
    obtain ⟨δ, hδpos, hδ⟩ := hmetric ε hε
    refine ⟨δ, hδpos, ?_⟩
    intro y hyS hyx
    have hq : |y - x|⁻¹ *
        |Statlib.StatFoundation.Convergence.populationCDF ν y -
          Statlib.StatFoundation.Convergence.populationCDF ν x -
          (y - x) * derivWithin
            (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) x| < ε := by
      simpa [Real.dist_eq, Real.norm_eq_abs, sub_eq_add_neg, abs_neg] using
        hδ hyS (by simpa [Real.dist_eq] using hyx)
    by_cases hyx0 : y = x
    · subst y
      simp
    · have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx0)
      have hmul : |Statlib.StatFoundation.Convergence.populationCDF ν y -
          Statlib.StatFoundation.Convergence.populationCDF ν x -
          (y - x) * derivWithin
            (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) x| < ε * |y - x| := by
        calc
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x -
              (y - x) * derivWithin
                (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) x|
              = (|y - x|⁻¹ *
                  |Statlib.StatFoundation.Convergence.populationCDF ν y -
                    Statlib.StatFoundation.Convergence.populationCDF ν x -
                    (y - x) * derivWithin
                      (Statlib.StatFoundation.Convergence.populationCDF ν)
                      (MeasureTheory.Measure.support ν) x|) * |y - x| := by
                field_simp [hpos.ne']
          _ < ε * |y - x| := mul_lt_mul_of_pos_right hq hpos
      rw [hdensity]
      simpa [mul_comm] using le_of_lt hmul
  have h_noatom : ∀ y : ℝ, ν {y} = 0 := by
    intro y
    have hall : ∀ ε : ℝ, 0 < ε → (ν {y}).toReal ≤ ε := by
      intro ε hε
      have hcontAt : ContinuousAt
          (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
        hF_cont.continuousAt
      obtain ⟨δ, hδpos, hδball⟩ :=
        (Metric.continuousAt_iff).mp hcontAt ε hε
      let t : ℝ := y - δ / 2
      have ht_lt_y : t < y := by
        dsimp [t]
        linarith [half_pos hδpos]
      have ht_dist : dist t y < δ := by
        rw [Real.dist_eq]
        have hdiff : t - y = -(δ / 2) := by dsimp [t]; ring
        rw [hdiff, abs_neg, abs_of_pos (half_pos hδpos)]
        linarith
      have hFtFy : dist
          (Statlib.StatFoundation.Convergence.populationCDF ν t)
          (Statlib.StatFoundation.Convergence.populationCDF ν y) < ε :=
        hδball ht_dist
      have hmono := Statlib.StatFoundation.Convergence.populationCDF_mono ν
      have hleF : Statlib.StatFoundation.Convergence.populationCDF ν t ≤
          Statlib.StatFoundation.Convergence.populationCDF ν y :=
        hmono (le_of_lt ht_lt_y)
      have hdiffreal :
          Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν t < ε := by
        rw [Real.dist_eq] at hFtFy
        rw [abs_of_nonpos (sub_nonpos.mpr hleF)] at hFtFy
        linarith
      have hIic_eq : Set.Iic y = Set.Iic t ∪ Set.Ioc t y := by
        ext z
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hz
          by_cases hzt : z ≤ t
          · exact Or.inl hzt
          · exact Or.inr ⟨lt_of_not_ge hzt, hz⟩
        · rintro (hzt | ⟨_, hzy⟩)
          · exact le_trans hzt (le_of_lt ht_lt_y)
          · exact hzy
      have hdisj : Disjoint (Set.Iic t) (Set.Ioc t y) := by
        rw [Set.disjoint_left]
        intro z hzt hzIoc
        exact (not_lt_of_ge hzt) hzIoc.1
      have hsum : ν (Set.Iic y) = ν (Set.Iic t) + ν (Set.Ioc t y) := by
        rw [hIic_eq]
        exact MeasureTheory.measure_union (μ := ν) hdisj measurableSet_Ioc
      have hIocR : (ν (Set.Ioc t y)).toReal =
          Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν t := by
        have hsumR :
            Statlib.StatFoundation.Convergence.populationCDF ν y =
              Statlib.StatFoundation.Convergence.populationCDF ν t +
                (ν (Set.Ioc t y)).toReal := by
          change (ν (Set.Iic y)).toReal = (ν (Set.Iic t)).toReal +
            (ν (Set.Ioc t y)).toReal
          rw [hsum, ENNReal.toReal_add (MeasureTheory.measure_ne_top ν _)
            (MeasureTheory.measure_ne_top ν _)]
        linarith
      have hsubset : ({y} : Set ℝ) ⊆ Set.Ioc t y := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨ht_lt_y, le_rfl⟩
      have hleReal : (ν {y}).toReal ≤ (ν (Set.Ioc t y)).toReal :=
        ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _)
          (MeasureTheory.measure_mono hsubset)
      calc
        (ν {y}).toReal ≤ (ν (Set.Ioc t y)).toReal := hleReal
        _ = Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν t := hIocR
        _ ≤ ε := le_of_lt hdiffreal
    have hrealzero : (ν {y}).toReal = 0 := by
      by_contra hne
      have hpos : 0 < (ν {y}).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have hle := hall ((ν {y}).toReal / 2) (half_pos hpos)
      linarith
    rcases (ENNReal.toReal_eq_zero_iff (ν {y})).mp hrealzero with hzero | htop
    · exact hzero
    · exact (MeasureTheory.measure_ne_top ν {y} htop).elim
  have h_not_isolated : ∀ y ∈ MeasureTheory.Measure.support ν,
      ∀ ε : ℝ, 0 < ε →
        ∃ z ∈ MeasureTheory.Measure.support ν, z ≠ y ∧ |z - y| < ε := by
    intro y hyS ε hε
    by_contra h
    push_neg at h
    have hball_nhds : Metric.ball y ε ∈ nhds y := Metric.ball_mem_nhds y hε
    have hpos : 0 < ν (Metric.ball y ε) :=
      (MeasureTheory.Measure.mem_support_iff_forall y).mp hyS _ hball_nhds
    have hsubset : Metric.ball y ε ⊆
        (MeasureTheory.Measure.support ν)ᶜ ∪ ({y} : Set ℝ) := by
      intro z hz
      rw [Metric.mem_ball] at hz
      by_cases hzy : z = y
      · exact Or.inr (by simp [hzy])
      · left
        intro hzS
        have hzge := h z hzS hzy
        rw [Real.dist_eq] at hz
        linarith
    have hdisj : Disjoint ((MeasureTheory.Measure.support ν)ᶜ : Set ℝ) ({y} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro z hzcomp hzy
      rw [Set.mem_singleton_iff] at hzy
      subst z
      exact hzcomp hyS
    have hmeasure_zero : ν ((MeasureTheory.Measure.support ν)ᶜ ∪ ({y} : Set ℝ)) = 0 := by
      rw [MeasureTheory.measure_union (μ := ν) hdisj (measurableSet_singleton y),
        MeasureTheory.Measure.measure_compl_support, h_noatom y, add_zero]
    have hnull : ν (Metric.ball y ε) = 0 := by
      have hle := MeasureTheory.measure_mono (μ := ν) hsubset
      rw [hmeasure_zero] at hle
      exact le_antisymm hle (zero_le _)
    exact hpos.ne' hnull
  have uniqueDiffWithinAt_of_acc :
      ∀ (T : Set ℝ) (y : ℝ), y ∈ T →
        (∀ ε : ℝ, 0 < ε → ∃ z ∈ T, z ≠ y ∧ |z - y| < ε) →
        UniqueDiffWithinAt ℝ T y := by
    intro T y hyT hacc
    rw [uniqueDiffWithinAt_iff]
    constructor
    · have hmem_tan : (1 : ℝ) ∈ tangentConeAt ℝ T y := by
        let z : ℕ → ℝ := fun n =>
          Classical.choose (hacc (1 / ((n : ℝ) + 1)) (by positivity))
        have hz : ∀ n, z n ∈ T ∧ z n ≠ y ∧
            |z n - y| < 1 / ((n : ℝ) + 1) := fun n =>
          Classical.choose_spec (hacc (1 / ((n : ℝ) + 1)) (by positivity))
        let d : ℕ → ℝ := fun n => z n - y
        have hd_ne : ∀ n, d n ≠ 0 := by
          intro n
          exact sub_ne_zero.mpr (hz n).2.1
        have hbound : ∀ n, |d n| < 1 / ((n : ℝ) + 1) := fun n => (hz n).2.2
        have hden : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1))
            Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have habs : Filter.Tendsto (fun n : ℕ => |d n|)
            Filter.atTop (nhds (0 : ℝ)) :=
          squeeze_zero (fun n => abs_nonneg (d n)) (fun n => le_of_lt (hbound n)) hden
        have hd_tend : Filter.Tendsto d Filter.atTop (nhds (0 : ℝ)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp habs) ε hε
          refine ⟨N, fun n hn => ?_⟩
          have hdist := hN n hn
          simpa [Real.dist_eq, abs_abs] using hdist
        let c : ℕ → ℝ := fun n => (d n)⁻¹
        have hc_norm : Filter.Tendsto (fun n : ℕ => ‖c n‖)
            Filter.atTop Filter.atTop := by
          have hpos_ev : ∀ᶠ n in Filter.atTop, |d n| ∈ Set.Ioi (0 : ℝ) :=
            Filter.Eventually.of_forall (fun n => abs_pos.mpr (hd_ne n))
          have habs_within : Filter.Tendsto (fun n : ℕ => |d n|)
              Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
            (tendsto_nhdsWithin_iff).mpr ⟨habs, hpos_ev⟩
          have hinv : Filter.Tendsto (fun n : ℕ => |d n|⁻¹)
              Filter.atTop Filter.atTop :=
            tendsto_inv_nhdsGT_zero.comp habs_within
          simpa [c, Real.norm_eq_abs, abs_inv] using hinv
        have hc_tend : Filter.Tendsto (fun n : ℕ => c n • d n)
            Filter.atTop (nhds (1 : ℝ)) := by
          have hconst : (fun n : ℕ => c n • d n) = fun _ => (1 : ℝ) := by
            funext n
            dsimp [c]
            rw [inv_mul_cancel₀ (hd_ne n)]
          rw [hconst]
          exact tendsto_const_nhds
        exact (mem_tangentConeAt_iff_exists_seq_norm_tendsto_atTop).mpr
          ⟨c, d, hc_norm, Filter.Eventually.of_forall (fun n => by
            simpa [d] using (hz n).1), hc_tend⟩
      have hspan_top : Submodule.span ℝ (tangentConeAt ℝ T y) = ⊤ := by
        apply eq_top_iff.mpr
        intro v _
        have h1 : (1 : ℝ) ∈ Submodule.span ℝ (tangentConeAt ℝ T y) :=
          Submodule.subset_span hmem_tan
        have hv : v = v • (1 : ℝ) := by simp
        rw [hv]
        exact Submodule.smul_mem _ v h1
      rw [hspan_top]
      exact dense_univ
    · exact subset_closure hyT
  let T : Set ℝ := MeasureTheory.Measure.support ν ∩ U
  have hUniqueT : UniqueDiffOn ℝ T := by
    intro y hyT
    apply uniqueDiffWithinAt_of_acc T y hyT
    intro ε hε
    have hyU : y ∈ U := hyT.2
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hyU)
    have hminpos : 0 < min ε δ := lt_min hε hδpos
    obtain ⟨z, hzS, hzney, hzlt⟩ :=
      h_not_isolated y hyT.1 (min ε δ) hminpos
    have hzε : |z - y| < ε := lt_of_lt_of_le hzlt (min_le_left _ _)
    have hzδ : |z - y| < δ := lt_of_lt_of_le hzlt (min_le_right _ _)
    refine ⟨z, ⟨hzS, ?_⟩, hzney, hzε⟩
    apply hδball
    rw [Metric.mem_ball]
    exact hzδ
  have hupper : ∀ η : ℝ, 0 < η →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ u v : ℝ,
          u ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ) →
          v ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ) →
          u < v →
          Statlib.StatFoundation.Convergence.populationCDF ν v -
              Statlib.StatFoundation.Convergence.populationCDF ν u ≤
            (densityAt ν x + η) * (v - u) := by
    intro η hη
    let d : ℝ → ℝ :=
      derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν) T
    have hF2_diff : DifferentiableOn ℝ
        (Statlib.StatFoundation.Convergence.populationCDF ν) T :=
      hF2.differentiableOn (by simp)
    have hDcd : ContDiffOn ℝ (1 : WithTop ℕ∞) d T := by
      dsimp [d]
      exact hF2.derivWithin hUniqueT (m := (1 : WithTop ℕ∞)) (by norm_num)
    have hDcont : ContinuousOn d T := hDcd.continuousOn
    have hxT : x ∈ T := hxSU
    have hDcont_x : ContinuousWithinAt d T x :=
      hDcont.continuousWithinAt hxT
    obtain ⟨δD, hδDpos, hδD⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp hDcont_x) (η / 2) (half_pos hη)
    obtain ⟨ρ0, hρ0pos, hρ0ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    have hdx : d x = densityAt ν x := by
      have hcong : T =ᶠ[nhds x] MeasureTheory.Measure.support ν := by
        filter_upwards [hU_nhds] with y hyU
        exact propext ⟨fun h => h.1, fun hyS => ⟨hyS, hyU⟩⟩
      have hdensity' : densityAt ν x =
          derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) x := by
        simp [densityAt, iteratedDerivWithin_one]
      dsimp [d]
      rw [hdensity']
      exact derivWithin_congr_set (f :=
        Statlib.StatFoundation.Convergence.populationCDF ν) hcong
    let ρ : ℝ := min ρ0 δD
    have hρpos : 0 < ρ := lt_min hρ0pos hδDpos
    refine ⟨ρ, hρpos, ?_⟩
    intro u v hu hv huv
    have hu_dist_ρ : |u - x| < ρ := by
      rw [abs_lt]
      constructor <;> linarith [hu.2.1, hu.2.2]
    have hv_dist_ρ : |v - x| < ρ := by
      rw [abs_lt]
      constructor <;> linarith [hv.2.1, hv.2.2]
    have hu_dist_ρ0 : dist u x < ρ0 := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hu_dist_ρ (min_le_left _ _)
    have hv_dist_ρ0 : dist v x < ρ0 := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hv_dist_ρ (min_le_left _ _)
    have huT : u ∈ T := ⟨hu.1, hρ0ball hu_dist_ρ0⟩
    have hvT : v ∈ T := ⟨hv.1, hρ0ball hv_dist_ρ0⟩
    let c : ℝ := densityAt ν x + η / 2
    have hcpos : 0 < c := by
      dsimp [c]
      linarith [hf_pos, half_pos hη]
    have hbound : ∀ z : ℝ, z ∈ MeasureTheory.Measure.support ν →
        z ∈ Set.Icc u v → z ∈ T ∧ d z < c := by
      intro z hzS hzuv
      have hz_dist_ρ : |z - x| < ρ := by
        have hux : |u - x| < ρ := hu_dist_ρ
        have hvx : |v - x| < ρ := hv_dist_ρ
        rw [abs_lt]
        constructor
        · rw [abs_lt] at hux
          rw [abs_lt] at hvx
          linarith [hzuv.1, hux.1]
        · rw [abs_lt] at hux
          rw [abs_lt] at hvx
          linarith [hzuv.2, hvx.2]
      have hz_dist_ρ0 : dist z x < ρ0 := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hz_dist_ρ (min_le_left _ _)
      have hzT : z ∈ T := ⟨hzS, hρ0ball hz_dist_ρ0⟩
      have hz_dist_D : dist z x < δD := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hz_dist_ρ (min_le_right _ _)
      have hzclose := hδD hzT hz_dist_D
      rw [Real.dist_eq] at hzclose
      have hzclose' : |d z - densityAt ν x| < η / 2 := by
        simpa [hdx] using hzclose
      have hdz : d z < c := by
        rw [abs_lt] at hzclose'
        dsimp [c]
        linarith [hzclose'.2]
      exact ⟨hzT, hdz⟩
    let A : Set ℝ := {t : ℝ |
      t ∈ MeasureTheory.Measure.support ν ∩ Set.Icc u v ∧
        Statlib.StatFoundation.Convergence.populationCDF ν t -
            Statlib.StatFoundation.Convergence.populationCDF ν u ≤ c * (t - u)}
    have huA : u ∈ A := by
      refine ⟨⟨hu.1, ⟨le_rfl, le_of_lt huv⟩⟩, ?_⟩
      simp
    have hAbdd : BddAbove A := by
      refine ⟨v, ?_⟩
      intro t ht
      exact ht.1.2.2
    have hAclosed : IsClosed A := by
      have hbase : IsClosed (MeasureTheory.Measure.support ν ∩ Set.Icc u v) :=
        hS_closed.inter isClosed_Icc
      have hcont1 : Continuous (fun t : ℝ =>
          Statlib.StatFoundation.Convergence.populationCDF ν t -
            Statlib.StatFoundation.Convergence.populationCDF ν u) :=
        hF_cont.sub continuous_const
      have hcont2 : Continuous (fun t : ℝ => c * (t - u)) :=
        continuous_const.mul (continuous_id.sub continuous_const)
      have hineq : IsClosed {t : ℝ |
          Statlib.StatFoundation.Convergence.populationCDF ν t -
              Statlib.StatFoundation.Convergence.populationCDF ν u ≤ c * (t - u)} :=
        isClosed_le hcont1 hcont2
      have hset : A =
          (MeasureTheory.Measure.support ν ∩ Set.Icc u v) ∩
            {t : ℝ |
              Statlib.StatFoundation.Convergence.populationCDF ν t -
                  Statlib.StatFoundation.Convergence.populationCDF ν u ≤
                c * (t - u)} := by
        ext t
        simp [A]
      rw [hset]
      exact hbase.inter hineq
    set s : ℝ := sSup A with hsdef
    have hsA : s ∈ A := by
      rw [hsdef]
      exact hAclosed.csSup_mem ⟨u, huA⟩ hAbdd
    have hsS : s ∈ MeasureTheory.Measure.support ν := hsA.1.1
    have hsIcc : s ∈ Set.Icc u v := hsA.1.2
    have hs_ineq :
        Statlib.StatFoundation.Convergence.populationCDF ν s -
            Statlib.StatFoundation.Convergence.populationCDF ν u ≤
          c * (s - u) := hsA.2
    have hsu : u ≤ s := hsIcc.1
    have hsvle : s ≤ v := hsIcc.2
    have hbound_s := hbound s hsS hsIcc
    have hsT : s ∈ T := hbound_s.1
    have hsv_eq : s = v := by
      by_contra hne
      have hsltv : s < v := lt_of_le_of_ne hsvle hne
      have hεpos : 0 < (c - d s) / 2 := by
        have := hbound_s.2
        linarith
      have hderiv_s : HasDerivWithinAt
          (Statlib.StatFoundation.Convergence.populationCDF ν) (d s) T s := by
        dsimp [d]
        exact (hF2_diff s hsT).hasDerivWithinAt
      have htend_s : Filter.Tendsto
          (fun z : ℝ => |z - s|⁻¹ *
            |Statlib.StatFoundation.Convergence.populationCDF ν z -
              Statlib.StatFoundation.Convergence.populationCDF ν s -
              (z - s) * d s|)
          (nhdsWithin s T) (nhds (0 : ℝ)) := by
        simpa [Real.norm_eq_abs, smul_eq_mul] using
          (hasDerivWithinAt_iff_tendsto).mp hderiv_s
      obtain ⟨δs, hδspos, hδs⟩ :=
        (Metric.tendsto_nhdsWithin_nhds.mp htend_s) ((c - d s) / 2) hεpos
      have hstep : ∀ z ∈ T, s < z → z < s + δs →
          Statlib.StatFoundation.Convergence.populationCDF ν z -
              Statlib.StatFoundation.Convergence.populationCDF ν s <
            c * (z - s) := by
        intro z hzT hsz hzss
        have hdist : dist z s < δs := by
          rw [Real.dist_eq]
          have habs : |z - s| = z - s := abs_of_pos (sub_pos.mpr hsz)
          rw [habs]
          linarith
        have hq := hδs hzT hdist
        have hq' : |z - s|⁻¹ *
            |Statlib.StatFoundation.Convergence.populationCDF ν z -
              Statlib.StatFoundation.Convergence.populationCDF ν s -
              (z - s) * d s| < (c - d s) / 2 := by
          simpa [Real.dist_eq, Real.norm_eq_abs, abs_abs, sub_zero] using hq
        have hzspos : 0 < |z - s| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hsz))
        have hmul :
            |Statlib.StatFoundation.Convergence.populationCDF ν z -
              Statlib.StatFoundation.Convergence.populationCDF ν s -
              (z - s) * d s| < ((c - d s) / 2) * |z - s| := by
          calc
            |Statlib.StatFoundation.Convergence.populationCDF ν z -
                Statlib.StatFoundation.Convergence.populationCDF ν s -
                (z - s) * d s|
                = (|z - s|⁻¹ *
                    |Statlib.StatFoundation.Convergence.populationCDF ν z -
                      Statlib.StatFoundation.Convergence.populationCDF ν s -
                      (z - s) * d s|) * |z - s| := by
                  field_simp [hzspos.ne']
            _ < ((c - d s) / 2) * |z - s| :=
              mul_lt_mul_of_pos_right hq' hzspos
        have hzabs : |z - s| = z - s := abs_of_pos (sub_pos.mpr hsz)
        rw [hzabs] at hmul
        have hlt := (abs_lt.mp hmul).2
        have hdslt : d s < c := hbound_s.2
        have hzspos' : 0 < z - s := sub_pos.mpr hsz
        nlinarith
      by_cases hex : ∃ z : ℝ,
          z ∈ MeasureTheory.Measure.support ν ∧ s < z ∧ z < s + δs ∧ z ≤ v
      · rcases hex with ⟨z, hzS, hsz, hzlt, hzv⟩
        have hzIcc : z ∈ Set.Icc u v :=
          ⟨le_trans hsu (le_of_lt hsz), hzv⟩
        have hzT : z ∈ T := (hbound z hzS hzIcc).1
        have hstepz := hstep z hzT hsz hzlt
        have hzA : z ∈ A := by
          refine ⟨⟨hzS, hzIcc⟩, ?_⟩
          have hsumlt :
              (Statlib.StatFoundation.Convergence.populationCDF ν z -
                  Statlib.StatFoundation.Convergence.populationCDF ν s) +
                (Statlib.StatFoundation.Convergence.populationCDF ν s -
                  Statlib.StatFoundation.Convergence.populationCDF ν u) <
              c * (z - s) + c * (s - u) :=
            add_lt_add_of_lt_of_le hstepz hs_ineq
          have heq : c * (z - s) + c * (s - u) = c * (z - u) := by ring
          have hsplit :
              Statlib.StatFoundation.Convergence.populationCDF ν z -
                  Statlib.StatFoundation.Convergence.populationCDF ν u =
                (Statlib.StatFoundation.Convergence.populationCDF ν z -
                  Statlib.StatFoundation.Convergence.populationCDF ν s) +
                (Statlib.StatFoundation.Convergence.populationCDF ν s -
                  Statlib.StatFoundation.Convergence.populationCDF ν u) := by ring
          linarith
        have hzle : z ≤ s := by
          rw [hsdef]
          exact le_csSup hAbdd hzA
        linarith
      · have hv_ge : s + δs ≤ v := by
          by_contra hlt
          push_neg at hlt
          exact hex ⟨v, hv.1, hsltv, hlt, le_rfl⟩
        let B : Set ℝ :=
          MeasureTheory.Measure.support ν ∩ Set.Icc (s + δs) v
        have hvB : v ∈ B := ⟨hv.1, ⟨hv_ge, le_rfl⟩⟩
        have hBclosed : IsClosed B := hS_closed.inter isClosed_Icc
        have hBbdd : BddBelow B := ⟨s + δs, fun z hz => hz.2.1⟩
        set b : ℝ := sInf B with hbdef
        have hbB : b ∈ B := by
          rw [hbdef]
          exact hBclosed.csInf_mem ⟨v, hvB⟩ hBbdd
        have hbS : b ∈ MeasureTheory.Measure.support ν := hbB.1
        have hb_ge : s + δs ≤ b := hbB.2.1
        have hb_le_v : b ≤ v := hbB.2.2
        have hsb : s < b := by linarith
        have hgap : ∀ z : ℝ, z ∈ MeasureTheory.Measure.support ν →
            s < z → z < b → False := by
          intro z hzS hsz hzb
          by_cases hzlt : z < s + δs
          · exact hex ⟨z, hzS, hsz, hzlt, le_trans (le_of_lt hzb) hb_le_v⟩
          · have hzge : s + δs ≤ z := le_of_not_gt hzlt
            have hzB : z ∈ B :=
              ⟨hzS, ⟨hzge, le_trans (le_of_lt hzb) hb_le_v⟩⟩
            have hbinfle : b ≤ z := by
              rw [hbdef]
              exact csInf_le hBbdd hzB
            linarith
        have hsubset_gap : Set.Ioc s b ⊆
            (MeasureTheory.Measure.support ν)ᶜ ∪ ({b} : Set ℝ) := by
          intro z hz
          rw [Set.mem_Ioc] at hz
          by_cases hzb' : z = b
          · exact Or.inr (by simp [hzb'])
          · left
            intro hzS
            exact hgap z hzS hz.1 (lt_of_le_of_ne hz.2 hzb')
        have hdisj_gap : Disjoint ((MeasureTheory.Measure.support ν)ᶜ : Set ℝ)
            ({b} : Set ℝ) := by
          rw [Set.disjoint_left]
          intro z hzcomp hzb'
          rw [Set.mem_singleton_iff] at hzb'
          subst z
          exact hzcomp hbS
        have hunion_gap :
            ν ((MeasureTheory.Measure.support ν)ᶜ ∪ ({b} : Set ℝ)) = 0 := by
          rw [MeasureTheory.measure_union (μ := ν) hdisj_gap (measurableSet_singleton b),
            MeasureTheory.Measure.measure_compl_support, h_noatom b, add_zero]
        have hIoc_null : ν (Set.Ioc s b) = 0 := by
          have hle := MeasureTheory.measure_mono (μ := ν) hsubset_gap
          rw [hunion_gap] at hle
          exact le_antisymm hle (zero_le _)
        have hIic_eq : Set.Iic b = Set.Iic s ∪ Set.Ioc s b := by
          ext z
          simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
          constructor
          · intro hz
            by_cases hzs : z ≤ s
            · exact Or.inl hzs
            · exact Or.inr ⟨lt_of_not_ge hzs, hz⟩
          · rintro (hzs | ⟨_, hzb'⟩)
            · exact le_trans hzs (le_of_lt hsb)
            · exact hzb'
        have hdisj_Iic : Disjoint (Set.Iic s) (Set.Ioc s b) := by
          rw [Set.disjoint_left]
          intro z hzs hzIoc
          exact (not_lt_of_ge hzs) hzIoc.1
        have hsum_Iic : ν (Set.Iic b) = ν (Set.Iic s) + ν (Set.Ioc s b) := by
          rw [hIic_eq]
          exact MeasureTheory.measure_union (μ := ν) hdisj_Iic measurableSet_Ioc
        have hIic_eq_meas : ν (Set.Iic b) = ν (Set.Iic s) := by
          simpa [hIoc_null] using hsum_Iic
        have hFb_eq :
            Statlib.StatFoundation.Convergence.populationCDF ν b =
              Statlib.StatFoundation.Convergence.populationCDF ν s := by
          change (ν (Set.Iic b)).toReal = (ν (Set.Iic s)).toReal
          rw [hIic_eq_meas]
        have hbA : b ∈ A := by
          refine ⟨⟨hbS, ⟨le_trans hsu (le_of_lt hsb), hb_le_v⟩⟩, ?_⟩
          have hb_ineq :
              Statlib.StatFoundation.Convergence.populationCDF ν b -
                  Statlib.StatFoundation.Convergence.populationCDF ν u ≤
                c * (s - u) := by
            simpa [hFb_eq] using hs_ineq
          have hclt : c * (s - u) < c * (b - u) := by
            nlinarith [hcpos, hsb]
          linarith
        have hble : b ≤ s := by
          rw [hsdef]
          exact le_csSup hAbdd hbA
        linarith
    have hinc :
        Statlib.StatFoundation.Convergence.populationCDF ν v -
            Statlib.StatFoundation.Convergence.populationCDF ν u ≤
          c * (v - u) := by
      simpa [hsv_eq] using hs_ineq
    have hc_le : c ≤ densityAt ν x + η := by
      dsimp [c]
      linarith
    have hnonneg : 0 ≤ v - u := le_of_lt (sub_pos.mpr huv)
    exact le_trans hinc (mul_le_mul_of_nonneg_right hc_le hnonneg)
  exact support_gap_volume_ratio_zero_from_peano_and_14023424
    ν x hx_support (densityAt ν x) hf_pos hF_cont hleft_acc hpeano hupper
  /- @proof-region region.target-node.session.97b19b2881ed9f6c end -/

end Statlib.Imported

