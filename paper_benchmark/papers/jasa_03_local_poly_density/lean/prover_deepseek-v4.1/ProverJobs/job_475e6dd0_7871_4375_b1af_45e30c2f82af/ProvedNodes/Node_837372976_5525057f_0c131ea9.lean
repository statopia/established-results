import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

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
theorem single_observation_second_moment_bound_5525057f : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p s : ℕ) (hp : 1 ≤ p) (hs : s ≤ 2 * p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      MeasureTheory.Integrable
        (fun t : ℝ => ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2) ν ∧
      (∫ t : ℝ, ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2 ∂ν) ≤ C * h n := by
  /- @proof-region region.target-node.session.083ca6f86a7536c8 begin -/
  classical
  intro ν hνinst p s hp hs x hx_support hF_cont h_support_smooth hf_pos K hK_cont hK_support h hh_pos hh_zero
  have hK_subset : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    have huc : u ∈ closure (Function.support K) := subset_closure hu
    rwa [hK_support] at huc
  have hK_zero_outside : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    by_contra hKu
    exact hu (hK_subset hKu)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hK_cont
  have hM_nonneg : 0 ≤ M := by
    exact le_trans (norm_nonneg (K 0)) (hM 0 (by constructor <;> norm_num))
  let g : ℝ → ℝ := fun u => u ^ s * K u
  have hg_bound : ∀ u : ℝ, |g u| ≤ M := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have huabs : |u| ≤ 1 := by
        rw [abs_le]
        exact ⟨hu.1, hu.2⟩
      have hpow : |u ^ s| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg u) huabs
      have hKb : |K u| ≤ M := by
        simpa [Real.norm_eq_abs] using hM u hu
      have hmul : |u ^ s| * |K u| ≤ 1 * M :=
        mul_le_mul hpow hKb (abs_nonneg (K u)) zero_le_one
      calc
        |g u| = |u ^ s| * |K u| := by simp [g, abs_mul]
        _ ≤ 1 * M := hmul
        _ = M := one_mul M
    · have hzero : K u = 0 := hK_zero_outside u hu
      simp [g, hzero, hM_nonneg]
  have hg_sq_bound : ∀ u : ℝ, (g u) ^ 2 ≤ M ^ 2 := by
    intro u
    have habs := hg_bound u
    have hsq_abs : (g u) ^ 2 = |g u| ^ 2 := (sq_abs (g u)).symm
    rw [hsq_abs, sq]
    have hmul : |g u| * |g u| ≤ M * M :=
      mul_le_mul habs habs (abs_nonneg (g u)) hM_nonneg
    simpa [sq] using hmul
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let S : Set ℝ := MeasureTheory.Measure.support ν
  have hd_eq : densityAt ν x = derivWithin F S x := by
    rw [densityAt, iteratedDerivWithin_succ]
    simp [F, S, iteratedDerivWithin]
  obtain ⟨δsupp, hδsupp_pos, hOrd, hContDiff⟩ := h_support_smooth
  let T : Set ℝ := S ∩ Set.Ioo (x - δsupp) (x + δsupp)
  have hxT : x ∈ T := by
    refine ⟨hx_support, ?_⟩
    constructor <;> linarith
  have hcontDiffAt : ContDiffWithinAt ℝ (p + 1) F T x := by
    have h0 := hContDiff.contDiffWithinAt hxT
    simpa [F, T, S] using h0
  have hp1_ne : (p + 1 : WithTop ℕ∞) ≠ 0 := by
    simp
  have hdiffT : DifferentiableWithinAt ℝ F T x :=
    hcontDiffAt.differentiableWithinAt hp1_ne
  have hderivT : HasDerivWithinAt F (derivWithin F T x) T x :=
    hdiffT.hasDerivWithinAt
  have hlittle : (fun y : ℝ => F y - F x - (y - x) • derivWithin F T x)
      =o[nhdsWithin x T] fun y : ℝ => y - x := by
    exact hasDerivWithinAt_iff_isLittleO.mp hderivT
  have hlocal_ev : ∀ᶠ y in nhdsWithin x T,
      |F y - F x - (y - x) * derivWithin F T x| ≤ |y - x| := by
    have h1 := Asymptotics.IsLittleO.def hlittle (show (0 : ℝ) < 1 by norm_num)
    simpa [Real.norm_eq_abs, smul_eq_mul] using h1
  rw [eventually_nhdsWithin_iff] at hlocal_ev
  rw [Metric.eventually_nhds_iff] at hlocal_ev
  obtain ⟨ε, hε_pos, hε_bound⟩ := hlocal_ev
  have hF_local : ∀ y ∈ T, dist y x < ε →
      |F y - F x| ≤ (1 + |derivWithin F T x|) * |y - x| := by
    intro y hy hdist
    have hdiff := hε_bound hdist hy
    have htri := abs_add_le (F y - F x - (y - x) * derivWithin F T x)
      ((y - x) * derivWithin F T x)
    have hEq : (F y - F x - (y - x) * derivWithin F T x) +
        (y - x) * derivWithin F T x = F y - F x := by ring
    rw [hEq, abs_mul] at htri
    have hyx : 0 ≤ |y - x| := abs_nonneg _
    have hd_abs : 0 ≤ |derivWithin F T x| := abs_nonneg _
    nlinarith
  have hF_apply : ∀ t : ℝ, F t = (ν (Set.Iic t)).toReal := by
    intro t
    simp [F, Statlib.StatFoundation.Convergence.populationCDF]
  have hK_cont_compl : ContinuousOn K ({(-1 : ℝ), 1}ᶜ) := by
    intro u hu
    have hu' : u ≠ -1 ∧ u ≠ 1 := by simpa using hu
    by_cases hlt : u < -1
    · have hmem : Set.Iio (-1 : ℝ) ∈ nhds u := by
        exact isOpen_Iio.mem_nhds hlt
      have heq : K =ᶠ[nhds u] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [hmem] with y hy
        refine hK_zero_outside y ?_
        intro hyIcc
        have hy_lt : y < -1 := by simpa using hy
        have hyIcc' : -1 ≤ y ∧ y ≤ 1 := by simpa using hyIcc
        linarith [hy_lt, hyIcc'.1]
      exact (((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) u)).congr_of_eventuallyEq heq).continuousWithinAt
    · by_cases hgt : 1 < u
      · have hmem : Set.Ioi (1 : ℝ) ∈ nhds u := by
          exact isOpen_Ioi.mem_nhds hgt
        have heq : K =ᶠ[nhds u] fun _ : ℝ => (0 : ℝ) := by
          filter_upwards [hmem] with y hy
          refine hK_zero_outside y ?_
          intro hyIcc
          have hy_gt : 1 < y := by simpa using hy
          have hyIcc' : -1 ≤ y ∧ y ≤ 1 := by simpa using hyIcc
          linarith [hy_gt, hyIcc'.2]
        exact (((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) u)).congr_of_eventuallyEq heq).continuousWithinAt
      · have hleft : -1 < u := lt_of_le_of_ne (not_lt.mp hlt) hu'.1.symm
        have hright : u < 1 := lt_of_le_of_ne (not_lt.mp hgt) hu'.2
        have hmem : Set.Icc (-1 : ℝ) 1 ∈ nhds u := by
          exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hleft, hright⟩)
            (fun y hy => ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
        exact (hK_cont.continuousAt hmem).continuousWithinAt
  have hK_meas : Measurable K := by
    refine measurable_of_measurable_on_compl_finite ({(-1 : ℝ), 1}) (Set.toFinite _) ?_
    exact (continuousOn_iff_continuous_restrict.mp hK_cont_compl).measurable
  haveI : NoAtoms ν := by
    refine ⟨?_⟩
    intro a
    let ell : ℕ → ℝ := fun n => a - 1 / ((n : ℝ) + 1)
    have hell_lt : ∀ n : ℕ, ell n < a := by
      intro n
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      simp [ell]
      linarith
    have hell_tend : Filter.Tendsto ell Filter.atTop (nhds a) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => a) Filter.atTop (nhds a)).sub h1
      simpa [ell] using h2
    have hFcont : Continuous F := by simpa [F] using hF_cont
    have hF_ell : Filter.Tendsto (fun n : ℕ => F (ell n)) Filter.atTop (nhds (F a)) :=
      (hFcont.tendsto a).comp hell_tend
    have hreal_each : ∀ n : ℕ, (ν (Set.Ioc (ell n) a)).toReal = F a - F (ell n) := by
      intro n
      have hset : Set.Ioc (ell n) a = Set.Iic a \ Set.Iic (ell n) := by
        ext y
        simp [Set.Ioc, Set.Iic]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
      have hsubic : Set.Iic (ell n) ⊆ Set.Iic a := by
        intro y hy
        have hy' : y ≤ ell n := by simpa using hy
        exact le_trans hy' (le_of_lt (hell_lt n))
      have hreal : ν.real (Set.Ioc (ell n) a) = F a - F (ell n) := by
        rw [hset, MeasureTheory.measureReal_diff hsubic measurableSet_Iic]
        rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
          ← hF_apply a, ← hF_apply (ell n)]
      rw [← MeasureTheory.Measure.real_def]
      exact hreal
    have hreal_tend : Filter.Tendsto (fun n : ℕ => (ν (Set.Ioc (ell n) a)).toReal)
        Filter.atTop (nhds 0) := by
      have hsub := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => F a) Filter.atTop (nhds (F a))).sub hF_ell
      have hfun : (fun n : ℕ => (ν (Set.Ioc (ell n) a)).toReal) =
          fun n : ℕ => F a - F (ell n) := by
        funext n
        exact hreal_each n
      rw [hfun]
      simpa using hsub
    have hENN : Filter.Tendsto (fun n : ℕ => ν (Set.Ioc (ell n) a)) Filter.atTop (nhds 0) :=
      (ENNReal.tendsto_toReal_zero_iff).mp hreal_tend
    refine le_antisymm ?_ (zero_le _)
    refine ge_of_tendsto hENN ?_
    exact Filter.Eventually.of_forall (fun n => by
      exact measure_mono (by
        intro y hy
        have hy' : y = a := by simpa using hy
        subst hy'
        constructor
        · exact hell_lt n
        · exact le_rfl))
  let C0 : ℝ := 1 + |derivWithin F T x|
  have hC0_nonneg : 0 ≤ C0 := by
    dsimp [C0]
    positivity
  let ρ : ℝ := min δsupp ε
  have hρ_pos : 0 < ρ := lt_min hδsupp_pos hε_pos
  have hev_ball : ∀ᶠ n : ℕ in Filter.atTop, h n ∈ Metric.ball 0 ρ :=
    hh_zero.eventually (Metric.ball_mem_nhds 0 hρ_pos)
  have hev_small : ∀ᶠ n : ℕ in Filter.atTop, |h n| < ρ := by
    filter_upwards [hev_ball] with n hn
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hn
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_small
  refine ⟨2 * M ^ 2 * C0, ?_, max N 1, le_max_right _ _, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) hC0_nonneg
  · intro n hn
    have hNle : N ≤ n := le_trans (le_max_left N 1) hn
    have hhn_small : |h n| < ρ := hN n hNle
    have hhn_pos : 0 < h n := hh_pos n
    have hhn_lt_rho : h n < ρ := (abs_lt.mp hhn_small).2
    have hhn_lt_delta : h n < δsupp := lt_of_lt_of_le hhn_lt_rho (min_le_left _ _)
    have hhn_lt_eps : h n < ε := lt_of_lt_of_le hhn_lt_rho (min_le_right _ _)
    let a : ℝ := x - h n
    let b : ℝ := x + h n
    let A : Set ℝ := Set.Icc a x ∩ S
    let B : Set ℝ := Set.Icc x b ∩ S
    have hcompA : IsCompact A := by
      simpa [A, a] using
        (isCompact_Icc (a := x - h n) (b := x)).inter_right
          (MeasureTheory.Measure.isClosed_support (μ := ν))
    have hcompB : IsCompact B := by
      simpa [B, b] using
        (isCompact_Icc (a := x) (b := x + h n)).inter_right
          (MeasureTheory.Measure.isClosed_support (μ := ν))
    have hnonA : A.Nonempty := by
      refine ⟨x, ?_, hx_support⟩
      constructor <;> linarith [hhn_pos]
    have hnonB : B.Nonempty := by
      refine ⟨x, ?_, hx_support⟩
      constructor <;> linarith [hhn_pos]
    obtain ⟨pminus, hpminus⟩ := hcompA.exists_isLeast hnonA
    obtain ⟨pplus, hpplus⟩ := hcompB.exists_isGreatest hnonB
    have hm_mem : pminus ∈ A := hpminus.1
    have hm_S : pminus ∈ S := hm_mem.2
    have hm_Icc : a ≤ pminus ∧ pminus ≤ x := by simpa using hm_mem.1
    have hp_mem : pplus ∈ B := hpplus.1
    have hp_S : pplus ∈ S := hp_mem.2
    have hp_Icc : x ≤ pplus ∧ pplus ≤ b := by simpa using hp_mem.1
    have hm_abs_le : |pminus - x| ≤ h n := by
      rw [abs_le]
      constructor <;> linarith [hm_Icc.1, hm_Icc.2, hhn_pos]
    have hp_abs_le : |pplus - x| ≤ h n := by
      rw [abs_le]
      constructor <;> linarith [hp_Icc.1, hp_Icc.2, hhn_pos]
    have hm_dist : dist pminus x < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hm_abs_le hhn_lt_eps
    have hp_dist : dist pplus x < ε := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hp_abs_le hhn_lt_eps
    have hm_Ioo : pminus ∈ Set.Ioo (x - δsupp) (x + δsupp) := by
      have hltδ : |pminus - x| < δsupp := lt_of_le_of_lt hm_abs_le hhn_lt_delta
      have hb := abs_lt.mp hltδ
      constructor <;> linarith [hb.1, hb.2]
    have hp_Ioo : pplus ∈ Set.Ioo (x - δsupp) (x + δsupp) := by
      have hltδ : |pplus - x| < δsupp := lt_of_le_of_lt hp_abs_le hhn_lt_delta
      have hb := abs_lt.mp hltδ
      constructor <;> linarith [hb.1, hb.2]
    have hm_T : pminus ∈ T := ⟨hm_S, hm_Ioo⟩
    have hp_T : pplus ∈ T := ⟨hp_S, hp_Ioo⟩
    have hm_cdf := hF_local pminus hm_T hm_dist
    have hp_cdf := hF_local pplus hp_T hp_dist
    have hdiff_bound : |F pplus - F pminus| ≤ 2 * C0 * h n := by
      have htri : |F pplus - F pminus| ≤ |F pplus - F x| + |F pminus - F x| := by
        have h := abs_add_le (F pplus - F x) (-(F pminus - F x))
        have heq : (F pplus - F x) + (-(F pminus - F x)) = F pplus - F pminus := by ring
        rw [heq, abs_neg] at h
        exact h
      have hsum : |F pplus - F x| + |F pminus - F x| ≤
          C0 * |pplus - x| + C0 * |pminus - x| :=
        add_le_add hp_cdf hm_cdf
      have hscaled : C0 * |pplus - x| + C0 * |pminus - x| ≤
          C0 * h n + C0 * h n := by
        exact add_le_add (mul_le_mul_of_nonneg_left hp_abs_le hC0_nonneg)
          (mul_le_mul_of_nonneg_left hm_abs_le hC0_nonneg)
      have htwo : 2 * C0 * h n = C0 * h n + C0 * h n := by ring
      linarith
    have hIoc_am_null : ν (Set.Ioc a pminus) = 0 := by
      have hunion_null : ν (Sᶜ ∪ ({pminus} : Set ℝ)) = 0 :=
        MeasureTheory.measure_union_null (MeasureTheory.Measure.measure_compl_support)
          (MeasureTheory.NoAtoms.measure_singleton pminus)
      refine measure_mono_null ?_ hunion_null
      intro y hy
      have hy_gt : a < y := hy.1
      have hy_le : y ≤ pminus := hy.2
      by_cases hyS : y ∈ S
      · right
        have hyA : y ∈ A := by
          refine ⟨?_, hyS⟩
          exact ⟨le_of_lt hy_gt, le_trans hy_le hm_Icc.2⟩
        have hle : pminus ≤ y := hpminus.2 hyA
        have hy_eq : y = pminus := le_antisymm hy_le hle
        simp [hy_eq]
      · exact Or.inl hyS
    have hIoc_pb_null : ν (Set.Ioc pplus b) = 0 := by
      refine measure_mono_null ?_ (MeasureTheory.Measure.measure_compl_support (μ := ν))
      intro y hy
      have hy_gt : pplus < y := hy.1
      have hy_le : y ≤ b := hy.2
      intro hyS
      have hyB : y ∈ B := by
        refine ⟨?_, hyS⟩
        exact ⟨le_trans hp_Icc.1 (le_of_lt hy_gt), hy_le⟩
      have hle : y ≤ pplus := hpplus.2 hyB
      linarith
    have hF_a_eq : F a = F pminus := by
      have hset : Set.Ioc a pminus = Set.Iic pminus \ Set.Iic a := by
        ext y
        simp [Set.Ioc, Set.Iic]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
      have hsubset : Set.Iic a ⊆ Set.Iic pminus := by
        intro y hy
        have hy' : y ≤ a := by simpa using hy
        exact le_trans hy' hm_Icc.1
      have hreal0 : ν.real (Set.Ioc a pminus) = 0 := by
        rw [MeasureTheory.Measure.real_def, hIoc_am_null]
        simp
      have hreal_diff : ν.real (Set.Ioc a pminus) = F pminus - F a := by
        rw [hset, MeasureTheory.measureReal_diff hsubset measurableSet_Iic]
        rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
          ← hF_apply pminus, ← hF_apply a]
      linarith
    have hF_b_eq : F b = F pplus := by
      have hset : Set.Ioc pplus b = Set.Iic b \ Set.Iic pplus := by
        ext y
        simp [Set.Ioc, Set.Iic]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
      have hsubset : Set.Iic pplus ⊆ Set.Iic b := by
        intro y hy
        have hy' : y ≤ pplus := by simpa using hy
        exact le_trans hy' hp_Icc.2
      have hreal0 : ν.real (Set.Ioc pplus b) = 0 := by
        rw [MeasureTheory.Measure.real_def, hIoc_pb_null]
        simp
      have hreal_diff : ν.real (Set.Ioc pplus b) = F b - F pplus := by
        rw [hset, MeasureTheory.measureReal_diff hsubset measurableSet_Iic]
        rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
          ← hF_apply b, ← hF_apply pplus]
      linarith
    have hIoc_bound : ν.real (Set.Ioc a b) ≤ 2 * C0 * h n := by
      have hset : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
        ext y
        simp [Set.Ioc, Set.Iic]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
      have hab : a ≤ b := by dsimp [a, b]; linarith [hhn_pos]
      have hsubset : Set.Iic a ⊆ Set.Iic b := by
        intro y hy
        have hy' : y ≤ a := by simpa using hy
        exact le_trans hy' hab
      have hreal_ab : ν.real (Set.Ioc a b) = F pplus - F pminus := by
        rw [hset, MeasureTheory.measureReal_diff hsubset measurableSet_Iic]
        rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
          ← hF_apply b, ← hF_apply a, hF_b_eq, hF_a_eq]
      rw [hreal_ab]
      exact le_trans (le_abs_self (F pplus - F pminus)) hdiff_bound
    have hpow_cont : Continuous (fun u : ℝ => u ^ s) := continuous_id.pow s
    have hg_meas : Measurable g := by
      dsimp [g]
      exact hpow_cont.measurable.mul hK_meas
    have hlin_cont : Continuous (fun t : ℝ => (t - x) / h n) :=
      (continuous_id.sub continuous_const).div_const (h n)
    have hcomp_meas : Measurable (fun t : ℝ => g ((t - x) / h n)) :=
      hg_meas.comp hlin_cont.measurable
    have hφ_meas : Measurable
        (fun t : ℝ => ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2) := by
      simpa [g, sq] using hcomp_meas.mul hcomp_meas
    have hφ_integrable : Integrable
        (fun t : ℝ => ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2) ν := by
      refine MeasureTheory.Integrable.of_bound hφ_meas.aestronglyMeasurable (M ^ 2) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hg_sq_bound ((t - x) / h n)
    let ψ : ℝ → ℝ := (Set.Ioc a b).indicator (fun _ => M ^ 2)
    have hψ_integrable : Integrable ψ ν := by
      dsimp [ψ]
      exact (MeasureTheory.integrable_const (M ^ 2)).indicator measurableSet_Ioc
    have hφ_le_ψ : ∀ᵐ t : ℝ ∂ν,
        ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2 ≤ ψ t := by
      have hae_ne_a : ∀ᵐ t : ℝ ∂ν, t ≠ a := by
        rw [MeasureTheory.ae_iff]
        simpa using (MeasureTheory.NoAtoms.measure_singleton (μ := ν) a)
      filter_upwards [hae_ne_a] with t hta
      by_cases ht : t ∈ Set.Ioc a b
      · have hψ_eq : ψ t = M ^ 2 := by simp [ψ, ht]
        rw [hψ_eq]
        simpa [g] using hg_sq_bound ((t - x) / h n)
      · have hψ_zero : ψ t = 0 := by simp [ψ, ht]
        rw [hψ_zero]
        have hout : t < a ∨ b < t := by
          by_cases ht_lt : t < a
          · exact Or.inl ht_lt
          · right
            have ha_lt : a < t :=
              lt_of_le_of_ne (not_lt.mp ht_lt) (Ne.symm hta)
            have hnot_le : ¬ t ≤ b := by
              intro hle
              exact ht ⟨ha_lt, hle⟩
            exact lt_of_not_ge hnot_le
        have hu_out : (t - x) / h n ∉ Set.Icc (-1 : ℝ) 1 := by
          intro huIcc
          have huIcc' : -1 ≤ (t - x) / h n ∧ (t - x) / h n ≤ 1 := by
            simpa using huIcc
          rcases hout with ht_lt | hb_lt
          · have hu_lt : (t - x) / h n < -1 := by
              rw [div_eq_mul_inv]
              have hx : t - x < -h n := by
                dsimp [a] at ht_lt
                linarith
              have hm := mul_lt_mul_of_pos_right hx (inv_pos.mpr hhn_pos)
              have hinv : (-h n) * (h n)⁻¹ = -1 := by
                field_simp [ne_of_gt hhn_pos]
              linarith
            linarith [huIcc'.1]
          · have hu_gt : 1 < (t - x) / h n := by
              rw [div_eq_mul_inv]
              have hx : h n < t - x := by
                dsimp [b] at hb_lt
                linarith
              have hm := mul_lt_mul_of_pos_right hx (inv_pos.mpr hhn_pos)
              have hinv : h n * (h n)⁻¹ = 1 := by
                field_simp [ne_of_gt hhn_pos]
              linarith
            linarith [huIcc'.2]
        have hKzero : K ((t - x) / h n) = 0 := hK_zero_outside _ hu_out
        simp [hKzero]
    have h_int_ψ : ∫ t : ℝ, ψ t ∂ν = ν.real (Set.Ioc a b) * M ^ 2 := by
      have h := MeasureTheory.integral_indicator_const (μ := ν) (s := Set.Ioc a b)
        (e := M ^ 2) measurableSet_Ioc
      simpa [ψ, smul_eq_mul] using h
    have hint_le : (∫ t : ℝ, ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2 ∂ν) ≤
        ν.real (Set.Ioc a b) * M ^ 2 := by
      calc
        ∫ t : ℝ, ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2 ∂ν
            ≤ ∫ t : ℝ, ψ t ∂ν :=
          integral_mono_ae hφ_integrable hψ_integrable hφ_le_ψ
        _ = ν.real (Set.Ioc a b) * M ^ 2 := h_int_ψ
    have hfinal_bound :
        (∫ t : ℝ, ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2 ∂ν) ≤
          (2 * M ^ 2 * C0) * h n := by
      have hmul := mul_le_mul_of_nonneg_right hIoc_bound (sq_nonneg M)
      calc
        ∫ t : ℝ, ((((t - x) / h n) ^ s) * K ((t - x) / h n)) ^ 2 ∂ν
            ≤ ν.real (Set.Ioc a b) * M ^ 2 := hint_le
        _ ≤ (2 * C0 * h n) * M ^ 2 := hmul
        _ = (2 * M ^ 2 * C0) * h n := by ring
    exact ⟨hφ_integrable, hfinal_bound⟩
  /- @proof-region region.target-node.session.083ca6f86a7536c8 end -/

end Statlib.Imported

