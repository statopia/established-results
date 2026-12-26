import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem smooth_compact_ae_approx_bounded_measurable_a2395d2c : ∀ (m : ℕ)
    (φ : DataSpace m → ℝ)
    (hφ : Measurable φ)
    (M : ℝ)
    (hM : ∀ x : DataSpace m, |φ x| ≤ M),
    ∃ ψ : ℕ → (DataSpace m → ℝ),
      (∀ n : ℕ, SmoothCompactSupport (ψ n)) ∧
      (∀ (n : ℕ) (x : DataSpace m), |ψ n x| ≤ M + 1) ∧
      (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        Tendsto (fun n : ℕ => ψ n x) atTop (𝓝 (φ x))) := by
  /- @proof-region region.target-node.session.d7fe1d1009b1d1a2 begin -/
  classical
  intro m φ hφ M hM
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (φ 0)) (hM 0)
  let B : ℕ → Set (DataSpace m) := fun n =>
    Metric.closedBall (0 : DataSpace m) ((n : ℝ) + 1)
  have hclip : ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧ (∀ y, |C y| ≤ M + 1) ∧
      (∀ y, |y| ≤ M → C y = y) ∧ LipschitzWith 1 C ∧ C 0 = 0 := by
    let h : ℝ → ℝ := fun t =>
      Real.smoothTransition (M + 1 + t) * Real.smoothTransition (M + 1 - t)
    have hcontdiff : ContDiff ℝ ∞ h := by
      have h1 : ContDiff ℝ ∞ (fun t : ℝ => M + 1 + t) := contDiff_const.add contDiff_id
      have h2 : ContDiff ℝ ∞ (fun t : ℝ => M + 1 - t) := contDiff_const.sub contDiff_id
      exact (Real.smoothTransition.contDiff.comp h1).mul
        (Real.smoothTransition.contDiff.comp h2)
    have hcont : Continuous h := hcontdiff.continuous
    have h_nonneg : ∀ t : ℝ, 0 ≤ h t := by
      intro t
      exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h_le_one : ∀ t : ℝ, h t ≤ 1 := by
      intro t
      have h1 : 0 ≤ Real.smoothTransition (M + 1 + t) := Real.smoothTransition.nonneg _
      have h2 : Real.smoothTransition (M + 1 + t) ≤ 1 := Real.smoothTransition.le_one _
      have h3 : 0 ≤ Real.smoothTransition (M + 1 - t) := Real.smoothTransition.nonneg _
      have h4 : Real.smoothTransition (M + 1 - t) ≤ 1 := Real.smoothTransition.le_one _
      nlinarith
    have h_eq_one : ∀ t : ℝ, |t| ≤ M → h t = 1 := by
      intro t ht
      have ht1 : -M ≤ t := neg_le_of_abs_le ht
      have ht2 : t ≤ M := le_of_abs_le ht
      have harg1 : 1 ≤ M + 1 + t := by linarith
      have harg2 : 1 ≤ M + 1 - t := by linarith
      simp [h, Real.smoothTransition.one_of_one_le harg1,
        Real.smoothTransition.one_of_one_le harg2]
    have h_eq_zero_left : ∀ t : ℝ, t ≤ -(M + 1) → h t = 0 := by
      intro t ht
      have harg : M + 1 + t ≤ 0 := by linarith
      simp [h, Real.smoothTransition.zero_of_nonpos harg]
    have h_eq_zero_right : ∀ t : ℝ, M + 1 ≤ t → h t = 0 := by
      intro t ht
      have harg : M + 1 - t ≤ 0 := by linarith
      simp [h, Real.smoothTransition.zero_of_nonpos harg]
    let C : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, h t
    have hint : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b =>
      hcont.intervalIntegrable a b
    have hC0 : C 0 = 0 := by simp [C]
    have hCid : ∀ y : ℝ, |y| ≤ M → C y = y := by
      intro y hy
      have hy_neg : -M ≤ y := neg_le_of_abs_le hy
      have hy_pos : y ≤ M := le_of_abs_le hy
      have hEq : Set.EqOn h (fun _ : ℝ => (1 : ℝ)) (Set.uIcc 0 y) := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        have ht_abs : |t| ≤ M := by
          rw [abs_le]
          rcases ht with ⟨h0, hy1⟩ | ⟨hy1, h0⟩
          · exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
        exact h_eq_one t ht_abs
      calc
        C y = ∫ t in (0 : ℝ)..y, (1 : ℝ) := intervalIntegral.integral_congr hEq
        _ = y := by simp
    have hClip : LipschitzWith 1 C := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hsub : C x - C y = ∫ t in y..x, h t := by
        dsimp [C]
        rw [← intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 y)]
      calc
        dist (C x) (C y) = |C x - C y| := Real.dist_eq _ _
        _ = ‖C x - C y‖ := by rw [Real.norm_eq_abs]
        _ = ‖∫ t in y..x, h t‖ := by rw [hsub]
        _ ≤ 1 * |x - y| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t _
          rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg t)]
          exact h_le_one t
        _ = 1 * dist x y := by rw [Real.dist_eq]
    have hCdist0 : ∀ y : ℝ, |C y| ≤ |y| := by
      intro y
      have h := hClip.dist_le_mul y 0
      simpa [Real.dist_eq, hC0] using h
    have hC_ge : ∀ y : ℝ, M + 1 ≤ y → C y = C (M + 1) := by
      intro y hy
      have hzero : ∫ t in (M + 1)..y, h t = 0 := by
        have hEq : Set.EqOn h (fun _ : ℝ => (0 : ℝ)) (Set.uIcc (M + 1) y) := by
          intro t ht
          rw [Set.mem_uIcc] at ht
          have ht' : M + 1 ≤ t := by
            rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1
            · linarith
          exact h_eq_zero_right t ht'
        rw [intervalIntegral.integral_congr hEq]
        simp
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint 0 (M + 1)) (hint (M + 1) y)
      rw [hzero, add_zero] at hadd
      simpa [C] using hadd.symm
    have hC_le : ∀ y : ℝ, y ≤ -(M + 1) → C y = C (-(M + 1)) := by
      intro y hy
      have hzero : ∫ t in (-(M + 1))..y, h t = 0 := by
        have hEq : Set.EqOn h (fun _ : ℝ => (0 : ℝ)) (Set.uIcc (-(M + 1)) y) := by
          intro t ht
          rw [Set.mem_uIcc] at ht
          have ht' : t ≤ -(M + 1) := by
            rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩
            · linarith
            · exact h2
          exact h_eq_zero_left t ht'
        rw [intervalIntegral.integral_congr hEq]
        simp
      have hsub := intervalIntegral.integral_interval_sub_left
        (hint 0 y) (hint 0 (-(M + 1)))
      rw [hzero] at hsub
      simpa [C] using sub_eq_zero.mp hsub
    have hCbound : ∀ y : ℝ, |C y| ≤ M + 1 := by
      intro y
      by_cases hy_small : |y| ≤ M + 1
      · exact le_trans (hCdist0 y) hy_small
      · have hlarge : M + 1 < |y| := lt_of_not_ge hy_small
        have hpos_bound : |C (M + 1)| ≤ M + 1 := by
          simpa [abs_of_nonneg (show 0 ≤ M + 1 by linarith)] using hCdist0 (M + 1)
        have hneg_bound : |C (-(M + 1))| ≤ M + 1 := by
          have h := hCdist0 (-(M + 1))
          rwa [abs_neg, abs_of_nonneg (show 0 ≤ M + 1 by linarith)] at h
        by_cases hy0 : 0 ≤ y
        · have hy_ge : M + 1 ≤ y := by
            rw [abs_of_nonneg hy0] at hlarge
            exact le_of_lt hlarge
          rw [hC_ge y hy_ge]
          exact hpos_bound
        · have hy_neg : y < 0 := lt_of_not_ge hy0
          have hy_ge : M + 1 ≤ -y := by
            rw [abs_of_neg hy_neg] at hlarge
            exact le_of_lt hlarge
          have hy_le : y ≤ -(M + 1) := by linarith
          rw [hC_le y hy_le]
          exact hneg_bound
    have hCderiv : ∀ x : ℝ, HasDerivAt C (h x) x := by
      intro x
      exact intervalIntegral.integral_hasDerivAt_right (hint 0 x)
        (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt
    have hCderiv_eq : deriv C = h := by
      funext x
      exact (hCderiv x).deriv
    have hCdiff : Differentiable ℝ C := fun x => (hCderiv x).differentiableAt
    have hC_contdiff : ContDiff ℝ ∞ C := by
      rw [contDiff_iff_forall_nat_le]
      intro n hn
      induction n with
      | zero =>
          exact contDiff_zero.mpr hCdiff.continuous
      | succ k ih =>
          have hk : ContDiff ℝ (↑k : WithTop ℕ∞) (deriv C) := by
            rw [hCderiv_eq]
            exact hcontdiff.of_le (WithTop.coe_le_coe.mpr le_top)
          have hstep : ContDiff ℝ ((↑k : WithTop ℕ∞) + 1) C := by
            rw [contDiff_succ_iff_deriv]
            exact ⟨hCdiff, by intro hk_top; exact False.elim (WithTop.coe_ne_top hk_top), hk⟩
          simpa [Nat.cast_succ] using hstep
    refine ⟨C, hC_contdiff, hCbound, hCid, hClip, hC0⟩
  rcases hclip with ⟨C, hCdiff, hCbound, hCid, hClip, hC0⟩
  have hdense : ∀ n : ℕ, ∃ g : DataSpace m → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∫ x in B n, |g x - φ x| ∂(volume : Measure (DataSpace m)) < (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    let F : DataSpace m → ℝ := (B n).indicator φ
    have hBclosed : IsClosed (B n) := Metric.isClosed_closedBall
    have hBmeas : MeasurableSet (B n) := hBclosed.measurableSet
    have hBcompact : IsCompact (B n) := by
      dsimp [B]
      exact isCompact_closedBall _ _
    have hBvol : (volume : Measure (DataSpace m)) (B n) < ⊤ := hBcompact.measure_lt_top
    have hφIntOn : IntegrableOn φ (B n) (volume : Measure (DataSpace m)) := by
      exact MeasureTheory.IntegrableOn.of_bound hBvol hφ.aestronglyMeasurable M (by
        filter_upwards with x
        simpa [Real.norm_eq_abs] using hM x)
    have hFmem : MemLp F 1 (volume : Measure (DataSpace m)) := by
      rw [MeasureTheory.memLp_one_iff_integrable]
      exact (MeasureTheory.integrable_indicator_iff hBmeas).mpr hφIntOn
    let q0 : Lp ℝ 1 (volume : Measure (DataSpace m)) := MemLp.toLp F hFmem
    haveI : Fact (1 ≤ (1 : ENNReal)) := ⟨by norm_num⟩
    have hDense : Dense {f : Lp ℝ 1 (volume : Measure (DataSpace m)) |
        ∃ g, ↑↑f =ᶠ[ae (volume : Measure (DataSpace m))] g ∧
          HasCompactSupport g ∧ ContDiff ℝ ∞ g} := by
      exact MeasureTheory.Lp.dense_hasCompactSupport_contDiff
        (E := DataSpace m) (F := ℝ) (μ := (volume : Measure (DataSpace m)))
        (p := 1) (by norm_num)
    have hε : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    rcases (Metric.dense_iff.mp hDense q0 ((1 / 2 : ℝ) ^ (n + 1)) hε) with
      ⟨q, hqball, hqS⟩
    rcases hqS with ⟨g, hqg, hgcompact, hgsmooth⟩
    have hqdist : dist q q0 < (1 / 2 : ℝ) ^ (n + 1) := hqball
    have hq0 : (↑↑q0 : DataSpace m → ℝ) =ᶠ[ae (volume : Measure (DataSpace m))] F := by
      simpa [q0] using MeasureTheory.MemLp.coeFn_toLp hFmem
    have hqsub : (↑↑(q - q0) : DataSpace m → ℝ) =ᶠ[ae (volume : Measure (DataSpace m))]
        (fun x => g x - F x) := by
      exact (MeasureTheory.Lp.coeFn_sub q q0).trans (hqg.sub hq0)
    have hIntNormEq :
        ∫ x, ‖((↑↑(q - q0) : DataSpace m → ℝ) x)‖ ∂(volume : Measure (DataSpace m)) =
          ∫ x, |g x - F x| ∂(volume : Measure (DataSpace m)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hqsub] with x hx
      rw [hx, Real.norm_eq_abs]
    have hglobal : ∫ x, |g x - F x| ∂(volume : Measure (DataSpace m)) <
        (1 / 2 : ℝ) ^ (n + 1) := by
      calc
        ∫ x, |g x - F x| ∂(volume : Measure (DataSpace m))
            = ∫ x, ‖((↑↑(q - q0) : DataSpace m → ℝ) x)‖ ∂(volume : Measure (DataSpace m)) :=
                hIntNormEq.symm
        _ = ‖q - q0‖ := (MeasureTheory.L1.norm_eq_integral_norm (q - q0)).symm
        _ = dist q q0 := (dist_eq_norm q q0).symm
        _ < (1 / 2 : ℝ) ^ (n + 1) := hqdist
    have hIntAbs : Integrable (fun x => |g x - F x|) (volume : Measure (DataSpace m)) := by
      have hIntQ : Integrable ((↑↑(q - q0) : DataSpace m → ℝ))
          (volume : Measure (DataSpace m)) :=
        MeasureTheory.memLp_one_iff_integrable.mp (MeasureTheory.Lp.memLp (q - q0))
      refine (hIntQ.norm).congr ?_
      filter_upwards [hqsub] with x hx
      rw [hx, Real.norm_eq_abs]
    refine ⟨g, hgsmooth, hgcompact, ?_⟩
    calc
      ∫ x in B n, |g x - φ x| ∂(volume : Measure (DataSpace m))
          = ∫ x in B n, |g x - F x| ∂(volume : Measure (DataSpace m)) := by
            apply MeasureTheory.setIntegral_congr_fun hBmeas
            intro x hx
            simp [F, hx]
      _ ≤ ∫ x, |g x - F x| ∂(volume : Measure (DataSpace m)) := by
            apply MeasureTheory.setIntegral_le_integral hIntAbs
            filter_upwards with x
            exact abs_nonneg _
      _ < (1 / 2 : ℝ) ^ (n + 1) := hglobal
  choose g hg using hdense
  let ψ : ℕ → DataSpace m → ℝ := fun n x => C (g n x)
  have hψcont : ∀ n : ℕ, Continuous (ψ n) := by
    intro n
    exact hCdiff.continuous.comp (hg n).1.continuous
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · dsimp [ψ]
      exact hCdiff.comp (hg n).1
    · dsimp [ψ]
      apply (hg n).2.1.comp_left hC0
  · intro n x
    simpa [ψ] using hCbound (g n x)
  · have hBmeas_all : ∀ n : ℕ, MeasurableSet (B n) := fun n =>
      Metric.isClosed_closedBall.measurableSet
    have hψerr : ∀ n : ℕ,
        ∫ x in B n, |ψ n x - φ x| ∂(volume : Measure (DataSpace m)) <
          (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      have hBcompact : IsCompact (B n) := by
        dsimp [B]
        exact isCompact_closedBall _ _
      have hBvol : (volume : Measure (DataSpace m)) (B n) < ⊤ := hBcompact.measure_lt_top
      obtain ⟨Cg, hCg⟩ := (hg n).2.1.exists_bound_of_continuous (hg n).1.continuous
      have hIntg : IntegrableOn (fun x => |g n x - φ x|) (B n)
          (volume : Measure (DataSpace m)) := by
        refine MeasureTheory.IntegrableOn.of_bound hBvol ?_ (Cg + M) ?_
        · exact ((hg n).1.continuous.measurable.sub hφ).abs.aestronglyMeasurable
        · filter_upwards with x
          have h1 : |g n x| ≤ Cg := by
            simpa [Real.norm_eq_abs] using hCg x
          have h2 : |g n x - φ x| ≤ |g n x| + |φ x| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le (g n x) (-φ x)
          calc
            ‖|g n x - φ x|‖ = |g n x - φ x| := by rw [Real.norm_eq_abs, abs_abs]
            _ ≤ |g n x| + |φ x| := h2
            _ ≤ Cg + M := add_le_add h1 (hM x)
      have hIntψ : IntegrableOn (fun x => |ψ n x - φ x|) (B n)
          (volume : Measure (DataSpace m)) := by
        refine MeasureTheory.IntegrableOn.of_bound hBvol ?_ (M + 1 + M) ?_
        · exact ((hψcont n).measurable.sub hφ).abs.aestronglyMeasurable
        · filter_upwards with x
          have h1 : |ψ n x| ≤ M + 1 := hCbound (g n x)
          have h2 : |ψ n x - φ x| ≤ |ψ n x| + |φ x| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le (ψ n x) (-φ x)
          calc
            ‖|ψ n x - φ x|‖ = |ψ n x - φ x| := by rw [Real.norm_eq_abs, abs_abs]
            _ ≤ |ψ n x| + |φ x| := h2
            _ ≤ (M + 1) + M := add_le_add h1 (hM x)
            _ = M + 1 + M := rfl
      have hmono :
          ∫ x in B n, |ψ n x - φ x| ∂(volume : Measure (DataSpace m)) ≤
            ∫ x in B n, |g n x - φ x| ∂(volume : Measure (DataSpace m)) := by
        apply MeasureTheory.integral_mono_ae hIntψ hIntg
        filter_upwards [MeasureTheory.ae_restrict_mem (μ := (volume : Measure (DataSpace m)))
            (hBmeas_all n)] with x hx
        have hCφ : C (φ x) = φ x := hCid (φ x) (hM x)
        have hdist := hClip.dist_le_mul (g n x) (φ x)
        have hdist' : |C (g n x) - C (φ x)| ≤ |g n x - φ x| := by
          simpa [Real.dist_eq] using hdist
        simpa [ψ, hCφ] using hdist'
      exact lt_of_le_of_lt hmono (hg n).2.2
    let E : ℕ → Set (DataSpace m) := fun n =>
      {x | x ∈ B n ∧ (1 : ℝ) / (n + 1) ≤ |ψ n x - φ x|}
    have hEmeas : ∀ n : ℕ, MeasurableSet (E n) := by
      intro n
      have hfun : Measurable (fun x : DataSpace m => |ψ n x - φ x|) :=
        ((hψcont n).measurable.sub hφ).abs
      exact (hBmeas_all n).inter (hfun measurableSet_Ici)
    have hMarkov : ∀ n : ℕ,
        (volume : Measure (DataSpace m)).real (E n) <
          (n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      let f : DataSpace m → ℝ := fun x => |ψ n x - φ x|
      have hcpos : 0 < (1 : ℝ) / (n + 1) := by positivity
      have hBcompact : IsCompact (B n) := by
        dsimp [B]
        exact isCompact_closedBall _ _
      have hBvol : (volume : Measure (DataSpace m)) (B n) < ⊤ := hBcompact.measure_lt_top
      have hfIntB : Integrable f ((volume : Measure (DataSpace m)).restrict (B n)) := by
        refine MeasureTheory.IntegrableOn.of_bound hBvol ?_ (M + 1 + M) ?_
        · exact ((hψcont n).measurable.sub hφ).abs.aestronglyMeasurable
        · filter_upwards with x
          have h1 : |ψ n x| ≤ M + 1 := hCbound (g n x)
          have h2 : |ψ n x - φ x| ≤ |ψ n x| + |φ x| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le (ψ n x) (-φ x)
          calc
            ‖f x‖ = |ψ n x - φ x| := by
              simp [f, Real.norm_eq_abs]
            _ ≤ |ψ n x| + |φ x| := h2
            _ ≤ (M + 1) + M := add_le_add h1 (hM x)
      have hcond_meas : MeasurableSet {x : DataSpace m | (1 : ℝ) / (n + 1) ≤ f x} := by
        have hfun : Measurable f := ((hψcont n).measurable.sub hφ).abs
        exact hfun measurableSet_Ici
      have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (μ := (volume : Measure (DataSpace m)).restrict (B n))
        (f := f) ?_ hfIntB ((1 : ℝ) / (n + 1))
      · have hEvol : ((volume : Measure (DataSpace m)).restrict (B n))
            {x | (1 : ℝ) / (n + 1) ≤ f x} =
            (volume : Measure (DataSpace m)) (E n) := by
          rw [MeasureTheory.Measure.restrict_apply' (hBmeas_all n)]
          congr 1
          ext x
          simp [E, f, and_comm]
        have hEreal : ((volume : Measure (DataSpace m)).restrict (B n)).real
            {x | (1 : ℝ) / (n + 1) ≤ f x} =
            (volume : Measure (DataSpace m)).real (E n) := by
          change (((volume : Measure (DataSpace m)).restrict (B n))
            {x | (1 : ℝ) / (n + 1) ≤ f x}).toReal = _
          rw [hEvol]
          rfl
        rw [hEreal] at hmark
        have hstep : (1 : ℝ) / (n + 1) * (volume : Measure (DataSpace m)).real (E n) <
            (1 / 2 : ℝ) ^ (n + 1) :=
          lt_of_le_of_lt hmark (hψerr n)
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have hc_mul : ((1 : ℝ) / (n + 1)) * (n + 1 : ℝ) = 1 := by
          field_simp [ne_of_gt hpos]
        have hmul := mul_lt_mul_of_pos_right hstep hpos
        have hlhs : ((1 : ℝ) / (n + 1) * (volume : Measure (DataSpace m)).real (E n)) *
            (n + 1 : ℝ) = (volume : Measure (DataSpace m)).real (E n) := by
          calc
            ((1 : ℝ) / (n + 1) * (volume : Measure (DataSpace m)).real (E n)) *
                (n + 1 : ℝ) =
                (((1 : ℝ) / (n + 1)) * (n + 1 : ℝ)) *
                  (volume : Measure (DataSpace m)).real (E n) := by ring
            _ = (volume : Measure (DataSpace m)).real (E n) := by rw [hc_mul, one_mul]
        rw [hlhs] at hmul
        calc
          (volume : Measure (DataSpace m)).real (E n) <
              (1 / 2 : ℝ) ^ (n + 1) * (n + 1 : ℝ) := hmul
          _ = (n + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by ring
      · filter_upwards with x
        exact abs_nonneg _
    have hsum : ∑' n : ℕ, (volume : Measure (DataSpace m)) (E n) ≠ ⊤ := by
      let a : ℕ → ℝ := fun n => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1)
      have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
        intro n
        dsimp [a]
        positivity
      have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 0
          (r := (1 / 2 : ℝ)) (by norm_num)
      have hlin : Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
          (r := (1 / 2 : ℝ)) (by norm_num)
      have hsum_n1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) := by
        have h := hlin.add hgeom
        simpa [add_mul, one_mul] using h
      have ha_sum : Summable a := by
        have h := hsum_n1.mul_left (1 / 2 : ℝ)
        simpa [a, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
      have hbound_measure : ∀ n : ℕ,
          (volume : Measure (DataSpace m)) (E n) ≤ ENNReal.ofReal (a n) := by
        intro n
        have hEsub : E n ⊆ B n := fun x hx => hx.1
        have hBcompact : IsCompact (B n) := by
          dsimp [B]
          exact isCompact_closedBall _ _
        have hElt : (volume : Measure (DataSpace m)) (E n) < ⊤ :=
          lt_of_le_of_lt (MeasureTheory.measure_mono hEsub) hBcompact.measure_lt_top
        have hreal : (volume : Measure (DataSpace m)).real (E n) ≤ a n :=
          le_of_lt (hMarkov n)
        have hEnone : (volume : Measure (DataSpace m)) (E n) ≠ ⊤ := ne_of_lt hElt
        calc
          (volume : Measure (DataSpace m)) (E n)
              = ENNReal.ofReal ((volume : Measure (DataSpace m)) (E n)).toReal :=
                  (ENNReal.ofReal_toReal hEnone).symm
          _ = ENNReal.ofReal ((volume : Measure (DataSpace m)).real (E n)) := by rfl
          _ ≤ ENNReal.ofReal (a n) := ENNReal.ofReal_le_ofReal hreal
      have hpartial : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (volume : Measure (DataSpace m)) (E n) ≤
            ENNReal.ofReal (∑' n : ℕ, a n) := by
        intro N
        calc
          ∑ n ∈ Finset.range N, (volume : Measure (DataSpace m)) (E n)
              ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal (a n) := by
                exact Finset.sum_le_sum (fun n _ => hbound_measure n)
          _ = ENNReal.ofReal (∑ n ∈ Finset.range N, a n) :=
                (ENNReal.ofReal_sum_of_nonneg (fun n _ => ha_nonneg n)).symm
          _ ≤ ENNReal.ofReal (∑' n : ℕ, a n) := by
                apply ENNReal.ofReal_le_ofReal
                exact ha_sum.sum_le_tsum (Finset.range N) (fun n _ => ha_nonneg n)
      have htsum_le : ∑' n : ℕ, (volume : Measure (DataSpace m)) (E n) ≤
          ENNReal.ofReal (∑' n : ℕ, a n) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        exact iSup_le hpartial
      exact ne_of_lt (lt_of_le_of_lt htsum_le ENNReal.ofReal_lt_top)
    have hae_notmem := MeasureTheory.ae_eventually_notMem hsum
    filter_upwards [hae_notmem] with x hx_not
    have hxB : ∀ᶠ n : ℕ in atTop, x ∈ B n := by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      dsimp [B]
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hbound_event : ∀ᶠ n : ℕ in atTop, |ψ n x - φ x| < (1 : ℝ) / (n + 1) := by
      filter_upwards [hx_not, hxB] with n hn hxmem
      have hnot : ¬ ((1 : ℝ) / (n + 1) ≤ |ψ n x - φ x|) := by
        intro hle
        exact hn ⟨hxmem, hle⟩
      exact lt_of_not_ge hnot
    have hconv_sub : Tendsto (fun n : ℕ => ψ n x - φ x) atTop (𝓝 0) := by
      apply squeeze_zero_norm'
      · filter_upwards [hbound_event] with n hn
        simpa [Real.norm_eq_abs] using le_of_lt hn
      · convert tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) using 1
        funext n
        simp [one_div]
    have hlim : Tendsto (fun n : ℕ => (ψ n x - φ x) + φ x) atTop (𝓝 (0 + φ x)) :=
      hconv_sub.add (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => φ x) atTop (𝓝 (φ x)))
    simpa [sub_add_cancel] using hlim
  /- @proof-region region.target-node.session.d7fe1d1009b1d1a2 end -/

end Statlib.Imported

