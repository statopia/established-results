import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem first_half_e2_complement_tail_8a8d8e90 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 ≤ N)
    (Z : Fin N → Ω → ℝ)
    (hZ_meas : ∀ i : Fin N, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (hZ_ident : ∀ i j : Fin N, ProbabilityTheory.IdentDistrib (Z i) (Z j) μ μ)
    (q η A₀ : ℝ)
    (hq_pos : 0 < q)
    (hq_le : q ≤ (1 : ℝ) / 36)
    (hη_nonneg : 0 ≤ η)
    (hη_le : η ≤ q / (10 : ℝ) ^ 8)
    (hA₀_pos : 0 < A₀)
    (hA₀_le : A₀ ≤ (1 : ℝ) / 192)
    (h_log : Real.log 4 < 8 * A₀ * (N : ℝ) * q)
    (ell : ℝ)
    (h_ell : μ.real {ω : Ω | Z ⟨0, hN⟩ ω < -ell}
      ≤ (8 * η + 96 * A₀ * q) / 4),
    MeasurableSet {ω : Ω |
        ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ)
          > (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
            - 2 * (N : ℝ) * η} ∧
      μ.real {ω : Ω |
        ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ)
          > (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
            - 2 * (N : ℝ) * η}
        ≤ Real.exp (-(8 * A₀ * (N : ℝ) * q)) := by
  /- @proof-region region.target-node.session.133f03745c52adec begin -/
  intro Ω _ μ _ N hN Z hZ_meas hZ_indep hZ_ident q η A₀
    hq_pos hq_le hη_nonneg hη_le hA₀_pos hA₀_le h_log ell h_ell
  let τ : ℝ := 8 * η + 96 * A₀ * q
  let X : Fin N → Ω → ℝ := fun i ω => if Z i ω < -ell then (1 : ℝ) else 0
  let C : Ω → ℝ := fun ω => ∑ i : Fin N, X i ω
  have hC_eq : ∀ ω : Ω,
      C ω = ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ) := by
    intro ω
    dsimp [C, X]
    rw [Finset.card_filter]
    push_cast
    rfl
  have hC_meas : Measurable C := by
    have hfun : C = fun ω : Ω =>
        ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ) :=
      funext hC_eq
    rw [hfun]
    have hsum : (fun ω : Ω =>
        ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ)) =
        fun ω => ∑ i : Fin N, if Z i ω < -ell then (1 : ℝ) else 0 := by
      funext ω
      rw [Finset.card_filter]
      push_cast
      simp
    rw [hsum]
    exact Finset.measurable_sum Finset.univ (fun i _ =>
      Measurable.ite (measurableSet_Iio.preimage (hZ_meas i))
        measurable_const measurable_const)
  have hmeas : MeasurableSet {ω : Ω |
      ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ)
        > (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
          - 2 * (N : ℝ) * η} := by
    rw [show {ω : Ω |
        ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ)
          > (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
            - 2 * (N : ℝ) * η} =
        {ω : Ω | (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
            - 2 * (N : ℝ) * η < C ω} by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [hC_eq ω]]
    exact measurableSet_Ioi.preimage hC_meas
  refine ⟨hmeas, ?_⟩
  let p₀ : ℝ := τ / 4
  let m : ℝ := (N : ℝ) * τ - 2 * (N : ℝ) * η - 1
  have hupper : μ.real {ω : Ω | (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
            - 2 * (N : ℝ) * η < C ω} ≤ Real.exp (-(8 * A₀ * (N : ℝ) * q)) := by
    have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hA₀q_pos : 0 < A₀ * q := mul_pos hA₀_pos hq_pos
    have h96_pos : 0 < 96 * A₀ * q := by positivity
    have hτ_pos : 0 < τ := by dsimp [τ]; linarith
    have hNτ_pos : 0 < (N : ℝ) * τ := mul_pos hN_real_pos hτ_pos
    have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
    have hNη_nonneg : 0 ≤ (N : ℝ) * η := mul_nonneg (le_of_lt hN_real_pos) hη_nonneg
    have hNτ_ge : 96 * A₀ * (N : ℝ) * q ≤ (N : ℝ) * τ := by
      dsimp [τ]
      nlinarith
    have hNτ_gt_log : 12 * Real.log 4 < (N : ℝ) * τ := by
      have h12 : 12 * Real.log 4 < 12 * (8 * A₀ * (N : ℝ) * q) := by linarith [h_log]
      have hring : 12 * (8 * A₀ * (N : ℝ) * q) = 96 * A₀ * (N : ℝ) * q := by ring
      rw [hring] at h12
      linarith
    have hlog4_gt_one : 1 < Real.log 4 := by
      have hlt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
      have := Real.log_lt_log (Real.exp_pos 1) hlt
      simpa using this
    have hNτ_gt12 : 12 < (N : ℝ) * τ := by nlinarith
    have h8η_lt : 8 * η < τ := by dsimp [τ]; linarith
    have h2η_lt : 2 * η < τ / 4 := by linarith
    have h2Nη_lt : 2 * (N : ℝ) * η < (N : ℝ) * τ / 4 := by
      have := mul_lt_mul_of_pos_left h2η_lt hN_real_pos
      nlinarith
    have hm_lower : (3 / 4) * ((N : ℝ) * τ) - 1 < m := by
      dsimp [m]
      linarith
    have hNτ_div12_ge : 8 * A₀ * (N : ℝ) * q ≤ (N : ℝ) * τ / 12 := by
      dsimp [τ]
      nlinarith
    have hexp_one_sub : Real.exp 1 - 1 < 2 := by linarith [Real.exp_one_lt_three]
    have hmgf_exp_lt : (N : ℝ) * p₀ * (Real.exp 1 - 1) < (N : ℝ) * τ / 2 := by
      have hNτ_nonneg : 0 ≤ (N : ℝ) * τ := le_of_lt hNτ_pos
      have hp₀_def : p₀ = τ / 4 := rfl
      rw [hp₀_def]
      have h1 : (N : ℝ) * (τ / 4) * (Real.exp 1 - 1) < (N : ℝ) * (τ / 4) * 2 := by
        apply mul_lt_mul_of_pos_left hexp_one_sub
        positivity
      nlinarith
    have h_exp_exponent : -m + (N : ℝ) * p₀ * (Real.exp 1 - 1)
        < -(8 * A₀ * (N : ℝ) * q) := by
      have htmp : 1 - (N : ℝ) * τ / 4 < -((N : ℝ) * τ / 12) := by
        nlinarith
      nlinarith
    have hceil : τ * (N : ℝ) ≤ (Nat.ceil (τ * (N : ℝ)) : ℝ) := by
      exact Nat.le_ceil _
    have hT_ge_m : m ≤ (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
        - 2 * (N : ℝ) * η := by
      have hτmul : (8 * η + 96 * A₀ * q) * (N : ℝ) = τ * (N : ℝ) := by
        rfl
      rw [hτmul]
      dsimp [m]
      nlinarith
    let s : Fin N → Set Ω := fun i => {ω : Ω | Z i ω < -ell}
    have hs_meas : ∀ i : Fin N, MeasurableSet (s i) := fun i =>
      measurableSet_Iio.preimage (hZ_meas i)
    have hr_eq : ∀ i : Fin N, μ.real (s i) = μ.real (s ⟨0, hN⟩) := by
      intro i
      have hmap : Measure.map (Z i) μ (Set.Iio (-ell)) =
          Measure.map (Z ⟨0, hN⟩) μ (Set.Iio (-ell)) :=
        congrArg (fun ν : Measure ℝ => ν (Set.Iio (-ell)))
          (hZ_ident i ⟨0, hN⟩).map_eq
      rw [Measure.map_apply (hZ_meas i) measurableSet_Iio,
          Measure.map_apply (hZ_meas ⟨0, hN⟩) measurableSet_Iio] at hmap
      simpa [Measure.real_def, s] using congrArg ENNReal.toReal hmap
    have hr_le_p₀ : ∀ i : Fin N, μ.real (s i) ≤ p₀ := by
      intro i
      rw [hr_eq i]
      simpa [p₀, τ, s] using h_ell
    let f : Fin N → ℝ → ℝ := fun _ x =>
      Real.exp (if x < -ell then (1 : ℝ) else 0)
    have hprod_point : ∀ ω : Ω, Real.exp (C ω) = ∏ i : Fin N, f i (Z i ω) := by
      intro ω
      dsimp [C, X, f]
      rw [Real.exp_sum]
    have hfactor : ∫ ω, Real.exp (C ω) ∂μ =
        ∏ i : Fin N, ∫ ω, f i (Z i ω) ∂μ := by
      have h := ProbabilityTheory.iIndepFun.integral_fun_prod_comp
        (μ := μ) (X := Z) (f := f) hZ_indep
        (fun i => (hZ_meas i).aemeasurable)
        (fun i => (show Measurable (f i) from by
          dsimp [f]
          exact Real.continuous_exp.measurable.comp
            (Measurable.ite measurableSet_Iio measurable_const measurable_const)).aestronglyMeasurable)
      have hfun : (fun ω : Ω => Real.exp (C ω)) =
          fun ω => ∏ i : Fin N, f i (Z i ω) := funext hprod_point
      rw [hfun]
      exact h
    have hint_f : ∀ i : Fin N, ∫ ω, f i (Z i ω) ∂μ =
        1 + μ.real (s i) * (Real.exp 1 - 1) := by
      intro i
      have hpw : (fun ω : Ω => f i (Z i ω)) =
          fun ω => (1 : ℝ) + (s i).indicator (fun _ : Ω => Real.exp 1 - 1) ω := by
        funext ω
        by_cases h : Z i ω < -ell
        · have hmem : ω ∈ s i := h
          simp [f, Set.indicator, hmem, h]
        · have hmem : ω ∉ s i := h
          simp [f, Set.indicator, hmem, h, Real.exp_zero]
      rw [hpw]
      have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
      have hind : Integrable ((s i).indicator (fun _ : Ω => Real.exp 1 - 1)) μ :=
        (integrable_const (Real.exp 1 - 1)).indicator (hs_meas i)
      rw [MeasureTheory.integral_add h1 hind]
      rw [MeasureTheory.integral_const, MeasureTheory.integral_indicator (hs_meas i),
          MeasureTheory.setIntegral_const]
      simp [Measure.real_def, smul_eq_mul]
    have h_int_le : ∫ ω, Real.exp ((1 : ℝ) * C ω) ∂μ ≤
        Real.exp ((N : ℝ) * p₀ * (Real.exp 1 - 1)) := by
      have hsimp : ∫ ω, Real.exp ((1 : ℝ) * C ω) ∂μ =
          ∫ ω, Real.exp (C ω) ∂μ := by simp
      rw [hsimp, hfactor]
      calc
        ∏ i : Fin N, ∫ ω, f i (Z i ω) ∂μ
            = ∏ i : Fin N, (1 + μ.real (s i) * (Real.exp 1 - 1)) := by
              apply Finset.prod_congr rfl
              intro i _
              exact hint_f i
        _ ≤ ∏ i : Fin N, Real.exp (p₀ * (Real.exp 1 - 1)) := by
              apply Finset.prod_le_prod
              · intro i _
                have hc_nonneg : 0 ≤ Real.exp 1 - 1 := by
                  linarith [Real.exp_one_gt_two]
                have hr_nonneg : 0 ≤ μ.real (s i) := MeasureTheory.measureReal_nonneg
                have hprod_nonneg : 0 ≤ μ.real (s i) * (Real.exp 1 - 1) :=
                  mul_nonneg hr_nonneg hc_nonneg
                linarith
              · intro i _
                have hc_nonneg : 0 ≤ Real.exp 1 - 1 := by
                  linarith [Real.exp_one_gt_two]
                have hle1 : 1 + μ.real (s i) * (Real.exp 1 - 1) ≤
                    1 + p₀ * (Real.exp 1 - 1) := by
                  nlinarith [hr_le_p₀ i]
                have hle2 : 1 + p₀ * (Real.exp 1 - 1) ≤
                    Real.exp (p₀ * (Real.exp 1 - 1)) := by
                  simpa [add_comm] using Real.add_one_le_exp (p₀ * (Real.exp 1 - 1))
                linarith
        _ = Real.exp ((N : ℝ) * p₀ * (Real.exp 1 - 1)) := by
              rw [← Real.exp_sum]
              congr 1
              simp
              ring
    have hC_nonneg : ∀ ω : Ω, 0 ≤ C ω := by
      intro ω
      dsimp [C]
      apply Finset.sum_nonneg
      intro i _
      dsimp [X]
      split <;> norm_num
    have hC_le_N : ∀ ω : Ω, C ω ≤ (N : ℝ) := by
      intro ω
      dsimp [C]
      calc
        ∑ i : Fin N, X i ω ≤ ∑ _i : Fin N, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          dsimp [X]
          split <;> norm_num
        _ = (N : ℝ) := by simp
    have hexpC_meas : Measurable (fun ω : Ω => Real.exp (C ω)) :=
      Real.continuous_exp.measurable.comp hC_meas
    have hint_expC : Integrable (fun ω : Ω => Real.exp (C ω)) μ := by
      refine MeasureTheory.Integrable.of_bound ?_ (Real.exp (N : ℝ)) ?_
      · exact hexpC_meas.aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (C ω))]
        exact Real.exp_le_exp.mpr (hC_le_N ω)
    have hint_lam : Integrable (fun ω : Ω => Real.exp ((1 : ℝ) * C ω)) μ := by
      simpa using hint_expC
    have hmark := Statlib.StatFoundation.Concentration.MomentType.cramer_chernoff
      μ C m 1 zero_lt_one hint_lam
    have hint_nonneg : 0 ≤ ∫ ω, Real.exp ((1 : ℝ) * C ω) ∂μ := by
      apply MeasureTheory.integral_nonneg
      intro ω
      exact le_of_lt (Real.exp_pos _)
    have hinner_nonneg : 0 ≤ Real.exp (-1 * m) *
        ∫ ω, Real.exp ((1 : ℝ) * C ω) ∂μ :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) hint_nonneg
    have hinner_le : Real.exp (-1 * m) * ∫ ω, Real.exp ((1 : ℝ) * C ω) ∂μ ≤
        Real.exp (-(8 * A₀ * (N : ℝ) * q)) := by
      have h1 : Real.exp (-1 * m) * ∫ ω, Real.exp ((1 : ℝ) * C ω) ∂μ ≤
          Real.exp (-1 * m) * Real.exp ((N : ℝ) * p₀ * (Real.exp 1 - 1)) := by
        exact mul_le_mul_of_nonneg_left h_int_le (le_of_lt (Real.exp_pos _))
      have h2 : Real.exp (-1 * m) * Real.exp ((N : ℝ) * p₀ * (Real.exp 1 - 1)) =
          Real.exp (-m + (N : ℝ) * p₀ * (Real.exp 1 - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h3 : Real.exp (-m + (N : ℝ) * p₀ * (Real.exp 1 - 1)) ≤
          Real.exp (-(8 * A₀ * (N : ℝ) * q)) :=
        Real.exp_le_exp.mpr (le_of_lt h_exp_exponent)
      exact le_trans h1 (h2 ▸ h3)
    have hsubset : {ω : Ω |
        (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
          - 2 * (N : ℝ) * η < C ω} ⊆ {ω : Ω | m ≤ C ω} := by
      intro ω hω
      dsimp only [Set.mem_setOf_eq] at hω ⊢
      linarith [hT_ge_m]
    have hreal1 : μ.real {ω : Ω |
        (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
          - 2 * (N : ℝ) * η < C ω} ≤ μ.real {ω : Ω | m ≤ C ω} :=
      MeasureTheory.measureReal_mono hsubset
    have hreal2 : μ.real {ω : Ω | m ≤ C ω} ≤
        Real.exp (-1 * m) * ∫ ω, Real.exp ((1 : ℝ) * C ω) ∂μ := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
      rw [ENNReal.toReal_ofReal hinner_nonneg] at hto
      simpa only [Measure.real_def, neg_one_mul, one_mul] using hto
    exact le_trans hreal1 (le_trans hreal2 hinner_le)
  have hset : {ω : Ω |
      ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ)
        > (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
          - 2 * (N : ℝ) * η} =
      {ω : Ω | (Nat.ceil ((8 * η + 96 * A₀ * q) * (N : ℝ)) : ℝ) - 1
          - 2 * (N : ℝ) * η < C ω} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [hC_eq ω]
  rw [hset]
  exact hupper
  /- @proof-region region.target-node.session.133f03745c52adec end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

