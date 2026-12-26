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
theorem first_half_e1_complement_tail_a1db11d5 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 ≤ N)
    (Z : Fin N → Ω → ℝ)
    (hZ_meas : ∀ i : Fin N, Measurable (Z i))
    (hZ_indep : iIndepFun Z μ)
    (hZ_ident : ∀ i : Fin N,
      IdentDistrib (Z i) (Z ⟨0, by omega⟩) μ μ)
    (q eta A0 : ℝ)
    (hq_pos : 0 < q) (hq_le : q ≤ (1 : ℝ) / 36)
    (heta_nonneg : 0 ≤ eta) (heta_le : eta ≤ q / 10 ^ 8)
    (hA0_pos : 0 < A0) (hA0_le : A0 ≤ (1 : ℝ) / 192)
    (hlog : Real.log 4 < 8 * A0 * (N : ℝ) * q)
    (v : ℝ)
    (hv : ((3 : ℝ) / 2) * (8 * eta + 96 * A0 * q)
      ≤ μ.real {ω : Ω | v ≤ Z ⟨0, by omega⟩ ω}),
    μ.real {ω : Ω |
      ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ)
        < ((8 * eta + 96 * A0 * q) + 2 * eta) * (N : ℝ) + 1}
      ≤ ((3 : ℝ) / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
  /- @proof-region region.target-node.session.a695ecf8b1ba907e begin -/
  intro Ω _ μ _ N hN Z hZ_meas hZ_indep hZ_ident q eta A0 hq_pos hq_le
    heta_nonneg heta_le hA0_pos hA0_le hlog v hv
  have hA0q_pos : 0 < A0 * q := mul_pos hA0_pos hq_pos
  have h96Aq_pos : 0 < 96 * A0 * q := by positivity
  have htau_pos : 0 < 8 * eta + 96 * A0 * q := by
    have h8eta : 0 ≤ 8 * eta := by positivity
    linarith
  set tau : ℝ := 8 * eta + 96 * A0 * q with htau_def
  have htau_pos' : 0 < tau := by simpa [htau_def] using htau_pos
  set p : ℝ := ((3 : ℝ) / 2) * tau with hp_def
  set r : ℝ := μ.real {ω : Ω | v ≤ Z ⟨0, by omega⟩ ω} with hr_def
  have hpr : p ≤ r := by simpa [p, tau, r] using hv
  have hr_le_one : r ≤ 1 := by
    have hmono : μ.real {ω : Ω | v ≤ Z ⟨0, by omega⟩ ω} ≤ μ.real Set.univ :=
      MeasureTheory.measureReal_mono (Set.subset_univ _)
    simpa [r] using hmono
  have hp_le_one : p ≤ 1 := le_trans hpr hr_le_one
  set lam : ℝ := 8 * eta / tau with hlam_def
  have hlam_nonneg : 0 ≤ lam := by
    rw [hlam_def]
    exact div_nonneg (by positivity) (le_of_lt htau_pos')
  have hlam_lt_one : lam < 1 := by
    rw [hlam_def, div_lt_one htau_pos', htau_def]
    linarith
  set s1 : ℝ := 1 + lam / 4 with hs1_def
  have hs1_ge_one : 1 ≤ s1 := by
    rw [hs1_def]
    linarith
  have hs1_lt_fivefour : s1 < (5 : ℝ) / 4 := by
    rw [hs1_def]
    linarith
  have htau_ne : tau ≠ 0 := ne_of_gt htau_pos'
  have htau_lam : tau * lam = 8 * eta := by
    rw [hlam_def]
    field_simp [htau_ne]
  have htau_one_minus : tau * (1 - lam) = 96 * A0 * q := by
    calc tau * (1 - lam) = tau - tau * lam := by ring
      _ = (8 * eta + 96 * A0 * q) - 8 * eta := by rw [htau_def, htau_lam]
      _ = 96 * A0 * q := by ring
  have htau_s1 : tau * s1 = tau + 2 * eta := by
    calc tau * s1 = tau * (1 + lam / 4) := by rw [hs1_def]
      _ = tau + (tau * lam) / 4 := by ring
      _ = tau + (8 * eta) / 4 := by rw [htau_lam]
      _ = tau + 2 * eta := by ring
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (by omega : 0 < N)
  have hNtau_pos : 0 < (N : ℝ) * tau := mul_pos hNreal_pos htau_pos'
  have hNtau_one_minus : (N : ℝ) * tau * (1 - lam) = 96 * A0 * (N : ℝ) * q := by
    calc (N : ℝ) * tau * (1 - lam) = (N : ℝ) * (tau * (1 - lam)) := by ring
      _ = (N : ℝ) * (96 * A0 * q) := by rw [htau_one_minus]
      _ = 96 * A0 * (N : ℝ) * q := by ring
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have h2 := Real.log_two_gt_d9
    have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hNtau_gt_four : (4 : ℝ) < (N : ℝ) * tau := by
    have hlow : (4 : ℝ) < (N : ℝ) * tau * (1 - lam) := by
      rw [hNtau_one_minus]
      have h12 : (4 : ℝ) < 12 * Real.log 4 := by linarith
      nlinarith [hlog]
    have hle : (N : ℝ) * tau * (1 - lam) ≤ (N : ℝ) * tau := by
      calc (N : ℝ) * tau * (1 - lam) = ((N : ℝ) * tau) * (1 - lam) := by ring
        _ ≤ ((N : ℝ) * tau) * 1 :=
          mul_le_mul_of_nonneg_left (show 1 - lam ≤ 1 by linarith) (le_of_lt hNtau_pos)
        _ = (N : ℝ) * tau := by ring
    linarith
  let t : ℝ := (tau + 2 * eta) * (N : ℝ) + 1
  have ht_eq : t = (N : ℝ) * tau * s1 + 1 := by
    dsimp [t]
    rw [← htau_s1]
    ring
  have hNtau_s1_ge : (N : ℝ) * tau ≤ (N : ℝ) * tau * s1 := by
    calc (N : ℝ) * tau = (N : ℝ) * tau * 1 := by ring
      _ ≤ (N : ℝ) * tau * s1 :=
        mul_le_mul_of_nonneg_left hs1_ge_one (le_of_lt hNtau_pos)
  have ht_pos : 0 < t := by
    rw [ht_eq]
    linarith
  have hp_pos : 0 < p := by
    rw [hp_def]
    positivity
  have hNp_pos : 0 < (N : ℝ) * p := mul_pos hNreal_pos hp_pos
  have ht_lt_Np : t < (N : ℝ) * p := by
    have hs1_lt : (N : ℝ) * tau * s1 < (N : ℝ) * tau * ((5 : ℝ) / 4) :=
      mul_lt_mul_of_pos_left hs1_lt_fivefour hNtau_pos
    have hquarter : (1 : ℝ) < (N : ℝ) * tau / 4 := by linarith
    have hNp_eq : (N : ℝ) * p = (3 : ℝ) / 2 * ((N : ℝ) * tau) := by
      rw [hp_def]
      ring
    rw [ht_eq, hNp_eq]
    nlinarith
  let theta : ℝ := Real.log (((N : ℝ) * p) / t)
  have hratio_gt_one : 1 < ((N : ℝ) * p) / t := by
    rw [one_lt_div ht_pos]
    exact ht_lt_Np
  have htheta_pos : 0 < theta := Real.log_pos hratio_gt_one
  have htheta_nonneg : 0 ≤ theta := le_of_lt htheta_pos
  let S : Fin N → Set Ω := fun i => {ω : Ω | v ≤ Z i ω}
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i =>
    measurableSet_le measurable_const (hZ_meas i)
  let X : Fin N → Ω → ℝ := fun i => (S i).indicator (fun _ => (1 : ℝ))
  have hX_meas : ∀ i, Measurable (X i) := fun i =>
    measurable_const.indicator (hS_meas i)
  let B : Ω → ℝ := fun ω => ∑ i : Fin N, X i ω
  have hB_meas : Measurable B := by
    dsimp [B]
    exact Finset.measurable_sum Finset.univ (fun i _ => hX_meas i)
  have hB_eq : ∀ ω, B ω = ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ) := by
    intro ω
    dsimp [B, X, S, Set.indicator]
    rw [Finset.card_filter]
    push_cast
    rfl
  let g : ℝ → ℝ := fun y => if v ≤ y then (1 : ℝ) else 0
  have hg_meas : Measurable g := by
    have hpre : MeasurableSet {y : ℝ | v ≤ y} :=
      measurableSet_le measurable_const measurable_id
    have h1 : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
    simpa [g, Set.indicator] using h1.indicator hpre
  have hX_indep : iIndepFun X μ := by
    have hcomp := hZ_indep.comp (fun _ => g) (fun _ => hg_meas)
    simpa [X, S, g, Set.indicator] using hcomp
  have hS_real_i : ∀ i : Fin N, μ.real (S i) = r := by
    intro i
    have hmap := (hZ_ident i).map_eq
    have happly_i : Measure.map (Z i) μ (Set.Ici v) = μ (S i) := by
      rw [Measure.map_apply (hZ_meas i) measurableSet_Ici]
      rfl
    have happly_0 :
        Measure.map (Z ⟨0, by omega⟩) μ (Set.Ici v) = μ (S ⟨0, by omega⟩) := by
      rw [Measure.map_apply (hZ_meas ⟨0, by omega⟩) measurableSet_Ici]
      rfl
    have hcongr := congrArg (fun ν : Measure ℝ => ν (Set.Ici v)) hmap
    have hμeq : μ (S i) = μ (S ⟨0, by omega⟩) := by
      rw [← happly_i, ← happly_0]
      exact hcongr
    have hreal_eq : μ.real (S i) = μ.real (S ⟨0, by omega⟩) := by
      simp [Measure.real_def, hμeq]
    simpa [S, r] using hreal_eq
  let c : ℝ := 1 - Real.exp (-theta)
  have hexp_neg_lt_one : Real.exp (-theta) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    linarith
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    linarith [Real.exp_pos (-theta)]
  have h_ind_int : ∀ i : Fin N,
      Integrable ((S i).indicator (fun _ => (1 : ℝ))) μ := by
    intro i
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator (hS_meas i)
  have h_expX_eq : ∀ i : Fin N,
      (fun ω => Real.exp (-theta * X i ω)) =
        fun ω => (1 : ℝ) +
          (Real.exp (-theta) - 1) * (S i).indicator (fun _ => (1 : ℝ)) ω := by
    intro i
    funext ω
    by_cases hω : ω ∈ S i <;> simp [X, hω, Set.indicator]
  have h_ind_const_integral : ∀ i : Fin N,
      ∫ ω, (S i).indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (S i) := by
    intro i
    simpa using (MeasureTheory.integral_indicator_const (μ := μ) (e := (1 : ℝ)) (hS_meas i))
  have hIntXi : ∀ i : Fin N, Integrable (fun ω => Real.exp (-theta * X i ω)) μ := by
    intro i
    rw [h_expX_eq i]
    exact (MeasureTheory.integrable_const (1 : ℝ)).add
      ((h_ind_int i).const_mul (Real.exp (-theta) - 1))
  have h_int_Xi : ∀ i : Fin N,
      ∫ ω, Real.exp (-theta * X i ω) ∂μ = 1 - r * c := by
    intro i
    rw [h_expX_eq i]
    have hc_int : Integrable
        (fun ω => (Real.exp (-theta) - 1) *
          (S i).indicator (fun _ => (1 : ℝ)) ω) μ :=
      (h_ind_int i).const_mul (Real.exp (-theta) - 1)
    calc ∫ ω, ((1 : ℝ) + (Real.exp (-theta) - 1) *
          (S i).indicator (fun _ => (1 : ℝ)) ω) ∂μ
        = ∫ ω, (1 : ℝ) ∂μ +
            ∫ ω, (Real.exp (-theta) - 1) *
              (S i).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
            rw [MeasureTheory.integral_add (MeasureTheory.integrable_const (1 : ℝ)) hc_int]
      _ = 1 + (Real.exp (-theta) - 1) * μ.real (S i) := by
            rw [MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
              h_ind_const_integral i]
            simp
      _ = 1 - r * c := by
            rw [hS_real_i i]
            dsimp [c]
            ring
  have h_expB_prod : ∀ ω, Real.exp (-theta * B ω) =
      ∏ i : Fin N, Real.exp (-theta * X i ω) := by
    intro ω
    dsimp [B]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
  have h_prod_integral :
      ∫ ω, (∏ i : Fin N, Real.exp (-theta * X i ω)) ∂μ =
        ∏ i : Fin N, ∫ ω, Real.exp (-theta * X i ω) ∂μ := by
    have h := hX_indep.integral_prod_comp
      (f := fun (_ : Fin N) (x : ℝ) => Real.exp (-theta * x))
      (by intro i; exact (hX_meas i).aemeasurable)
      (by
        intro i
        have hcont : Continuous (fun x : ℝ => Real.exp (-theta * x)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        exact hcont.aestronglyMeasurable)
    simpa [Function.comp_def] using h
  have h_int_expB : ∫ ω, Real.exp (-theta * B ω) ∂μ = (1 - r * c) ^ N := by
    rw [show (fun ω => Real.exp (-theta * B ω)) =
        fun ω => ∏ i : Fin N, Real.exp (-theta * X i ω) from funext h_expB_prod]
    rw [h_prod_integral]
    calc ∏ i : Fin N, ∫ ω, Real.exp (-theta * X i ω) ∂μ
        = ∏ _i : Fin N, (1 - r * c) := by
          apply Finset.prod_congr rfl
          intro i _
          exact h_int_Xi i
      _ = (1 - r * c) ^ N := by simp
  have hIntExpB : Integrable (fun ω => Real.exp (theta * (-B ω))) μ := by
    have hsum : Integrable
        (fun ω => Real.exp ((-theta) * ∑ i : Fin N, X i ω)) μ := by
      have hraw := hX_indep.integrable_exp_mul_sum (t := -theta) hX_meas
        (s := Finset.univ) (by intro i _; exact hIntXi i)
      simpa [Finset.sum_apply] using hraw
    have hEq : (fun ω => Real.exp (theta * (-B ω))) =
        fun ω => Real.exp ((-theta) * ∑ i : Fin N, X i ω) := by
      funext ω
      congr 1
      dsimp [B]
      ring
    rw [hEq]
    exact hsum
  have hr_pos : 0 < r := lt_of_lt_of_le hp_pos hpr
  have h_q0_pos : 0 < 1 - r * c := by
    have hEq : 1 - r * c = (1 - r) + r * Real.exp (-theta) := by
      dsimp [c]
      ring
    rw [hEq]
    have h1 : 0 ≤ 1 - r := by linarith
    have h2 : 0 < r * Real.exp (-theta) := mul_pos hr_pos (Real.exp_pos _)
    linarith
  have h_q0_le_u : 1 - r * c ≤ 1 - p * c := by
    have hpc_le_rc : p * c ≤ r * c := mul_le_mul_of_nonneg_right hpr hc_nonneg
    linarith
  have h_u_pos : 0 < 1 - p * c := lt_of_lt_of_le h_q0_pos h_q0_le_u
  have h_log_u : Real.log (1 - p * c) ≤ -(p * c) := by
    have h := Real.log_le_sub_one_of_pos h_u_pos
    linarith
  have h_q0_exp : (1 - r * c) ^ N ≤ Real.exp (-((N : ℝ) * p * c)) := by
    have hpow : (1 - r * c) ^ N ≤ (1 - p * c) ^ N :=
      pow_le_pow_left₀ (le_of_lt h_q0_pos) h_q0_le_u N
    have hu_pow : (1 - p * c) ^ N =
        Real.exp ((N : ℝ) * Real.log (1 - p * c)) := by
      calc (1 - p * c) ^ N = (Real.exp (Real.log (1 - p * c))) ^ N := by
            rw [Real.exp_log h_u_pos]
        _ = Real.exp ((N : ℝ) * Real.log (1 - p * c)) := by
            rw [Real.exp_nat_mul]
    calc (1 - r * c) ^ N ≤ (1 - p * c) ^ N := hpow
      _ = Real.exp ((N : ℝ) * Real.log (1 - p * c)) := hu_pow
      _ ≤ Real.exp (-((N : ℝ) * p * c)) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left h_log_u (le_of_lt hNreal_pos)
            nlinarith
  have h_int_expNegB : ∫ ω, Real.exp (-(theta * B ω)) ∂μ = (1 - r * c) ^ N := by
    simpa [neg_mul] using h_int_expB
  have hmarkov_enn : μ {ω : Ω | -t ≤ -B ω} ≤
      ENNReal.ofReal (Real.exp (theta * t) * (1 - r * c) ^ N) := by
    have hraw := Statlib.StatFoundation.Concentration.MomentType.cramer_chernoff
      μ (fun ω => -B ω) (-t) theta htheta_pos hIntExpB
    simpa [h_int_expNegB] using hraw
  have h_q0_pow_pos : 0 < (1 - r * c) ^ N := pow_pos h_q0_pos N
  have hR_pos : 0 < Real.exp (theta * t) * (1 - r * c) ^ N :=
    mul_pos (Real.exp_pos _) h_q0_pow_pos
  have hmarkov_real : μ.real {ω : Ω | -t ≤ -B ω} ≤
      Real.exp (theta * t) * (1 - r * c) ^ N := by
    have hto := ENNReal.toReal_mono (a := μ {ω : Ω | -t ≤ -B ω})
      (b := ENNReal.ofReal (Real.exp (theta * t) * (1 - r * c) ^ N))
      (by simp) hmarkov_enn
    simpa [Measure.real_def, ENNReal.toReal_ofReal (le_of_lt hR_pos)] using hto
  have h_subset_neg : {ω : Ω | B ω < t} ⊆ {ω : Ω | -t ≤ -B ω} := by
    intro ω hω
    change B ω < t at hω
    change -t ≤ -B ω
    linarith
  have h_event_le_R : μ.real {ω : Ω | B ω < t} ≤
      Real.exp (theta * t) * (1 - r * c) ^ N :=
    le_trans (MeasureTheory.measureReal_mono h_subset_neg) hmarkov_real
  have h_rhs_exp : Real.exp (theta * t) * (1 - r * c) ^ N ≤
      Real.exp (theta * t - (N : ℝ) * p * c) := by
    have := mul_le_mul_of_nonneg_left h_q0_exp (le_of_lt (Real.exp_pos (theta * t)))
    have hEqExp : Real.exp (theta * t) * Real.exp (-((N : ℝ) * p * c)) =
        Real.exp (theta * t - (N : ℝ) * p * c) := by
      rw [← Real.exp_add]
      ring_nf
    rwa [hEqExp] at this
  have h_event_le_exp : μ.real {ω : Ω | B ω < t} ≤
      Real.exp (theta * t - (N : ℝ) * p * c) :=
    le_trans h_event_le_R h_rhs_exp
  have hratio_pos : 0 < ((N : ℝ) * p) / t := div_pos hNp_pos ht_pos
  have hexp_neg_theta : Real.exp (-theta) = t / ((N : ℝ) * p) := by
    dsimp [theta]
    rw [Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  have hNp_mul_c : ((N : ℝ) * p) * c = (N : ℝ) * p - t := by
    dsimp [c]
    rw [hexp_neg_theta]
    field_simp [ne_of_gt hNp_pos]
  let s' : ℝ := t / ((N : ℝ) * tau)
  let h1fun : ℝ → ℝ := fun s => (3 : ℝ) / 2 - s + s * Real.log (2 * s / 3)
  have harg_s' : 2 * s' / 3 = t / ((N : ℝ) * p) := by
    dsimp [s']
    rw [hp_def]
    field_simp [ne_of_gt hNtau_pos, ne_of_gt hNreal_pos]
  have hlog_s' : Real.log (2 * s' / 3) = -theta := by
    rw [harg_s']
    dsimp [theta]
    rw [show t / ((N : ℝ) * p) = (((N : ℝ) * p) / t)⁻¹ by
      rw [inv_div], Real.log_inv]
  have h_exp_alg : theta * t - (N : ℝ) * p * c =
      -((N : ℝ) * tau) * h1fun s' := by
    rw [hNp_mul_c]
    dsimp [h1fun, s']
    rw [show Real.log (2 * (t / ((N : ℝ) * tau)) / 3) = -theta from by
      simpa [s'] using hlog_s']
    have hNp_eq : (N : ℝ) * p = (3 : ℝ) / 2 * ((N : ℝ) * tau) := by
      rw [hp_def]
      ring
    rw [hNp_eq]
    have hAne : (N : ℝ) * tau ≠ 0 := ne_of_gt hNtau_pos
    field_simp [hAne]
    ring
  have hlog_quad : ∀ x : ℝ, 0 < x → x ≤ 1 → (x - x⁻¹) / 2 ≤ Real.log x := by
    intro x hx hxle
    let f : ℝ → ℝ := fun t => Real.log t - (t - t⁻¹) / 2
    have hcont : ContinuousOn f (Set.Ioi 0) := by
      have hlog_cont : ContinuousOn Real.log (Set.Ioi 0) :=
        Real.continuousOn_log.mono (by intro t ht; exact ne_of_gt ht)
      have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Ioi 0) :=
        continuousOn_inv₀.mono (by intro t ht; exact ne_of_gt ht)
      have hlin_cont : ContinuousOn (fun t : ℝ => t - t⁻¹) (Set.Ioi 0) :=
        continuousOn_id.sub hinv_cont
      simpa [f] using hlog_cont.sub (hlin_cont.div_const 2)
    have hdiff : DifferentiableOn ℝ f (interior (Set.Ioi 0)) := by
      have hdiff0 : DifferentiableOn ℝ f (Set.Ioi 0) := by
        have hlog_diff : DifferentiableOn ℝ Real.log (Set.Ioi 0) :=
          Real.differentiableOn_log.mono (by intro t ht; exact ne_of_gt ht)
        have hinv_diff : DifferentiableOn ℝ (fun t : ℝ => t⁻¹) (Set.Ioi 0) :=
          differentiableOn_id.inv (by intro t ht; exact ne_of_gt ht)
        have hlin_diff : DifferentiableOn ℝ (fun t : ℝ => t - t⁻¹) (Set.Ioi 0) :=
          differentiableOn_id.sub hinv_diff
        simpa [f] using hlog_diff.sub (hlin_diff.div_const 2)
      exact hdiff0.mono interior_subset
    have hderiv_nonpos : ∀ x ∈ interior (Set.Ioi 0), deriv f x ≤ 0 := by
      intro x hx
      have hxmem : x ∈ Set.Ioi 0 := interior_subset hx
      have hxpos : 0 < x := hxmem
      have hxne : x ≠ 0 := ne_of_gt hxpos
      change deriv (fun t : ℝ => Real.log t - (t - t⁻¹) / 2) x ≤ 0
      have hlog : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hxne
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x :=
        hasDerivAt_inv hxne
      have hid : HasDerivAt (fun t : ℝ => t) (1 : ℝ) x := hasDerivAt_id x
      have hlin : HasDerivAt (fun t : ℝ => t - t⁻¹) (1 - (-(x ^ 2)⁻¹)) x :=
        hid.sub hinv
      have hhalf : HasDerivAt (fun t : ℝ => (t - t⁻¹) / 2)
          ((1 - (-(x ^ 2)⁻¹)) / 2) x := hlin.div_const 2
      have hf : HasDerivAt (fun t : ℝ => Real.log t - (t - t⁻¹) / 2)
          (x⁻¹ - ((1 - (-(x ^ 2)⁻¹)) / 2)) x := hlog.sub hhalf
      rw [hf.deriv]
      have hEqD : x⁻¹ - ((1 - (-(x ^ 2)⁻¹)) / 2) =
          -((x - 1) ^ 2) / (2 * x ^ 2) := by
        field_simp [hxne]
        ring
      rw [hEqD, neg_div]
      apply neg_nonpos.mpr
      exact div_nonneg (sq_nonneg _) (by positivity)
    have hanti := antitoneOn_of_deriv_nonpos (D := Set.Ioi 0)
      (convex_Ioi 0) hcont hdiff hderiv_nonpos
    have hxmem : x ∈ Set.Ioi 0 := hx
    have h1mem : (1 : ℝ) ∈ Set.Ioi 0 := by norm_num
    have hle := hanti hxmem h1mem hxle
    have hf1 : f 1 = 0 := by simp [f]
    rw [hf1] at hle
    dsimp [f] at hle
    linarith
  have hs1_pos : 0 < s1 := by linarith
  have h1_lower : h1fun s1 ≥ (1 - lam) / 12 := by
    have hxpos : 0 < 2 * s1 / 3 := by positivity
    have hxle : 2 * s1 / 3 ≤ 1 := by linarith
    have hquad := hlog_quad (2 * s1 / 3) hxpos hxle
    have hinv_eq : (2 * s1 / 3)⁻¹ = 3 / (2 * s1) := by
      field_simp [ne_of_gt hs1_pos]
    have hmul := mul_le_mul_of_nonneg_left hquad (le_of_lt hs1_pos)
    rw [hinv_eq] at hmul
    have hquad_s : (3 : ℝ) / 4 - s1 + s1 ^ 2 / 3 ≤
        (3 : ℝ) / 2 - s1 + s1 * Real.log (2 * s1 / 3) := by
      have hleft : (3 : ℝ) / 4 - s1 + s1 ^ 2 / 3 =
          (3 : ℝ) / 2 - s1 +
            s1 * ((2 * s1 / 3 - 3 / (2 * s1)) / 2) := by
        field_simp [ne_of_gt hs1_pos]
        ring
      rw [hleft]
      linarith
    have hdesired : (1 - lam) / 12 ≤ (3 : ℝ) / 4 - s1 + s1 ^ 2 / 3 := by
      have hlam_eq : lam = 4 * (s1 - 1) := by
        dsimp [s1]
        ring
      rw [hlam_eq]
      nlinarith [sq_nonneg (s1 - 1)]
    dsimp [h1fun]
    linarith
  have hs'_eq : s' = s1 + 1 / ((N : ℝ) * tau) := by
    dsimp [s']
    rw [ht_eq]
    field_simp [ne_of_gt hNtau_pos]
  have hs'_pos : 0 < s' := by
    rw [hs'_eq]
    have hδ : 0 < 1 / ((N : ℝ) * tau) := one_div_pos.mpr hNtau_pos
    linarith
  let u : ℝ := s' / s1
  have hu_pos : 0 < u := div_pos hs'_pos hs1_pos
  have hs'_u : s' = s1 * u := by
    dsimp [u]
    field_simp [ne_of_gt hs1_pos]
  have h_one := Real.one_sub_inv_le_log_of_pos hu_pos
  have hmul_u := mul_le_mul_of_nonneg_left h_one (le_of_lt hu_pos)
  have hleft_u : u * (1 - u⁻¹) = u - 1 := by
    field_simp [ne_of_gt hu_pos]
  have hulog : u - 1 ≤ u * Real.log u := by
    rwa [hleft_u] at hmul_u
  have hBpos : 0 < 2 * s1 / 3 := by positivity
  have harg_eq_u : 2 * s' / 3 = (2 * s1 / 3) * u := by
    rw [hs'_u]
    ring
  have hlog_mul_u : Real.log (2 * s' / 3) =
      Real.log (2 * s1 / 3) + Real.log u := by
    rw [harg_eq_u, Real.log_mul (ne_of_gt hBpos) (ne_of_gt hu_pos)]
  have h_tangent : h1fun s' ≥ h1fun s1 + (s' - s1) * Real.log (2 * s1 / 3) := by
    have hterm : 0 ≤ s1 * (u * Real.log u - (u - 1)) :=
      mul_nonneg (le_of_lt hs1_pos) (by linarith)
    have hEqExpand : h1fun s' =
        h1fun s1 + (s' - s1) * Real.log (2 * s1 / 3) +
          s1 * (u * Real.log u - (u - 1)) := by
      dsimp [h1fun]
      rw [hlog_mul_u, hs'_u]
      ring
    rw [hEqExpand]
    linarith
  have hBge : ((3 : ℝ) / 2)⁻¹ ≤ 2 * s1 / 3 := by
    have hinv : ((3 : ℝ) / 2)⁻¹ = 2 / 3 := by norm_num
    rw [hinv]
    linarith
  have hlogB_ge : -Real.log ((3 : ℝ) / 2) ≤ Real.log (2 * s1 / 3) := by
    have hmono := Real.log_le_log (by positivity : 0 < ((3 : ℝ) / 2)⁻¹) hBge
    rw [Real.log_inv] at hmono
    exact hmono
  have h_step : h1fun s' ≥
      h1fun s1 - (1 / ((N : ℝ) * tau)) * Real.log ((3 : ℝ) / 2) := by
    have hδ : 0 ≤ s' - s1 := by
      rw [hs'_eq]
      have := one_div_pos.mpr hNtau_pos
      linarith
    have hmulδ := mul_le_mul_of_nonneg_left hlogB_ge hδ
    have h_tan2 := h_tangent
    have hδ_eq : s' - s1 = 1 / ((N : ℝ) * tau) := by
      rw [hs'_eq]
      ring
    rw [hδ_eq] at h_tan2 hmulδ
    linarith
  have h_fun_lower : h1fun s' ≥
      (1 - lam) / 12 - Real.log ((3 : ℝ) / 2) / ((N : ℝ) * tau) := by
    have hEqTerm : (1 / ((N : ℝ) * tau)) * Real.log ((3 : ℝ) / 2) =
        Real.log ((3 : ℝ) / 2) / ((N : ℝ) * tau) := by ring
    linarith
  have h_Ntau_fun : 8 * A0 * (N : ℝ) * q - Real.log ((3 : ℝ) / 2) ≤
      (N : ℝ) * tau * h1fun s' := by
    have hmul := mul_le_mul_of_nonneg_left h_fun_lower (le_of_lt hNtau_pos)
    have hsimp : ((N : ℝ) * tau) *
        ((1 - lam) / 12 - Real.log ((3 : ℝ) / 2) / ((N : ℝ) * tau)) =
        8 * A0 * (N : ℝ) * q - Real.log ((3 : ℝ) / 2) := by
      have hNtau_ne : (N : ℝ) * tau ≠ 0 := ne_of_gt hNtau_pos
      rw [mul_sub]
      have hfirst : (N : ℝ) * tau * ((1 - lam) / 12) =
          8 * A0 * (N : ℝ) * q := by
        rw [show (N : ℝ) * tau * ((1 - lam) / 12) =
            ((N : ℝ) * tau * (1 - lam)) / 12 by ring, hNtau_one_minus]
        ring
      have hsecond : (N : ℝ) * tau *
          (Real.log ((3 : ℝ) / 2) / ((N : ℝ) * tau)) = Real.log ((3 : ℝ) / 2) := by
        field_simp [hNtau_ne]
      rw [hfirst, hsecond]
    rwa [hsimp] at hmul
  have h_neg_exponent : -((N : ℝ) * tau * h1fun s') ≤
      -(8 * A0 * (N : ℝ) * q - Real.log ((3 : ℝ) / 2)) := by
    linarith
  have h_event_final_exp : μ.real {ω : Ω | B ω < t} ≤
      Real.exp (-(8 * A0 * (N : ℝ) * q) + Real.log ((3 : ℝ) / 2)) := by
    have h1 : μ.real {ω : Ω | B ω < t} ≤
        Real.exp (-((N : ℝ) * tau * h1fun s')) := by
      simpa [h_exp_alg] using h_event_le_exp
    have h2 : Real.exp (-((N : ℝ) * tau * h1fun s')) ≤
        Real.exp (-(8 * A0 * (N : ℝ) * q - Real.log ((3 : ℝ) / 2))) :=
      Real.exp_le_exp.mpr h_neg_exponent
    have h3 : Real.exp (-(8 * A0 * (N : ℝ) * q - Real.log ((3 : ℝ) / 2))) =
        Real.exp (-(8 * A0 * (N : ℝ) * q) + Real.log ((3 : ℝ) / 2)) := by
      congr 1
      ring
    linarith
  have h_event_set : {ω : Ω | B ω < t} =
      {ω : Ω | ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ) <
        ((8 * eta + 96 * A0 * q) + 2 * eta) * (N : ℝ) + 1} := by
    ext ω
    change B ω < t ↔ ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ) <
      ((8 * eta + 96 * A0 * q) + 2 * eta) * (N : ℝ) + 1
    rw [hB_eq ω]
  have h_final_le : μ.real
      {ω : Ω | ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ) <
        ((8 * eta + 96 * A0 * q) + 2 * eta) * (N : ℝ) + 1}
      ≤ ((3 : ℝ) / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
    rw [← h_event_set]
    have hExpEq : Real.exp (-(8 * A0 * (N : ℝ) * q) + Real.log ((3 : ℝ) / 2)) =
        ((3 : ℝ) / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)]
      ring
    have hBound := h_event_final_exp
    rw [hExpEq] at hBound
    exact hBound
  exact h_final_le
  /- @proof-region region.target-node.session.a695ecf8b1ba907e end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

