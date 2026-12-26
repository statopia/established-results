import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_1639128788_a1db11d5_54f4ea86
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_2633407888_8a8d8e90_c4b8bc2d
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_3525751280_d5617fe1_31cbf2de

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
theorem first_half_trim_event_tail_784cef9d : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 ≤ N)
    (Z : Fin N → Ω → ℝ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (hZ_ident : ∀ i j : Fin N,
      ProbabilityTheory.IdentDistrib (Z i) (Z j) μ μ)
    (hZ_mean : ∀ i, Integrable (Z i) μ ∧ (∫ ω, Z i ω ∂μ) = 0)
    (V0 : ℝ) (hV0 : 0 < V0)
    (hZ_second : ∀ i,
      Integrable (fun ω => (Z i ω) ^ 2) μ ∧
        (∫ ω, (Z i ω) ^ 2 ∂μ) ≤ V0)
    (q eta A0 : ℝ)
    (hq_pos : 0 < q) (hq_le : q ≤ (1 : ℝ) / 36)
    (heta_nonneg : 0 ≤ eta) (heta_le : eta ≤ q / (10 : ℝ) ^ 8)
    (hA0_pos : 0 < A0) (hA0_le : A0 ≤ (1 : ℝ) / 192)
    (hlog : Real.log 4 < 8 * A0 * (N : ℝ) * q),
    (let tau : ℝ := 8 * eta + 96 * A0 * q;
     let pval : ℝ := (3 / 2) * tau;
     let ell : ℝ := 2 * Real.sqrt (V0 / tau);
     ∃ v : ℝ,
       pval ≤ μ.real {ω : Ω | v ≤ Z ⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩ ω} ∧
       μ.real {ω : Ω | v < Z ⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩ ω} ≤ pval ∧
       -ell ≤ v ∧
       (let E1 : Set Ω :=
          {ω : Ω |
            ((Finset.univ.filter (fun i : Fin N =>
              v ≤ Z i ω)).card : ℝ) ≥
                (tau + 2 * eta) * (N : ℝ) + 1};
        let E2 : Set Ω :=
          {ω : Ω |
            ((Finset.univ.filter (fun i : Fin N =>
              Z i ω < -ell)).card : ℝ) ≤
                (Nat.ceil (tau * (N : ℝ)) : ℝ) - 1 - 2 * (N : ℝ) * eta};
        MeasurableSet E1 ∧ MeasurableSet E2 ∧
          μ.real ((E1 ∩ E2)ᶜ) ≤
            (5 / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)))) := by
  /- @proof-region region.target-node.session.521c3dbdeb1e94c6 begin -/
  intro Ω _ μ _ N hN Z hZ_meas hZ_indep hZ_ident hZ_mean V0 hV0 hZ_second
    q eta A0 hq_pos hq_le heta_nonneg heta_le hA0_pos hA0_le hlog
  dsimp only
  classical
  let tau : ℝ := 8 * eta + 96 * A0 * q
  let pval : ℝ := (3 / 2) * tau
  let ell : ℝ := 2 * Real.sqrt (V0 / tau)
  have htau_pos : 0 < tau := by
    dsimp [tau]
    have hA0q_pos : 0 < A0 * q := mul_pos hA0_pos hq_pos
    nlinarith
  have htau_le_q : tau ≤ ((8 : ℝ) / (10 : ℝ) ^ 8 + (1 : ℝ) / 2) * q := by
    dsimp [tau]
    have heta_le' : 8 * eta ≤ 8 * (q / (10 : ℝ) ^ 8) := by
      nlinarith [heta_le]
    have hA0q_le : A0 * q ≤ ((1 : ℝ) / 192) * q :=
      mul_le_mul_of_nonneg_right hA0_le (le_of_lt hq_pos)
    have hA0q_le' : 96 * (A0 * q) ≤ 96 * (((1 : ℝ) / 192) * q) := by
      nlinarith
    nlinarith
  have htau_lt : (7 / 4) * tau < 1 := by
    have hcoef_pos : 0 ≤ (7 / 4) * ((8 : ℝ) / (10 : ℝ) ^ 8 + (1 : ℝ) / 2) := by
      norm_num
    have h1 : (7 / 4) * tau ≤
        (7 / 4) * (((8 : ℝ) / (10 : ℝ) ^ 8 + (1 : ℝ) / 2) * q) := by
      gcongr
    have h2 : (7 / 4) * (((8 : ℝ) / (10 : ℝ) ^ 8 + (1 : ℝ) / 2) * q) ≤
        (7 / 4) * (((8 : ℝ) / (10 : ℝ) ^ 8 + (1 : ℝ) / 2) * ((1 : ℝ) / 36)) := by
      have hcoef_nonneg : 0 ≤ (7 / 4) * ((8 : ℝ) / (10 : ℝ) ^ 8 + (1 : ℝ) / 2) := hcoef_pos
      gcongr
    have h3 : (7 / 4) * (((8 : ℝ) / (10 : ℝ) ^ 8 + (1 : ℝ) / 2) * ((1 : ℝ) / 36)) < 1 := by
      norm_num
    linarith
  let i0 : Fin N := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hN⟩
  have hv_ex := quantile_level_existence_and_lower_bound_d5617fe1
    μ (Z i0) (hZ_meas i0) (hZ_mean i0).1 (hZ_mean i0).2
    (hZ_second i0).1 V0 hV0 (hZ_second i0).2
    tau pval ell htau_pos rfl rfl htau_lt
  rcases hv_ex with ⟨v, hv1, hv2, hv3⟩
  let E1 : Set Ω :=
    {ω : Ω |
      ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ) ≥
        (tau + 2 * eta) * (N : ℝ) + 1}
  let E2 : Set Ω :=
    {ω : Ω |
      ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ) ≤
        (Nat.ceil (tau * (N : ℝ)) : ℝ) - 1 - 2 * (N : ℝ) * eta}
  have hCard1_meas :
      Measurable (fun ω : Ω =>
        ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ)) := by
    have hterm : ∀ i : Fin N,
        Measurable (fun ω : Ω => if v ≤ Z i ω then (1 : ℝ) else 0) := by
      intro i
      have hA : MeasurableSet {ω : Ω | v ≤ Z i ω} :=
        measurableSet_le (f := fun _ : Ω => v) (g := Z i) measurable_const (hZ_meas i)
      have hid := (measurable_const : Measurable (fun _ : Ω => (1 : ℝ))).indicator hA
      simpa [Set.indicator] using hid
    have hsum : Measurable (fun ω : Ω =>
        ∑ i : Fin N, (if v ≤ Z i ω then (1 : ℝ) else 0)) :=
      Finset.measurable_sum Finset.univ (fun i _ => hterm i)
    convert hsum using 1
    funext ω
    rw [Finset.card_filter]
    push_cast
    rfl
  have hE1_meas : MeasurableSet E1 := by
    apply measurableSet_le
      (f := fun _ : Ω => (tau + 2 * eta) * (N : ℝ) + 1)
      (g := fun ω : Ω =>
        ((Finset.univ.filter (fun i : Fin N => v ≤ Z i ω)).card : ℝ))
    · exact measurable_const
    · exact hCard1_meas
  have hell_pos : 0 < ell := by
    dsimp [ell]
    have hdiv_pos : 0 < V0 / tau := div_pos hV0 htau_pos
    positivity
  have hdiv_pos : 0 < V0 / tau := div_pos hV0 htau_pos
  have hX2_nonneg : 0 ≤ᶠ[ae μ] fun ω : Ω => (Z i0 ω) ^ 2 := by
    filter_upwards with ω
    exact sq_nonneg _
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω : Ω => (Z i0 ω) ^ 2) hX2_nonneg (hZ_second i0).1 (ell ^ 2)
  have hsub : {ω : Ω | Z i0 ω < -ell} ⊆
      {ω : Ω | ell ^ 2 ≤ (Z i0 ω) ^ 2} := by
    intro ω hω
    have hzlt : Z i0 ω < -ell := hω
    have h1 : Z i0 ω + ell < 0 := by linarith
    have h2 : Z i0 ω - ell < 0 := by linarith
    have hpos : 0 < (Z i0 ω - ell) * (Z i0 ω + ell) :=
      mul_pos_of_neg_of_neg h2 h1
    have hprod_eq : (Z i0 ω - ell) * (Z i0 ω + ell) = (Z i0 ω) ^ 2 - ell ^ 2 := by ring
    have hsqdiff : 0 < (Z i0 ω) ^ 2 - ell ^ 2 := by
      rw [← hprod_eq]
      exact hpos
    change ell ^ 2 ≤ (Z i0 ω) ^ 2
    exact le_of_lt (sub_pos.mp hsqdiff)
  have hmono : μ.real {ω : Ω | Z i0 ω < -ell} ≤
      μ.real {ω : Ω | ell ^ 2 ≤ (Z i0 ω) ^ 2} :=
    MeasureTheory.measureReal_mono hsub
  have hell_sq : ell ^ 2 = 4 * (V0 / tau) := by
    dsimp [ell]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hdiv_pos)]
    norm_num
  have hscaled : ell ^ 2 * (tau / 4) = V0 := by
    rw [hell_sq]
    rw [show 4 * (V0 / tau) * (tau / 4) = (V0 / tau) * tau by ring]
    exact div_mul_cancel₀ V0 (ne_of_gt htau_pos)
  have hell_bound : μ.real {ω : Ω | Z i0 ω < -ell} ≤ tau / 4 := by
    apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hell_pos)).mp
    calc
      ell ^ 2 * μ.real {ω : Ω | Z i0 ω < -ell}
          ≤ ell ^ 2 * μ.real {ω : Ω | ell ^ 2 ≤ (Z i0 ω) ^ 2} := by
            exact mul_le_mul_of_nonneg_left hmono (le_of_lt (sq_pos_of_pos hell_pos))
      _ ≤ ∫ ω : Ω, (Z i0 ω) ^ 2 ∂μ := hmark
      _ ≤ V0 := (hZ_second i0).2
      _ = ell ^ 2 * (tau / 4) := hscaled.symm
  have hE2 := first_half_e2_complement_tail_8a8d8e90
    μ N hN Z hZ_meas hZ_indep hZ_ident q eta A0
    hq_pos hq_le heta_nonneg heta_le hA0_pos hA0_le hlog ell
    (by simpa [tau, i0] using hell_bound)
  have hE1_bound := first_half_e1_complement_tail_a1db11d5
    μ N hN Z hZ_meas hZ_indep (fun i => hZ_ident i i0)
    q eta A0 hq_pos hq_le heta_nonneg heta_le hA0_pos hA0_le hlog v
    (by simpa [tau, pval, i0] using hv1)
  have hE2_meas : MeasurableSet E2 := by
    have hset : E2 = {ω : Ω |
        ((Finset.univ.filter (fun i : Fin N => Z i ω < -ell)).card : ℝ) >
          (Nat.ceil (tau * (N : ℝ)) : ℝ) - 1 - 2 * (N : ℝ) * eta}ᶜ := by
      ext ω
      simp [E2, not_lt, tau]
    rw [hset]
    simpa [tau] using hE2.1.compl
  have hE1c : μ.real E1ᶜ ≤ ((3 : ℝ) / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
    simpa [E1, Set.compl_setOf, not_le, tau] using hE1_bound
  have hE2c : μ.real E2ᶜ ≤ Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
    simpa [E2, Set.compl_setOf, not_le, tau] using hE2.2
  have hfinal : μ.real (E1 ∩ E2)ᶜ ≤
      (5 / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by
    calc
      μ.real (E1 ∩ E2)ᶜ = μ.real (E1ᶜ ∪ E2ᶜ) := by rw [Set.compl_inter]
      _ ≤ μ.real E1ᶜ + μ.real E2ᶜ := MeasureTheory.measureReal_union_le _ _
      _ ≤ ((3 : ℝ) / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) +
          Real.exp (-(8 * A0 * (N : ℝ) * q)) := add_le_add hE1c hE2c
      _ = (5 / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q)) := by ring
  refine ⟨v, hv1, hv2, hv3, ?_⟩
  change MeasurableSet E1 ∧ MeasurableSet E2 ∧
    μ.real (E1 ∩ E2)ᶜ ≤ (5 / 2) * Real.exp (-(8 * A0 * (N : ℝ) * q))
  exact ⟨hE1_meas, hE2_meas, hfinal⟩
  /- @proof-region region.target-node.session.521c3dbdeb1e94c6 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

