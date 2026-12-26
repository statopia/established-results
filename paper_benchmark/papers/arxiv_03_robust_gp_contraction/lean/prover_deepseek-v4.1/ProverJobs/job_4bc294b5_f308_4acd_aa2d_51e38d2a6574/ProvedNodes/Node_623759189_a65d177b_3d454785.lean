import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ProvedNodes.Node_2239340229_561075c9_7b22248e

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem one_coordinate_gaussian_likelihood_a65d177b : ∀ (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (f0 f : (Fin d → ℝ) → ℝ) (hf0 : Continuous f0) (hf : Continuous f)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
    (observationLaw P_X f sigma) ≪ (observationLaw P_X f0 sigma) ∧
    (∀ᵐ p ∂(observationLaw P_X f0 sigma),
      (Measure.rnDeriv (observationLaw P_X f sigma) (observationLaw P_X f0 sigma) p).toReal
        = Real.exp (((p.2 - f0 p.1) ^ 2 - (p.2 - f p.1) ^ 2) / (2 * sigma ^ 2))) ∧
    Integrable
      (fun p : (Fin d → ℝ) × ℝ =>
        ((Measure.rnDeriv (observationLaw P_X f sigma) (observationLaw P_X f0 sigma) p).toReal) ^ lam)
      (observationLaw P_X f0 sigma) ∧
    0 < ∫ p, ((Measure.rnDeriv (observationLaw P_X f sigma)
        (observationLaw P_X f0 sigma) p).toReal) ^ lam
        ∂(observationLaw P_X f0 sigma) ∧
    (∫ p, ((Measure.rnDeriv (observationLaw P_X f sigma)
        (observationLaw P_X f0 sigma) p).toReal) ^ lam
        ∂(observationLaw P_X f0 sigma)) ≤ 1 ∧
    (∫ p, ((Measure.rnDeriv (observationLaw P_X f sigma)
        (observationLaw P_X f0 sigma) p).toReal) ^ lam
        ∂(observationLaw P_X f0 sigma))
      = Real.exp
          (-(1 - lam) * renyiDivergence lam
            (observationLaw P_X f sigma) (observationLaw P_X f0 sigma)) := by
  /- @proof-region region.target-node.session.91938df6d0184eaa begin -/
  intro d P_X inst_PX sigma hsigma f0 f hf0 hf lam hlam_pos hlam_lt
  classical
  let P0 : Measure ((Fin d → ℝ) × ℝ) := observationLaw P_X f0 sigma
  let Pf : Measure ((Fin d → ℝ) × ℝ) := observationLaw P_X f sigma
  let u : (Fin d → ℝ) × ℝ → ℝ :=
    fun z => Real.exp (((z.2 - f0 z.1) ^ 2 - (z.2 - f z.1) ^ 2) / (2 * sigma ^ 2))
  haveI hfin0 : IsFiniteMeasure (observationLaw P_X f0 sigma) := by
    unfold observationLaw
    infer_instance
  haveI hfinf : IsFiniteMeasure (observationLaw P_X f sigma) := by
    unfold observationLaw
    infer_instance
  have hdep := observation_law_with_density_561075c9 d P_X sigma hsigma f0 f hf0 hf
  dsimp only at hdep
  rcases hdep with ⟨hu_cont, hu_meas, hu_pos, hu_with, hu_lint, hu_ac⟩
  have hmeas_enn : Measurable (fun z => ENNReal.ofReal (u z)) := by
    measurability
  have hrn_enn : (Measure.rnDeriv Pf P0) =ᵐ[P0] (fun z => ENNReal.ofReal (u z)) := by
    change (Measure.rnDeriv (observationLaw P_X f sigma) (observationLaw P_X f0 sigma))
      =ᵐ[observationLaw P_X f0 sigma] (fun z => ENNReal.ofReal (u z))
    rw [hu_with]
    simpa [u] using
      Measure.rnDeriv_withDensity (observationLaw P_X f0 sigma) hmeas_enn
  have hrn_real : ∀ᵐ z ∂P0, (Measure.rnDeriv Pf P0 z).toReal = u z := by
    filter_upwards [hrn_enn] with z hz
    rw [hz]
    exact ENNReal.toReal_ofReal (le_of_lt (hu_pos z))
  have hPf_univ : Pf Set.univ = 1 := by
    change (Measure.map (fun p : (Fin d → ℝ) × ℝ => (p.1, f p.1 + sigma * p.2))
      (P_X.prod (gaussianReal (0 : ℝ) (1 : ℝ≥0)))) Set.univ = 1
    rw [Measure.map_apply (by measurability) MeasurableSet.univ]
    simp
  have hmeas_lt : ∀ᵐ z ∂P0, ENNReal.ofReal (u z) < ⊤ := by
    filter_upwards with z
    simp
  have h_toReal : (fun z : (Fin d → ℝ) × ℝ => (ENNReal.ofReal (u z)).toReal) = u := by
    funext z
    exact ENNReal.toReal_ofReal (le_of_lt (hu_pos z))
  have hint_u : Integrable u P0 := by
    have hiff := (MeasureTheory.integrable_withDensity_iff
      (μ := P0) (f := fun z => ENNReal.ofReal (u z)) hmeas_enn hmeas_lt
      (g := fun _ : (Fin d → ℝ) × ℝ => (1 : ℝ))).mp ?_
    · simpa [one_mul, h_toReal] using hiff
    · simpa [P0, u, ← hu_with] using (integrable_const (μ := Pf) (1 : ℝ))
  have h_lintegral_u : ∫⁻ z, ENNReal.ofReal (u z) ∂P0 = 1 := by
    have h1 := hu_lint (fun _ => (1 : ENNReal)) measurable_const
    rw [lintegral_one, hPf_univ] at h1
    simpa [u, P0, one_mul] using h1.symm
  have h_int_u : ∫ z, u z ∂P0 = 1 := by
    have hnonneg : 0 ≤ᵐ[P0] u :=
      Filter.Eventually.of_forall fun z => le_of_lt (hu_pos z)
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u hnonneg
    have hof_one : ENNReal.ofReal (∫ z, u z ∂P0) = 1 := by
      rw [hof, h_lintegral_u]
    have hnonneg_int : 0 ≤ ∫ z, u z ∂P0 := integral_nonneg fun z => le_of_lt (hu_pos z)
    have h := congrArg ENNReal.toReal hof_one
    simpa [ENNReal.toReal_ofReal hnonneg_int] using h
  have h_affine : ∀ t : ℝ, 0 ≤ t → t ^ lam ≤ 1 - lam + lam * t := by
    intro t ht
    have hgeo := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := lam) (w₂ := 1 - lam) (p₁ := t) (p₂ := 1)
      (le_of_lt hlam_pos) (by linarith) ht zero_le_one (by ring)
    simpa [Real.one_rpow, mul_one, add_comm, add_left_comm, add_assoc] using hgeo
  have hP0_univ : P0 Set.univ = 1 := by
    change (Measure.map (fun p : (Fin d → ℝ) × ℝ => (p.1, f0 p.1 + sigma * p.2))
      (P_X.prod (gaussianReal (0 : ℝ) (1 : ℝ≥0)))) Set.univ = 1
    rw [Measure.map_apply (by measurability) MeasurableSet.univ]
    simp
  have hdom_int : Integrable (fun z : (Fin d → ℝ) × ℝ => 1 - lam + lam * u z) P0 := by
    exact (integrable_const (μ := P0) (1 - lam)).add (hint_u.const_mul lam)
  have hpow_int : Integrable (fun z => u z ^ lam) P0 := by
    refine MeasureTheory.Integrable.mono' hdom_int ?_ ?_
    · exact ((Real.continuous_rpow_const (le_of_lt hlam_pos)).measurable.comp hu_meas).aestronglyMeasurable
    · filter_upwards with z
      have hpos : 0 < u z ^ lam := Real.rpow_pos_of_pos (hu_pos z) lam
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      exact h_affine (u z) (le_of_lt (hu_pos z))
  have hrpow_eq :
      (fun z : (Fin d → ℝ) × ℝ => ((Measure.rnDeriv Pf P0 z).toReal) ^ lam)
        =ᵐ[P0] (fun z => u z ^ lam) := by
    filter_upwards [hrn_real] with z hz
    rw [hz]
  have h_int_pow_eq :
      ∫ z, ((Measure.rnDeriv Pf P0 z).toReal) ^ lam ∂P0 =
        ∫ z, u z ^ lam ∂P0 :=
    integral_congr_ae hrpow_eq
  have h_pos_u : 0 < ∫ z, u z ^ lam ∂P0 := by
    have hnonneg : 0 ≤ᵐ[P0] (fun z => u z ^ lam) :=
      Filter.Eventually.of_forall fun z => le_of_lt (Real.rpow_pos_of_pos (hu_pos z) lam)
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnonneg hpow_int]
    have hsupp : Function.support (fun z => u z ^ lam) = Set.univ := by
      ext z
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (Real.rpow_pos_of_pos (hu_pos z) lam)
    rw [hsupp, hP0_univ]
    simp
  have h_bound_u : ∫ z, u z ^ lam ∂P0 ≤ 1 := by
    have hae_le : (fun z : (Fin d → ℝ) × ℝ => u z ^ lam) ≤ᵐ[P0]
        (fun z => 1 - lam + lam * u z) :=
      Filter.Eventually.of_forall fun z => h_affine (u z) (le_of_lt (hu_pos z))
    have hmono := MeasureTheory.integral_mono_ae hpow_int hdom_int hae_le
    have h_int_dom : ∫ z, (1 - lam + lam * u z) ∂P0 = 1 := by
      have hc : Integrable (fun _ : (Fin d → ℝ) × ℝ => 1 - lam) P0 :=
        integrable_const (1 - lam)
      have hsl : Integrable (fun z : (Fin d → ℝ) × ℝ => lam * u z) P0 :=
        hint_u.const_mul lam
      have hreal : P0.real Set.univ = 1 := by
        simp [Measure.real, hP0_univ]
      calc
        ∫ z, (1 - lam + lam * u z) ∂P0
            = ∫ z, (1 - lam) ∂P0 + ∫ z, lam * u z ∂P0 :=
              MeasureTheory.integral_add hc hsl
        _ = P0.real Set.univ • (1 - lam) + lam * ∫ z, u z ∂P0 := by
              rw [MeasureTheory.integral_const, MeasureTheory.integral_const_mul]
        _ = 1 := by
              rw [hreal, h_int_u]
              simp
    exact hmono.trans_eq h_int_dom
  have hIpos : 0 < ∫ z, ((Measure.rnDeriv Pf P0 z).toReal) ^ lam ∂P0 := by
    rw [h_int_pow_eq]
    exact h_pos_u
  refine ⟨hu_ac, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [u] using hrn_real
  · exact hpow_int.congr hrpow_eq.symm
  · simpa [P0, Pf] using hIpos
  · rw [h_int_pow_eq]
    exact h_bound_u
  · have hrenyi :
        Real.exp
            (-(1 - lam) * renyiDivergence lam Pf P0)
          = ∫ z, ((Measure.rnDeriv Pf P0 z).toReal) ^ lam ∂P0 := by
      rw [renyiDivergence]
      have hne1 : lam - 1 ≠ 0 := by linarith
      have hne2 : 1 - lam ≠ 0 := by linarith
      have hcoef :
          -(1 - lam) *
              ((lam - 1)⁻¹ * Real.log (∫ z, ((Measure.rnDeriv Pf P0 z).toReal) ^ lam ∂P0))
            = Real.log (∫ z, ((Measure.rnDeriv Pf P0 z).toReal) ^ lam ∂P0) := by
        field_simp [hne1, hne2]
        ring
      rw [hcoef]
      exact Real.exp_log hIpos
    simpa [P0, Pf] using hrenyi.symm
  /- @proof-region region.target-node.session.91938df6d0184eaa end -/

end

end Statlib.Imported

