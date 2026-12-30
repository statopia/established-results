import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem gaussian_trade_off_endpoint_values_f3cf5934 : ∀ (mu : ℝ) (hmu : 0 ≤ mu),
    tradeOff (ProbabilityTheory.gaussianReal 0 1)
        (ProbabilityTheory.gaussianReal mu 1) 0 = 1 ∧
      tradeOff (ProbabilityTheory.gaussianReal 0 1)
        (ProbabilityTheory.gaussianReal mu 1) 1 = 0 := by
  /- @proof-region region.target-node.session.82527705d58f86ab begin -/
  intro mu hmu
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let Q : Measure ℝ := ProbabilityTheory.gaussianReal mu 1
  haveI : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  haveI : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  change tradeOff P Q 0 = 1 ∧ tradeOff P Q 1 = 0
  constructor
  · let S : Set ℝ :=
      {y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∫ x, φ x ∂P) ≤ (0 : ℝ) ∧ y = 1 - ∫ x, φ x ∂Q}
    change sInf S = 1
    have hmem1 : (1 : ℝ) ∈ S := by
      dsimp [S]
      refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
      · intro x
        norm_num
      · simp [MeasureTheory.integral_zero]
      · simp [MeasureTheory.integral_zero]
    have hall : ∀ y ∈ S, y = 1 := by
      intro y hy
      dsimp [S] at hy
      rcases hy with ⟨φ, hφ_meas, hφ_bd, hφ_int_le, rfl⟩
      have hφ_nonneg_ae_P : (fun _ : ℝ => (0 : ℝ)) ≤ᶠ[ae P] φ :=
        Filter.Eventually.of_forall (fun x => (hφ_bd x).1)
      have hφ_norm_bound_P : ∀ᵐ x ∂P, ‖φ x‖ ≤ 1 := by
        refine Filter.Eventually.of_forall (fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd x).1]
        exact (hφ_bd x).2
      have hφ_integrable_P : Integrable φ P :=
        MeasureTheory.Integrable.of_bound hφ_meas.aestronglyMeasurable 1 hφ_norm_bound_P
      have hφ_integral_nonneg_P : 0 ≤ ∫ x, φ x ∂P :=
        MeasureTheory.integral_nonneg_of_ae hφ_nonneg_ae_P
      have hφ_integral_zero_P : ∫ x, φ x ∂P = 0 :=
        le_antisymm hφ_int_le hφ_integral_nonneg_P
      have hφ_ae_zero_P : φ =ᵐ[P] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hφ_nonneg_ae_P hφ_integrable_P).mp
          hφ_integral_zero_P
      have hQP : Q ≪ P := by
        dsimp [Q, P]
        exact (ProbabilityTheory.gaussianReal_absolutelyContinuous mu
          (by norm_num : (1 : NNReal) ≠ 0)).trans
            (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0
              (by norm_num : (1 : NNReal) ≠ 0))
      have hφ_ae_zero_Q : φ =ᵐ[Q] 0 :=
        MeasureTheory.Measure.AbsolutelyContinuous.ae_eq hQP hφ_ae_zero_P
      have hφ_integral_zero_Q : ∫ x, φ x ∂Q = 0 := by
        simpa using MeasureTheory.integral_congr_ae hφ_ae_zero_Q
      rw [hφ_integral_zero_Q]
      norm_num
    have hge : ∀ y ∈ S, (1 : ℝ) ≤ y := by
      intro y hy
      rw [hall y hy]
    have hle_sInf : sInf S ≤ (1 : ℝ) :=
      csInf_le ⟨1, hge⟩ hmem1
    have hge_sInf : (1 : ℝ) ≤ sInf S :=
      le_csInf ⟨1, hmem1⟩ hge
    exact le_antisymm hle_sInf hge_sInf
  · let S : Set ℝ :=
      {y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∫ x, φ x ∂P) ≤ (1 : ℝ) ∧ y = 1 - ∫ x, φ x ∂Q}
    change sInf S = 0
    have hmem0 : (0 : ℝ) ∈ S := by
      dsimp [S]
      refine ⟨fun _ => 1, measurable_const, ?_, ?_, ?_⟩
      · intro x
        norm_num
      · rw [MeasureTheory.integral_const]
        have hPuniv : P.real Set.univ = 1 := MeasureTheory.measureReal_univ_eq_one
        simp [hPuniv]
      · rw [MeasureTheory.integral_const]
        have hQuniv : Q.real Set.univ = 1 := MeasureTheory.measureReal_univ_eq_one
        simp [hQuniv]
    have hnonneg : ∀ y ∈ S, (0 : ℝ) ≤ y := by
      intro y hy
      dsimp [S] at hy
      rcases hy with ⟨φ, hφ_meas, hφ_bd, hφ_feas, rfl⟩
      have hφ_nonneg_ae_Q : (fun _ : ℝ => (0 : ℝ)) ≤ᶠ[ae Q] φ :=
        Filter.Eventually.of_forall (fun x => (hφ_bd x).1)
      have hφ_norm_bound_Q : ∀ᵐ x ∂Q, ‖φ x‖ ≤ 1 := by
        refine Filter.Eventually.of_forall (fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd x).1]
        exact (hφ_bd x).2
      have hφ_integrable_Q : Integrable φ Q :=
        MeasureTheory.Integrable.of_bound hφ_meas.aestronglyMeasurable 1 hφ_norm_bound_Q
      have hφ_integral_le_one_Q : ∫ x, φ x ∂Q ≤ 1 := by
        have hmono : ∫ x, φ x ∂Q ≤ ∫ x, (1 : ℝ) ∂Q :=
          MeasureTheory.integral_mono hφ_integrable_Q
            (MeasureTheory.integrable_const (μ := Q) (1 : ℝ))
            (fun x => (hφ_bd x).2)
        calc
          ∫ x, φ x ∂Q ≤ ∫ x, (1 : ℝ) ∂Q := hmono
          _ = 1 := by
            rw [MeasureTheory.integral_const]
            have hQuniv : Q.real Set.univ = 1 := MeasureTheory.measureReal_univ_eq_one
            simp [hQuniv]
      exact sub_nonneg.mpr hφ_integral_le_one_Q
    have hle_sInf : sInf S ≤ (0 : ℝ) :=
      csInf_le ⟨0, hnonneg⟩ hmem0
    have hge_sInf : (0 : ℝ) ≤ sInf S :=
      le_csInf ⟨0, hmem0⟩ hnonneg
    exact le_antisymm hle_sInf hge_sInf
  /- @proof-region region.target-node.session.82527705d58f86ab end -/

end Statlib.Imported

