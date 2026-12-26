import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1669497056_09331ccc_34c46d7f

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_vector_cond_exp_linear_regression_8137b00e : ∀ (d : ℕ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pos : Matrix.PosDef Sigma)
    (tau : ℝ)
    (htau : 0 < tau),
    ∀ᵐ p ∂(jointMeasure Sigma
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d)
        ((tau ^ 2 : ℝ) • Sigma))),
      condExp (posteriorSigma d)
        (jointMeasure Sigma
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d)
            ((tau ^ 2 : ℝ) • Sigma)))
        (fun q : Vec d × Vec d => q.1) p
      = (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2) := by
  /- @proof-region region.target-node.session.80719e42123c6661 begin -/
  intro d Sigma hSigma_symm hSigma_pos tau htau
  have hden_pos : 0 < 1 + tau ^ 2 := by positivity
  have hden_ne : 1 + tau ^ 2 ≠ 0 := ne_of_gt hden_pos
  let alpha : ℝ := tau ^ 2 / (1 + tau ^ 2)
  let mu : Measure (Vec d × Vec d) :=
    jointMeasure Sigma
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) ((tau ^ 2 : ℝ) • Sigma))
  let S : Vec d × Vec d → Vec d := fun p => p.1 + p.2
  let R : Vec d × Vec d → Vec d := fun p => p.1 - alpha • (p.1 + p.2)
  rcases gaussian_residual_independent_of_sum_09331ccc d Sigma hSigma_symm hSigma_pos tau htau with
    ⟨hR_int, hR_mean, hRS_indep⟩
  have halpha_pos : 0 < alpha := by
    change 0 < tau ^ 2 / (1 + tau ^ 2)
    exact div_pos (by positivity) hden_pos
  have htau2_pos : 0 < tau ^ 2 := by positivity
  have hA_pos : ((tau ^ 2 : ℝ) • Sigma).PosDef := hSigma_pos.smul htau2_pos
  have hA_symm : ((tau ^ 2 : ℝ) • Sigma).transpose = (tau ^ 2 : ℝ) • Sigma := by
    rw [Matrix.transpose_smul, hSigma_symm]
  have hA_sym_matrix :
      ((1 / 2 : ℝ) • (((tau ^ 2 : ℝ) • Sigma) + ((tau ^ 2 : ℝ) • Sigma).transpose))
        = (tau ^ 2 : ℝ) • Sigma := by
    rw [hA_symm]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hA_psd :
      ((1 / 2 : ℝ) • (((tau ^ 2 : ℝ) • Sigma) + ((tau ^ 2 : ℝ) • Sigma).transpose)).PosSemidef := by
    rw [hA_sym_matrix]
    exact hA_pos.posSemidef
  have hπ_int :
      Integrable (fun x : Vec d => x)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2 : ℝ) • Sigma)) := by
    have hbase :
        Integrable (fun x : Vec d => x)
          (Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 (1 : NNReal))) := by
      simpa [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi] using
        Statlib.StatFoundation.RandomVariable.Gaussian.integrable_id_standardPi d
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hA_psd]
    let L : Vec d →L[ℝ] Vec d :=
      (Matrix.mulVecLin hA_psd.sqrt).toContinuousLinearMap
    have hf : (fun y : Vec d => (0 : Vec d) + hA_psd.sqrt *ᵥ y) = ⇑L := by
      funext y
      simp [L, Matrix.coe_mulVecLin]
    rw [hf]
    rw [MeasureTheory.integrable_map_measure]
    · simpa [Function.comp] using L.integrable_comp hbase
    · exact measurable_id.aestronglyMeasurable
    · exact L.continuous.measurable.aemeasurable
  have hSigma_sym_matrix :
      ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
    rw [hSigma_symm]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hν_finite :
      IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos (by rw [hSigma_sym_matrix]; exact hSigma_pos.posSemidef)]
    infer_instance
  have hπ_finite :
      IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2 : ℝ) • Sigma)) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hA_psd]
    infer_instance
  haveI hμ_finite : IsFiniteMeasure mu := by
    change IsFiniteMeasure
      (Measure.prod
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2 : ℝ) • Sigma))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma))
    letI : IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2 : ℝ) • Sigma)) := hπ_finite
    letI : IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := hν_finite
    infer_instance
  have hT_int : Integrable (fun p : Vec d × Vec d => p.1) mu := by
    change Integrable (fun p : Vec d × Vec d => p.1)
      (Measure.prod
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2 : ℝ) • Sigma))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma))
    letI : IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := hν_finite
    exact hπ_int.comp_fst _
  have hS_eq : S = alpha⁻¹ • ((fun p : Vec d × Vec d => p.1) - R) := by
    funext p
    simp [S, R, smul_smul, inv_mul_cancel₀ (ne_of_gt halpha_pos)]
  have hS_int : Integrable S mu := by
    rw [hS_eq]
    exact (hT_int.sub hR_int).smul alpha⁻¹
  have hS_meas : Measurable S := by
    change Measurable (fun p : Vec d × Vec d => p.1 + p.2)
    exact measurable_fst.add measurable_snd
  have hR_meas : Measurable R := by
    change Measurable (fun p : Vec d × Vec d => p.1 - alpha • (p.1 + p.2))
    exact measurable_fst.sub (measurable_const.smul (measurable_fst.add measurable_snd))
  have hR_strong_comap :
      @MeasureTheory.StronglyMeasurable (Vec d × Vec d) (Vec d)
        inferInstance (MeasurableSpace.comap R (inferInstance : MeasurableSpace (Vec d))) R := by
    exact (comap_measurable R).stronglyMeasurable
  have hpost_le : posteriorSigma d ≤ (inferInstance : MeasurableSpace (Vec d × Vec d)) :=
    hS_meas.comap_le
  have hR_le :
      MeasurableSpace.comap R (inferInstance : MeasurableSpace (Vec d)) ≤
        (inferInstance : MeasurableSpace (Vec d × Vec d)) :=
    hR_meas.comap_le
  have hindep :
      Indep (MeasurableSpace.comap R (inferInstance : MeasurableSpace (Vec d)))
        (posteriorSigma d) mu := by
    simpa [posteriorSigma, S] using
      (ProbabilityTheory.IndepFun_iff_Indep R S mu).1 hRS_indep
  have hcondR :
      condExp (posteriorSigma d) mu R =ᵐ[mu]
        (fun _ : Vec d × Vec d => (0 : Vec d)) := by
    have h := MeasureTheory.condExp_indep_eq (μ := mu) (f := R)
      hR_le hpost_le hR_strong_comap hindep
    have hint_zero : (fun _ : Vec d × Vec d => ∫ p, R p ∂mu) =
        (fun _ : Vec d × Vec d => (0 : Vec d)) := by
      funext p
      exact hR_mean
    rwa [hint_zero] at h
  have hαS_int : Integrable (alpha • S) mu := hS_int.smul alpha
  have hαS_meas : Measurable (alpha • S) :=
    Measurable.smul (f := fun _ : Vec d × Vec d => alpha) (g := S)
      measurable_const hS_meas
  have hS_meas_post :
      @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d) inferInstance S := by
    simpa [posteriorSigma]
      using (comap_measurable (fun p : Vec d × Vec d => p.1 + p.2))
  have hαS_meas_post :
      @Measurable (Vec d × Vec d) (Vec d) (posteriorSigma d) inferInstance (alpha • S) :=
    Measurable.smul (f := fun _ : Vec d × Vec d => alpha) (g := S)
      measurable_const hS_meas_post
  have hαS_strong_post :
      @MeasureTheory.StronglyMeasurable (Vec d × Vec d) (Vec d)
        inferInstance (posteriorSigma d) (alpha • S) :=
    hαS_meas_post.stronglyMeasurable
  have hcondαS :
      condExp (posteriorSigma d) mu (alpha • S) = alpha • S :=
    MeasureTheory.condExp_of_stronglyMeasurable hpost_le
      hαS_strong_post hαS_int
  have hT_eq :
      (fun p : Vec d × Vec d => p.1) = R + alpha • S := by
    funext p
    simp [R, S]
  have hAdd :
      condExp (posteriorSigma d) mu (R + alpha • S) =ᵐ[mu]
        condExp (posteriorSigma d) mu R +
          condExp (posteriorSigma d) mu (alpha • S) :=
    MeasureTheory.condExp_add hR_int hαS_int (posteriorSigma d)
  have hmain :
      condExp (posteriorSigma d) mu (fun p : Vec d × Vec d => p.1) =ᵐ[mu]
        alpha • S := by
    rw [hT_eq]
    filter_upwards [hAdd, hcondR] with p hp hz
    simp [hp, hz, hcondαS]
  filter_upwards [hmain] with p hp
  simpa [alpha, S] using hp
  /- @proof-region region.target-node.session.80719e42123c6661 end -/

end Statlib.Imported

