import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2330011651_4429797a_60b68cf7
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3966957462_c9032e13_9a09e9af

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
theorem gaussian_sample_residual_decomposition_c45f49f2_7978d42f : ∀ (d n : ℕ) (hn : 0 < n) (mu : Vec d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef),
    let P : Measure (Fin n → Vec d) := sampleMeasure n (0 : Vec d) Sigma
    let W : (Fin n → Vec d) → Vec d :=
      fun x => Real.sqrt (n : ℝ) • sampleMean n x
    let R : (Fin n → Vec d) → (Fin n → Vec d) :=
      fun x i => x i - sampleMean n x
    IsProbabilityMeasure P ∧
    (∀ m : Vec d,
      sampleMeasure n m Sigma =
        Measure.map (fun x : Fin n → Vec d => fun i : Fin n => m + x i) P) ∧
    (Measurable W ∧ Measurable R ∧ IndepFun W R P) ∧
    Measure.map W P =
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma := by
  /- @proof-region region.target-node.session.0a413b018634a94e begin -/
  intro d n hn mu Sigma hSigma_symm hSigma_psd
  have hsum : (1 / 2 : ℝ) • (Sigma + Sigma) = Sigma := by
    rw [← two_smul ℝ Sigma, smul_smul]
    norm_num
  have hSymmPSD : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    rw [hSigma_symm, hsum]
    exact hSigma_psd
  have hPprob : IsProbabilityMeasure (sampleMeasure n (0 : Vec d) Sigma) := by
    simp only [sampleMeasure, Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure,
      dif_pos hSymmPSD]
    have hmap : ∀ _ : Fin n,
        IsProbabilityMeasure
          (Measure.map (fun y => 0 + hSymmPSD.sqrt *ᵥ y)
            (Measure.pi fun _ : Fin d => gaussianReal 0 1)) := by
      intro _
      exact Measure.isProbabilityMeasure_map (by fun_prop)
    exact @Measure.pi.instIsProbabilityMeasure (Fin n) (fun _ => Vec d) _ _ _ hmap
  haveI : IsProbabilityMeasure (sampleMeasure n (0 : Vec d) Sigma) := hPprob
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hPprob
  · intro m
    simp only [sampleMeasure,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure, dif_pos hSymmPSD]
    rw [Measure.pi_map_pi (ι := Fin n) (f := fun (_ : Fin n) (v : Vec d) => m + v)]
    · apply congrArg Measure.pi
      funext _
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext y
      simp
    · fun_prop
  · refine ⟨?_, ?_, ?_⟩
    · change Measurable (fun x : Fin n → Vec d => Real.sqrt (n : ℝ) • sampleMean n x)
      simp only [sampleMean]
      fun_prop
    · change Measurable (fun x : Fin n → Vec d => fun i : Fin n => x i - sampleMean n x)
      simp only [sampleMean]
      fun_prop
    · exact sample_mean_residual_independent_c9032e13 d n hn Sigma hSigma_symm hSigma_psd
  · exact scaled_sample_mean_gaussian_law_4429797a d n hn Sigma hSigma_symm hSigma_psd
  /- @proof-region region.target-node.session.0a413b018634a94e end -/

end Statlib.Imported

