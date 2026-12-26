import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ExternalNodes.Node_f4a0306df612439790bc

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
theorem sample_coordinates_iid_gaussian_e791809a : ∀ (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (f0 : ↥F)
    (n : ℕ) (hn : 1 ≤ n),
    let mu : Measure (SampleSpace d n) :=
      cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
    (∀ i : Fin n,
      Measurable (fun data : SampleSpace d n =>
        ((data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1) / sigma)) ∧
    iIndepFun (fun (i : Fin n) (data : SampleSpace d n) =>
        ((data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1) / sigma) mu ∧
    (∀ i : Fin n,
      mu.map (fun data : SampleSpace d n =>
          ((data i).2 - (f0 : (Fin d → ℝ) → ℝ) (data i).1) / sigma) =
        ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
  /- @proof-region region.target-node.session.5776bed670b2ac20 begin -/
  intro d P_X _ sigma hsigma F hF f0 n hn
  dsimp only [cleanSampleLaw]
  let f : (Fin d → ℝ) → ℝ := (f0 : (Fin d → ℝ) → ℝ)
  let r : (Fin d → ℝ) × ℝ → ℝ := fun p => (p.2 - f p.1) / sigma
  let φ : (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ :=
    fun p => (p.1, f p.1 + sigma * p.2)
  have hf_cont : Continuous f := (hF f f0.2).1
  have hf_meas : Measurable f := hf_cont.measurable
  have hr : Measurable r :=
    (measurable_snd.sub (hf_meas.comp measurable_fst)).div_const sigma
  have hφ_meas : Measurable φ :=
    measurable_fst.prodMk
      ((hf_meas.comp measurable_fst).add (measurable_snd.const_mul sigma))
  haveI hobs_prob : IsProbabilityMeasure (observationLaw P_X f sigma) := by
    rw [observationLaw]
    exact Measure.isProbabilityMeasure_map hφ_meas.aemeasurable
  have hcomp : r ∘ φ = Prod.snd := by
    funext p
    dsimp [r, φ]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ p.2 (ne_of_gt hsigma)]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact hr.comp (measurable_pi_apply i)
  · haveI : ∀ i : Fin n,
        IsProbabilityMeasure ((fun _ : Fin n => observationLaw P_X f sigma) i) :=
      fun _ => hobs_prob
    exact iIndepFun_pi (μ := fun _ : Fin n => observationLaw P_X f sigma)
      (X := fun _ : Fin n => r)
      (fun _ => hr.aemeasurable)
  · intro i
    have h_eval_map :
        Measure.map (Function.eval i)
            (Measure.pi (fun _ : Fin n => observationLaw P_X f sigma)) =
          observationLaw P_X f sigma := by
      rw [Measure.pi_map_eval]
      have hprod : (∏ j ∈ Finset.univ.erase i,
          (fun _ : Fin n => observationLaw P_X f sigma) j Set.univ) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        exact MeasureTheory.IsProbabilityMeasure.measure_univ
      rw [hprod, one_smul]
    have hξ : (fun data : SampleSpace d n =>
        ((data i).2 - f (data i).1) / sigma) = r ∘ Function.eval i := rfl
    rw [hξ]
    rw [← Measure.map_map hr (measurable_pi_apply i)]
    rw [h_eval_map]
    rw [observationLaw]
    rw [Measure.map_map hr hφ_meas]
    change Measure.map (r ∘ φ)
        (P_X.prod (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0))) =
      ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)
    rw [hcomp]
    rw [Measure.map_snd_prod]
    simp
  /- @proof-region region.target-node.session.5776bed670b2ac20 end -/

end

end Statlib.Imported

