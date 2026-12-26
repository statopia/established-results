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
theorem finite_joint_law_product_b7425a8f : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_law : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) ν μ)
    (n : ℕ) (a : Fin n → ℕ) (ha : Function.Injective a),
    ProbabilityTheory.HasLaw (fun (ω : Ω) (r : Fin n) => X (a r) ω)
      (MeasureTheory.Measure.pi (fun (_ : Fin n) => ν)) μ := by
  /- @proof-region region.target-node.session.24e6774c91e707df begin -/
  intro Ω _ μ _ ν _ X hX_meas hX_indep hX_law n a ha
  have hY_meas : ∀ r : Fin n, Measurable (fun ω => X (a r) ω) :=
    fun r => hX_meas (a r)
  have hY_indep : ProbabilityTheory.iIndepFun (fun r : Fin n => fun ω => X (a r) ω) μ :=
    ProbabilityTheory.iIndepFun.precomp ha hX_indep
  have hmap :
      Measure.map (fun ω (r : Fin n) => X (a r) ω) μ =
        Measure.pi (fun r : Fin n => Measure.map (fun ω => X (a r) ω) μ) :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (f := fun r : Fin n => fun ω => X (a r) ω)
      (fun r => (hY_meas r).aemeasurable)).1 hY_indep
  have hmapPi :
      Measure.pi (fun r : Fin n => Measure.map (fun ω => X (a r) ω) μ) =
        Measure.pi (fun _ : Fin n => ν) := by
    congr 1
    funext r
    exact ProbabilityTheory.HasLaw.map_eq (hX_law (a r))
  constructor
  · exact (measurable_pi_iff.mpr hY_meas).aemeasurable
  · exact hmap.trans hmapPi
  /- @proof-region region.target-node.session.24e6774c91e707df end -/

end Statlib.Imported

