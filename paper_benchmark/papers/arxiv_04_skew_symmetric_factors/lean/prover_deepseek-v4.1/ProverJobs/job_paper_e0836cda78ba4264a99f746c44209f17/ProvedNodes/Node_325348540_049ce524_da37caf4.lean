import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_440735062_90cd275f_df176b39
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_1387dd035df18a2fa812
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_a5e3aca30a584647934f

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_pointwise_resolvent_fluctuation_049ce524 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε upperTriIndex01) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex, ∀ k : ℕ, 1 ≤ k →
      MeasureTheory.MemLp (upperTriX ε p) (k : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = 1)
    (x : ℂ)
    (hx : ¬ (x.im = 0 ∧ (-2 : ℝ) ≤ x.re ∧ x.re ≤ 2))
    (hx_bound : ‖x‖ ≤ (8 : ℝ))
    (v w : (n : ℕ) → Fin n → ℂ)
    (hv : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖v n i‖ ^ 2 = (1 : ℝ))
    (hw : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖w n i‖ ^ 2 = (1 : ℝ)),
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
            - normalizedResolventTrace ε x n ω * conjInner (w n) (v n))
        atTop (𝓝 (0 : ℂ)) := by
  /- @proof-region region.target-node.session.1bc741245f332850 begin -/
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second x hx hx_bound v w hv hw
  exact local_pointwise_resolvent_fluctuation_90cd275f
    ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second x hx hx_bound v w hv hw
  /- @proof-region region.target-node.session.1bc741245f332850 end -/

end Statlib.Imported

