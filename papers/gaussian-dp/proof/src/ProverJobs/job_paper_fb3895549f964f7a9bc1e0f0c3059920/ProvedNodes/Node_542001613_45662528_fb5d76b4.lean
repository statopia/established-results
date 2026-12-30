import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_2478494551_dfe8388d_0482a2c6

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
theorem tradeoff_threshold_duality_45662528 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Ω → ℝ≥0∞)
    (hL_meas : Measurable L)
    (hL_top : P {ω | L ω = ⊤} = 0)
    (hL_int : ∫⁻ ω, L ω ∂P < ⊤),
    let P_L : Measure Ω := P.withDensity L;
    let S : ℝ → Set ℝ := fun α =>
      {y : ℝ | ∃ φ : Ω → ℝ,
        Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧ y = ∫ ω, φ ω ∂P_L};
    let H : ℝ → ℝ := fun α => sSup (S α);
    let F : ℝ → ℝ := fun t =>
      (∫⁻ ω, max (L ω - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂P).toReal;
    (∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → (S α).Nonempty ∧ BddAbove (S α)) ∧
    (∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, max (L ω - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂P < ⊤) ∧
    (∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ, 0 ≤ t →
      H α = sInf {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = F s + s * α} ∧
      F t = sSup {y : ℝ | ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ y = H a - t * a}) := by
  /- @proof-region region.target-node.session.ea9adb0386a2f578 begin -/
  classical
  intro Ω _ P _ L hL_meas hL_top hL_int
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    constructor
    · refine ⟨0, ?_⟩
      refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
      · intro ω
        simp
      · simp [hα.1]
      · simp
    · refine ⟨((P.withDensity L) Set.univ).toReal, ?_⟩
      rintro y ⟨φ, hφm, hφb, hφint, rfl⟩
      have hPLfin : (P.withDensity L) Set.univ ≠ ⊤ := by
        rw [withDensity_apply _ MeasurableSet.univ]
        simp only [Measure.restrict_univ]
        exact ne_of_lt hL_int
      have h := integral_le_measure (μ := P.withDensity L) (f := φ) (s := Set.univ)
        (fun x _ => (hφb x).2) (by simp)
      exact (ENNReal.ofReal_le_iff_le_toReal hPLfin).mp h
  · intro t ht
    refine lt_of_le_of_lt ?_ hL_int
    apply lintegral_mono
    intro ω
    exact max_le tsub_le_self (zero_le _)
  · intro α hα t ht
    exact threshold_conjugate_duality_dfe8388d P L hL_meas hL_top hL_int α hα t ht
  /- @proof-region region.target-node.session.ea9adb0386a2f578 end -/

end Statlib.Imported

