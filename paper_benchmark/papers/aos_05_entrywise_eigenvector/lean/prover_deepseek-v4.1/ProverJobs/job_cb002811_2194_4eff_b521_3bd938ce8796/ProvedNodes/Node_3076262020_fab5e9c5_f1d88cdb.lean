import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_1598941970_64fe9674_3657c5f2
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3997223219_9dd52211_f1999f9b
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_9fd2d23e1bf84b98bac4

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796


open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem canonical_eigenblock_projector_measurable_fab5e9c5 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (Astar : Matrix (Fin n) (Fin n) ℝ)
    (hAstar : Astar.IsHermitian)
    (hd : 0 < Statlib.Imported.deltaStar
      (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hB_sym : ∀ ω, (B ω).IsHermitian)
    (hB_meas : ∀ i j : Fin n, Measurable (fun ω => B ω i j))
    (S : Set Ω) (hS : MeasurableSet S)
    (hB_close : ∀ ω ∈ S,
      Statlib.HighDim.MatrixAnalysis.opNorm (B ω - Astar) ≤
        Statlib.Imported.deltaStar
          (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr / (4 : ℝ)),
    (∀ i j : Fin n,
      Measurable (Set.indicator S (fun ω : Ω =>
        (Statlib.Imported.eigenBlock (B ω) (hB_sym ω) hsr *
         (Statlib.Imported.eigenBlock (B ω) (hB_sym ω) hsr).transpose) i j))) ∧
    (∀ i j : Fin n,
      Continuous (fun M : {M : Matrix (Fin n) (Fin n) ℝ //
        M.IsHermitian ∧
        Statlib.HighDim.MatrixAnalysis.opNorm (M - Astar) ≤
          Statlib.Imported.deltaStar
            (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr / (4 : ℝ)} =>
        ((Statlib.Imported.eigenBlock M.1 M.2.1 hsr) *
         (Statlib.Imported.eigenBlock M.1 M.2.1 hsr).transpose) i j)) := by
  /- @proof-region region.target-node.session.a2b161413de00abb begin -/
  intro n r s hr hsr Astar hAstar hd Ω _ B hB_sym hB_meas S hS hB_close
  classical
  let d := Statlib.Imported.deltaStar
    (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr
  let K := {M : Matrix (Fin n) (Fin n) ℝ //
    M.IsHermitian ∧ Statlib.HighDim.MatrixAnalysis.opNorm (M - Astar) ≤ d / 4}
  have hcont : ∀ i j : Fin n,
      Continuous (fun M : K =>
        ((Statlib.Imported.eigenBlock M.1 M.2.1 hsr) *
         (Statlib.Imported.eigenBlock M.1 M.2.1 hsr).transpose) i j) := by
    intro i j
    exact eigenblock_projector_continuity_on_ball_64fe9674
      n r s hr hsr Astar hAstar hd i j
  constructor
  · intro i j
    let Btilde : Ω → Matrix (Fin n) (Fin n) ℝ :=
      fun ω => if ω ∈ S then B ω else Astar
    have hsym : ∀ ω, (Btilde ω).IsHermitian := by
      intro ω
      by_cases hω : ω ∈ S
      · simpa [Btilde, hω] using hB_sym ω
      · simpa [Btilde, hω] using hAstar
    have hAstar_close :
        Statlib.HighDim.MatrixAnalysis.opNorm (Astar - Astar) ≤ d / 4 := by
      change ‖Astar - Astar‖ ≤ d / 4
      rw [sub_self, norm_zero]
      positivity
    have hclose : ∀ ω,
        Statlib.HighDim.MatrixAnalysis.opNorm (Btilde ω - Astar) ≤ d / 4 := by
      intro ω
      by_cases hω : ω ∈ S
      · simpa [Btilde, hω] using hB_close ω hω
      · simpa [Btilde, hω] using hAstar_close
    have hBtilde_entry : ∀ a b : Fin n,
        Measurable (fun ω => Btilde ω a b) := by
      intro a b
      have heq : (fun ω => Btilde ω a b) =
          (fun ω => if ω ∈ S then B ω a b else Astar a b) := by
        funext ω
        by_cases hω : ω ∈ S <;> simp [Btilde, hω]
      rw [heq]
      exact Measurable.ite hS (hB_meas a b) measurable_const
    have hBtilde_meas : Measurable Btilde := by
      exact measurable_pi_iff.mpr fun a =>
        measurable_pi_iff.mpr fun b => hBtilde_entry a b
    let f : Ω → K := fun ω => ⟨Btilde ω, hsym ω, hclose ω⟩
    have hf : Measurable f := by
      exact Measurable.subtype_mk (p := fun M : Matrix (Fin n) (Fin n) ℝ =>
        M.IsHermitian ∧ Statlib.HighDim.MatrixAnalysis.opNorm (M - Astar) ≤ d / 4)
        hBtilde_meas
    let g : K → ℝ := fun M =>
      ((Statlib.Imported.eigenBlock M.1 M.2.1 hsr) *
       (Statlib.Imported.eigenBlock M.1 M.2.1 hsr).transpose) i j
    have hg : Measurable g := (Continuous.measurable (hcont i j))
    have hcomp' : Measurable (g ∘ f) :=
      Measurable.comp (g := g) (f := f) hg hf
    have hcomp : Measurable (fun ω => g (f ω)) := by
      simpa only [Function.comp_apply] using hcomp'
    have hind : Measurable (S.indicator (fun ω => g (f ω))) :=
      Measurable.indicator hcomp hS
    convert hind using 1
    ext ω
    by_cases hω : ω ∈ S <;> simp [Set.indicator, Btilde, f, g, hω]
  · intro i j
    exact eigenblock_projector_continuity_on_ball_64fe9674
      n r s hr hsr Astar hAstar hd i j
  /- @proof-region region.target-node.session.a2b161413de00abb end -/

end Statlib.Imported

