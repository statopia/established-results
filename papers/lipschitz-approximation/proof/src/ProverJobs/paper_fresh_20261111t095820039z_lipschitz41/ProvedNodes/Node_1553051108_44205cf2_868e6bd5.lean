import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1553051108_44205cf2 : ∀ (d : ℕ) (u : ℕ) (g : (Fin d → ℝ) → ℝ)
    (hg : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) g (LNN.cube d))
    (l : List (Fin d)) (hl : l.length ≤ u),
    ContinuousOn (List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g l) (LNN.cube d) := by
  /- @proof-region region.target-node.session.ce8ac916471b6fa3 begin -/
  intro d u g hg l hl
  have hU : UniqueDiffOn ℝ (LNN.cube d) := by
    unfold LNN.cube
    exact UniqueDiffOn.univ_pi (fun _ : Fin d => uniqueDiffOn_Icc_zero_one)
  have key : ∀ (L : List (Fin d)) (n : ℕ) (G : (Fin d → ℝ) → ℝ),
      ContDiffOn ℝ ((n : ℕ∞) : WithTop ℕ∞) G (LNN.cube d) → L.length ≤ n →
      ContDiffOn ℝ (((n - L.length : ℕ) : ℕ∞) : WithTop ℕ∞)
        (List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) G L) (LNN.cube d) := by
    intro L
    induction L with
    | nil =>
      intro n G hG _
      simpa using hG
    | cons i L' ih =>
      intro n G hG hLn
      simp only [List.length_cons] at hLn
      have hn : 1 ≤ n := by omega
      have hL' : L'.length ≤ n - 1 := by omega
      have hstep : ContDiffOn ℝ (((n - 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
          (LNN.partialWithin i (LNN.cube d) G) (LNN.cube d) := by
        have hle : (((n - 1 : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((n : ℕ∞) : WithTop ℕ∞) := by
          have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
          conv_rhs => rw [← h1]
          simp
        have hfd : ContDiffOn ℝ (((n - 1 : ℕ) : ℕ∞) : WithTop ℕ∞)
            (fderivWithin ℝ G (LNN.cube d)) (LNN.cube d) :=
          ContDiffOn.fderivWithin hG hU hle
        have hclm := (contDiffOn_clm_apply.mp hfd) (LNN.stdBasis i)
        simpa [LNN.partialWithin] using hclm
      have hmain := ih (n - 1) (LNN.partialWithin i (LNN.cube d) G) hstep hL'
      rw [List.foldl_cons]
      have hsub : n - (i :: L').length = (n - 1) - L'.length := by
        simp only [List.length_cons]
        omega
      rw [hsub]
      exact hmain
  exact (key l u g hg hl).continuousOn
  /- @proof-region region.target-node.session.ce8ac916471b6fa3 end -/

end Statlib.Imported

