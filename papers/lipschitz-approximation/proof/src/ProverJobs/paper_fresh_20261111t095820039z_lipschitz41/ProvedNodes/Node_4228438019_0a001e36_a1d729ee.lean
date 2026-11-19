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
theorem statopia_math_node_4228438019_0a001e36 : ∀ (d u : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) f (LNN.cube d))
    (huniq : UniqueDiffOn ℝ (LNN.cube d))
    (w : Fin d → ℕ) (hw : (∑ k, w k) ≤ u),
    ContinuousOn (fun x => LNN.multiDeriv w (LNN.cube d) f x) (LNN.cube d) := by
  /- @proof-region region.target-node.session.1886cd4815f3f862 begin -/
  intro d u f hf huniq w hw
  have coesucc : ∀ m : ℕ,
      (((m : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((((m + 1 : ℕ) : ℕ∞)) : WithTop ℕ∞) := by
    intro m
    rw [Nat.cast_add, Nat.cast_one, WithTop.coe_add]
    exact le_rfl
  have step : ∀ (i : Fin d) (h : (Fin d → ℝ) → ℝ) (m : ℕ),
      ContDiffOn ℝ ((((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞)) h (LNN.cube d) →
      ContDiffOn ℝ (((m : ℕ) : ℕ∞) : WithTop ℕ∞)
        (LNN.partialWithin i (LNN.cube d) h) (LNN.cube d) := by
    intro i h m hh x hx
    have hfd : ContDiffOn ℝ (((m : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fderivWithin ℝ h (LNN.cube d)) (LNN.cube d) :=
      hh.fderivWithin huniq (coesucc m)
    have h1 : ContDiffWithinAt ℝ (((m : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun x => (fderivWithin ℝ h (LNN.cube d) x) (LNN.stdBasis i)) (LNN.cube d) x :=
      (hfd x hx).clm_apply (contDiffWithinAt_const (c := LNN.stdBasis i))
    simpa [LNN.partialWithin] using h1
  have iter : ∀ (i : Fin d) (j : ℕ) (n : ℕ) (g : (Fin d → ℝ) → ℝ), j ≤ n →
      ContDiffOn ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞) g (LNN.cube d) →
      ContDiffOn ℝ ((((n - j : ℕ)) : ℕ∞) : WithTop ℕ∞)
        ((LNN.partialWithin i (LNN.cube d))^[j] g) (LNN.cube d) := by
    intro i j
    induction j with
    | zero =>
      intro n g _ hg
      simpa using hg
    | succ j ih =>
      intro n g hj hg
      have hge : ContDiffOn ℝ ((((n - 1 + 1 : ℕ)) : ℕ∞) : WithTop ℕ∞) g (LNN.cube d) := by
        simpa [show n - 1 + 1 = n from by omega] using hg
      have h1 : ContDiffOn ℝ ((((n - 1 : ℕ)) : ℕ∞) : WithTop ℕ∞)
          (LNN.partialWithin i (LNN.cube d) g) (LNN.cube d) :=
        step i g (n - 1) hge
      have hj' : j ≤ n - 1 := by omega
      have h2 := ih (n - 1) (LNN.partialWithin i (LNN.cube d) g) hj' h1
      have hord : (n - 1) - j = n - (j + 1) := by omega
      rw [hord] at h2
      simpa using h2
  have key : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ) (n : ℕ),
      ContDiffOn ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞) g (LNN.cube d) →
      ((l.map w).sum ≤ n) →
      ContDiffOn ℝ ((((n - (l.map w).sum : ℕ)) : ℕ∞) : WithTop ℕ∞)
        (l.foldr (fun k g => ((LNN.partialWithin k (LNN.cube d))^[w k]) g) g) (LNN.cube d) := by
    intro l g n hg
    induction l with
    | nil =>
      intro _
      simpa using hg
    | cons k l ih =>
      intro hsum
      simp only [List.map_cons, List.sum_cons] at hsum ⊢
      have hS : (l.map w).sum ≤ n := by omega
      have hwk : w k ≤ n - (l.map w).sum := by omega
      have hprev := ih hS
      have hite := iter k (w k) (n - (l.map w).sum)
        (l.foldr (fun k g => ((LNN.partialWithin k (LNN.cube d))^[w k]) g) g) hwk hprev
      have heq : n - (w k + (l.map w).sum) = (n - (l.map w).sum) - w k := by omega
      rw [heq]
      simpa using hite
  have hsum_eq : ((List.finRange d).map w).sum = ∑ k, w k := by
    rw [← List.sum_toFinset w (List.nodup_finRange d), List.toFinset_finRange]
  have hmain := key (List.finRange d) f u hf (by rw [hsum_eq]; exact hw)
  exact (by simpa [LNN.multiDeriv] using hmain.continuousOn)
  /- @proof-region region.target-node.session.1886cd4815f3f862 end -/

end Statlib.Imported

