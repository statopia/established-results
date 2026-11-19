import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2339846715_bf78034c_20652ff0

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2411070475_e61139b2 : ∀ (s : ℝ) (hs : 2 < s)
    (f : (Fin 1 → ℝ) → ℝ) (hf : LNN.holderClass 1 s 1 f),
    DifferentiableOn ℝ
        (fun t : ℝ => fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => t) (fun _ : Fin 1 => 1))
        (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖derivWithin
            (fun t : ℝ => fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => t) (fun _ : Fin 1 => 1))
            (Set.Icc (0 : ℝ) 1) x‖ ≤ 1) := by
  /- @proof-region region.target-node.session.ff2c4f90e713b697 begin -/
  intro s hs f hf
  simp only [LNN.holderClass] at hf
  obtain ⟨hC, hbnd, hHold⟩ := hf
  have hs2 : 2 ≤ LNN.smoothOrder s := by
    have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    have h2 : (2 : ℕ) < Nat.ceil s := by
      have h3 : (2 : ℝ) < (Nat.ceil s : ℝ) := lt_of_lt_of_le hs h1
      exact_mod_cast h3
    have h4 : LNN.smoothOrder s = Nat.ceil s - 1 := rfl
    omega
  have hC2 : ContDiffOn ℝ 2 f (LNN.cube 1) := hC.of_le (by exact_mod_cast hs2)
  have hstd : LNN.stdBasis (0 : Fin 1) = (fun _ : Fin 1 => (1 : ℝ)) := by
    funext k
    fin_cases k
    simp [LNN.stdBasis]
  have hmulti : ∀ y ∈ LNN.cube 1, |LNN.multiDeriv 1 (LNN.cube 1) (fun _ : Fin 1 => 2) f y| ≤ 1 := by
    intro y hy
    have hsum : (∑ j : Fin 1, (2 : ℕ)) ≤ LNN.smoothOrder s := by simpa using hs2
    exact hbnd (fun _ : Fin 1 => 2) hsum y hy
  have hΦ : DifferentiableOn ℝ (fun y => fderivWithin ℝ f (LNN.cube 1) y (fun _ : Fin 1 => 1)) (LNN.cube 1) :=
    statopia_math_node_2339846715_bf78034c f hC2
  have hγ : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => (fun _ : Fin 1 => t)) (fun _ : Fin 1 => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) x := by
    intro x hx
    have h0 : HasDerivAt (id : ℝ → ℝ) (1 : ℝ) x := hasDerivAt_id x
    have h1 := (h0.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)).smul_const (fun _ : Fin 1 => (1 : ℝ))
    have hgoal : (fun t : ℝ => (fun _ : Fin 1 => t)) = (fun y : ℝ => y • (fun _ : Fin 1 => (1 : ℝ))) := by
      funext y k
      simp
    rw [hgoal]
    simpa [one_smul] using h1
  have hmap : Set.MapsTo (fun t : ℝ => (fun _ : Fin 1 => t)) (Set.Icc (0 : ℝ) 1) (LNN.cube 1) := by
    intro t ht
    exact fun i _ => ht
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => t) (fun _ : Fin 1 => 1))
        ((fderivWithin ℝ (fun y => fderivWithin ℝ f (LNN.cube 1) y (fun _ : Fin 1 => 1)) (LNN.cube 1) (fun _ : Fin 1 => x)) (fun _ : Fin 1 => 1))
        (Set.Icc (0 : ℝ) 1) x := by
    intro x hx
    have hd : DifferentiableWithinAt ℝ (fun y => fderivWithin ℝ f (LNN.cube 1) y (fun _ : Fin 1 => 1)) (LNN.cube 1) (fun _ : Fin 1 => x) :=
      hΦ (fun _ : Fin 1 => x) (hmap hx)
    exact HasFDerivWithinAt.comp_hasDerivWithinAt (x := x) hd.hasFDerivWithinAt (hγ x hx) hmap
  have hdir : LNN.dirList 1 (fun _ : Fin 1 => 2) = [0, 0] := by
    decide
  have hΦeq : (fun z : Fin 1 → ℝ => fderivWithin ℝ f (LNN.cube 1) z (fun _ : Fin 1 => 1)) = LNN.partialWithin 1 (LNN.cube 1) 0 f := by
    funext z
    show fderivWithin ℝ f (LNN.cube 1) z (fun _ : Fin 1 => 1) = fderivWithin ℝ f (LNN.cube 1) z (LNN.stdBasis (0 : Fin 1))
    rw [hstd]
  have hident : ∀ y : Fin 1 → ℝ,
      ((fderivWithin ℝ (fun z => fderivWithin ℝ f (LNN.cube 1) z (fun _ : Fin 1 => 1)) (LNN.cube 1) y) (fun _ : Fin 1 => 1))
        = LNN.multiDeriv 1 (LNN.cube 1) (fun _ : Fin 1 => 2) f y := by
    intro y
    rw [hΦeq, ← hstd]
    rw [show LNN.multiDeriv 1 (LNN.cube 1) (fun _ : Fin 1 => 2) f y = LNN.iterPartials 1 (LNN.cube 1) [0, 0] f y from by
      show LNN.iterPartials 1 (LNN.cube 1) (LNN.dirList 1 (fun _ : Fin 1 => 2)) f y = LNN.iterPartials 1 (LNN.cube 1) [0, 0] f y
      rw [hdir]]
    rfl
  refine ⟨fun x hx => (hderiv x hx).differentiableWithinAt, ?_⟩
  intro x hx
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) x :=
    uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) x hx
  have hval := (hderiv x hx).derivWithin huniq
  rw [hval, hident]
  exact (Real.norm_eq_abs _).trans_le (hmulti (fun _ : Fin 1 => x) (hmap hx))
  /- @proof-region region.target-node.session.ff2c4f90e713b697 end -/

end

end Statlib.Imported

