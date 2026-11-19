import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2411070475_e61139b2_aab4bef8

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
theorem statopia_math_node_100930184_83bdf6d4 : ∀ (s : ℝ) (hs : 2 < s)
    (f : (Fin 1 → ℝ) → ℝ) (hf : LNN.holderClass 1 s 1 f),
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => u) (fun _ : Fin 1 => 1) -
        fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => v) (fun _ : Fin 1 => 1)|
        ≤ |u - v|) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ => f (fun _ : Fin 1 => r))
        (fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => t) (fun _ : Fin 1 => 1))
        (Set.Icc (0 : ℝ) 1) t) := by
  /- @proof-region region.target-node.session.57ba8c548aec4b90 begin -/
  intro s hs f hf
  refine ⟨?_, ?_⟩
  · intro u hu v hv
    obtain ⟨hGdiff, hGbound⟩ := statopia_math_node_2411070475_e61139b2 s hs f hf
    have hMVT := Convex.norm_image_sub_le_of_norm_derivWithin_le hGdiff hGbound (convex_Icc (0:ℝ) 1) hu hv
    simp only [Real.norm_eq_abs, one_mul] at hMVT
    rw [abs_sub_comm
        (fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => u) (fun _ : Fin 1 => 1))
        (fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => v) (fun _ : Fin 1 => 1)),
      abs_sub_comm u v]
    exact hMVT
  · intro t ht
    have htI : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hmem : (fun _ : Fin 1 => t) ∈ LNN.cube 1 := by
      rw [LNN.cube, Set.mem_pi]
      intro i _
      simpa using htI
    have hs2 : 2 ≤ LNN.smoothOrder s := by
      have hsc : 2 < Nat.ceil s := by
        have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
        have h2 : (2:ℝ) < (Nat.ceil s : ℝ) := lt_of_lt_of_le hs h1
        exact_mod_cast h2
      simp only [LNN.smoothOrder]
      omega
    have hne : (↑(LNN.smoothOrder s) : WithTop ℕ∞) ≠ 0 := by
      exact_mod_cast (show LNN.smoothOrder s ≠ 0 by omega)
    have houter : HasFDerivWithinAt f (fderivWithin ℝ f (LNN.cube 1) (fun _ : Fin 1 => t)) (LNN.cube 1) (fun _ : Fin 1 => t) :=
      ((hf.1.contDiffWithinAt hmem).differentiableWithinAt hne).hasFDerivWithinAt
    have hbase : HasDerivWithinAt (fun y : ℝ => y) (1:ℝ) (Set.Icc (0:ℝ) 1) t := by
      simpa using (ContinuousLinearMap.hasFDerivWithinAt (1 : ℝ →L[ℝ] ℝ) (x := t) (s := Set.Icc (0:ℝ) 1)).hasDerivWithinAt
    have hγ : HasDerivWithinAt (fun r : ℝ => fun _ : Fin 1 => r) (fun _ : Fin 1 => (1:ℝ)) (Set.Icc (0:ℝ) 1) t := by
      have h := hbase.smul_const (fun _ : Fin 1 => (1:ℝ))
      have hd : ((1:ℝ) • (fun _ : Fin 1 => (1:ℝ))) = (fun _ : Fin 1 => (1:ℝ)) := by simp
      have hf2 : (fun y : ℝ => y • (fun _ : Fin 1 => (1:ℝ))) = (fun r : ℝ => fun _ : Fin 1 => r) := by
        funext y i
        simp
      rw [hf2, hd] at h
      exact h
    have hmap : Set.MapsTo (fun r : ℝ => fun _ : Fin 1 => r) (Set.Icc (0:ℝ) 1) (LNN.cube 1) := by
      intro r hr
      rw [LNN.cube, Set.mem_pi]
      intro i _
      simpa using hr
    have hcomp := houter.comp_hasDerivWithinAt t hγ hmap
    simpa using hcomp
  /- @proof-region region.target-node.session.57ba8c548aec4b90 end -/

end

end Statlib.Imported

