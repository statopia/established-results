import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem source_local_zero (d W : ℕ) :
    ∃N:ReLUNet W 1,N.rho d=0 ∧ ∀x:Fin d→ℝ,netFun N x=0 := by
  classical
  have op_zero (m n : Type) [Fintype m] [Fintype n] : opNorm (0:Matrix m n ℝ)=0 := by
    unfold opNorm
    apply le_antisymm
    · apply Real.sSup_le _ le_rfl
      rintro z ⟨v,hv,rfl⟩
      simp [l2norm]
    · apply Real.sSup_nonneg
      rintro z ⟨v,hv,rfl⟩
      simp [l2norm]
  have layer_zero (A B : Set (Finset (Fin W))) : layerNorm (0:Matrix (Fin W) (Fin W) ℝ) A B=0 := by
    unfold layerNorm
    apply le_antisymm
    · apply Real.sSup_le _ le_rfl
      rintro z ⟨I,hI,J,hJ,rfl⟩
      change opNorm (0:Matrix I J ℝ) ≤ 0
      rw [op_zero]
    · apply Real.sSup_nonneg
      rintro z ⟨I,hI,J,hJ,rfl⟩
      change 0 ≤ opNorm (0:Matrix I J ℝ)
      rw [op_zero]
  let N : ReLUNet W 1 := {weight:=fun _=>0,bias:=fun _=>0}
  refine ⟨N,?_,?_⟩
  · simp [ReLUNet.rho,ReLUNet.layers,N,List.ofFn_succ,rhoList,layer_zero]
  · intro x
    simp [netFun,ReLUNet.layers,N,List.ofFn_succ,runLayers,affineMap,outCoord]
#print axioms source_local_zero
end
end Statlib.Imported

