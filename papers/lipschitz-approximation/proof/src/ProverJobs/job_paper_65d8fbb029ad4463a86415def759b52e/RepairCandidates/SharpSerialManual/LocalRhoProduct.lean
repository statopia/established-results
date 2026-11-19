import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3684823609_89cb1bf8_97707194

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
theorem rhoList_cons_nonempty {W : ℕ} (A : Set (Finset (Fin W)))
    (p : Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))
    (L : List (Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))) (hL:L≠[]) :
    rhoList A (p::L)=layerNorm p.1 A (admissibleSets p.1 p.2)*rhoList (admissibleSets p.1 p.2) L := by
  cases L with
  | nil=>exact False.elim (hL rfl)
  | cons q rest=>rfl

theorem rhoList_prefix_product {W : ℕ} (D : ℕ)
    (P : ℕ→Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))
    (A : ℕ→Set (Finset (Fin W)))
    (hmid : ∀j,j<D→A (j+1)=admissibleSets (P j).1 (P j).2)
    (hend : A (D+1)=outSet W) :
    ∀(len off:ℕ),off+len=D+1→
      rhoList (A off) (List.ofFn (fun i:Fin len=>P (off+(i:ℕ))))=
      ∏i:Fin len,layerNorm (P (off+(i:ℕ))).1 (A (off+(i:ℕ))) (A (off+(i:ℕ)+1)) := by
  intro len
  induction len with
  | zero=>intro off hoff;simp [rhoList]
  | succ len ih=>
    intro off hoff
    cases len with
    | zero=>
      have ho:off=D := by omega
      subst off
      simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.add_zero,
        rhoList,Fin.prod_univ_one]
      change layerNorm (P D).1 (A D) (outSet W)=
        ∏i:Fin 1,layerNorm (P (D+(i:ℕ))).1 (A (D+(i:ℕ))) (A (D+(i:ℕ)+1))
      rw [Fin.prod_univ_one (fun i:Fin 1=>layerNorm (P (D+(i:ℕ))).1 (A (D+(i:ℕ))) (A (D+(i:ℕ)+1)))]
      simp only [Fin.val_zero,Nat.add_zero,hend]
    | succ len=>
      rw [List.ofFn_succ,rhoList_cons_nonempty _ _ _ (by simp),Fin.prod_univ_succ]
      have ht : (fun i:Fin (len+1)=>P (off+(i.succ:ℕ)))=(fun i:Fin (len+1)=>P ((off+1)+(i:ℕ))) := by
        funext i
        simp only [Fin.val_succ]
        congr 1
        omega
      rw [ht]
      have ho : off<D := by omega
      simp only [Fin.val_zero,Nat.add_zero]
      rw [←hmid off ho,ih (off+1) (by omega)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]


#print axioms rhoList_prefix_product
end
end Statlib.Imported.SharpSerialManual

