import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.WeightedMaximum
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualFirstSharp
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.SourceMargin

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.LipschitzIntermediateRepair
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem intermediate_source_first_weighted_maximum_sharp : ∀ (d p J : ℕ) (hd : 2 ≤ d) (hp : 1 ≤ p) (hpd : p+1 ≤ d) (s : ℝ) (hs : (d:ℝ)/2+1<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (lam : passiveLambda (d-1) J) (E : Fin p ≃ passiveDetailSet (d-1) J lam),
    let α : Fin d → ℕ := fun i=>([⟨0,by omega⟩] : List (Fin d)).count i
    let κ := min (1/8 : ℝ) ((s-(d:ℝ)/2-1)/(4*(d:ℝ)))
    let θ := 1/2+2*κ
    ∃dstar : ℝ,0 ≤ dstar ∧ dstar ≤ (2:ℝ)^d ∧
      (∀(k : Fin 1 → Fin (2^J)) (b : passiveCells (d-1) J lam),
        |intermediateTensorCoefficient d 1 J (by omega) α f (fun _=>1) lam k b| ≤ dstar) ∧
      (∃(k : Fin 1 → Fin (2^J)) (b : passiveCells (d-1) J lam),
        |intermediateTensorCoefficient d 1 J (by omega) α f (fun _=>1) lam k b|=dstar) ∧
      (((2:ℝ)^J)⁻¹)^(-(1/2:ℝ))*dstar ≤
        ((2:ℝ)^d/2)*∏i : Fin p,(Sum.elim (fun _ : Fin 2=>(1:ℝ))
          (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam (E i)))^θ := by
  /- @proof-region region.native.ActualFirstMaximumSharp begin -/
  intro d p J hd hp hpd s hs f hf lam E

  dsimp only
  let α : Fin d → ℕ := fun i=>([⟨0,by omega⟩] : List (Fin d)).count i
  let κ := min (1/8 : ℝ) ((s-(d:ℝ)/2-1)/(4*(d:ℝ)))
  let θ := 1/2+2*κ
  have hs2 : 2<s := by
    have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hα : midxNorm α=1 := by dsimp [α];simp [midxNorm,List.count_cons]
  have hceil : 2<Nat.ceil s := by exact_mod_cast hs2.trans_le (Nat.le_ceil s)
  have hm := intermediate_source_theta_margin d p 1 (by omega) hpd s hs
  have hm' : 0<κ ∧ 1/2<θ ∧ θ ≤ 3/4 ∧ (p:ℝ)*θ+1/2+1<s := by simpa only [Nat.cast_one] using hm
  clear hm
  have hm := hm'
  apply intermediate_weighted_coefficient_maximum d 1 J (by omega) s f hf α (by omega) (fun _=>1) lam
  intro k b
  exact intermediate_actual_tensor_first_gain_sharp d p J hp (by omega) hpd s θ hs2
    ⟨hm.2.1.le,by linarith [hm.2.2.1]⟩ (by linarith [hm.2.2.2]) f hf lam E k b
  /- @proof-region region.native.ActualFirstMaximumSharp end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_first_weighted_maximum_sharp

