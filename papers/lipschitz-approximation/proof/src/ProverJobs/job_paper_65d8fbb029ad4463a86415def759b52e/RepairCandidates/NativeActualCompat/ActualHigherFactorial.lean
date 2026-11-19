import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.OperatorBridge
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.ActualTensorAsMixed
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.CoefAHigherFactorial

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
theorem intermediate_actual_tensor_higher_gain_factorial : ∀ (d q p J : ℕ) (hp : 1 ≤ p) (hqd : q ≤ d) (hqp : q+p ≤ d) (s θ : ℝ) (hs : 0<s) (hθ : 0 ≤ θ ∧ θ ≤ 2) (hmargin : (p:ℝ)*θ+(q:ℝ)/2+1<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1) (hr : 2 ≤ midxNorm α) (hqr : q ≤ midxNorm α) (η : Fin q → ℕ) (lam : passiveLambda (d-q) J) (E : Fin p ≃ passiveDetailSet (d-q) J lam) (k : Fin q → Fin (2^J)) (b : passiveCells (d-q) J lam),
    (((2:ℝ)^J)⁻¹)^((midxNorm α:ℝ)-1-(q:ℝ)/2)*
      |intermediateTensorCoefficient d q J hqd α f η lam k b| ≤
      ((2:ℝ)^d/(midxFact α:ℝ))*∏i : Fin p,(Sum.elim (fun _ : Fin 2=>(1:ℝ))
        (fun l : Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam (E i)))^θ := by
  /- @proof-region region.native.ActualHigherFactorial begin -/
  intro d q p J hp hqd hqp s θ hs hθ hmargin f hf α hα hr hqr η lam E k b

  obtain ⟨H,xc,a,ha,hH,hxc,hmesh,hformula,heq⟩ := intermediate_actual_tensor_as_mixed (d-q) J p lam b E
  have he : Function.Injective (fun i : Fin p=>(E i).val) := by intro i j hij; apply E.injective; exact Subtype.ext hij
  have hh : 0<((2:ℝ)^J)⁻¹ ∧ ((2:ℝ)^J)⁻¹ ≤ 1 :=
    ⟨by positivity,(inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩
  have hactive : ∀ν : Fin q → Fin 2,∀i,0 ≤ ((2:ℝ)^J)⁻¹*((k i:ℝ)+(ν i:ℕ)) ∧
      ((2:ℝ)^J)⁻¹*((k i:ℝ)+(ν i:ℕ)) ≤ 1 := by
    intro ν i
    have hb : (k i:ℝ)+(ν i:ℕ) ≤ (2:ℝ)^J := by
      have hk := (k i).isLt
      have hv := (ν i).isLt
      exact_mod_cast (show (k i:ℕ)+(ν i:ℕ) ≤ 2^J by omega)
    refine ⟨by positivity,?_⟩
    calc _ ≤ ((2:ℝ)^J)⁻¹*((2:ℝ)^J) := mul_le_mul_of_nonneg_left hb hh.1.le
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hbound := intermediate_coefA_passive_higher_gain_factorial d q p hp hqd hqp s θ hs hθ hmargin f hf α hα hr hqr
    (fun i=>(E i).val) he a ha (((2:ℝ)^J)⁻¹) hh (fun i=>(k i:ℕ)) η hactive H xc hH hxc hmesh
  change (((2:ℝ)^J)⁻¹)^((midxNorm α:ℝ)-1-(q:ℝ)/2)*
    |IntermediateMixed.mixedCenteredDiff
      (fun z=>coefA q (((2:ℝ)^J)⁻¹) (fun w=>partialDeriv f α w/(midxFact α:ℝ))
        (fun i=>α ⟨i,lt_of_lt_of_le i.isLt hqd⟩) η (fun i=>(k i:ℕ))
          (fun j=>(∑i : Fin p,if (E i).val=j then z i else 0)+(if ∃i,(E i).val=j then 0 else a j))) H xc| ≤
      ((2:ℝ)^d/(midxFact α:ℝ))*∏i : Fin p,(H i)^θ at hbound
  rw [←heq] at hbound
  simpa only [intermediateTensorCoefficient,intermediate_sourcePartial_eq,midxFact,Nat.cast_prod,hformula] using hbound
  /- @proof-region region.native.ActualHigherFactorial end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_actual_tensor_higher_gain_factorial

