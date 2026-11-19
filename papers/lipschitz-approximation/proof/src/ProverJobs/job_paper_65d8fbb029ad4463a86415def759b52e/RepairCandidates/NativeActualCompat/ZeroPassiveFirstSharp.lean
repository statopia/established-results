import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.SourceFTC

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
theorem intermediate_zero_passive_first_gain_sharp : ∀ (d : ℕ) (s : ℝ) (hs : 2<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (j : Fin d) (x : Fin d → ℝ) (h : ℝ) (hh : 0<h ∧ h ≤ 1) (hmaps : Set.MapsTo (fun t : ℝ=>x+t•(h•dirVec j)) (Set.Icc (0:ℝ) 1) (unitCube d)),
    h^(-(1/2:ℝ))*|partialDeriv f (fun i=>([j] : List (Fin d)).count i) x-
      partialDeriv f (fun i=>([j] : List (Fin d)).count i) (x+h•dirVec j)| ≤ 1 := by
  /- @proof-region region.native.ZeroPassiveFirstSharp begin -/
  intro d s hs f hf j x h hh hmaps

  let α : Fin d → ℕ := fun i=>([j,j] : List (Fin d)).count i
  have hα : midxNorm α=2 := by dsimp [α];simp [midxNorm,List.count_cons,Finset.sum_add_distrib]
  have hceil : 2<Nat.ceil s := by exact_mod_cast hs.trans_le (Nat.le_ceil s)
  have hαord : midxNorm α ≤ Nat.ceil s-1 := by omega
  have hfact : midxFact α=2 := by
    have he (i : Fin d) : ((α i).factorial)=(if i=j then 2 else 1) := by
      by_cases hi : i=j
      · subst i;norm_num [α]
      · simp [α,List.count_cons,hi,Ne.symm hi]
    simp only [midxFact,he]
    simp
  have hi : |∫t : ℝ in (0:ℝ)..1,partialDeriv f α (x+t•(h•dirVec j))| ≤ 1 := by
    have hb : ∀t∈Set.uIoc (0:ℝ) 1,‖partialDeriv f α (x+t•(h•dirVec j))‖ ≤ 1 := by
      intro t ht
      have ht' : t∈Set.Ioc (0:ℝ) 1 := by simpa only [Set.uIoc_of_le zero_le_one] using ht
      exact (Real.norm_eq_abs _).symm ▸ hf.2.1 α hαord _ (hmaps ⟨ht'.1.le,ht'.2⟩)
    simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hftc := intermediate_source_first_derivative_FTC hs hf j x h hmaps
  change _ = -2*h*∫t : ℝ in (0:ℝ)..1,partialDeriv f α (x+t•(h•dirVec j))/(midxFact α:ℝ) at hftc
  rw [hfact,Nat.cast_ofNat] at hftc
  simp_rw [div_eq_mul_inv] at hftc
  rw [intervalIntegral.integral_mul_const] at hftc
  have he : partialDeriv f (fun i=>([j] : List (Fin d)).count i) x-
      partialDeriv f (fun i=>([j] : List (Fin d)).count i) (x+h•dirVec j) =
      -h*∫t : ℝ in (0:ℝ)..1,partialDeriv f α (x+t•(h•dirVec j)) := by
    norm_num at hftc
    nlinarith
  rw [he,abs_mul,abs_neg,abs_of_pos hh.1,←mul_assoc]
  calc
    _ ≤ h^(-(1/2:ℝ))*h := mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hh.1.le _) hh.1.le) hi
    _ = h^(1/2:ℝ) := by
      calc
        h^(-(1/2:ℝ))*h=h^(-(1/2:ℝ))*h^(1:ℝ) := by rw [Real.rpow_one]
        _ = h^(-(1/2:ℝ)+1) := by rw [Real.rpow_add hh.1]
        _ = h^(1/2:ℝ) := by norm_num
    _ ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  /- @proof-region region.native.ZeroPassiveFirstSharp end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_zero_passive_first_gain_sharp

