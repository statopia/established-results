import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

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
theorem intermediate_first_holder_low_smoothness : ∀ {d : ℕ} (s : ℝ) (hs : 3/2<s) (hs2 : s ≤ 2) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s 1) (j : Fin d) (x : Fin d → ℝ) (h : ℝ) (hh : 0<h ∧ h ≤ 1) (hx : x∈unitCube d) (hy : x+h•dirVec j∈unitCube d),
    h^(-(1/2:ℝ))*|partialDeriv f (fun i=>([j] : List (Fin d)).count i) x-
      partialDeriv f (fun i=>([j] : List (Fin d)).count i) (x+h•dirVec j)| ≤ 1 := by
  /- @proof-region region.native.FirstLowSmoothness begin -/
  intro d s hs hs2 f hf j x h hh hx hy

  let α : Fin d → ℕ := fun i=>([j] : List (Fin d)).count i
  have hα : midxNorm α=1 := by dsimp [α];simp [midxNorm,List.count_cons]
  have hceil : Nat.ceil s=2 := by
    have hlo : 1<Nat.ceil s := by exact_mod_cast (show (1:ℝ)<(Nat.ceil s:ℝ) from lt_of_lt_of_le (by linarith) (Nat.le_ceil s))
    have hhi : Nat.ceil s ≤ 2 := Nat.ceil_le.mpr hs2
    omega
  have hnorm : l2norm (x-(x+h•dirVec j))=h := by
    have he : ∑i : Fin d,((x-(x+h•dirVec j)) i)^2=h^2 := by
      rw [Finset.sum_eq_single j]
      · simp [dirVec]
      · intro i hi hij
        simp [dirVec,hij]
      · intro hj;exact False.elim (hj (Finset.mem_univ _))
    rw [l2norm,he,Real.sqrt_sq_eq_abs,abs_of_pos hh.1]
  have hne : x≠x+h•dirVec j := by
    intro he
    have h := congrArg (fun z : Fin d → ℝ=>z j) he
    simp [dirVec] at h
    linarith
  have hb := hf.2.2 α (by omega) x hx (x+h•dirVec j) hy hne
  rw [hnorm,hceil] at hb
  norm_num at hb
  have hdif : |partialDeriv f α x-partialDeriv f α (x+h•dirVec j)| ≤ h^(s-1) :=
    (div_le_one (Real.rpow_pos_of_pos hh.1 _)).mp hb
  change h^(-(1/2:ℝ))*|partialDeriv f α x-partialDeriv f α (x+h•dirVec j)| ≤ 1
  calc
    _ ≤ h^(-(1/2:ℝ))*h^(s-1) := mul_le_mul_of_nonneg_left hdif (Real.rpow_nonneg hh.1.le _)
    _ = h^(s-3/2) := by rw [←Real.rpow_add hh.1];congr 1;ring
    _ ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by linarith)
  /- @proof-region region.native.FirstLowSmoothness end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_first_holder_low_smoothness

