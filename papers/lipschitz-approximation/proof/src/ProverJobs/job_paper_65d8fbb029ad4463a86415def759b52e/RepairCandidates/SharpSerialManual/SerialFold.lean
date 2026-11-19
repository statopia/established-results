import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.AffineCarrier_zero_affine_ssnp

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
set_option maxRecDepth 10000
theorem sharp_zero_serial_fold : ∀ {d : ℕ} {ι : Type} (L : List ι) (f : ι → (Fin d→ℝ) → ℝ) (B : ι → ℝ) (hB : ∀i,0≤B i) (hb : ∀i x, x∈unitCube d → |f i x|≤B i) (U : ι → (Fin (d+1)→ℝ) → (Fin (d+1)→ℝ)) (hu : ∀i v, (∀j,0≤v j) → 0≤v 0+f i (fun j=>v j.succ) →
      U i v=@Fin.cons d (fun _=>ℝ) (v 0+f i (fun j=>v j.succ)) (fun j=>v j.succ)) (x : Fin d→ℝ) (hx : x∈unitCube d) (S : ℝ) (hS : (L.map B).sum≤S),
    L.foldl (fun v i=>U i v) (@Fin.cons d (fun _=>ℝ) S x) =
      @Fin.cons d (fun _=>ℝ) (S+(L.map (fun i=>f i x)).sum) x := by
  /- @proof-region region.native.SerialFold begin -/
  intro d ι L f B hB hb U hu x hx S hS
  have hsum : ∀ Q : List ι, 0≤(Q.map B).sum := by
    intro Q
    apply List.sum_nonneg
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact hB i
  induction L generalizing S with
  | nil => simp
  | cons i L ih =>
    have ht : (L.map B).sum ≤ S+f i x := by
      have hf := (abs_le.mp (hb i x hx)).1
      simp only [List.map_cons,List.sum_cons] at hS
      linarith
    have hs0 : 0≤S := (hsum (i::L)).trans hS
    have hs1 : 0≤S+f i x := (hsum L).trans ht
    have hv : ∀j : Fin (d+1), 0≤@Fin.cons d (fun _=>ℝ) S x j := by
      intro j
      refine Fin.cases ?_ (fun k=>?_) j
      · exact hs0
      · exact hx.1 k
    have he : U i (@Fin.cons d (fun _=>ℝ) S x) = @Fin.cons d (fun _=>ℝ) (S+f i x) x := by
      simpa only [Fin.cons_zero,Fin.cons_succ] using hu i (@Fin.cons d (fun _=>ℝ) S x) hv hs1
    rw [List.foldl_cons,he,ih (S+f i x) ht]
    simp only [List.map_cons,List.sum_cons]
    congr 1
    ring
  /- @proof-region region.native.SerialFold end -/
#print axioms sharp_zero_serial_fold
end
end Statlib.Imported.SharpSerialManual

