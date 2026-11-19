import Lean
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Vocabulary
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Base
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_3213321852_18b94f0d_f18fbe77

namespace PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported.FNN

open scoped BigOperators
open Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
attribute [local instance] Classical.propDecidable

set_option autoImplicit false in
theorem statopia_math_node_219354168_3ab6ea96 : ∀ (d : ℕ) (hd : 2 ≤ d) (c t h : ℝ)
    (M beta : Idx d → ℝ),
    let Ms : ℝ := MStar c M
    let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
      if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
      else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
      else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
      else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
      else (if j.1 = i.1 - (d + 1) then -Ms else 0)
    let bV : Fin (2 * d + 2) → ℝ := fun i =>
      if i.1 = d + 1 then -Ms * t
      else if i.1 = d + 2 then Ms * t
      else if hlate : d + 2 < i.1 then
        (by
          have hlt : i.1 - (d + 1) < d + 1 := by omega
          have hge : 2 ≤ i.1 - (d + 1) := by omega
          exact Ms * beta ⟨⟨i.1 - (d + 1), hlt⟩, hge⟩)
      else 0
    let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
      if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if r.1 = 1 then
        ((if j.1 = d + 1 then -(c / Ms) else 0) + (if j.1 = d + 2 then -(c / Ms) else 0)
          + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0))
      else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
      else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
    let dM : Fin (d + 2) → ℝ := fun r => if r.1 = 1 then c * h / 2 else 0
    let sq2 : ℝ := Real.sqrt 2
    let P : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ := fun r j =>
      if r.1 = 0 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 1 then
        -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 2 then
        ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else if r.1 = 3 then
        -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else (if j.1 = r.1 - 2 then (1 : ℝ) else 0)
    let W2 : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ := fun i j =>
      if i.1 = 0 then
        ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
          + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0))
      else (if j.1 = i.1 + 3 then (1 : ℝ) else 0)
    let p : ℕ → ℕ := fun m =>
      if m = 0 then d + 1 else if m = 1 then 2 * d + 2 else if m = 2 then d + 4 else d + 1
    let net : FNN 2 p :=
      { W := fun m => match m with
          | ⟨0, _⟩ => V
          | ⟨1, _⟩ => P * A
          | ⟨2, _⟩ => W2
        b := fun m => match m with
          | ⟨0, _⟩ => bV
          | ⟨1, _⟩ => P.mulVec dM
          | ⟨2, _⟩ => fun _ => (0 : ℝ) }
    net.splitNorm (2 : Fin (2 + 1)) ≤ 1 := by
  /- @proof-region region.target-node.session.81dcbf1eef68aa1b begin -/
  intro d hd c t h M beta
  intro Ms V bV A dM sq2 P W2 p net
  simp only [splitNorm]
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨I, J, hI, hJ, rfl⟩
  have hIu : I = Finset.univ := by
    simp only [rowFam] at hI
    simpa using hI
  subst hIu
  have hJadm : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      (((P * A) i, (P.mulVec dM) i) : (Fin (2 * d + 2) → ℝ) × ℝ)
        ≠ -((P * A) j, (P.mulVec dM) j) := by
    simpa only [colFam, RowAdm] using hJ
  have hdep := statopia_math_node_3213321852_18b94f0d d hd c h M J hJadm
  have hstep : ∀ B : Matrix (Fin (d + 1)) {j : Fin (d + 4) // j ∈ J} ℝ,
      opNormMat (B.submatrix
          (fun i : {i : Fin (d + 1) // i ∈ (Finset.univ : Finset (Fin (d + 1)))} => i.1)
          (id : {j : Fin (d + 4) // j ∈ J} → {j : Fin (d + 4) // j ∈ J}))
        ≤ opNormMat B := by
    intro B
    simp only [opNormMat]
    refine ContinuousLinearMap.opNorm_le_bound
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix
        (fun i : {i : Fin (d + 1) // i ∈ (Finset.univ : Finset (Fin (d + 1)))} => i.1)
        (id : {j : Fin (d + 4) // j ∈ J} → {j : Fin (d + 4) // j ∈ J}))))
      (norm_nonneg _) (fun x => ?_)
    have hnorm : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix
          (fun i : {i : Fin (d + 1) // i ∈ (Finset.univ : Finset (Fin (d + 1)))} => i.1)
          (id : {j : Fin (d + 4) // j ∈ J} → {j : Fin (d + 4) // j ∈ J})))) x‖
        = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x‖ := by
      simp only [show (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix
              (fun i : {i : Fin (d + 1) // i ∈ (Finset.univ : Finset (Fin (d + 1)))} => i.1)
              (id : {j : Fin (d + 4) // j ∈ J} → {j : Fin (d + 4) // j ∈ J})))) x
            = (Matrix.toEuclideanLin (B.submatrix
              (fun i : {i : Fin (d + 1) // i ∈ (Finset.univ : Finset (Fin (d + 1)))} => i.1)
              (id : {j : Fin (d + 4) // j ∈ J} → {j : Fin (d + 4) // j ∈ J}))) x from rfl,
          show (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x
            = (Matrix.toEuclideanLin B) x from rfl,
          EuclideanSpace.norm_eq, Matrix.ofLp_toEuclideanLin_apply]
      congr 1
      exact Equiv.sum_comp
        (⟨fun i : {i : Fin (d + 1) // i ∈ (Finset.univ : Finset (Fin (d + 1)))} => i.1,
          fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩ :
          {i : Fin (d + 1) // i ∈ (Finset.univ : Finset (Fin (d + 1)))} ≃ Fin (d + 1))
        (fun i : Fin (d + 1) => ‖(B.mulVec x.ofLp) i‖ ^ 2)
    rw [hnorm]
    exact ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x
  exact le_trans
    (hstep (W2.submatrix id (fun j : {j : Fin (d + 4) // j ∈ J} => j.1))) hdep
  /- @proof-region region.target-node.session.81dcbf1eef68aa1b end -/

end

end Statlib.Imported

