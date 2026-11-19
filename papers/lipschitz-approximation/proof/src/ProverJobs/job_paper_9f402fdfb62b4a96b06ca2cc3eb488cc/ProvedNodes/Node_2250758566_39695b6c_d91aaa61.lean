import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_1805955932_80f22bee_6ecfbba2

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2250758566_39695b6c : layerNorm
        (⟨fun l => if l = 0 then 2 else 3,
          fun l i j =>
            if l = 0 then
              (if (j : ℕ) = 0 then (if (i : ℕ) = 2 then (0 : ℝ) else (1 / 2 : ℝ))
                else (if (i : ℕ) = 1 then (0 : ℝ) else (1 / 2 : ℝ)))
            else 0,
          fun _ _ => 0⟩ : Net 0) 0 = Real.sqrt 3 / 2 ∧
      layerNorm
        (⟨fun l => if l = 0 then 3 else 1,
          fun l i j =>
            if l = 0 then (if (j : ℕ) = 0 then (2 : ℝ) else (-2 : ℝ)) else 0,
          fun _ _ => 0⟩ : Net 0) 0 = 2 * Real.sqrt 3 := by
  /- @proof-region region.target-node.session.5534616ab8939b8f begin -/
  classical
  have hlay : ∀ (Θ : Net 0), layerNorm Θ 0 =
      subOpNorm (Θ.W 0) (Finset.univ : Finset (Fin (Θ.dim (0 + 1)))) (Finset.univ : Finset (Fin (Θ.dim 0))) := by
    intro Θ
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = subOpNorm (Θ.W 0) (Finset.univ : Finset (Fin (Θ.dim (0 + 1))))
        (Finset.univ : Finset (Fin (Θ.dim 0))) := ⟨_, rfl⟩
    rw [← hc]
    have h1 : fam Θ (0 + 1) = {(Finset.univ : Finset (Fin (Θ.dim (0 + 1))))} := by
      unfold fam
      rw [dif_neg (show ¬ (0 + 1 = 0) from by decide), dif_pos rfl]
    have h0 : fam Θ 0 = {(Finset.univ : Finset (Fin (Θ.dim 0)))} := by
      unfold fam
      rw [dif_pos rfl]
    unfold layerNorm
    rw [h1, h0]
    have hset : {x : ℝ | ∃ I ∈ ({(Finset.univ : Finset (Fin (Θ.dim (0 + 1))))} : Finset (Finset (Fin (Θ.dim (0 + 1))))),
        ∃ J ∈ ({(Finset.univ : Finset (Fin (Θ.dim 0)))} : Finset (Finset (Fin (Θ.dim 0)))),
          x = subOpNorm (Θ.W 0) I J} = ({c} : Set ℝ) := by
      ext x
      simp [hc]
    rw [hset]
    have hLUB := Real.isLUB_sSup (s := ({(c)} : Set ℝ)) ⟨c, by simp⟩
      ⟨c, by intro b hb; simp at hb; exact le_of_eq hb⟩
    have hlow : c ≤ sSup ({(c)} : Set ℝ) := hLUB.1 (by simp)
    have hup : sSup ({(c)} : Set ℝ) ≤ c := hLUB.2 (by intro b hb; simp at hb; exact le_of_eq hb)
    exact le_antisymm hup hlow
  have hsub : ∀ (r p : ℕ) (M : Matrix (Fin r) (Fin p) ℝ),
      subOpNorm M (Finset.univ : Finset (Fin r)) (Finset.univ : Finset (Fin p)) = matOpNorm M := by
    intro r p M
    let er : Fin r ≃ ↥(Finset.univ : Finset (Fin r)) :=
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩, invFun := fun i => i.1,
        left_inv := fun i => rfl, right_inv := fun i => rfl }
    let ep : ↥(Finset.univ : Finset (Fin p)) ≃ Fin p :=
      { toFun := fun j => j.1, invFun := fun j => ⟨j, Finset.mem_univ j⟩,
        left_inv := fun j => rfl, right_inv := fun j => rfl }

    have hop : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
          (fun (i : ↥(Finset.univ : Finset (Fin r))) (j : ↥(Finset.univ : Finset (Fin p))) => M i j)
        = ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ er).toLinearIsometry.toContinuousLinearMap).comp
            (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).comp
              ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ep).toLinearIsometry.toContinuousLinearMap)) := by
      ext x i
      show ((Matrix.toEuclideanLin (fun (i : ↥(Finset.univ : Finset (Fin r))) (j : ↥(Finset.univ : Finset (Fin p))) => M i j)) x).ofLp i
        = (((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ er))
            ((Matrix.toEuclideanLin M) ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ep) x))).ofLp i
      simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Matrix.ofLp_toEuclideanLin_apply]
      have hrow : ∀ (i : ↥(Finset.univ : Finset (Fin r))), er.symm i = i.1 := fun i => rfl
      have hcol : ∀ (j' : Fin p), ep.symm j' = ⟨j', Finset.mem_univ j'⟩ := fun j' => rfl
      have hP0 : ∀ (z : ↥(Finset.univ : Finset (Fin p)) → ℝ),
          (Equiv.piCongrLeft' (fun _ => ℝ) ep) z = fun j' => z (ep.symm j') := fun z => rfl
      have hP : ∀ (z : ↥(Finset.univ : Finset (Fin p)) → ℝ),
          (Equiv.piCongrLeft' (fun _ => ℝ) ep) z = fun j' => z ⟨j', Finset.mem_univ j'⟩ := by
        intro z
        rw [hP0]
        funext j'
        rw [hcol]
      have hR0 : ∀ (u : Fin r → ℝ),
          (Equiv.piCongrLeft' (fun _ => ℝ) er) u = fun i' => u (er.symm i') := fun u => rfl
      have hR : ∀ (u : Fin r → ℝ) (i : ↥(Finset.univ : Finset (Fin r))),
          (Equiv.piCongrLeft' (fun _ => ℝ) er) u i = u i.1 := by
        intro u i
        rw [hR0]
        exact congrArg u (hrow i)
      rw [hP, hR]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_attach (Finset.univ : Finset (Fin p))
        (fun j' : Fin p => M i.1 j' * x.ofLp ⟨j', Finset.mem_univ j'⟩)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      congr 1
    have key : ∀ (f : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin r)),
        ‖((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ er).toLinearIsometry.toContinuousLinearMap).comp
            (f.comp ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ep).toLinearIsometry.toContinuousLinearMap))‖
          = ‖f‖ := by
      intro f
      rw [LinearIsometry.norm_toContinuousLinearMap_comp]
      rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    exact (congrArg (fun f => ‖f‖) hop).trans (key _)


  refine ⟨?_, ?_⟩
  · rw [hlay, hsub]
    exact statopia_math_node_1805955932_80f22bee.1
  · rw [hlay, hsub]
    exact statopia_math_node_1805955932_80f22bee.2



  /- @proof-region region.target-node.session.5534616ab8939b8f end -/

end Statlib.Imported

