import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3845821441_f1cb30a2_a6516f5c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_460137566_500ad6b9 : ∀ (d D : ℕ) (N : LNN.FNNRep d D),
    ∃ R : ReluNet d D N.p,
      (∀ v : Fin (N.p 0) → ℝ,
        R.eval N.hp_last v = N.toFun (fun i => v (Fin.cast N.hp_zero.symm i))) ∧
      R.rho ≤ N.rho := by
  /- @proof-region region.target-node.session.b414e88c98876894 begin -/
  intro d D N
  classical
  let R : ReluNet d D N.p := ⟨(fun j => N.W j.val), (fun j => N.b j.val)⟩
  have hhid : ∀ k, k ≤ D → ∀ x : Fin (N.p 0) → ℝ, R.hidVec k x = N.evalAux k x := by
    intro k
    induction k with
    | zero => intro hk x; rfl
    | succ k ih =>
      intro hk x
      simp only [ReluNet.hidVec, dif_pos (show k < D by omega)]
      rw [ih (by omega)]
      rfl
  have hfamily : ∀ (k : Fin (D+1)) (J : Finset (Fin (N.p k.val))),
      J ∈ R.levelIdx k ↔ J ∈ N.rowFam k.val := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · intro J; simp [ReluNet.levelIdx, LNN.FNNRep.rowFam]
    · intro J
      simp [ReluNet.levelIdx, LNN.FNNRep.rowFam, LNN.admissibleRows, Iota, R]
  have hnn : ∀ l, 0 ≤ N.ssnpLayer l := by
    intro l
    unfold LNN.FNNRep.ssnpLayer
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    rw [statopia_math_node_3845821441_f1cb30a2]
    exact norm_nonneg _
  have hfactor : ∀ k : Fin (D+1), R.ssnpFactor k ≤ N.ssnpLayer k.val := by
    intro k
    unfold ReluNet.ssnpFactor ssnp
    apply Real.sSup_le _ (hnn k.val)
    rintro c ⟨I,hI,J,hJ,rfl⟩
    change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      ((N.W k.val).submatrix (Subtype.val : ↥I → Fin (N.p (k.val+1)))
        (Subtype.val : ↥J → Fin (N.p k.val))))‖ ≤ N.ssnpLayer k.val
    rw [← statopia_math_node_3845821441_f1cb30a2]
    have hJ' : J ∈ N.rowFam k.val := (hfamily k J).mp hJ
    have hb : BddAbove {r : ℝ | ∃ I ∈ N.rowFamAbove k.val,
        ∃ J ∈ N.rowFam k.val, r = LNN.subOpNorm (N.W k.val) I J} := by
      apply (Set.finite_range (fun p : Finset (Fin (N.p (k.val+1))) × Finset (Fin (N.p k.val)) =>
        LNN.subOpNorm (N.W k.val) p.1 p.2)).bddAbove.mono
      rintro r ⟨I,hI,J,hJ,rfl⟩
      exact ⟨(I,J),rfl⟩
    by_cases hlast : k.val = D
    · have hdim : N.p (k.val+1) = 1 := by rw [hlast, N.hp_last]
      haveI : Subsingleton (Fin (N.p (k.val+1))) := by rw [hdim]; infer_instance
      by_cases hi : I.Nonempty
      · have hiu : I = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro i
          obtain ⟨j,hj⟩ := hi
          simpa only [Subsingleton.elim j i] using hj
        have hI' : I ∈ N.rowFamAbove k.val := by
          simp [LNN.FNNRep.rowFamAbove, hlast, hiu]
        exact le_csSup hb ⟨I,hI',J,hJ',rfl⟩
      · have hie : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
        subst I
        have he : LNN.subOpNorm (N.W k.val) ∅ J = 0 := by
          unfold LNN.subOpNorm
          simp only [Finset.sum_empty, Real.sqrt_zero]
          have hs : {x : Fin (N.p k.val) → ℝ | (∑ j ∈ J, (x j)^2) ≤ 1 ∧ ∀j,j∉J→x j=0}.Nonempty :=
            ⟨0, by simp⟩
          simp [hs]
        rw [he]
        exact hnn _
    · have hI' : I ∈ N.rowFamAbove k.val := by
        simp only [LNN.FNNRep.rowFamAbove, if_neg (show ¬ k.val+1=D+1 by omega)]
        simpa [LNN.admissibleRows, Iota, R] using hI
      exact le_csSup hb ⟨I,hI',J,hJ',rfl⟩
  refine ⟨R, ?_, ?_⟩
  · intro v
    unfold ReluNet.eval ReluNet.output LNN.FNNRep.toFun
    rw [hhid D le_rfl]
    rfl
  · unfold ReluNet.rho LNN.FNNRep.rho
    have hprod : (∏ k : Fin (D+1), N.ssnpLayer k.val) = ∏ l ∈ Finset.range (D+1), N.ssnpLayer l := by
      apply Finset.prod_bij (fun k _ => k.val)
      · intro k hk; exact Finset.mem_range.mpr k.isLt
      · intro a ha b hb h; exact Fin.ext h
      · intro l hl; exact ⟨⟨l, Finset.mem_range.mp hl⟩,Finset.mem_univ _,rfl⟩
      · intro k hk; rfl
    rw [← hprod]
    apply Finset.prod_le_prod _ (fun k _ => hfactor k)
    intro k hk
    unfold ReluNet.ssnpFactor ssnp
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    exact norm_nonneg _
  /- @proof-region region.target-node.session.b414e88c98876894 end -/

end

end Statlib.Imported

