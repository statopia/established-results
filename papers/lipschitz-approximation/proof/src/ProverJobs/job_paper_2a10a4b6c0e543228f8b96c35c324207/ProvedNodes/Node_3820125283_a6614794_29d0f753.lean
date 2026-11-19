import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1869526696_3b385552_9edac3b8
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1912291213_5faf8874_c5a8f47f
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2305850881_02f78aea_7e0711db
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2549644642_708d9ccb_8cc305b8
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
theorem statopia_math_node_3820125283_a6614794 : ∀ (d K : ℕ) (N : LNN.FNNRep d K) (C : ℝ) (hC : 0 ≤ C) (hrho : N.rho ≤ C),
    ∃ (D : ℕ) (p : ℕ → ℕ) (T : SSNP.Representation D p)
      (hin : p 0=d+1) (hout : p (D+1)=d+1),
      D ≤ K+1 ∧ SSNP.width D p ≤ N.width+d+1 ∧ SSNP.rho T ≤ 1+C ∧
      ∀ (v : Fin (d+1) → ℝ), (∀j,0≤v j) → 0≤v 0+N.toFun (fun j=>v j.succ) →
        ∀i, SSNP.netFun T (fun j=>v (Fin.cast hin j)) (Fin.cast hout.symm i) =
          @Fin.cons d (fun _=>ℝ) (v 0+N.toFun (fun j=>v j.succ)) (fun j=>v j.succ) i := by
  /- @proof-region region.target-node.session.382aaff1ec31817e begin -/
  intro d K N C hC hrho
  classical
  rcases N with ⟨pN,hp,h0,hl,WN,bN⟩
  subst d
  let N : LNN.FNNRep (pN 0) K := ⟨pN,hp,rfl,hl,WN,bN⟩
  by_cases hnc : ∃ x y : Fin (pN 0) → ℝ, N.toFun x ≠ N.toFun y
  · have hCpos : 0 < C := by
      have hn : 0 ≤ N.rho := by
        unfold LNN.FNNRep.rho
        apply Finset.prod_nonneg
        intro l hl
        unfold LNN.FNNRep.ssnpLayer
        apply Real.sSup_nonneg
        rintro r ⟨I,hI,J,hJ,rfl⟩
        rw [statopia_math_node_3845821441_f1cb30a2]
        exact norm_nonneg _
      by_contra h
      have hz : N.rho=0 := by linarith
      obtain ⟨x,y,hxy⟩ := hnc
      exact hxy (statopia_math_node_2549644642_708d9ccb _ _ N hz x y)
    cases K with
    | zero =>
      let w : Fin (pN 0) → ℝ := fun j=>WN 0 (Fin.cast hl.symm 0) j
      let bias : ℝ := bN 0 (Fin.cast hl.symm 0)
      have hwn : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (fun (_ : Fin 1) (j : Fin (pN 0))=>w j))‖ ≤ C :=
        (le_of_eq (statopia_math_node_1869526696_3b385552 (pN 0) N)).trans hrho
      obtain ⟨p,T,hi,ho,hw,hn,hv⟩ := statopia_math_node_1912291213_5faf8874 (pN 0) w bias C hC hwn
      have hfun : ∀ v : Fin (pN 0+1) → ℝ,
          N.toFun (fun j=>v j.succ) = (∑j : Fin (pN 0),w j*v j.succ)+bias := by
        intro v
        have hidx : Fin.cast hl.symm (0 : Fin 1) =
            (⟨0,by have := hp 1 (by norm_num); omega⟩ : Fin (pN 1)) := by
          apply Fin.ext
          simp
        simp only [LNN.FNNRep.toFun,N,LNN.FNNRep.evalAux,w,bias,hidx]
        rfl
      refine ⟨0,p,T,hi,ho,(by omega),?_,hn,?_⟩
      · exact hw.trans (by omega)
      · intro v hvn hsum i
        have hh := congrFun (hv v) i
        simpa only [hfun,add_assoc] using hh
    | succ K =>
      obtain ⟨p,T,hi,ho,hw,hn,hv⟩ := statopia_math_node_2305850881_02f78aea (pN 0) (K+1) N (by omega) C hCpos hrho hnc
      refine ⟨K+2,p,T,hi,ho,le_rfl,hw,hn,?_⟩
      intro v hvn hsum i
      simpa only [N,Fin.cast_refl] using hv v hvn hsum i
  · let bias : ℝ := N.toFun 0
    have hconst : ∀ x : Fin (pN 0) → ℝ, N.toFun x = bias := by
      intro x
      by_contra h
      exact hnc ⟨x,0,h⟩
    obtain ⟨p,T,hi,ho,hw,hn,hv⟩ := statopia_math_node_1912291213_5faf8874 (pN 0) (fun _=>0) bias 0 le_rfl (by simp; rfl)
    refine ⟨0,p,T,hi,ho,(by omega),?_,?_,?_⟩
    · exact hw.trans (by omega)
    · exact hn.trans (by linarith)
    · intro v hvn hsum i
      have hh := congrFun (hv v) i
      change SSNP.netFun T (fun j=>v (Fin.cast hi j)) (Fin.cast ho.symm i) =
        @Fin.cons (pN 0) (fun _=>ℝ) (v 0+N.toFun (fun j=>v j.succ)) (fun j=>v j.succ) i
      rw [hconst]
      simpa only [zero_mul,Finset.sum_const_zero,add_zero] using hh
  /- @proof-region region.target-node.session.382aaff1ec31817e end -/

end

end Statlib.Imported

