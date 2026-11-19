import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2799777615_c590fc1f_5d1fbf22
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2986887255_e1f465e2_7e651faf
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
theorem statopia_math_node_4152630410_666a1a09 : ∀ (d D : ℕ) (p : ℕ → ℕ) (R : ReluNet d D p) (hfull : (Finset.univ : Finset (Fin (p (D+1)))) ∈
      Iota (R.W ⟨D,Nat.lt_succ_self D⟩) (R.b ⟨D,Nat.lt_succ_self D⟩)),
    let T : SSNP.Representation D p := ⟨R.W,R.b⟩
    (∀ v, SSNP.netFun T v = R.output v) ∧ SSNP.rho T ≤ R.rho := by
  /- @proof-region region.target-node.session.4aba053b86128faf begin -/
  intro d D p R hfull
  classical
  let T : SSNP.Representation D p := ⟨R.W,R.b⟩
  have hreindex : ∀ (m n : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
      (J : Finset (Fin n)),
      opNorm (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n))
        = HighDim.MatrixAnalysis.opNorm (W.submatrix (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
            (⇑(J.orderEmbOfFin (rfl : J.card = J.card)))) := by
    intro m n W I J
    have h1 : opNorm (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n))
        = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
            (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n))‖ := rfl
    rw [HighDim.MatrixAnalysis.opNorm_eq_l2, h1, ← Matrix.l2_opNorm_def]
    exact statopia_math_node_2986887255_e1f465e2 m n W I J
  have hfamily : ∀ (k : Fin (D+1)) (J : Finset (Fin (p k.val))),
      J ∈ SSNP.Ifam T k.castSucc ↔ J ∈ R.levelIdx k := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · intro J
      simp [SSNP.Ifam, SSNP.IfamAux, ReluNet.levelIdx]
    · intro J
      simp [SSNP.Ifam, SSNP.IfamAux, SSNP.Iadmiss, ReluNet.levelIdx, Iota, T,
        show ¬ (j:ℕ)=D from by omega]
      rfl
  have hnn : ∀ k, 0 ≤ R.ssnpFactor k := by
    intro k
    unfold ReluNet.ssnpFactor ssnp
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    exact norm_nonneg _
  have hfactors : ∀ k : Fin (D+1), SSNP.ssnp T k ≤ R.ssnpFactor k := by
    intro k
    unfold SSNP.ssnp
    apply Real.sSup_le _ (hnn k)
    rintro c ⟨I,hI,J,hJ,rfl⟩
    have hJ' := (hfamily k J).mp hJ
    have hI' : I ∈ Iota (R.W k) (R.b k) := by
      by_cases hk : k.val = D
      · have he : k = ⟨D,Nat.lt_succ_self D⟩ := Fin.ext hk
        subst k
        have hiu : I = Finset.univ := by
          simpa [SSNP.Ifam, SSNP.IfamAux] using hI
        simpa only [hiu] using hfull
      · simpa [SSNP.Ifam, SSNP.IfamAux, SSNP.Iadmiss, Iota, T, hk] using hI
    have hb : BddAbove {r : ℝ | ∃ I ∈ Iota (R.W k) (R.b k), ∃ J ∈ R.levelIdx k,
        r = opNorm ((R.W k).submatrix (Subtype.val : ↥I → Fin (p (k.val+1)))
          (Subtype.val : ↥J → Fin (p k.val)))} := by
      apply (Set.finite_range (fun q : Finset (Fin (p (k.val+1))) × Finset (Fin (p k.val)) =>
        opNorm ((R.W k).submatrix (Subtype.val : ↥q.1 → Fin (p (k.val+1)))
          (Subtype.val : ↥q.2 → Fin (p k.val))))).bddAbove.mono
      rintro r ⟨I,hI,J,hJ,rfl⟩
      exact ⟨(I,J),rfl⟩
    change HighDim.MatrixAnalysis.opNorm ((R.W k).submatrix
      (⇑(I.orderEmbOfFin (rfl : I.card=I.card)))
      (⇑(J.orderEmbOfFin (rfl : J.card=J.card)))) ≤ R.ssnpFactor k
    exact (le_of_eq (hreindex (p (k.val+1)) (p k.val) (R.W k) I J).symm).trans
      (le_csSup hb ⟨I,hI',J,hJ',rfl⟩)
  constructor
  · intro v
    exact (statopia_math_node_2799777615_c590fc1f D p d T v).symm
  · unfold SSNP.rho ReluNet.rho
    exact Finset.prod_le_prod (fun k _ => by
      unfold SSNP.ssnp
      apply Real.sSup_nonneg
      rintro r ⟨I,hI,J,hJ,rfl⟩
      exact norm_nonneg _) (fun k _ => hfactors k)
  /- @proof-region region.target-node.session.4aba053b86128faf end -/

end

end Statlib.Imported

