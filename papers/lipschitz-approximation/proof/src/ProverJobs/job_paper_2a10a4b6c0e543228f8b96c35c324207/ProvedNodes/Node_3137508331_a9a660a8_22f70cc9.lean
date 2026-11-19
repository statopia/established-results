import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported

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
theorem statopia_math_node_3137508331_a9a660a8 : ∀ (k M : ℕ) (hk : 2 ≤ k) (hM : 1 ≤ M),
    ∃ (D : ℕ) (p : ℕ → ℕ) (Theta : SSNP.Representation D p) (h0 : p 0 = k)
      (hout : p (D + 1) = 1),
      SSNP.width D p ≤ 10 * k ∧
      (D : ℝ) ≤ ((k : ℝ) + 1) * ((M : ℝ) + 1) ∧
      SSNP.rho Theta ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ k ∧
      (∀ x : Fin k → ℝ, x ∈ Statlib.Imported.unitCube k →
        0 ≤ SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0) ∧
        SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0) ≤ 1) ∧
      (∀ x : Fin k → ℝ, x ∈ Statlib.Imported.unitCube k → (∏ j : Fin k, x j) = 0 →
        SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0) = 0) ∧
      (∀ x : Fin k → ℝ, x ∈ Statlib.Imported.unitCube k →
        |SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0) -
            ∏ j : Fin k, x j| ≤
          6 * ((2 : ℝ) ^ k - 1) * Real.rpow 2 (-(2 * (M : ℝ)))) := by
  /- @proof-region region.target-node.session.a1a06e1244a69cf9 begin -/
  classical
  have carrier_matrix_reindex_le {α β α' β' : Type}
      [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
      [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
      (er : α' ≃ α) (ec : β' ≃ β) (A : Matrix α β ℝ) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix er ec))‖ ≤
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y : EuclideanSpace ℝ β := WithLp.toLp 2 (fun j => x.ofLp (ec.symm j))
    have hy : ‖y‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      change (∑ j : β, ‖x.ofLp (ec.symm j)‖ ^ 2) = ∑ j : β', ‖x.ofLp j‖ ^ 2
      exact ec.symm.sum_comp (fun j : β' => ‖x.ofLp j‖ ^ 2)
    have hout : ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ =
        ‖(Matrix.toEuclideanLin A) y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      change (∑ i : α', ‖∑ j : β', A (er i) (ec j) * x.ofLp j‖ ^ 2) =
        ∑ i : α, ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2
      calc
        _ = ∑ i : α', ‖∑ j : β, A (er i) j * x.ofLp (ec.symm j)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          congr 2
          simpa only [Equiv.symm_apply_apply] using
            (ec.sum_comp (fun j : β => A (er i) j * x.ofLp (ec.symm j)))
        _ = _ := er.sum_comp (fun i : α => ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2)
    change ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ ≤ _
    rw [hout, ← hy]
    exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) y

  have carrier_matrix_reindex {α β α' β' : Type}
      [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
      [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
      (er : α' ≃ α) (ec : β' ≃ β) (A : Matrix α β ℝ) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix er ec))‖ =
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    apply le_antisymm (carrier_matrix_reindex_le er ec A)
    have h := carrier_matrix_reindex_le er.symm ec.symm (A.submatrix er ec)
    simpa only [Matrix.submatrix_submatrix, Function.comp_def, Equiv.apply_symm_apply,
      Matrix.submatrix_id_id] using h


  let RNet := PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net
  let oldEval := @PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux
  let fromRNet {D : ℕ} (N : RNet D) : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D N.dims := ⟨N.W,N.b⟩
  have fromRNet_eval {D : ℕ} (N : RNet D) (x : Fin (N.dims 0) → ℝ) :
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun (fromRNet N) x = oldEval N (D+1) le_rfl x := by
    have aux : ∀ l : ℕ, ∀ hl : l < D+2,
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D N.dims (fromRNet N) ⟨l,hl⟩ x = oldEval N l (by omega) x := by
      intro l
      induction l with
      | zero => intro hl; rfl
      | succ l ih =>
        intro hl
        have h := ih (by omega)
        change (if l+1=D+1 then
          PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (N.W ⟨l,by omega⟩) (N.b ⟨l,by omega⟩)
            (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D N.dims (fromRNet N) ⟨l,by omega⟩ x)
          else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (N.W ⟨l,by omega⟩) (N.b ⟨l,by omega⟩)
            (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D N.dims (fromRNet N) ⟨l,by omega⟩ x))) = _
        rw [h]
        rfl
    exact aux (D+1) (by omega)

  have fromRNet_cols {D : ℕ} (N : RNet D) (j : Fin (D+1))
      (J : Finset (Fin (N.dims j.val))) :
      J ∈ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam (fromRNet N) j.castSucc ↔ J ∈
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N j.val (by omega) := by
    classical
    rcases j with ⟨j,hj⟩
    cases j with
    | zero => simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols]
    | succ j =>
      have hne : j ≠ D := by omega
      simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,hne,fromRNet,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss,
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols,
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible]

  have fromRNet_rows {D : ℕ} (N : RNet D) (j : Fin (D+1))
      (I : Finset (Fin (N.dims (j.val+1)))) :
      I ∈ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam (fromRNet N) j.succ ↔ I ∈
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N j.val (by omega) := by
    classical
    by_cases h : j.val = D
    · simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,h,
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows]
    · simp [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux,h,fromRNet,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss,
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows,
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible]

  have fromRNet_subnorm {D : ℕ} (N : RNet D) (j : Fin (D+1))
      (I : Finset (Fin (N.dims (j.val+1)))) (J : Finset (Fin (N.dims j.val))) :
      Statlib.HighDim.MatrixAnalysis.opNorm ((N.W j).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) =
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          ((N.W j).submatrix (fun i : I => i.val) (fun i : J => i.val)) := by
    classical
    let A : Matrix I J ℝ := fun i k => N.W j i k
    have h := carrier_matrix_reindex (I.orderIsoOfFin rfl).toEquiv (J.orderIsoOfFin rfl).toEquiv A
    simpa only [Statlib.HighDim.MatrixAnalysis.opNorm,
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm,
      A, Matrix.submatrix_apply, Finset.coe_orderIsoOfFin_apply] using h

  have fromRNet_ssnp {D : ℕ} (N : RNet D) (j : Fin (D+1)) :
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp (fromRNet N) j =
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N j := by
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt
    congr 1
    ext v
    constructor
    · rintro ⟨I,hI,J,hJ,hv⟩
      exact ⟨I,(fromRNet_rows N j I).mp hI,J,(fromRNet_cols N j J).mp hJ,
        hv.trans (fromRNet_subnorm N j I J)⟩
    · rintro ⟨I,hI,J,hJ,hv⟩
      exact ⟨I,(fromRNet_rows N j I).mpr hI,J,(fromRNet_cols N j J).mpr hJ,
        hv.trans (fromRNet_subnorm N j I J).symm⟩

  have fromRNet_rho {D : ℕ} (N : RNet D) :
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho (fromRNet N) =
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N := by
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho
    exact Finset.prod_congr rfl (fun j _ => fromRNet_ssnp N j)

  have ssnp_continuous {D : ℕ} {p : ℕ → ℕ} (Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p) :
      Continuous (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta) := by
    have aux : ∀ i : Fin (D+2), Continuous (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p Theta i) := by
      intro i
      refine Fin.induction (motive := fun i => Continuous (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p Theta i)) ?_ ?_ i
      · exact continuous_id
      · intro j ih
        have ha : Continuous (fun x => PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (Theta.W j) (Theta.b j)
            (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux D p Theta j.castSucc x)) := by
          apply continuous_pi
          intro r
          exact (continuous_finset_sum Finset.univ (fun c _ =>
            continuous_const.mul ((continuous_apply c).comp ih))).add continuous_const
        change Continuous (fun x => if j.val+1=D+1 then _ else _)
        by_cases h : j.val+1=D+1
        · simpa only [h,if_pos] using ha
        · simp only [h,if_neg]
          apply continuous_pi
          intro r
          exact ((continuous_apply r).comp ha).max continuous_const
    exact aux (Fin.last (D+1))

  intro k M hk hM
  obtain ⟨phi,hss,hrange,hzero,herr⟩ :=
    (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.paper_d74d92e956af485fba4679cc0a460516 k M hk hM).2 M hM
  obtain ⟨N,h0,hout,⟨_,hwidth,_⟩,hrho,hfun⟩ := hss
  let Theta := fromRNet N
  have hval : ∀ x : Fin k → ℝ,
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0) = phi x := by
    intro x
    rw [fromRNet_eval]
    rw [hfun x]
    unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar
    have castfun : ∀ (a b : ℕ) (h : a=b) (z : Fin b → ℝ),
        (fun i : Fin a => z (Fin.cast h i)) = h.symm ▸ z := by
      intro a b h z
      subst b
      rfl
    rw [castfun]
    rfl
  have hm_le : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k ≤ k := by
    unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.natCeil_logb_natCast]
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hC : 1 ≤ 3 * Real.sqrt (2 * Real.exp 1) := by
    have hexp : 1 ≤ Real.exp (1:ℝ) := Real.one_le_exp (by norm_num)
    have hs : 1 ≤ Real.sqrt (2 * Real.exp 1) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      nlinarith
    linarith
  refine ⟨_,N.dims,Theta,h0,hout,?_,?_,?_,?_,?_,?_⟩
  · exact Finset.sup_le (fun l hl => hwidth l (by have h := Finset.mem_range.mp hl; omega))
  · push_cast
    have hm : (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k : ℝ) ≤ k := by exact_mod_cast hm_le
    nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  · rw [fromRNet_rho]
    exact le_trans hrho (pow_le_pow_right₀ hC hm_le)
  · intro x hx
    rw [hval]
    exact hrange x hx
  · intro x hx hz
    rw [hval]
    exact hzero x hx hz
  · intro x hx
    rw [hval]
    have hphi : Continuous phi := by
      have hnet := ssnp_continuous Theta
      have hin : Continuous (fun x : Fin k → ℝ => fun i : Fin (N.dims 0) => x (Fin.cast h0 i)) :=
        continuous_pi (fun i => continuous_apply (Fin.cast h0 i))
      have hv := (continuous_apply (Fin.cast hout.symm 0)).comp (hnet.comp hin)
      exact hv.congr (fun x => hval x)
    have hcont : Continuous (fun x : Fin k → ℝ => |phi x - ∏ j : Fin k, x j|) := by
      exact (hphi.sub (continuous_finset_prod Finset.univ (fun j _ => continuous_apply j))).abs
    have hbd : BddAbove ((fun x : Fin k → ℝ => |phi x - ∏ j : Fin k, x j|) '' unitCube k) :=
      (isCompact_Icc.image hcont).bddAbove
    have hpoint := le_csSup hbd (Set.mem_image_of_mem _ hx)
    have hexp : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2*M) =
        Real.rpow 2 (-(2*(M:ℝ))) := by
      unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg
      have he : Real.rpow 2 (-(2 * (M : ℝ))) = (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
        rw [show -(2 * (M : ℝ)) = ((-(2 * (M : ℤ)) : ℤ) : ℝ) by push_cast; ring]
        exact Real.rpow_intCast 2 _
      rw [he, zpow_neg]
      congr 1
    have hpow : (2:ℝ) ^ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k ≤ (2:ℝ)^k :=
      pow_le_pow_right₀ (by norm_num) hm_le
    exact le_trans hpoint (le_trans herr (by
      rw [hexp]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by norm_num) _)))


  /- @proof-region region.target-node.session.a1a06e1244a69cf9 end -/

end

end Statlib.Imported

