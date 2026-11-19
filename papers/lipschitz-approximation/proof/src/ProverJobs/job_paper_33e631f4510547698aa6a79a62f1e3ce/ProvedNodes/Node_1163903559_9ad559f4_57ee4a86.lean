import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1163903559_9ad559f4 : ∀ (m : ℕ) (hm : 1 ≤ m) (a b : Fin m → ℕ)
    (M : (j : Fin m) → Matrix (Fin (a j)) (Fin (b j)) ℝ),
    Statlib.HighDim.MatrixAnalysis.opNorm
      (Matrix.submatrix
        (Matrix.of
          (fun (p : Σ j : Fin m, Fin (a j)) (q : Σ j : Fin m, Fin (b j)) =>
            if h : p.1 = q.1 then M p.1 p.2 (Fin.cast (congrArg b h).symm q.2) else 0))
        (fun (k : Fin (∑ j : Fin m, a j)) => finSigmaFinEquiv.symm k)
        (fun (l : Fin (∑ j : Fin m, b j)) => finSigmaFinEquiv.symm l))
      ≤ sSup {v : ℝ | ∃ j : Fin m, v = Statlib.HighDim.MatrixAnalysis.opNorm (M j)} := by
  /- @proof-region region.target-node.session.cdd3d734822e0420 begin -/
  classical
  intro m hm a b M
  let B : Matrix (Fin (∑ j : Fin m, a j)) (Fin (∑ j : Fin m, b j)) ℝ :=
    Matrix.submatrix
      (Matrix.of
        (fun (p : Σ j : Fin m, Fin (a j)) (q : Σ j : Fin m, Fin (b j)) =>
          if h : p.1 = q.1 then M p.1 p.2 (Fin.cast (congrArg b h).symm q.2) else 0))
      (fun (k : Fin (∑ j : Fin m, a j)) => finSigmaFinEquiv.symm k)
      (fun (l : Fin (∑ j : Fin m, b j)) => finSigmaFinEquiv.symm l)
  let C : ℝ := sSup {v : ℝ | ∃ j : Fin m, v = HighDim.MatrixAnalysis.opNorm (M j)}
  change HighDim.MatrixAnalysis.opNorm B ≤ C
  have hbdd : BddAbove {v : ℝ | ∃ j : Fin m, v = HighDim.MatrixAnalysis.opNorm (M j)} := by
    refine ⟨Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => HighDim.MatrixAnalysis.opNorm (M j)), ?_⟩
    rintro v ⟨j, rfl⟩
    exact Finset.le_sup' (fun j => HighDim.MatrixAnalysis.opNorm (M j)) (Finset.mem_univ j)
  have hC_bound : ∀ j : Fin m, HighDim.MatrixAnalysis.opNorm (M j) ≤ C := by
    intro j
    exact le_csSup hbdd ⟨j, rfl⟩
  have hC_nonneg : 0 ≤ C := by
    exact le_trans (HighDim.MatrixAnalysis.opNorm_nonneg (M ⟨0, by omega⟩)) (hC_bound ⟨0, by omega⟩)
  have hvec : ∀ x : EuclideanSpace ℝ (Fin (∑ j : Fin m, b j)),
      ‖(Matrix.toEuclideanLin B) x‖ ≤ C * ‖x‖ := by
    intro x
    let xj : (j : Fin m) → EuclideanSpace ℝ (Fin (b j)) :=
      fun j => (EuclideanSpace.equiv (Fin (b j)) ℝ).symm
        (fun i => x.ofLp (finSigmaFinEquiv ⟨j, i⟩))
    have hxnorm : ‖x‖ ^ 2 = ∑ j, ‖xj j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [← (finSigmaFinEquiv (m := m) (n := b)).sum_comp (fun k => ‖x.ofLp k‖ ^ 2)]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      simp [xj]
    have hto : ∀ {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ)
        (y : EuclideanSpace ℝ (Fin c)) (k : Fin r),
        (Matrix.toEuclideanLin A y).ofLp k = (A.mulVec y.ofLp) k := by
      intro r c A y k
      rfl
    have hynorm : ‖(Matrix.toEuclideanLin B) x‖ ^ 2
        = ∑ j, ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ ^ 2 := by
      have hxj_ofLp : ∀ j : Fin m,
          (xj j).ofLp = fun i => x.ofLp (finSigmaFinEquiv ⟨j, i⟩) := by
        intro j
        funext i
        simp [xj]
      have hBmul : ∀ (j : Fin m) (i : Fin (a j)),
          (B.mulVec x.ofLp) (finSigmaFinEquiv ⟨j, i⟩)
            = (M j).mulVec (fun i' => x.ofLp (finSigmaFinEquiv ⟨j, i'⟩)) i := by
        intro j i
        change (∑ l : Fin (∑ j : Fin m, b j),
            B (finSigmaFinEquiv ⟨j, i⟩) l * x.ofLp l)
          = ∑ i' : Fin (b j), M j i i' * x.ofLp (finSigmaFinEquiv ⟨j, i'⟩)
        rw [← (finSigmaFinEquiv (m := m) (n := b)).sum_comp
          (fun l => B (finSigmaFinEquiv ⟨j, i⟩) l * x.ofLp l)]
        rw [Fintype.sum_sigma]
        simp only [B, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
        let F : Fin m → ℝ := fun j' => ∑ i', (if h : j = j' then M j i (Fin.cast (congrArg b h).symm i') else 0) * x.ofLp (finSigmaFinEquiv ⟨j', i'⟩)
        have hFj : F j = ∑ i', M j i i' * x.ofLp (finSigmaFinEquiv ⟨j, i'⟩) := by
          dsimp only [F]
          apply Finset.sum_congr rfl
          intro i' _
          simp
        have hzero : ∑ j' ∈ Finset.univ.erase j, F j' = 0 := by
          apply Finset.sum_eq_zero
          intro j' hj
          rw [Finset.mem_erase] at hj
          dsimp only [F]
          have hne' : j ≠ j' := hj.1.symm
          simp [hne']
        have hsplit : ∑ j' : Fin m, F j' = F j + ∑ j' ∈ Finset.univ.erase j, F j' := by
          conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
          rw [Finset.sum_insert]
          simp
        calc
          ∑ j' : Fin m, F j' = F j + ∑ j' ∈ Finset.univ.erase j, F j' := hsplit
          _ = F j + 0 := by rw [hzero]
          _ = F j := by ring
          _ = ∑ i', M j i i' * x.ofLp (finSigmaFinEquiv ⟨j, i'⟩) := hFj
      have hcoord : ∀ (j : Fin m) (i : Fin (a j)),
          ((Matrix.toEuclideanLin B) x).ofLp (finSigmaFinEquiv ⟨j, i⟩)
            = ((Matrix.toEuclideanLin (M j)) (xj j)).ofLp i := by
        intro j i
        rw [hto B x (finSigmaFinEquiv ⟨j, i⟩), hto (M j) (xj j) i, hBmul j i,
          hxj_ofLp j]
      rw [EuclideanSpace.norm_sq_eq]
      rw [← (finSigmaFinEquiv (m := m) (n := a)).sum_comp
        (fun k => ‖(Matrix.toEuclideanLin B x).ofLp k‖ ^ 2)]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord j i]
    have hsum : ∑ j, ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ ^ 2
        ≤ C ^ 2 * ∑ j, ‖xj j‖ ^ 2 := by
      calc
        ∑ j, ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ ^ 2
            ≤ ∑ j, (HighDim.MatrixAnalysis.opNorm (M j)) ^ 2 * ‖xj j‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              have h := HighDim.MatrixAnalysis.opNorm_vec_le (M j) (xj j)
              have hnn : (0 : ℝ) ≤ ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ := norm_nonneg _
              have hbc : (0 : ℝ) ≤ HighDim.MatrixAnalysis.opNorm (M j) * ‖xj j‖ :=
                mul_nonneg (HighDim.MatrixAnalysis.opNorm_nonneg (M j)) (norm_nonneg _)
              have hsq : ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ ^ 2
                  ≤ (HighDim.MatrixAnalysis.opNorm (M j) * ‖xj j‖) ^ 2 := by
                calc
                  ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ ^ 2
                      = ‖(Matrix.toEuclideanLin (M j)) (xj j)‖
                          * ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ := by ring
                  _ ≤ (HighDim.MatrixAnalysis.opNorm (M j) * ‖xj j‖)
                        * (HighDim.MatrixAnalysis.opNorm (M j) * ‖xj j‖) :=
                      mul_le_mul h h hnn hbc
                  _ = (HighDim.MatrixAnalysis.opNorm (M j) * ‖xj j‖) ^ 2 := by ring
              simpa [mul_pow] using hsq
        _ ≤ ∑ j, C ^ 2 * ‖xj j‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_right
                (by simpa [pow_two] using
                  mul_self_le_mul_self (HighDim.MatrixAnalysis.opNorm_nonneg (M j)) (hC_bound j))
                (sq_nonneg _)
        _ = C ^ 2 * ∑ j, ‖xj j‖ ^ 2 := by
              rw [Finset.mul_sum]
    have hmain : ‖(Matrix.toEuclideanLin B) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      calc
        ‖(Matrix.toEuclideanLin B) x‖ ^ 2
            = ∑ j, ‖(Matrix.toEuclideanLin (M j)) (xj j)‖ ^ 2 := hynorm
        _ ≤ C ^ 2 * ∑ j, ‖xj j‖ ^ 2 := hsum
        _ = C ^ 2 * ‖x‖ ^ 2 := by rw [← hxnorm]
        _ = (C * ‖x‖) ^ 2 := by ring
    have habs := (sq_le_sq.mp hmain)
    simpa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hC_nonneg (norm_nonneg _))] using habs
  rw [HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC_nonneg
  intro x
  simpa using hvec x
  /- @proof-region region.target-node.session.cdd3d734822e0420 end -/

end Statlib.Imported

