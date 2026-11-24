import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_1219623350_122bf110_63490b13
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_1664294540_373b75fa_aff0d02c
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_171138981_9b56beaf_d34fbe06
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_2851232268_70a9b5a2_7b2f6b1f
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_764646020_95fbd08a_80f108b5





open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2361963976_e7c2ac88 : ∀ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : TensorFrame k E)
    (lamLR lamSP : ℝ) (I_LR I_SP : Finset (Fin k))
    (Mstar Delta : E)
    (hlamLR : I_LR.Nonempty → 0 ≤ lamLR)
    (hlamSP : I_SP.Nonempty → 0 ≤ lamSP)
    (rr : Fin k → ℕ)
    (U : (l : Fin k) → Matrix (Fin (F.nrows l)) (Fin (rr l)) ℝ)
    (Sig : (l : Fin k) → Matrix (Fin (rr l)) (Fin (rr l)) ℝ)
    (V : (l : Fin k) → Matrix (Fin (F.ncols l)) (Fin (rr l)) ℝ)
    (W : (l : Fin k) → Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ)
    (hArank : ∀ l ∈ I_LR, Matrix.rank (F.unf l Mstar) = rr l)
    (hAfact : ∀ l ∈ I_LR, F.unf l Mstar = U l * Sig l * Matrix.transpose (V l))
    (hUorth : ∀ l ∈ I_LR, Matrix.transpose (U l) * U l = 1)
    (hVorth : ∀ l ∈ I_LR, Matrix.transpose (V l) * V l = 1)
    (hSigDiag : ∀ l ∈ I_LR, ∀ i j : Fin (rr l), i ≠ j → Sig l i j = 0)
    (hSigNonneg : ∀ l ∈ I_LR, ∀ i : Fin (rr l), 0 ≤ Sig l i i)
    (hWnormal : ∀ l ∈ I_LR,
      ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U l * Matrix.transpose (U l)) * W l *
          ((1 : Matrix (Fin (F.ncols l)) (Fin (F.ncols l)) ℝ) - V l * Matrix.transpose (V l))
        = W l)
    (hWop : ∀ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.opNorm (W l) ≤ 1)
    (G : (p : Fin k) → Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ)
    (hG : ∀ p ∈ I_SP, ∀ i : Fin (F.nrows p),
      G p i =
        (if F.unf p Mstar i ≠ 0 then
          (fun j : Fin (F.ncols p) => F.unf p Mstar i j / rowL2 (F.unf p Mstar i))
         else
          (if F.unf p Delta i ≠ 0 then
            (fun j : Fin (F.ncols p) => F.unf p Delta i j / rowL2 (F.unf p Delta i))
           else (0 : Fin (F.ncols p) → ℝ)))),
    inner ℝ
        (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (U l * Matrix.transpose (V l) + W l))
          + lamSP • (∑ p ∈ I_SP, (F.unf p).symm (G p))) Delta
      ≤ Rpen F lamLR lamSP I_LR I_SP (Mstar + Delta)
        - Rpen F lamLR lamSP I_LR I_SP Mstar := by
  /- @proof-region region.target-node.session.38d93b32f18bc176 begin -/
  classical
  intro k E instNA instIP F lamLR lamSP I_LR I_SP Mstar Delta hlamLR hlamSP rr U Sig V W
    hArank hAfact hUorth hVorth hSigDiag hSigNonneg hWnormal hWop G hG
  have hnorm : ∀ (M N : E), ‖M + N‖ ^ 2 - ‖M - N‖ ^ 2 = 4 * inner ℝ M N := by
    intro M N
    rw [← real_inner_self_eq_norm_sq (M + N), ← real_inner_self_eq_norm_sq (M - N)]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_comm N M]
    ring
  have hpair : ∀ (l : Fin k) (X : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
      inner ℝ ((F.unf l).symm X) Delta
        = Statlib.HighDim.MatrixAnalysis.traceInner X (F.unf l Delta) := by
    intro l X
    have hti : ∀ (A B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
        Statlib.HighDim.MatrixAnalysis.traceInner A B = ∑ i, ∑ j, A i j * B i j := by
      intro A B
      simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    have hquad : ∀ (A B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
        frobSq (A + B) - frobSq (A - B) = 4 * ∑ i, ∑ j, A i j * B i j := by
      intro A B
      show (∑ i, ∑ j, (A i j + B i j) ^ 2) - ∑ i, ∑ j, (A i j - B i j) ^ 2
        = 4 * ∑ i, ∑ j, A i j * B i j
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hgen : ∀ (M M' : E), 4 * inner ℝ M M'
        = 4 * Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l M) (F.unf l M') := by
      intro M M'
      rw [hti (F.unf l M) (F.unf l M'), ← hquad (F.unf l M) (F.unf l M'),
        ← map_add (F.unf l) M M', ← map_sub (F.unf l) M M',
        ← F.frob_norm l (M + M'), ← F.frob_norm l (M - M'), hnorm M M']
    have h2 := hgen ((F.unf l).symm X) Delta
    simp only [LinearEquiv.apply_symm_apply] at h2
    linarith [h2]
  have hlr : ∀ l ∈ I_LR,
      Statlib.HighDim.MatrixAnalysis.traceInner
          (U l * Matrix.transpose (V l) + W l) (F.unf l Delta)
        ≤ Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (Mstar + Delta))
          - Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar) := by
    intro l hl
    have h := statopia_math_node_764646020_95fbd08a (F.nrows l) (F.ncols l) (rr l)
      (F.unf l Mstar) (U l) (Sig l) (V l) (W l) (F.unf l Delta)
      (hAfact l hl) (hUorth l hl) (hVorth l hl) (hSigDiag l hl) (hSigNonneg l hl)
      (hWnormal l hl) (hWop l hl)
    have e : F.unf l (Mstar + Delta) = F.unf l Mstar + F.unf l Delta :=
      map_add (F.unf l) Mstar Delta
    rw [e]
    exact h
  have hsp : ∀ p ∈ I_SP,
      Statlib.HighDim.MatrixAnalysis.traceInner (G p) (F.unf p Delta)
        ≤ l21Norm (F.unf p (Mstar + Delta)) - l21Norm (F.unf p Mstar) := by
    intro p hp
    have h := statopia_math_node_1664294540_373b75fa (F.nrows p) (F.ncols p)
      (F.unf p Mstar) (F.unf p Delta) (G p) (hG p hp)
    have e : F.unf p (Mstar + Delta) = F.unf p Mstar + F.unf p Delta :=
      map_add (F.unf p) Mstar Delta
    rw [e]
    exact h
  have hLHS : inner ℝ (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (U l * Matrix.transpose (V l) + W l))
        + lamSP • (∑ p ∈ I_SP, (F.unf p).symm (G p))) Delta
      = lamLR * (∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner
            (U l * Matrix.transpose (V l) + W l) (F.unf l Delta))
        + lamSP * (∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (G p) (F.unf p Delta)) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    simp only [sum_inner, hpair]
  have h1 : lamLR * (∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner
        (U l * Matrix.transpose (V l) + W l) (F.unf l Delta))
      ≤ lamLR * (∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (Mstar + Delta))
          - Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun l hl => mul_le_mul_of_nonneg_left (hlr l hl) (hlamLR ⟨l, hl⟩))
  have h2 : lamSP * (∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (G p) (F.unf p Delta))
      ≤ lamSP * (∑ p ∈ I_SP, (l21Norm (F.unf p (Mstar + Delta)) - l21Norm (F.unf p Mstar))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hsp p hp) (hlamSP ⟨p, hp⟩))
  have hRpen : Rpen F lamLR lamSP I_LR I_SP (Mstar + Delta)
        - Rpen F lamLR lamSP I_LR I_SP Mstar
      = lamLR * (∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (Mstar + Delta))
            - Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar)))
        + lamSP * (∑ p ∈ I_SP, (l21Norm (F.unf p (Mstar + Delta)) - l21Norm (F.unf p Mstar))) := by
    simp only [Rpen, RLR, RSP]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [hLHS, hRpen]
  linarith [h1, h2]
  /- @proof-region region.target-node.session.38d93b32f18bc176 end -/

end Statlib.Imported
