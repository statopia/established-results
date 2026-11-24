import Statlib.HighDim.Concentration.HansonWright
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3652286582_c38ffb49_52633c0a

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open scoped Matrix.Norms.L2Operator

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3486385664_94894a90 : ∀ (m n r : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (Sig : Matrix (Fin r) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (h1 : A = U * Sig * Matrix.transpose V)
    (h2 : Matrix.transpose U * U = (1 : Matrix (Fin r) (Fin r) ℝ))
    (h3 : Matrix.transpose V * V = (1 : Matrix (Fin r) (Fin r) ℝ))
    (h4 : ∀ i j : Fin r, i ≠ j → Sig i j = 0)
    (h5 : ∀ i : Fin r, 0 ≤ Sig i i),
    Statlib.HighDim.Vocabulary.nuclearNorm A = ∑ i : Fin r, Sig i i := by
  /- @proof-region region.target-node.session.7a24031e93d3db82 begin -/
  intro m n r A U Sig V h1 h2 h3 h4 h5
  have hti : ∀ (p q : ℕ) (X Y : Matrix (Fin p) (Fin q) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner X Y = (Matrix.transpose X * Y).trace := by
    intro p q X Y
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.transpose_apply]
    try rw [Finset.sum_comm]
  have htrdiag : ∀ M : Matrix (Fin r) (Fin r) ℝ, M.trace = ∑ i, M i i := by
    intro M
    simp [Matrix.trace, Matrix.diag]
  have hSigT : Matrix.transpose Sig = Sig := by
    ext i j
    rw [Matrix.transpose_apply]
    by_cases hij : i = j
    · rw [hij]
    · rw [h4 i j hij, h4 j i (Ne.symm hij)]
  have hAT : Matrix.transpose A = V * Matrix.transpose Sig * Matrix.transpose U := by
    rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hfact : ∀ X : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner A X
        = ∑ a, Sig a a * (Matrix.transpose U * X * V) a a := by
    intro X
    calc Statlib.HighDim.MatrixAnalysis.traceInner A X
        = (Matrix.transpose A * X).trace := hti m n A X
      _ = ((V * Sig * Matrix.transpose U) * X).trace := by rw [hAT, hSigT]
      _ = (V * (Sig * (Matrix.transpose U * X))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Sig * (Matrix.transpose U * X)) * V).trace :=
            Matrix.trace_mul_comm V (Sig * (Matrix.transpose U * X))
      _ = (Sig * (Matrix.transpose U * X * V)).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ a, Sig a a * (Matrix.transpose U * X * V) a a := by
            rw [htrdiag]
            apply Finset.sum_congr rfl
            intro a _
            rw [Matrix.mul_apply, Finset.sum_eq_single a]
            · intro b _ hb
              rw [h4 a b (Ne.symm hb), zero_mul]
            · intro hmem
              exact absurd (Finset.mem_univ a) hmem
  have hop_mul : ∀ {p q s : ℕ} (P : Matrix (Fin p) (Fin q) ℝ) (Q : Matrix (Fin q) (Fin s) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm (P * Q)
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm P * Statlib.HighDim.MatrixAnalysis.opNorm Q := by
    intro p q s P Q
    simpa only [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2] using Matrix.l2_opNorm_mul P Q
  have h0op : ∀ (p q : ℕ),
      Statlib.HighDim.MatrixAnalysis.opNorm (0 : Matrix (Fin p) (Fin q) ℝ) ≤ 1 := by
    intro p q
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
    simp
  have hUop : Statlib.HighDim.MatrixAnalysis.opNorm U ≤ 1 := by
    have h := statopia_math_node_3652286582_c38ffb49 m r r U (1 : Matrix (Fin r) (Fin r) ℝ)
      (0 : Matrix (Fin m) (Fin r) ℝ) h2 (by simp) (by simp) (by simp) (h0op m r)
    simpa using h
  have hVop : Statlib.HighDim.MatrixAnalysis.opNorm V ≤ 1 := by
    have h := statopia_math_node_3652286582_c38ffb49 r n r (1 : Matrix (Fin r) (Fin r) ℝ) V
      (0 : Matrix (Fin r) (Fin n) ℝ) (by simp) h3 (by simp) (by simp) (h0op r n)
    rw [← Statlib.HighDim.MatrixAnalysis.opNorm_transpose]
    simpa using h
  have hupper : Statlib.HighDim.Vocabulary.nuclearNorm A ≤ ∑ i, Sig i i := by
    rw [Statlib.HighDim.MatrixAnalysis.nuclearNorm_eq_iSup_opNorm_le_one A]
    refine Real.iSup_le ?_ ?_
    · intro X
      have hXop : Statlib.HighDim.MatrixAnalysis.opNorm (X : Matrix (Fin m) (Fin n) ℝ) ≤ 1 := X.2
      have hMop : Statlib.HighDim.MatrixAnalysis.opNorm
          (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ) * V) ≤ 1 := by
        have h1 := hop_mul (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ)) V
        have h2 := hop_mul (Matrix.transpose U) (X : Matrix (Fin m) (Fin n) ℝ)
        have hUt : Statlib.HighDim.MatrixAnalysis.opNorm (Matrix.transpose U) ≤ 1 := by
          rw [Statlib.HighDim.MatrixAnalysis.opNorm_transpose]
          exact hUop
        have e1 : Statlib.HighDim.MatrixAnalysis.opNorm (Matrix.transpose U)
            * Statlib.HighDim.MatrixAnalysis.opNorm (X : Matrix (Fin m) (Fin n) ℝ) ≤ 1 := by
          nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (Matrix.transpose U),
            Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (X : Matrix (Fin m) (Fin n) ℝ)]
        have e2 : Statlib.HighDim.MatrixAnalysis.opNorm
            (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ)) ≤ 1 := le_trans h2 e1
        have e3 : Statlib.HighDim.MatrixAnalysis.opNorm
            (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ))
            * Statlib.HighDim.MatrixAnalysis.opNorm V ≤ 1 := by
          nlinarith [Statlib.HighDim.MatrixAnalysis.opNorm_nonneg
            (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ))]
        exact le_trans h1 e3
      have hentry : ∀ a : Fin r,
          (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ) * V) a a ≤ 1 := by
        intro a
        have h1 := Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm
          (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ) * V) a a
        have h2 : ‖(Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ) * V)‖ ≤ 1 := by
          rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
          exact hMop
        exact (abs_le.mp (le_trans h1 h2)).2
      rw [hfact (X : Matrix (Fin m) (Fin n) ℝ)]
      have hterm : ∀ a : Fin r,
          Sig a a * (Matrix.transpose U * (X : Matrix (Fin m) (Fin n) ℝ) * V) a a ≤ Sig a a := by
        intro a
        have h := mul_le_mul_of_nonneg_left (hentry a) (h5 a)
        simpa using h
      exact Finset.sum_le_sum (fun a _ => hterm a)
    · exact Finset.sum_nonneg (fun i _ => h5 i)
  have hUV : Matrix.transpose U * (U * Matrix.transpose V) * V
      = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    simp only [Matrix.mul_assoc, h3, Matrix.mul_one, h2]
  have htri : Statlib.HighDim.MatrixAnalysis.traceInner A (U * Matrix.transpose V)
      = ∑ i, Sig i i := by
    rw [hfact (U * Matrix.transpose V), hUV]
    simp
  have hop_UV : Statlib.HighDim.MatrixAnalysis.opNorm (U * Matrix.transpose V) ≤ 1 := by
    have h := statopia_math_node_3652286582_c38ffb49 m n r U V
      (0 : Matrix (Fin m) (Fin n) ℝ) h2 h3 (by simp) (by simp) (h0op m n)
    simpa using h
  have hlower : (∑ i, Sig i i) ≤ Statlib.HighDim.Vocabulary.nuclearNorm A := by
    have hdual := Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op A (U * Matrix.transpose V)
    have hnn := (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg A).1
    calc (∑ i, Sig i i)
        = Statlib.HighDim.MatrixAnalysis.traceInner A (U * Matrix.transpose V) := htri.symm
      _ ≤ Statlib.HighDim.Vocabulary.nuclearNorm A
            * Statlib.HighDim.MatrixAnalysis.opNorm (U * Matrix.transpose V) := hdual
      _ ≤ Statlib.HighDim.Vocabulary.nuclearNorm A * 1 := mul_le_mul_of_nonneg_left hop_UV hnn
      _ = Statlib.HighDim.Vocabulary.nuclearNorm A := mul_one _
  exact le_antisymm hupper hlower
  /- @proof-region region.target-node.session.7a24031e93d3db82 end -/

end Statlib.Imported
