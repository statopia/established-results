import Statlib.HighDim.MatrixAnalysis.FrobeniusNormSvdRelation
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SvSoftThreshold
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3252733567_2ad20fcd : ∀ (m n r : ℕ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (W Delta : Matrix (Fin m) (Fin n) ℝ)
    (hUorth : Matrix.transpose U * U = 1)
    (hVorth : Matrix.transpose V * V = 1)
    (hUtW : Matrix.transpose U * W = 0)
    (hWV : W * V = 0)
    (hWtr : Statlib.HighDim.MatrixAnalysis.traceInner W
        ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)) =
      Statlib.HighDim.Vocabulary.nuclearNorm
        ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V))),
    Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V + W) Delta ≥
      (-(Real.sqrt (r : ℝ))) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta +
        Statlib.HighDim.Vocabulary.nuclearNorm
          ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)) := by
  /- @proof-region region.target-node.session.9c69b260e4fb70e2 begin -/
  intro m n r U V W Delta hUorth hVorth hUtW hWV hWtr
  have hUtrW : Matrix.transpose W * U = 0 := by
    have h := Matrix.transpose_mul (Matrix.transpose U) W
    rw [Matrix.transpose_transpose] at h
    rw [← h, hUtW, Matrix.transpose_zero]
  have hWP : Matrix.transpose W * (U * Matrix.transpose U) = 0 := by
    rw [← Matrix.mul_assoc, hUtrW, Matrix.zero_mul]
  have hW1P : Matrix.transpose W * (1 - U * Matrix.transpose U) = Matrix.transpose W := by
    rw [Matrix.mul_sub, Matrix.mul_one, hWP, sub_zero]
  have hKey : Matrix.transpose W * ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V))
      = Matrix.transpose W * Delta - (Matrix.transpose W * Delta) * (V * Matrix.transpose V) := by
    conv_lhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW1P, Matrix.mul_sub, Matrix.mul_one]
  have hWVD : (Matrix.transpose W * Delta * (V * Matrix.transpose V)).trace = 0 := by
    have h1 : Matrix.transpose W * Delta * (V * Matrix.transpose V)
        = (Matrix.transpose W * Delta * V) * Matrix.transpose V := by
      rw [← Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm (Matrix.transpose W * Delta * V) (Matrix.transpose V)]
    have h2 : Matrix.transpose V * (Matrix.transpose W * Delta * V) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul W V, hWV, Matrix.transpose_zero]
      simp
    rw [h2]
    simp
  have hWDelta : Statlib.HighDim.MatrixAnalysis.traceInner W Delta
      = Statlib.HighDim.MatrixAnalysis.traceInner W ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V)) := by
    show (Matrix.transpose W * Delta).trace
        = (Matrix.transpose W * ((1 - U * Matrix.transpose U) * Delta * (1 - V * Matrix.transpose V))).trace
    rw [hKey, Matrix.trace_sub, hWVD, sub_zero]
  have hadd : Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V + W) Delta
      = Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V) Delta
        + Statlib.HighDim.MatrixAnalysis.traceInner W Delta := by
    unfold Statlib.HighDim.MatrixAnalysis.traceInner
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  have hfrobUV : Statlib.HighDim.MatrixAnalysis.frobeniusNorm (U * Matrix.transpose V) = Real.sqrt (r : ℝ) := by
    show Real.sqrt (∑ i, ∑ j, (U * Matrix.transpose V) i j ^ 2) = Real.sqrt (r : ℝ)
    have hsvd := (Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation (U * Matrix.transpose V)).2.2
    rw [← hsvd]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose U) U (Matrix.transpose V), hUorth, Matrix.one_mul]
    rw [Matrix.trace_mul_comm V (Matrix.transpose V), hVorth]
    simp
  have hCS : Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V) Delta
      ≥ -(Real.sqrt (r : ℝ)) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta := by
    have hCSgen : ∀ (A B : Matrix (Fin m) (Fin n) ℝ),
        |Statlib.HighDim.MatrixAnalysis.traceInner A B| ≤
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm A * Statlib.HighDim.MatrixAnalysis.frobeniusNorm B := by
      intro A B
      have htb : Statlib.HighDim.MatrixAnalysis.traceInner A B = A.vec ⬝ᵥ B.vec := by
        show (A.transpose * B).trace = A.vec ⬝ᵥ B.vec
        rw [Matrix.vec_dotProduct_vec]
      have hfa : Statlib.HighDim.MatrixAnalysis.frobeniusNorm A = Real.sqrt (A.vec ⬝ᵥ A.vec) := by
        show Real.sqrt (∑ i, ∑ j, A i j ^ 2) = Real.sqrt (A.vec ⬝ᵥ A.vec)
        congr 1
        rw [← (Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation A).2.2]
        exact (Matrix.vec_dotProduct_vec A A).symm
      have hfb : Statlib.HighDim.MatrixAnalysis.frobeniusNorm B = Real.sqrt (B.vec ⬝ᵥ B.vec) := by
        show Real.sqrt (∑ i, ∑ j, B i j ^ 2) = Real.sqrt (B.vec ⬝ᵥ B.vec)
        congr 1
        rw [← (Statlib.HighDim.MatrixAnalysis.frobenius_norm_svd_relation B).2.2]
        exact (Matrix.vec_dotProduct_vec B B).symm
      rw [htb, hfa, hfb]
      have hsq2 : (A.vec ⬝ᵥ B.vec) ^ 2 ≤ (A.vec ⬝ᵥ A.vec) * (B.vec ⬝ᵥ B.vec) := by
        simpa [dotProduct, pow_two] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin m))
            (fun x => A.vec x) (fun x => B.vec x)
      have hP : 0 ≤ A.vec ⬝ᵥ A.vec := by
        simp only [dotProduct]
        exact Finset.sum_nonneg (fun x _ => mul_self_nonneg (A.vec x))
      have hQ : 0 ≤ B.vec ⬝ᵥ B.vec := by
        simp only [dotProduct]
        exact Finset.sum_nonneg (fun x _ => mul_self_nonneg (B.vec x))
      have hsq3 : (A.vec ⬝ᵥ B.vec) ^ 2
          ≤ (Real.sqrt (A.vec ⬝ᵥ A.vec) * Real.sqrt (B.vec ⬝ᵥ B.vec)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ]
        exact hsq2
      have habs : |A.vec ⬝ᵥ B.vec| ≤ Real.sqrt (A.vec ⬝ᵥ A.vec) * Real.sqrt (B.vec ⬝ᵥ B.vec) := by
        have h1 : Real.sqrt ((A.vec ⬝ᵥ B.vec) ^ 2)
            ≤ Real.sqrt ((Real.sqrt (A.vec ⬝ᵥ A.vec) * Real.sqrt (B.vec ⬝ᵥ B.vec)) ^ 2) :=
          Real.sqrt_le_sqrt hsq3
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
        exact h1
      exact habs
    have hb : |Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V) Delta|
        ≤ Real.sqrt (r : ℝ) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta := by
      have h0 := hCSgen (U * Matrix.transpose V) Delta
      rwa [hfrobUV] at h0
    calc Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V) Delta
        ≥ -|Statlib.HighDim.MatrixAnalysis.traceInner (U * Matrix.transpose V) Delta| := neg_abs_le _
      _ ≥ -(Real.sqrt (r : ℝ) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta) := by linarith [hb]
      _ = -(Real.sqrt (r : ℝ)) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta := by ring
  rw [hadd, hWDelta, hWtr]
  linarith [hCS]
  /- @proof-region region.target-node.session.9c69b260e4fb70e2 end -/

end Statlib.Imported
