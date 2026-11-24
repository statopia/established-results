import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_264348802_5d703669 : ∀ (m n r : ℕ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ)
    (hU : Matrix.transpose U * U = (1 : Matrix (Fin r) (Fin r) ℝ))
    (hV : Matrix.transpose V * V = (1 : Matrix (Fin r) (Fin r) ℝ)),
    frobSq (U * Matrix.transpose U * B
        + ((1 : Matrix (Fin m) (Fin m) ℝ) - U * Matrix.transpose U) * B
            * (V * Matrix.transpose V)) ≤ frobSq B := by
  /- @proof-region region.target-node.session.6e6bc75f5d6bb256 begin -/
  intro m n r U V B hU hV
  have hfrob : ∀ {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ),
      frobSq A = (Matrix.transpose A * A).trace :=
    fun A => Statlib.HighDim.MatrixAnalysis.frobSq_eq_trace A
  set P : Matrix (Fin m) (Fin m) ℝ := U * Matrix.transpose U with hP
  set Q : Matrix (Fin m) (Fin m) ℝ := 1 - P with hQ
  set R : Matrix (Fin n) (Fin n) ℝ := V * Matrix.transpose V with hR
  set S : Matrix (Fin n) (Fin n) ℝ := 1 - R with hS
  have hPt : Matrix.transpose P = P := by
    rw [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hQt : Matrix.transpose Q = Q := by
    rw [hQ, Matrix.transpose_sub, Matrix.transpose_one, hPt]
  have hRt : Matrix.transpose R = R := by
    rw [hR, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hSt : Matrix.transpose S = S := by
    rw [hS, Matrix.transpose_sub, Matrix.transpose_one, hRt]
  have hPP : P * P = P := by
    rw [hP]
    calc (U * Matrix.transpose U) * (U * Matrix.transpose U)
        = ((U * Matrix.transpose U) * U) * Matrix.transpose U := by
            rw [← Matrix.mul_assoc]
      _ = (U * (Matrix.transpose U * U)) * Matrix.transpose U := by
            rw [Matrix.mul_assoc U (Matrix.transpose U) U]
      _ = (U * (1 : Matrix (Fin r) (Fin r) ℝ)) * Matrix.transpose U := by rw [hU]
      _ = U * Matrix.transpose U := by rw [Matrix.mul_one]
  have hRR : R * R = R := by
    rw [hR]
    calc (V * Matrix.transpose V) * (V * Matrix.transpose V)
        = ((V * Matrix.transpose V) * V) * Matrix.transpose V := by
            rw [← Matrix.mul_assoc]
      _ = (V * (Matrix.transpose V * V)) * Matrix.transpose V := by
            rw [Matrix.mul_assoc V (Matrix.transpose V) V]
      _ = (V * (1 : Matrix (Fin r) (Fin r) ℝ)) * Matrix.transpose V := by rw [hV]
      _ = V * Matrix.transpose V := by rw [Matrix.mul_one]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self,
      sub_zero]
  have hSS : S * S = S := by
    rw [hS, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hRR, sub_self,
      sub_zero]
  have hPQ : P * Q = 0 := by
    rw [hQ, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hRS : R * S = 0 := by
    rw [hS, Matrix.mul_sub, Matrix.mul_one, hRR, sub_self]
  have hSR : S * R = 0 := by
    rw [hS, Matrix.sub_mul, Matrix.one_mul, hRR, sub_self]
  have hP1 : P + Q = 1 := by rw [hQ]; abel
  have hRS1 : R + S = 1 := by rw [hS]; abel
  have hPB : P * B + Q * B = B := by
    rw [← Matrix.add_mul, hP1, Matrix.one_mul]
  have hBB : Matrix.transpose B * B
      = Matrix.transpose B * P * B + Matrix.transpose B * Q * B := by
    calc Matrix.transpose B * B
        = Matrix.transpose B * (P * B + Q * B) := by rw [hPB]
      _ = Matrix.transpose B * (P * B) + Matrix.transpose B * (Q * B) := by
            rw [Matrix.mul_add]
      _ = Matrix.transpose B * P * B + Matrix.transpose B * Q * B := by
            rw [← Matrix.mul_assoc (Matrix.transpose B) P B,
              ← Matrix.mul_assoc (Matrix.transpose B) Q B]
  have hQB2 : Matrix.transpose B * Q * B
      = Matrix.transpose B * Q * B * R + Matrix.transpose B * Q * B * S := by
    calc Matrix.transpose B * Q * B
        = Matrix.transpose B * Q * B * (R + S) := by rw [hRS1, Matrix.mul_one]
      _ = Matrix.transpose B * Q * B * R + Matrix.transpose B * Q * B * S := by
            rw [Matrix.mul_add]
  have hXsq : Matrix.transpose (P * B + Q * B * R) * (P * B + Q * B * R)
      = Matrix.transpose B * P * B + R * Matrix.transpose B * Q * B * R := by
    have ht : Matrix.transpose (P * B + Q * B * R)
        = Matrix.transpose B * P + R * (Matrix.transpose B * Q) := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, hPt, hQt, hRt]
    rw [ht]
    simp only [Matrix.add_mul, Matrix.mul_add]
    have t1 : (Matrix.transpose B * P) * (P * B) = Matrix.transpose B * P * B := by
      rw [Matrix.mul_assoc (Matrix.transpose B) P (P * B),
        ← Matrix.mul_assoc P P B, hPP, Matrix.mul_assoc (Matrix.transpose B) P B]
    have t2 : (Matrix.transpose B * P) * (Q * B * R) = 0 := by
      rw [Matrix.mul_assoc (Matrix.transpose B) P (Q * B * R),
        ← Matrix.mul_assoc P (Q * B) R, ← Matrix.mul_assoc P Q B, hPQ]
      simp
    have t3 : (R * (Matrix.transpose B * Q)) * (P * B) = 0 := by
      rw [Matrix.mul_assoc R (Matrix.transpose B * Q) (P * B),
        Matrix.mul_assoc (Matrix.transpose B) Q (P * B), ← Matrix.mul_assoc Q P B, hQP]
      simp
    have t4 : (R * (Matrix.transpose B * Q)) * (Q * B * R)
        = R * Matrix.transpose B * Q * B * R := by
      rw [Matrix.mul_assoc R (Matrix.transpose B * Q) (Q * B * R),
        Matrix.mul_assoc (Matrix.transpose B) Q (Q * B * R),
        ← Matrix.mul_assoc Q (Q * B) R, ← Matrix.mul_assoc Q Q B, hQQ]
      simp only [Matrix.mul_assoc]
    rw [t1, t2, t3, t4]
    abel
  have hQBSsq : Matrix.transpose (Q * B * S) * (Q * B * S)
      = S * Matrix.transpose B * Q * B * S := by
    have ht2 : Matrix.transpose (Q * B * S) = S * (Matrix.transpose B * Q) := by
      simp only [Matrix.transpose_mul, hSt, hQt]
    rw [ht2]
    rw [Matrix.mul_assoc S (Matrix.transpose B * Q) (Q * B * S),
      Matrix.mul_assoc (Matrix.transpose B) Q (Q * B * S),
      ← Matrix.mul_assoc Q (Q * B) S, ← Matrix.mul_assoc Q Q B, hQQ]
    simp only [Matrix.mul_assoc]
  have hcyc2 : (S * Matrix.transpose B * Q * B * S).trace
      = (Matrix.transpose B * Q * B * S).trace := by
    have e1 : S * Matrix.transpose B * Q * B * S
        = S * (Matrix.transpose B * Q * B * S) := by simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm S (Matrix.transpose B * Q * B * S)]
    rw [Matrix.mul_assoc (Matrix.transpose B * Q * B) S S, hSS]
  have hcyctr : (R * Matrix.transpose B * Q * B * R).trace
      = (Matrix.transpose B * Q * B * R).trace := by
    have e1 : R * Matrix.transpose B * Q * B * R
        = R * (Matrix.transpose B * Q * B * R) := by simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm R (Matrix.transpose B * Q * B * R)]
    rw [Matrix.mul_assoc (Matrix.transpose B * Q * B) R R, hRR]
  have htX : frobSq (P * B + Q * B * R)
      = (Matrix.transpose B * P * B).trace
        + (R * Matrix.transpose B * Q * B * R).trace := by
    rw [hfrob, hXsq, Matrix.trace_add]
  have htB : frobSq B
      = (Matrix.transpose B * P * B).trace + (Matrix.transpose B * Q * B).trace := by
    rw [hfrob, hBB, Matrix.trace_add]
  have htQB : (Matrix.transpose B * Q * B).trace
      = (Matrix.transpose B * Q * B * R).trace
        + (Matrix.transpose B * Q * B * S).trace := by
    conv_lhs => rw [hQB2]
    rw [Matrix.trace_add]
  have htQBS : (Matrix.transpose B * Q * B * S).trace = frobSq (Q * B * S) := by
    rw [hfrob, hQBSsq, ← hcyc2]
  have hkey : frobSq (P * B + Q * B * R) + frobSq (Q * B * S) = frobSq B := by
    linarith [htX, htB, htQB, hcyctr, htQBS]
  have hnn : (0 : ℝ) ≤ frobSq (Q * B * S) := by
    unfold frobSq
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  linarith [hkey, hnn]
  /- @proof-region region.target-node.session.6e6bc75f5d6bb256 end -/

end Statlib.Imported
