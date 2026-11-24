import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SvSoftThreshold
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_410647288_6759a39a_e5da768f
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_4227425196_8c928d62_88c43323


open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_171138981_9b56beaf : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    (∀ D : Matrix (Fin m) (Fin n) ℝ,
      l21Norm D =
          l21Norm (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) +
            l21Norm (D - Matrix.of (fun i => if A i ≠ 0 then D i else 0)) ∧
      l21Norm (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) ≤
          Real.sqrt (suppCard A : ℝ) *
            Statlib.HighDim.MatrixAnalysis.frobeniusNorm
              (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) ∧
      Real.sqrt (suppCard A : ℝ) *
            Statlib.HighDim.MatrixAnalysis.frobeniusNorm
              (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) ≤
          Real.sqrt (suppCard A : ℝ) *
            Statlib.HighDim.MatrixAnalysis.frobeniusNorm D ∧
      Statlib.HighDim.MatrixAnalysis.frobeniusNorm
            (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) ≤
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm D) ∧
    (∀ Delta : Matrix (Fin m) (Fin n) ℝ,
      ∃ G : Matrix (Fin m) (Fin n) ℝ,
        l2InfNorm G ≤ 1 ∧
        Statlib.HighDim.MatrixAnalysis.traceInner G A = l21Norm A ∧
        Statlib.HighDim.MatrixAnalysis.traceInner G Delta ≥
          -(Real.sqrt (suppCard A : ℝ) *
              Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta) +
            l21Norm (Delta - Matrix.of (fun i => if A i ≠ 0 then Delta i else 0)) ∧
        ∀ B : Matrix (Fin m) (Fin n) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner G B ≤
            l21Norm (A + B) - l21Norm A) := by
  /- @proof-region region.target-node.session.b1f95328ee3dfc0c begin -/
  intro m n A
  refine ⟨?_, ?_⟩
  · intro D
    have hd : Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Matrix.of (fun i => if A i ≠ 0 then D i else 0))
          ≤ Statlib.HighDim.MatrixAnalysis.frobeniusNorm D := by
        simp only [Statlib.HighDim.MatrixAnalysis.frobeniusNorm, Matrix.of_apply]
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : A i = 0
        · have hz : (if A i ≠ 0 then D i else 0) = (0 : Fin n → ℝ) := if_neg (by simpa using h)
          simp only [hz, Pi.zero_apply, pow_two, zero_mul]
          exact mul_self_nonneg (D i j)
        · have hz : (if A i ≠ 0 then D i else 0) = D i := if_pos h
          simp only [hz]
          exact le_refl _
    refine ⟨?_, ?_, ?_, ?_⟩
    · have key : ∀ i, rowL2 (D i) = rowL2 (if A i ≠ 0 then D i else 0) + rowL2 (D i - (if A i ≠ 0 then D i else 0)) := by
        intro i
        by_cases h : A i = 0
        · have hf : (if A i ≠ 0 then D i else 0) = 0 := if_neg (by simp [h])
          rw [hf, sub_zero]
          simp [rowL2]
        · have hf : (if A i ≠ 0 then D i else 0) = D i := if_pos h
          rw [hf, sub_self]
          simp [rowL2]
      have hP : ∀ i, (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) i = (if A i ≠ 0 then D i else 0) := fun i => rfl
      have hQ : ∀ i, (D - Matrix.of (fun i => if A i ≠ 0 then D i else 0)) i = D i - (if A i ≠ 0 then D i else 0) := fun i => rfl
      simp only [l21Norm, hP, hQ]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => key i)
    · exact statopia_math_node_4227425196_8c928d62 m n A D
    · exact mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)
    · exact hd
  · intro Delta
    exact statopia_math_node_410647288_6759a39a m n A Delta
  /- @proof-region region.target-node.session.b1f95328ee3dfc0c end -/

end Statlib.Imported
