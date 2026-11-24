import Statlib.HighDim.MatrixAnalysis.FenchelDualNuclearNormProx
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SVDFoundation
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
theorem statopia_math_node_3843288066_6bff06ae : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    Statlib.HighDim.MatrixAnalysis.traceInner
        (Statlib.HighDim.MatrixAnalysis.svdPosU
            (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M)) *
          (Statlib.HighDim.MatrixAnalysis.svdPosV
            (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M))).transpose)
        M =
      ∑ k : Fin (min m n),
        (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M)).singularValue k := by
  /- @proof-region region.target-node.session.698b90be4f1b8789 begin -/
  intro m n M
  let s := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists M)
  change Statlib.HighDim.MatrixAnalysis.traceInner (Statlib.HighDim.MatrixAnalysis.svdPosU s * (Statlib.HighDim.MatrixAnalysis.svdPosV s).transpose) M = ∑ k, s.singularValue k
  obtain ⟨U, V, sigma, hU, hV, hdiag, hnonneg, h_eq⟩ := s
  let s' : Statlib.HighDim.Vocabulary.SVD M := ⟨U, V, sigma, hU, hV, hdiag, hnonneg, h_eq⟩
  have hM' : M = U * sigma * V.transpose := h_eq
  have hU' : U.transpose * U = 1 := hU
  have hV' : V.transpose * V = 1 := hV
  have hsigma_diag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ (j : ℕ) → sigma i j = 0 := hdiag
  have hsigma_nonneg : ∀ (i : Fin m) (j : Fin n), 0 ≤ sigma i j := hnonneg
  let I := { k : Fin (min m n) // 0 < sigma (Fin.castLE (min_le_left m n) k) (Fin.castLE (min_le_right m n) k) }
  let castL : I → Fin m := fun k => Fin.castLE (min_le_left m n) k.1
  let castR : I → Fin n := fun k => Fin.castLE (min_le_right m n) k.1
  have hsv : ∀ k : Fin (min m n), s'.singularValue k = sigma (Fin.castLE (min_le_left m n) k) (Fin.castLE (min_le_right m n) k) := by
    intro k
    rfl
  have hUb : Statlib.HighDim.MatrixAnalysis.svdPosU s' = U.submatrix id castL := by
    rfl
  have hVb : Statlib.HighDim.MatrixAnalysis.svdPosV s' = V.submatrix id castR := by
    rfl
  change Statlib.HighDim.MatrixAnalysis.traceInner (Statlib.HighDim.MatrixAnalysis.svdPosU s' * (Statlib.HighDim.MatrixAnalysis.svdPosV s').transpose) M = ∑ k, s'.singularValue k
  let Ub : Matrix (Fin m) I ℝ := U.submatrix id castL
  let Vb : Matrix (Fin n) I ℝ := V.submatrix id castR
  let Srow : Matrix I (Fin n) ℝ := sigma.submatrix castL id
  let S : Matrix I I ℝ := sigma.submatrix castL castR
  have hUbU : Ub.transpose * U = (1 : Matrix (Fin m) (Fin m) ℝ).submatrix castL id := by
    dsimp [Ub]
    rw [Matrix.transpose_submatrix]
    have h := Matrix.submatrix_mul U.transpose U castL id id (Function.bijective_id)
    rw [hU] at h
    simpa using h.symm
  have hSrow : Ub.transpose * U * sigma = Srow := by
    rw [hUbU]
    dsimp [Srow]
    have h := Matrix.submatrix_mul (1 : Matrix (Fin m) (Fin m) ℝ) sigma castL id id (Function.bijective_id)
    rw [Matrix.one_mul] at h
    simpa using h.symm
  have hVbV : V.transpose * Vb = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id castR := by
    dsimp [Vb]
    have h := Matrix.submatrix_mul V.transpose V id id castR (Function.bijective_id)
    rw [hV] at h
    simpa using h.symm
  have hS : Srow * (V.transpose * Vb) = S := by
    rw [hVbV]
    dsimp [Srow, S]
    have h := Matrix.submatrix_mul sigma (1 : Matrix (Fin n) (Fin n) ℝ) castL id castR (Function.bijective_id)
    rw [Matrix.mul_one] at h
    simpa using h.symm
  have hTrace : Statlib.HighDim.MatrixAnalysis.traceInner (Ub * Vb.transpose) M = S.trace := by
    rw [Statlib.HighDim.MatrixAnalysis.traceInner]
    rw [hM']
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      ((Vb * Ub.transpose) * ((U * sigma) * V.transpose)).trace
          = (Vb * (Ub.transpose * ((U * sigma) * V.transpose))).trace := by
              rw [Matrix.mul_assoc Vb Ub.transpose ((U * sigma) * V.transpose)]
      _ = (Vb * (Ub.transpose * (U * (sigma * V.transpose)))).trace := by
              rw [Matrix.mul_assoc U sigma V.transpose]
      _ = (Vb * ((Ub.transpose * U) * (sigma * V.transpose))).trace := by
              rw [← Matrix.mul_assoc Ub.transpose U (sigma * V.transpose)]
      _ = (Vb * (((Ub.transpose * U) * sigma) * V.transpose)).trace := by
              rw [← Matrix.mul_assoc (Ub.transpose * U) sigma V.transpose]
      _ = (Vb * (Srow * V.transpose)).trace := by rw [hSrow]
      _ = ((Srow * V.transpose) * Vb).trace := by rw [Matrix.trace_mul_comm]
      _ = (Srow * (V.transpose * Vb)).trace := by rw [Matrix.mul_assoc]
      _ = S.trace := by rw [hS]
  have hTraceS : S.trace = ∑ k : I, S k k := by
    rfl
  have hSsum : ∑ k : I, S k k = ∑ k : Fin (min m n), s'.singularValue k := by
    let g : Fin (min m n) → ℝ := fun v => sigma (Fin.castLE (min_le_left m n) v) (Fin.castLE (min_le_right m n) v)
    have hg : ∑ k : I, S k k = ∑ k : I, g k.1 := by
      apply Finset.sum_congr rfl
      intro k hk
      rfl
    rw [hg]
    have hsum_bij : ∑ k : I, g k.1 = ∑ v ∈ (Finset.univ.filter (fun v => 0 < g v)), g v := by
      refine Finset.sum_bij (fun k hk => k.1) ?_ ?_ ?_ ?_
      · intro k hk
        simpa using k.2
      · intro k1 hk1 k2 hk2 heq
        exact Subtype.ext heq
      · intro v hv
        simp only [Finset.mem_univ, Finset.mem_filter, true_and] at hv
        exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      · intro k hk
        rfl
    rw [hsum_bij]
    have hfilter : ∑ v ∈ (Finset.univ.filter (fun v => 0 < g v)), g v = ∑ v : Fin (min m n), g v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : 0 < g v
      · simp [h]
      · have hnonneg : 0 ≤ g v := hsigma_nonneg (Fin.castLE (min_le_left m n) v) (Fin.castLE (min_le_right m n) v)
        have hzero : g v = 0 := le_antisymm (le_of_not_gt h) hnonneg
        simp [h, hzero]
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hsv v]
  calc
    Statlib.HighDim.MatrixAnalysis.traceInner (Statlib.HighDim.MatrixAnalysis.svdPosU s' * (Statlib.HighDim.MatrixAnalysis.svdPosV s').transpose) M
        = Statlib.HighDim.MatrixAnalysis.traceInner (Ub * Vb.transpose) M := by rw [hUb, hVb]
    _ = S.trace := hTrace
    _ = ∑ k : I, S k k := hTraceS
    _ = ∑ k : Fin (min m n), s'.singularValue k := hSsum
  /- @proof-region region.target-node.session.698b90be4f1b8789 end -/

end Statlib.Imported
