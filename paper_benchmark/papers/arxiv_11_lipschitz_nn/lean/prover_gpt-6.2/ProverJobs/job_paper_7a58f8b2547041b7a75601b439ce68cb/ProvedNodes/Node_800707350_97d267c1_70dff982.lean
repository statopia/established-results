import ProverJobs.job_paper_7a58f8b2547041b7a75601b439ce68cb.Vocabulary
import ProverJobs.job_paper_7a58f8b2547041b7a75601b439ce68cb.Base

open BigOperators
open Statlib.Imported
open Statlib.Imported.TentInsertion
open Statlib.Imported.TentInsertion.ReLUNet
open TentInsertion

noncomputable section
open BigOperators
namespace Statlib.Imported
open TentInsertion

set_option autoImplicit false in
theorem tent_hinge_restriction_bounds_97d267c1 : ∀ (c : ℝ) (hc : 0 ≤ c) (I : Finset (Fin 4))
    (hI : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I)),
    let B : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, c; 0, -c]
    let A : Matrix (Fin 3) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, -1, -1; 0, 1, 0, 0]
    let incl : {i : Fin 4 // i ∈ I} → Fin 4 := Subtype.val
    (if I = ∅ then 0 else
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix incl id))‖) ≤
      Real.sqrt (1 + c ^ 2) ∧
    (if I = ∅ then 0 else
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix id incl))‖) ≤ 1 := by
  /- @proof-region region.target-node.session.7d4521664e78f10a begin -/
  intro c hc I hI B A incl
  classical
  have hC : 0 ≤ 1 + c ^ 2 := by positivity
  by_cases hE : I = ∅
  · simp [hE, Real.sqrt_nonneg]
  simp only [if_neg hE]
  have hsum (f : Fin 4 → ℝ) :
      (∑ i : {i : Fin 4 // i ∈ I}, f i.val) =
        ∑ i : Fin 4, if i ∈ I then f i else 0 := by
    calc
      _ = ∑ i ∈ I, f i := Finset.sum_attach I f
      _ = ∑ i ∈ I, (if i ∈ I then f i else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [hi]
      _ = _ := Finset.sum_subset (by simp) (by
        intro i _ hi
        simp [hi])
  have hnorm {n : Type} [Fintype n] (x : EuclideanSpace ℝ n) :
      ‖x‖ ^ 2 = ∑ i, x.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  constructor
  · apply (ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)).2
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hC]
    change ‖Matrix.toEuclideanLin (B.submatrix incl id) x‖ ^ 2 ≤ _
    rw [Matrix.toEuclideanLin_apply, hnorm, hnorm x]
    let f (i : Fin 4) := (B.mulVec x.ofLp i) ^ 2
    change (∑ i : {i : Fin 4 // i ∈ I}, f i.val) ≤ _
    rw [hsum f]
    have h0 : f 0 = x.ofLp 0 ^ 2 := by simp [f, B, Matrix.mulVec]
    have h1 : f 1 = x.ofLp 1 ^ 2 := by simp [f, B, Matrix.mulVec]
    have h2 : f 2 = (c * x.ofLp 1) ^ 2 := by simp [f, B, Matrix.mulVec]
    have h3 : f 3 = (c * x.ofLp 1) ^ 2 := by simp [f, B, Matrix.mulVec]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (if (0 : Fin 4) ∈ I then f 0 else 0) +
      ((if (1 : Fin 4) ∈ I then f 1 else 0) +
        ((if (2 : Fin 4) ∈ I then f 2 else 0) + (if (3 : Fin 4) ∈ I then f 3 else 0))) ≤
      (1 + c ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
    rw [h0, h1, h2, h3]
    by_cases hi2 : (2 : Fin 4) ∈ I
    · have hi3 : (3 : Fin 4) ∉ I := fun h => hI ⟨hi2, h⟩
      by_cases hi0 : (0 : Fin 4) ∈ I <;> by_cases hi1 : (1 : Fin 4) ∈ I <;>
        simp [hi0, hi1, hi2, hi3, mul_pow] <;>
        nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1),
          sq_nonneg (c * x.ofLp 0), sq_nonneg (c * x.ofLp 1)]
    · by_cases hi0 : (0 : Fin 4) ∈ I <;> by_cases hi1 : (1 : Fin 4) ∈ I <;>
        by_cases hi3 : (3 : Fin 4) ∈ I <;>
        simp [hi0, hi1, hi2, hi3, mul_pow] <;>
        nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1),
          sq_nonneg (c * x.ofLp 0), sq_nonneg (c * x.ofLp 1)]
  · apply (ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2
    intro x
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    change ‖Matrix.toEuclideanLin (A.submatrix id incl) x‖ ^ 2 ≤ ‖x‖ ^ 2
    rw [Matrix.toEuclideanLin_apply, hnorm, hnorm x]
    let X (i : Fin 4) : ℝ := if h : i ∈ I then x.ofLp ⟨i, h⟩ else 0
    have hX (i : {i : Fin 4 // i ∈ I}) : X i.val = x.ofLp i := by
      simp [X, i.property]
    have hX0 (i : Fin 4) (hi : i ∉ I) : X i = 0 := by simp [X, hi]
    have hmask (g : Fin 4 → ℝ) (hg : ∀ i, i ∉ I → g i = 0) :
        (∑ i : {i : Fin 4 // i ∈ I}, g i.val) = ∑ i, g i := by
      rw [hsum g]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I <;> simp [hi, hg]
    have hinput : (∑ i, x.ofLp i ^ 2) = ∑ i, X i ^ 2 := by
      calc
        _ = ∑ i : {i : Fin 4 // i ∈ I}, X i.val ^ 2 := by simp [hX]
        _ = _ := hmask (fun i => X i ^ 2) (by intro i hi; simp [hX0 i hi])
    have hout (j : Fin 3) : (A.submatrix id incl).mulVec x.ofLp j = A.mulVec X j := by
      change (∑ i : {i : Fin 4 // i ∈ I}, A j i.val * x.ofLp i) = ∑ i, A j i * X i
      calc
        _ = ∑ i : {i : Fin 4 // i ∈ I}, A j i.val * X i.val := by simp [hX]
        _ = _ := hmask (fun i => A j i * X i) (by intro i hi; simp [hX0 i hi])
    change (∑ j : Fin 3, ((A.submatrix id incl).mulVec x.ofLp j) ^ 2) ≤ _
    simp only [hout, hinput, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (A.mulVec X 0) ^ 2 + ((A.mulVec X 1) ^ 2 + (A.mulVec X 2) ^ 2) ≤
      X 0 ^ 2 + (X 1 ^ 2 + (X 2 ^ 2 + X 3 ^ 2))
    have ha0 : A.mulVec X 0 = X 0 := by
      simp [A, Matrix.mulVec] <;> rfl
    have ha1 : A.mulVec X 1 = -X 2 - X 3 := by
      simp [A, Matrix.mulVec]
      change -X 2 + -X 3 = -X 2 - X 3
      ring
    have ha2 : A.mulVec X 2 = X 1 := by
      simp [A, Matrix.mulVec] <;> rfl
    rw [ha0, ha1, ha2]
    by_cases hi2 : (2 : Fin 4) ∈ I
    · rw [hX0 3 (fun h => hI ⟨hi2, h⟩)]
      ring_nf <;> exact le_rfl
    · rw [hX0 2 hi2]
      ring_nf <;> exact le_rfl
  /- @proof-region region.target-node.session.7d4521664e78f10a end -/

end Statlib.Imported
end
