import Statlib.HighDim.MatrixAnalysis.SvSoftThreshold
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_4227425196_8c928d62 : ∀ (m n : ℕ)
    (A D : Matrix (Fin m) (Fin n) ℝ),
    l21Norm (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) ≤
      Real.sqrt (suppCard A : ℝ) *
        Statlib.HighDim.MatrixAnalysis.frobeniusNorm
          (Matrix.of (fun i => if A i ≠ 0 then D i else 0)) := by
  /- @proof-region region.target-node.session.cfcd78a42fbead14 begin -/
  intro m n A D
  show l21Norm (Matrix.of (fun i => if A i ≠ 0 then D i else 0))
      ≤ Real.sqrt (suppCard A : ℝ) *
        Statlib.HighDim.MatrixAnalysis.frobeniusNorm
          (Matrix.of (fun i => if A i ≠ 0 then D i else 0))
  set P : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i => if A i ≠ 0 then D i else 0) with hP
  set S : Finset (Fin m) := Finset.univ.filter (fun i => A i ≠ 0) with hS
  have hmem : ∀ i : Fin m, i ∈ S ↔ A i ≠ 0 := by
    intro i
    rw [hS]
    simp
  have hrow : ∀ (i : Fin m) (j : Fin n), P i j = if A i ≠ 0 then D i j else 0 := by
    intro i j
    rw [hP]
    by_cases h : A i = 0 <;> simp [Matrix.of_apply, h]
  have hrowL2zero : ∀ i : Fin m, i ∉ S → rowL2 (P i) = 0 := by
    intro i hi
    have hAi : ¬ A i ≠ 0 := fun h => hi ((hmem i).mpr h)
    have hP0 : ∀ j : Fin n, P i j = 0 := by
      intro j
      rw [hrow i j, if_neg hAi]
    have hsum : (∑ j, (P i j) ^ 2) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [hP0 j]
      ring
    have h : rowL2 (P i) = Real.sqrt (∑ j, (P i j) ^ 2) := rfl
    rw [h, hsum, Real.sqrt_zero]
  have hsq : ∀ i : Fin m, (rowL2 (P i)) ^ 2 = ∑ j, (P i j) ^ 2 := by
    intro i
    have h : rowL2 (P i) = Real.sqrt (∑ j, (P i j) ^ 2) := rfl
    rw [h, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (P i j)))]
  have hl21 : l21Norm P = ∑ i ∈ S, rowL2 (P i) := by
    have h1 : l21Norm P = ∑ i : Fin m, rowL2 (P i) := rfl
    have h2 : (∑ i : Fin m, rowL2 (P i)) = ∑ i ∈ S, rowL2 (P i) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro i _
        exact Finset.mem_univ i
      · intro i _ hi
        exact hrowL2zero i hi
    rw [h1, h2]
  have hsumS : (∑ i : Fin m, ∑ j : Fin n, (P i j) ^ 2) = ∑ i ∈ S, (rowL2 (P i)) ^ 2 := by
    have h1 : (∑ i : Fin m, ∑ j : Fin n, (P i j) ^ 2) = ∑ i : Fin m, (rowL2 (P i)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (hsq i).symm)
    have h2 : (∑ i : Fin m, (rowL2 (P i)) ^ 2) = ∑ i ∈ S, (rowL2 (P i)) ^ 2 := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro i _
        exact Finset.mem_univ i
      · intro i _ hi
        rw [hrowL2zero i hi]
        ring
    rw [h1, h2]
  have hfrob : Statlib.HighDim.MatrixAnalysis.frobeniusNorm P
      = Real.sqrt (∑ i ∈ S, (rowL2 (P i)) ^ 2) := by
    have hdef : Statlib.HighDim.MatrixAnalysis.frobeniusNorm P
        = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (P i j) ^ 2) := by
      simp [Statlib.HighDim.MatrixAnalysis.frobeniusNorm]
    rw [hdef, hsumS]
  have hCS : (∑ i ∈ S, rowL2 (P i)) ^ 2
      ≤ (∑ i ∈ S, (rowL2 (P i)) ^ 2) * (S.card : ℝ) := by
    have hcard1 : (∑ i ∈ S, ((1 : ℝ)) ^ 2) = (S.card : ℝ) := by
      simp
    calc (∑ i ∈ S, rowL2 (P i)) ^ 2
        = (∑ i ∈ S, rowL2 (P i) * 1) ^ 2 := by simp
      _ ≤ (∑ i ∈ S, (rowL2 (P i)) ^ 2) * (∑ i ∈ S, ((1 : ℝ)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq S (fun i => rowL2 (P i)) (fun _ => 1)
      _ = (∑ i ∈ S, (rowL2 (P i)) ^ 2) * (S.card : ℝ) := by rw [hcard1]
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ S, rowL2 (P i) :=
    Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg (∑ j, (P i j) ^ 2))
  have hle : ∑ i ∈ S, rowL2 (P i)
      ≤ Real.sqrt ((∑ i ∈ S, (rowL2 (P i)) ^ 2) * (S.card : ℝ)) := by
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hCS
  have hmul : Real.sqrt ((∑ i ∈ S, (rowL2 (P i)) ^ 2) * (S.card : ℝ))
      = Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, (rowL2 (P i)) ^ 2) := by
    rw [Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg (rowL2 (P i))))]
    ring
  have hcard : (S.card : ℝ) = (suppCard A : ℝ) := by
    have h : S.card = suppCard A := by
      rw [hS]
      unfold suppCard
      congr 1
    rw [h]
  calc l21Norm P = ∑ i ∈ S, rowL2 (P i) := hl21
    _ ≤ Real.sqrt ((∑ i ∈ S, (rowL2 (P i)) ^ 2) * (S.card : ℝ)) := hle
    _ = Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, (rowL2 (P i)) ^ 2) := hmul
    _ = Real.sqrt (suppCard A : ℝ) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm P := by
        rw [hcard, hfrob]
  /- @proof-region region.target-node.session.cfcd78a42fbead14 end -/

end Statlib.Imported
