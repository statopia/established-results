import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1664294540_373b75fa : ∀ (m n : ℕ)
    (B Delta G : Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ i : Fin m,
      G i = (if B i ≠ 0 then (fun j : Fin n => B i j / rowL2 (B i))
             else (if Delta i ≠ 0 then (fun j : Fin n => Delta i j / rowL2 (Delta i))
                   else (0 : Fin n → ℝ)))),
    Statlib.HighDim.MatrixAnalysis.traceInner G Delta
      ≤ l21Norm (B + Delta) - l21Norm B := by
  /- @proof-region region.target-node.session.208e02204a6f64de begin -/
  intro m n B Dlt G h
  have hadd : ∀ i : Fin m, (B + Dlt) i = B i + Dlt i := fun i => by
    funext j
    exact Matrix.add_apply B Dlt i j
  have hpair : Statlib.HighDim.MatrixAnalysis.traceInner G Dlt = ∑ i, ∑ j, G i j * Dlt i j := by
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hsplit : l21Norm (B + Dlt) - l21Norm B
      = ∑ i, (rowL2 ((B + Dlt) i) - rowL2 (B i)) := by
    simp only [l21Norm]
    rw [← Finset.sum_sub_distrib]
  have key : ∀ u : Fin n → ℝ, u ≠ 0 → ∑ j, (u j / rowL2 u) * u j = rowL2 u := by
    intro u hu
    have hSnn : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (u j)
    have hSpos : 0 < ∑ j, u j ^ 2 := by
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
        by_contra H
        exact hu (funext fun j => by
          by_contra hj
          exact H ⟨j, hj⟩)
      have h1 : 0 < u j ^ 2 := by
        rcases lt_or_gt_of_ne (Ne.symm hj) with hneg | hpos
        · rw [pow_two]
          exact mul_pos hneg hneg
        · rw [pow_two]
          exact mul_pos_of_neg_of_neg hpos hpos
      exact lt_of_lt_of_le h1
        (Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j))
    have hr2 : rowL2 u * rowL2 u = ∑ j, u j ^ 2 := Real.mul_self_sqrt hSnn
    have hrne : rowL2 u ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hSpos)
    have hstep : ∑ j, (u j / rowL2 u) * u j = (∑ j, u j ^ 2) / rowL2 u := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [div_mul_eq_mul_div, pow_two]
    rw [hstep, ← hr2]
    field_simp
  rw [hpair, hsplit]
  apply Finset.sum_le_sum
  intro i _
  by_cases hB : B i = 0
  · by_cases hD : Dlt i = 0
    · have hG0 : G i = 0 := by rw [h i]; simp [hB, hD]
      have hrow : (B + Dlt) i = B i := by rw [hadd i, hB, hD, zero_add]
      rw [hG0, hrow, hB, hD]
      simp [rowL2]
    · have hsum2 : ∑ j, G i j * Dlt i j = ∑ j, (Dlt i j / rowL2 (Dlt i)) * Dlt i j :=
        Finset.sum_congr rfl fun j _ => by simp [h i, hB, hD]
      have hrow : (B + Dlt) i = Dlt i := by rw [hadd i, hB, zero_add]
      rw [hsum2, key (Dlt i) hD, hrow, hB]
      simp [rowL2]
  · have hGsum : ∑ j, G i j * Dlt i j = ∑ j, (B i j / rowL2 (B i)) * Dlt i j :=
      Finset.sum_congr rfl fun j _ => by simp [h i, hB]
    have hSnn : 0 ≤ ∑ j, B i j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (B i j)
    have hSpos : 0 < ∑ j, B i j ^ 2 := by
      obtain ⟨j, hj⟩ : ∃ j, B i j ≠ 0 := by
        by_contra H
        exact hB (funext fun j => by
          by_contra hj
          exact H ⟨j, hj⟩)
      have h1 : 0 < B i j ^ 2 := by
        rcases lt_or_gt_of_ne (Ne.symm hj) with hneg | hpos
        · rw [pow_two]
          exact mul_pos hneg hneg
        · rw [pow_two]
          exact mul_pos_of_neg_of_neg hpos hpos
      exact lt_of_lt_of_le h1
        (Finset.single_le_sum (fun k _ => sq_nonneg (B i k)) (Finset.mem_univ j))
    have hrpos : 0 < rowL2 (B i) := Real.sqrt_pos_of_pos hSpos
    have hr2 : rowL2 (B i) * rowL2 (B i) = ∑ j, B i j ^ 2 := Real.mul_self_sqrt hSnn
    have hCS : ∑ j, B i j * (B i j + Dlt i j) ≤ rowL2 (B i) * rowL2 (B i + Dlt i) := by
      have hh := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
        (fun j => B i j) (fun j => B i j + Dlt i j)
      simpa [rowL2] using hh
    have hkey : ∑ j, B i j * Dlt i j + ∑ j, B i j ^ 2
        ≤ rowL2 (B i) * rowL2 (B i + Dlt i) := by
      have hsplit2 : ∑ j, B i j * Dlt i j + ∑ j, B i j ^ 2
          = ∑ j, B i j * (B i j + Dlt i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit2]
      exact hCS
    have hdiv : ∑ j, (B i j / rowL2 (B i)) * Dlt i j
        = (∑ j, B i j * Dlt i j) / rowL2 (B i) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [div_mul_eq_mul_div]
    have hle : (∑ j, B i j * Dlt i j) / rowL2 (B i)
        ≤ rowL2 (B i + Dlt i) - rowL2 (B i) := by
      rw [div_le_iff₀ hrpos]
      nlinarith [hkey, hr2]
    rw [hadd i, hGsum, hdiv]
    exact hle
  /- @proof-region region.target-node.session.208e02204a6f64de end -/

end Statlib.Imported
