import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df

open scoped BigOperators
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.FNN

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_740498112_a465d264 : ∀ (d : ℕ) (I J : Finset (Fin d)),
    spectralNorm ((1 : Matrix (Fin d) (Fin d) ℝ).submatrix (fun i : I => (i : Fin d))
      (fun j : J => (j : Fin d))) ≤ 1 := by
  /- @proof-region region.target-node.session.f967acf7e071c2ae begin -/
  intro d I J
  set A : Matrix I J ℝ := (1 : Matrix (Fin d) (Fin d) ℝ).submatrix (fun i : I => (i : Fin d)) (fun j : J => (j : Fin d)) with hA
  have hAentry : ∀ (i : I) (j : J), A i j = if (i : Fin d) = (j : Fin d) then 1 else 0 := by
    intro i j
    rw [hA]
    simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hA_nonneg : ∀ (i : I) (j : J), 0 ≤ A i j := by
    intro i j
    rw [hAentry i j]
    split_ifs <;> norm_num
  have hA_sq : ∀ (i : I) (j : J), A i j * A i j = A i j := by
    intro i j
    rw [hAentry i j]
    split_ifs <;> norm_num
  have hA_sq2 : ∀ (i : I) (j : J), (A i j) ^ 2 = A i j := by
    intro i j
    rw [pow_two]
    exact hA_sq i j
  have hfinj : Function.Injective (fun i : I => (i : Fin d)) := fun a b h => Subtype.ext h
  have hginj : Function.Injective (fun j : J => (j : Fin d)) := fun a b h => Subtype.ext h
  have hrowsum : ∀ i : I, (∑ j : J, A i j) ≤ 1 := by
    intro i
    have himg : (Finset.univ.image (fun j : J => (j : Fin d))).sum (fun k => if (i : Fin d) = k then (1 : ℝ) else 0)
        = ∑ j : J, A i j := by
      rw [Finset.sum_image (fun a _ b _ h => hginj h)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hAentry i j]
    rw [← himg]
    calc (Finset.univ.image (fun j : J => (j : Fin d))).sum (fun k => if (i : Fin d) = k then (1 : ℝ) else 0)
        ≤ (Finset.univ : Finset (Fin d)).sum (fun k => if (i : Fin d) = k then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro k _ _
          split_ifs <;> norm_num
      _ = 1 := by simp
  have hcolsum : ∀ j : J, (∑ i : I, A i j) ≤ 1 := by
    intro j
    have himg : (Finset.univ.image (fun i : I => (i : Fin d))).sum (fun k => if k = (j : Fin d) then (1 : ℝ) else 0)
        = ∑ i : I, A i j := by
      rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hAentry i j]
    rw [← himg]
    calc (Finset.univ.image (fun i : I => (i : Fin d))).sum (fun k => if k = (j : Fin d) then (1 : ℝ) else 0)
        ≤ (Finset.univ : Finset (Fin d)).sum (fun k => if k = (j : Fin d) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro k _ _
          split_ifs <;> norm_num
      _ = 1 := by simp
  unfold spectralNorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  change ‖(Matrix.toEuclideanLin A) v‖ ≤ 1 * ‖v‖
  rw [Matrix.toEuclideanLin_apply, one_mul]
  simp only [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hwi : ∀ i : I, (A.mulVec v.ofLp) i = ∑ j : J, A i j * v.ofLp j := by
    intro i
    simp [Matrix.mulVec, dotProduct, Finset.univ_eq_attach]
  simp only [hwi]
  have hper : ∀ i : I, (∑ j : J, A i j * v.ofLp j) ^ 2 ≤ ∑ j : J, A i j * (v.ofLp j) ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun j => A i j) (fun j => A i j * v.ofLp j)
    have e1 : (∑ j : J, A i j * (A i j * v.ofLp j)) = ∑ j : J, A i j * v.ofLp j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, hA_sq i j]
    have e2 : (∑ j : J, (A i j) ^ 2) = ∑ j : J, A i j := by
      apply Finset.sum_congr rfl
      intro j _
      exact hA_sq2 i j
    have e3 : (∑ j : J, (A i j * v.ofLp j) ^ 2) = ∑ j : J, A i j * (v.ofLp j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, hA_sq2 i j]
    rw [e1, e2, e3] at hcs
    have hnn : 0 ≤ ∑ j : J, A i j * (v.ofLp j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hA_nonneg i j) (sq_nonneg _))
    calc (∑ j : J, A i j * v.ofLp j) ^ 2
        ≤ (∑ j : J, A i j) * (∑ j : J, A i j * (v.ofLp j) ^ 2) := hcs
      _ ≤ 1 * (∑ j : J, A i j * (v.ofLp j) ^ 2) := mul_le_mul_of_nonneg_right (hrowsum i) hnn
      _ = ∑ j : J, A i j * (v.ofLp j) ^ 2 := one_mul _
  calc ∑ i : I, (∑ j : J, A i j * v.ofLp j) ^ 2
      ≤ ∑ i : I, ∑ j : J, A i j * (v.ofLp j) ^ 2 := Finset.sum_le_sum (fun i _ => hper i)
    _ = ∑ j : J, ∑ i : I, A i j * (v.ofLp j) ^ 2 := Finset.sum_comm
    _ = ∑ j : J, (∑ i : I, A i j) * (v.ofLp j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
    _ ≤ ∑ j : J, 1 * (v.ofLp j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hcolsum j) (sq_nonneg _)
    _ = ∑ j : J, (v.ofLp j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [one_mul]
  /- @proof-region region.target-node.session.f967acf7e071c2ae end -/

end

end Statlib.Imported

