import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ProvedNodes.Node_2443754533_ecd9b50c_b38a6fae

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open WishartD5

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open Statlib.RandomMatrix.Vocabulary (mpMeasure)

set_option autoImplicit false in
theorem haar_diagonal_quadratic_variance_55a0a022 : ∀ (p : ℕ) (hp : 0 < p)
    (m : Measure (Matrix.orthogonalGroup (Fin p) ℝ))
    [m.IsHaarMeasure] [IsProbabilityMeasure m]
    (D : Matrix (Fin p) (Fin p) ℝ) (hD : D.IsDiag) (w : Fin p → ℝ),
    (∫ Q : Matrix.orthogonalGroup (Fin p) ℝ,
      (dotProduct w (((Q : Matrix (Fin p) (Fin p) ℝ) * D * Q.valᵀ) *ᵥ w) -
        dotProduct w w * Matrix.trace D / (p : ℝ)) ^ (2 : ℕ) ∂m) =
      (2 * (dotProduct w w) ^ (2 : ℕ) / ((p : ℝ) * ((p : ℝ) + 2))) *
        (Matrix.trace (D ^ (2 : ℕ)) - (Matrix.trace D) ^ (2 : ℕ) / (p : ℝ)) := by
  /- @proof-region region.target-node.session.377a38986fa04b54 begin -/
  intro p hp m _ _ D hD w
  classical
  let G := Matrix.orthogonalGroup (Fin p) ℝ
  let x (Q : G) : Fin p → ℝ := Q.valᵀ *ᵥ w
  let d : Fin p → ℝ := D.diag
  have hdiag : Matrix.diagonal d = D := hD.diagonal_diag
  have ht : Matrix.trace D = ∑ i, d i := by
    rw [← hdiag, Matrix.trace_diagonal]
  have ht₂ : Matrix.trace (D ^ 2) = ∑ i, d i ^ 2 := by
    rw [pow_two, ← hdiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [pow_two]
  have hq (Q : G) :
      dotProduct w ((Q.val * D * Q.valᵀ) *ᵥ w) = ∑ i, d i * x Q i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.transpose_transpose Q.val, Matrix.vecMul_transpose]
    change dotProduct (x Q) (D *ᵥ x Q) = _
    rw [← hdiag]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal]
    ring
  let r : ℝ := dotProduct w w
  let c : ℝ := (∑ i, d i) / (p : ℝ)
  let e (i : Fin p) : ℝ := d i - c
  let k : ℝ := r ^ 2 / ((p : ℝ) * ((p : ℝ) + 2))
  have hn (Q : G) : ∑ i, x Q i ^ 2 = r := by
    simp only [pow_two]
    change dotProduct (Q.valᵀ *ᵥ w) (Q.valᵀ *ᵥ w) = dotProduct w w
    have hQ := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp Q.property
    have hv : Matrix.vecMul w Q.val = Q.valᵀ *ᵥ w := by
      simpa only [Matrix.transpose_transpose] using
        (Matrix.vecMul_transpose Q.valᵀ w)
    calc
      _ = dotProduct w (Q.val *ᵥ (Q.valᵀ *ᵥ w)) := by
        rw [Matrix.dotProduct_mulVec w Q.val, hv]
      _ = _ := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hcenter (Q : G) : (∑ i, d i * x Q i ^ 2) - r * (∑ i, d i) / (p : ℝ) =
      ∑ i, e i * x Q i ^ 2 := by
    simp only [e, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hn]
    dsimp [c]
    ring
  have hm (i j : Fin p) : (∫ Q : G, x Q i ^ 2 * x Q j ^ 2 ∂m) =
      k * (1 + 2 * (if i = j then 1 else 0)) := by
    dsimp [x, k, r]
    rw [haar_orthogonal_coordinate_fourth_moments_ecd9b50c p hp m w i j]
    ring
  simp_rw [hq, ht, ht₂]
  change (∫ Q : G, ((∑ i, d i * x Q i ^ 2) - r * (∑ i, d i) / (p : ℝ)) ^ 2 ∂m) = _
  simp_rw [hcenter]
  calc
    _ = 2 * k * ((∑ i, d i ^ 2) - (∑ i, d i) ^ 2 / (p : ℝ)) := by
      have hx (i : Fin p) : Continuous (fun Q : G => x Q i) := by
        change Continuous (fun Q : G => ∑ j, Q.val j i * w j)
        have hterm (j : Fin p) : Continuous (fun Q : G => Q.val j i * w j) :=
          ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)).mul
            continuous_const
        suffices hs : ∀ s : Finset (Fin p), Continuous (fun Q : G => ∑ j ∈ s, Q.val j i * w j) from
          hs Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous (fun _ : G => (0 : ℝ)))
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          fun_prop
      have hI (i j : Fin p) : Integrable
          (fun Q : G => (e i * e j) * (x Q i ^ 2 * x Q j ^ 2)) m := by
        have hcont : Continuous (fun Q : G => (e i * e j) * (x Q i ^ 2 * x Q j ^ 2)) := by
          fun_prop
        apply Integrable.of_bound hcont.aestronglyMeasurable (|e i * e j| * (r * r))
        filter_upwards with Q
        have hb (a : Fin p) : x Q a ^ 2 ≤ r := by
          rw [← hn Q]
          exact Finset.single_le_sum (fun b _ => sq_nonneg (x Q b)) (by simp)
        have hr : 0 ≤ r := le_trans (sq_nonneg (x Q i)) (hb i)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x Q i ^ 2 * x Q j ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hb i) (hb j) (sq_nonneg _) hr) (abs_nonneg _)
      have hexpand (Q : G) : (∑ i, e i * x Q i ^ 2) ^ 2 =
          ∑ i, ∑ j, (e i * e j) * (x Q i ^ 2 * x Q j ^ 2) := by
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp_rw [hexpand]
      rw [integral_finset_sum Finset.univ (fun i _ =>
        integrable_finset_sum Finset.univ (fun j _ => hI i j))]
      simp_rw [integral_finset_sum Finset.univ (fun j _ => hI _ j), integral_const_mul, hm]
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
      have hc : (p : ℝ) * c = ∑ i, d i := by
        dsimp [c]
        field_simp
      have hsumc (a : ℝ) : (∑ _ : Fin p, a) = (p : ℝ) * a := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have he : ∑ i, e i = 0 := by
        simp only [e, Finset.sum_sub_distrib, hsumc, hc, sub_self]
      have hrow (i : Fin p) :
          (∑ j, (e i * e j) * (k * (1 + 2 * (if i = j then 1 else 0)))) =
            2 * k * e i ^ 2 := by
        calc
          _ = ∑ j, ((e i * k) * e j + (if i = j then 2 * k * e i ^ 2 else 0)) := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : i = j
            · subst j; simp; ring
            · simp only [if_neg h]; ring
          _ = _ := by
            simp [Finset.sum_add_distrib, ← Finset.mul_sum, he, Finset.sum_ite_eq]
      simp_rw [hrow, ← Finset.mul_sum]
      congr 1
      calc
        (∑ i, e i ^ 2) = ∑ i, (d i ^ 2 - (2 * c) * d i + c ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [e]
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumc]
          dsimp [c]
          field_simp
          ring
    _ = _ := by dsimp [k, r]; ring
  /- @proof-region region.target-node.session.377a38986fa04b54 end -/

end Statlib.Imported

