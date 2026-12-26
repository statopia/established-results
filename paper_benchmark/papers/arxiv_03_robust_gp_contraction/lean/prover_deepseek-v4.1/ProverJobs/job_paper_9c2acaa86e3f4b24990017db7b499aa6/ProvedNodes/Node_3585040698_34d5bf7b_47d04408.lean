import Lean
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Vocabulary
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Base

namespace PaperProofTasks.job_paper_9c2acaa86e3f4b24990017db7b499aa6

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section

set_option autoImplicit false in
theorem weighted_loss_contamination_sandwich_34d5bf7b : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (tau : ℝ)
    (w : ℝ → ℝ)
    (hw_nonneg : ∀ y : ℝ, 0 ≤ w y)
    (hw_le : ∀ y : ℝ, w y ≤ lam)
    (hw_sq : ∀ y : ℝ, y ^ 2 * w y ≤ lam * tau ^ 2)
    (e e' : SampleSpace d n)
    (f : (Fin d → ℝ) → ℝ),
    let O : Finset (Fin n) := by
      classical
      exact Finset.univ.filter (fun i : Fin n => e' i ≠ e i)
    let J : Finset (Fin n) := Finset.univ \ O
    weightedSubLoss w sigma e J f ≤
        weightedSubLoss w sigma e' Finset.univ f ∧
      weightedSubLoss w sigma e' Finset.univ f ≤
        weightedSubLoss w sigma e J f +
          (lam / sigma ^ 2) *
            ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2) := by
  /- @proof-region region.target-node.session.693cffe90b4fac75 begin -/
  classical
  intro d n hn sigma hsigma lam hlam tau w hw_nonneg hw_le hw_sq e e' f
  let O : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => e' i ≠ e i)
  let J : Finset (Fin n) := Finset.univ \ O
  change weightedSubLoss w sigma e J f ≤
      weightedSubLoss w sigma e' Finset.univ f ∧
    weightedSubLoss w sigma e' Finset.univ f ≤
      weightedSubLoss w sigma e J f +
        (lam / sigma ^ 2) * ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2)
  have hc_nonneg : 0 ≤ 1 / (2 * sigma ^ 2) := by positivity
  have hterm_nonneg :
      ∀ i : Fin n, 0 ≤ w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 := by
    intro i
    exact mul_nonneg (hw_nonneg _) (sq_nonneg _)
  have hJ_eq :
      ∑ i ∈ J, w (e i).2 * (f (e i).1 - (e i).2) ^ 2 =
        ∑ i ∈ J, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hJmem : i ∈ Finset.univ \ O := by simpa [J] using hi
    have hnot : i ∉ O := (Finset.mem_sdiff.mp hJmem).2
    have heq : e' i = e i := by
      by_contra hne
      exact hnot (by
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hne)
    rw [heq]
  have hsplit :
      ∑ i ∈ Finset.univ,
          w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 =
        (∑ i ∈ J, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2) +
          ∑ i ∈ O, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 := by
    have hs :
        (∑ i ∈ Finset.univ \ O,
            w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2) +
          ∑ i ∈ O, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 =
        ∑ i ∈ Finset.univ,
          w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 :=
      Finset.sum_sdiff (Finset.subset_univ O)
    simpa [J] using hs.symm
  have hO_sum_nonneg :
      0 ≤ ∑ i ∈ O, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 :=
    Finset.sum_nonneg (fun i _ => hterm_nonneg i)
  constructor
  · unfold weightedSubLoss
    have hsum_le :
        ∑ i ∈ J, w (e i).2 * (f (e i).1 - (e i).2) ^ 2 ≤
          ∑ i ∈ Finset.univ,
            w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 := by
      rw [hsplit, hJ_eq]
      linarith [hO_sum_nonneg]
    exact mul_le_mul_of_nonneg_left hsum_le hc_nonneg
  · have hcoord : ∀ (x : Fin d → ℝ) (y : ℝ),
        w y * (f x - y) ^ 2 ≤ 2 * lam * (tau ^ 2 + f x ^ 2) := by
      intro x y
      have hsquare : (f x - y) ^ 2 ≤ 2 * y ^ 2 + 2 * (f x) ^ 2 := by
        nlinarith [sq_nonneg (y + f x)]
      have hwmul :
          w y * (f x - y) ^ 2 ≤ w y * (2 * y ^ 2 + 2 * (f x) ^ 2) :=
        mul_le_mul_of_nonneg_left hsquare (hw_nonneg y)
      have hysq : w y * y ^ 2 ≤ lam * tau ^ 2 := by
        simpa [mul_comm] using hw_sq y
      have hfx : w y * (f x) ^ 2 ≤ lam * (f x) ^ 2 :=
        mul_le_mul_of_nonneg_right (hw_le y) (sq_nonneg _)
      calc
        w y * (f x - y) ^ 2 ≤
            w y * (2 * y ^ 2 + 2 * (f x) ^ 2) := hwmul
        _ = 2 * (w y * y ^ 2) + 2 * (w y * (f x) ^ 2) := by ring
        _ ≤ 2 * (lam * tau ^ 2) + 2 * (lam * (f x) ^ 2) := by nlinarith
        _ = 2 * lam * (tau ^ 2 + (f x) ^ 2) := by ring
    have hO_le :
        ∑ i ∈ O, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 ≤
          ∑ i ∈ O, 2 * lam * (tau ^ 2 + f (e' i).1 ^ 2) := by
      exact Finset.sum_le_sum (fun i _ => hcoord (e' i).1 (e' i).2)
    have hO_le' :
        ∑ i ∈ O, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 ≤
          2 * lam * ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2) := by
      calc
        ∑ i ∈ O, w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 ≤
            ∑ i ∈ O, 2 * lam * (tau ^ 2 + f (e' i).1 ^ 2) := hO_le
        _ = 2 * lam * ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2) := by
          rw [Finset.mul_sum]
    have hsum_bound :
        ∑ i ∈ Finset.univ,
            w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 ≤
          (∑ i ∈ J, w (e i).2 * (f (e i).1 - (e i).2) ^ 2) +
            2 * lam * ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2) := by
      rw [hsplit, ← hJ_eq]
      linarith [hO_le']
    have hcoef :
        (1 / (2 * sigma ^ 2)) *
            (2 * lam * ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2)) =
          (lam / sigma ^ 2) *
            ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2) := by
      have hsigma_ne : sigma ≠ 0 := ne_of_gt hsigma
      have hsigma2 : sigma ^ 2 ≠ 0 := pow_ne_zero 2 hsigma_ne
      field_simp [hsigma2]
    unfold weightedSubLoss
    have hmul := mul_le_mul_of_nonneg_left hsum_bound hc_nonneg
    calc
      (1 / (2 * sigma ^ 2)) *
          ∑ i ∈ Finset.univ,
            w (e' i).2 * (f (e' i).1 - (e' i).2) ^ 2 ≤
        (1 / (2 * sigma ^ 2)) *
          ((∑ i ∈ J, w (e i).2 * (f (e i).1 - (e i).2) ^ 2) +
            2 * lam * ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2)) := hmul
      _ = (1 / (2 * sigma ^ 2)) *
            (∑ i ∈ J, w (e i).2 * (f (e i).1 - (e i).2) ^ 2) +
          (lam / sigma ^ 2) *
            ∑ i ∈ O, (tau ^ 2 + f (e' i).1 ^ 2) := by
        rw [mul_add, hcoef]
  /- @proof-region region.target-node.session.693cffe90b4fac75 end -/

end

end Statlib.Imported
-- Main formalization revision f7f16f0fd9ffb4ba4c12e90f

