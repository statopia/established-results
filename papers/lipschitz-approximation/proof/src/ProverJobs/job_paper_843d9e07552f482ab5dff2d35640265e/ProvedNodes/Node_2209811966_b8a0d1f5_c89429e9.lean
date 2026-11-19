import Lean
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Vocabulary
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Base
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_1338936366_597978e7_b361a604

namespace PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e
open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported.FNN

open scoped BigOperators
open Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
attribute [local instance] Classical.propDecidable

set_option autoImplicit false in
theorem statopia_math_node_2209811966_b8a0d1f5 : ∀ (d : ℕ) (hd : 2 ≤ d) (c t : ℝ) (β M : Idx d → ℝ),
    let Ms : ℝ := MStar c M
    let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
      if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
      else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
      else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
      else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
      else (if j.1 = i.1 - (d + 1) then -Ms else 0)
    let b : Fin (2 * d + 2) → ℝ := fun i =>
      if i.1 = d + 1 then -Ms * t
      else if i.1 = d + 2 then Ms * t
      else if hlate : d + 2 < i.1 then
        (by
          have hlt : i.1 - (d + 1) < d + 1 := by omega
          have hge : 2 ≤ i.1 - (d + 1) := by omega
          exact Ms * β ⟨⟨i.1 - (d + 1), hlt⟩, hge⟩)
      else 0
    ∀ I : Finset (Fin (2 * d + 2)),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        ((V i, b i) : (Fin (d + 1) → ℝ) × ℝ) ≠ -(V j, b j)) →
      opNormMat (V.submatrix (fun i : {i // i ∈ I} => i.1) (fun j => j)) ≤
        Real.sqrt (1 + Ms ^ 2) := by
  /- @proof-region region.target-node.session.9f3547bc3a96fe18 begin -/
  intro d hd c t β M
  dsimp only
  intro I hI
  set Ms : ℝ := MStar c M with hMs
  obtain ⟨coord, val, hVrow, hsum⟩ :=
    statopia_math_node_1338936366_597978e7 d hd Ms t β I hI
  clear hI
  set V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
      if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
      else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
      else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
      else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
      else (if j.1 = i.1 - (d + 1) then -Ms else 0) with hV
  have hkey : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ) (cd : m → n) (vl : m → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i j, A i j = if j = cd i then vl i else 0) →
      (∀ j, ∑ i : m, (if j = cd i then vl i ^ 2 else 0) ≤ B) →
      opNormMat A ≤ Real.sqrt B := by
    intro m n _ _ _ A cd vl B hB hA hs
    have hmulVec : ∀ (y : n → ℝ) (i : m), A.mulVec y i = vl i * y (cd i) := by
      intro y i
      show (∑ j : n, A i j * y j) = vl i * y (cd i)
      rw [Finset.sum_eq_single (cd i)]
      · rw [hA i (cd i), if_pos rfl]
      · intro j _ hj
        rw [hA i j, if_neg hj, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ (cd i)) h
    have hsq : ∀ y : n → ℝ, ∑ i : m, (A.mulVec y i) ^ 2 ≤ B * ∑ j : n, y j ^ 2 := by
      intro y
      have h1 : ∑ i : m, (A.mulVec y i) ^ 2 = ∑ i : m, vl i ^ 2 * y (cd i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hmulVec y i, mul_pow]
      have h2 : (∑ j : n, (∑ i : m, (if j = cd i then vl i ^ 2 else 0)) * y j ^ 2)
          = ∑ i : m, vl i ^ 2 * y (cd i) ^ 2 := by
        have step1 : (∑ j : n, (∑ i : m, (if j = cd i then vl i ^ 2 else 0)) * y j ^ 2)
            = ∑ j : n, ∑ i : m, (if j = cd i then vl i ^ 2 * y j ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h : j = cd i
          · simp [h]
          · simp [h]
        rw [step1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_eq_single (cd i)]
        · rw [if_pos rfl]
        · intro j _ hj
          rw [if_neg hj]
        · intro h
          exact absurd (Finset.mem_univ (cd i)) h
      calc ∑ i : m, (A.mulVec y i) ^ 2
          = ∑ i : m, vl i ^ 2 * y (cd i) ^ 2 := h1
        _ = ∑ j : n, (∑ i : m, (if j = cd i then vl i ^ 2 else 0)) * y j ^ 2 := h2.symm
        _ ≤ ∑ j : n, B * y j ^ 2 := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            exact mul_le_mul_of_nonneg_right (hs j) (sq_nonneg _)
        _ = B * ∑ j : n, y j ^ 2 := by rw [Finset.mul_sum]
    refine ContinuousLinearMap.opNorm_le_bound
      (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
      (Real.sqrt_nonneg B) (fun x => ?_)
    change ‖(Matrix.toEuclideanLin A) x‖ ≤ Real.sqrt B * ‖x‖
    have hL : ‖(Matrix.toEuclideanLin A) x‖
        = Real.sqrt (∑ i : m, (A.mulVec x.ofLp i) ^ 2) := by
      rw [Matrix.toEuclideanLin_apply, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Real.norm_eq_abs]
    have hR : ‖x‖ = Real.sqrt (∑ j : n, (x.ofLp j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Real.norm_eq_abs]
    rw [hL, hR, ← Real.sqrt_mul hB]
    rw [Real.sqrt_le_sqrt_iff (mul_nonneg hB (Finset.sum_nonneg (fun j _ => sq_nonneg _)))]
    exact hsq x.ofLp
  refine hkey (A := V.submatrix (fun i : {i // i ∈ I} => i.1) (fun j => j))
    (cd := fun i : {i // i ∈ I} => coord i.1) (vl := fun i : {i // i ∈ I} => val i.1)
    (B := 1 + Ms ^ 2) (by positivity) ?_ ?_
  · intro i j
    exact hVrow i.1 j
  · exact hsum
  /- @proof-region region.target-node.session.9f3547bc3a96fe18 end -/

end

end Statlib.Imported

