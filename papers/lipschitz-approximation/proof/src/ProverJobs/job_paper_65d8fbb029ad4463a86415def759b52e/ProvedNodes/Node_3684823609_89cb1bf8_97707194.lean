import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3684823609_89cb1bf8 : (∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ),
        (0 ≤ opNorm M) ∧
        (∀ v : n → ℝ, 0 ≤ l2norm v) ∧
        (∀ v : n → ℝ, v ≠ 0 → 0 < l2norm v) ∧
        (∀ v : n → ℝ, l2norm (M.mulVec v) ≤ opNorm M * l2norm v)) ∧
      (∀ {α β : Type} [Fintype α] [Fintype β] (φ : α ≃ β) (u : β → ℝ),
        l2norm (fun a => u (φ a)) = l2norm u) := by
  /- @proof-region region.target-node.session.10f25db2282a0461 begin -/
  constructor
  · intro m n _ _ M
    have hsingle : ∀ (v : n → ℝ) (i : n), v i ^ 2 ≤ ∑ j, v j ^ 2 := by
      intro v i
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hl2nonneg : ∀ v : n → ℝ, 0 ≤ l2norm v := fun v => Real.sqrt_nonneg _
    have hl2pos : ∀ v : n → ℝ, v ≠ 0 → 0 < l2norm v := by
      intro v hv
      have hex : ∃ i, v i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hv (funext h)
      obtain ⟨i, hi⟩ := hex
      have hpos : 0 < v i ^ 2 := by
        rw [pow_two]
        exact mul_self_pos.mpr hi
      exact Real.sqrt_pos.2 (lt_of_lt_of_le hpos (hsingle v i))
    have hcoord : ∀ (v : n → ℝ) (i : n), |v i| ≤ l2norm v := by
      intro v i
      unfold l2norm
      calc |v i| = Real.sqrt (v i ^ 2) := (Real.sqrt_sq_eq_abs (v i)).symm
        _ ≤ Real.sqrt (∑ j, v j ^ 2) := Real.sqrt_le_sqrt (hsingle v i)
    have hmv : ∀ (v : n → ℝ) (i : m), (M.mulVec v) i = ∑ j, M i j * v j := by
      intro v i
      simp [Matrix.mulVec, dotProduct]
    have hrow : ∀ (v : n → ℝ) (i : m), |(M.mulVec v) i| ≤ (∑ j, |M i j|) * l2norm v := by
      intro v i
      rw [hmv v i]
      calc |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |M i j| * |v j| := by simp only [abs_mul]
        _ ≤ ∑ j, |M i j| * l2norm v :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hcoord v j) (abs_nonneg _))
        _ = (∑ j, |M i j|) * l2norm v := by simp [Finset.sum_mul]
    set K : ℝ := Real.sqrt (∑ i, (∑ j, |M i j|) ^ 2) with hK
    have hKbound : ∀ v : n → ℝ, l2norm (M.mulVec v) ≤ K * l2norm v := by
      intro v
      have hsum : ∑ i, (M.mulVec v) i ^ 2 ≤ (∑ i, (∑ j, |M i j|) ^ 2) * (l2norm v) ^ 2 := by
        have hstep : ∑ i, (M.mulVec v) i ^ 2 ≤ ∑ i, ((∑ j, |M i j|) * l2norm v) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h := hrow v i
          have hc : 0 ≤ (∑ j, |M i j|) * l2norm v :=
            mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (M i j)) (hl2nonneg v)
          have h1 : -((∑ j, |M i j|) * l2norm v) ≤ (M.mulVec v) i := (abs_le.mp h).1
          have h2 : (M.mulVec v) i ≤ (∑ j, |M i j|) * l2norm v := (abs_le.mp h).2
          have hprod : 0 ≤ (((∑ j, |M i j|) * l2norm v) - (M.mulVec v) i) *
              (((∑ j, |M i j|) * l2norm v) + (M.mulVec v) i) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith [hprod]
        calc ∑ i, (M.mulVec v) i ^ 2 ≤ ∑ i, ((∑ j, |M i j|) * l2norm v) ^ 2 := hstep
          _ = ∑ i, (∑ j, |M i j|) ^ 2 * (l2norm v) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              rw [mul_pow]
          _ = (∑ i, (∑ j, |M i j|) ^ 2) * (l2norm v) ^ 2 := by simp [Finset.sum_mul]
      calc l2norm (M.mulVec v) = Real.sqrt (∑ i, (M.mulVec v) i ^ 2) := by simp only [l2norm]
        _ ≤ Real.sqrt ((∑ i, (∑ j, |M i j|) ^ 2) * (l2norm v) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = K * l2norm v := by
            rw [hK, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.sqrt_sq (hl2nonneg v)]
    have hbdd : BddAbove {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M.mulVec v) / l2norm v} := by
      refine ⟨K, ?_⟩
      rintro r ⟨v, hv, rfl⟩
      rw [div_le_iff₀ (hl2pos v hv)]
      exact hKbound v
    constructor
    · unfold opNorm
      apply Real.sSup_nonneg
      rintro r ⟨v, hv, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hl2pos v hv))
    constructor
    · exact hl2nonneg
    constructor
    · exact hl2pos
    · intro v
      unfold opNorm
      rcases eq_or_ne v 0 with hv0 | hv
      · rw [hv0]
        have hzero : l2norm (M.mulVec (0 : n → ℝ)) = 0 := by
          simp [l2norm, Matrix.mulVec, dotProduct]
        rw [hzero]
        simp [l2norm]
      · have hne : ({r : ℝ | ∃ w : n → ℝ, w ≠ 0 ∧ r = l2norm (M.mulVec w) / l2norm w} : Set ℝ).Nonempty :=
          ⟨l2norm (M.mulVec v) / l2norm v, v, hv, rfl⟩
        have hub : l2norm (M.mulVec v) / l2norm v ≤
            sSup {r : ℝ | ∃ w : n → ℝ, w ≠ 0 ∧ r = l2norm (M.mulVec w) / l2norm w} :=
          (Real.isLUB_sSup hne hbdd).1 ⟨v, hv, rfl⟩
        exact (div_le_iff₀ (hl2pos v hv)).mp hub
  · intro α β _ _ φ u
    show Real.sqrt (∑ a, u (φ a) ^ 2) = Real.sqrt (∑ b, u b ^ 2)
    rw [Equiv.sum_comp φ (fun b => u b ^ 2)]
  /- @proof-region region.target-node.session.10f25db2282a0461 end -/

end Statlib.Imported
end

