import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2581044022_973e09cb_c87bb24f

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3270605029_1e5f7fee : ∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A) (B : Fin d → ℝ) (hB : ∀ k, 0 < B k),
    let Sd : ℕ := 2 ^ d + 3 * d - 2
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let Eta := (k : TI) → Fin 2
    ∀ (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
      (idx : Fin (2 ^ d) ≃ (Eta × Fin 2))
      (Nmat : Matrix (Fin (2 ^ d * d)) (Fin Sd) ℝ),
      (∀ (r : Fin (2 ^ d * d)) (c1 : Fin Sd),
        let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
        let cop : Fin (2 ^ d) := p.1
        let slot : Fin d := p.2
        Nmat r c1 =
          (if h0 : (slot : ℕ) = 0 then
            (if c1 = e.symm (Sum.inl (idx cop)) then A⁻¹ else 0)
          else
            (if c1 = e.symm (Sum.inr (Sum.inl
                (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                 (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
             then (B slot)⁻¹ else 0))) →
      SSNN.matOpNorm Nmat ≤
        max A⁻¹ (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) := by
  /- @proof-region region.target-node.session.6073dab2e67fbc41 begin -/
  intro d hd A hA B hB Sd i0 TI Eta e idx Nmat hNmat
  set M : ℝ := max A⁻¹ (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) *
    (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹)) with hM
  have hMnonneg : 0 ≤ M := by
    rw [hM]
    exact le_of_lt (lt_of_lt_of_le (inv_pos.mpr hA) (le_max_left _ _))
  unfold SSNN.matOpNorm
  apply ContinuousLinearMap.opNorm_le_bound (M := M)
  · exact hMnonneg
  · intro v
    change ‖(Matrix.toEuclideanLin Nmat) v‖ ≤ M * ‖v‖
    rw [Matrix.toEuclideanLin_apply]
    have h1 : 0 ≤ ‖WithLp.toLp 2 (Nmat.mulVec v.ofLp)‖ := norm_nonneg _
    have h2 : 0 ≤ M * ‖v‖ := mul_nonneg hMnonneg (norm_nonneg _)
    rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
    apply Real.sqrt_le_sqrt
    rw [mul_pow]
    rw [Statlib.HighDim.MatrixAnalysis.col_norm_sq (WithLp.toLp 2 (Nmat.mulVec v.ofLp))]
    rw [Statlib.HighDim.MatrixAnalysis.col_norm_sq v]
    show ∑ r, (Nmat.mulVec v.ofLp) r ^ 2 ≤ M ^ 2 * ∑ i, (v.ofLp i) ^ 2
    set w : Fin Sd → ℝ := v.ofLp with hw
    set col : Fin (2 ^ d * d) → Fin Sd := fun r =>
      if h0 : ((finProdFinEquiv.symm r).2 : ℕ) = 0 then
        e.symm (Sum.inl (idx (finProdFinEquiv.symm r).1))
      else
        e.symm (Sum.inr (Sum.inl
          (⟨(finProdFinEquiv.symm r).2, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
           (idx (finProdFinEquiv.symm r).1).1 ⟨(finProdFinEquiv.symm r).2, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩))) with hcol
    set val : Fin (2 ^ d * d) → ℝ := fun r =>
      if h0 : ((finProdFinEquiv.symm r).2 : ℕ) = 0 then A⁻¹ else (B (finProdFinEquiv.symm r).2)⁻¹ with hval
    have hrow : ∀ r c1, Nmat r c1 = if c1 = col r then val r else 0 := by
      intro r c1
      rw [hNmat r c1]
      by_cases h0 : ((finProdFinEquiv.symm r).2 : ℕ) = 0
      · simp only [hcol, hval, dif_pos h0]
      · simp only [hcol, hval, dif_neg h0]
    have hy : ∀ r, (Nmat.mulVec w) r = val r * w (col r) := by
      intro r
      simp only [Matrix.mulVec, dotProduct, hrow r]
      rw [Finset.sum_eq_single (col r)
        (by intro b _ hb; rw [if_neg hb, zero_mul])
        (by intro h; exact absurd (Finset.mem_univ _) h)]
      simp
    have hsum : ∑ r, (Nmat.mulVec w) r ^ 2 = ∑ r, (val r * w (col r)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hy r]
    rw [hsum]
    have hW : ∀ c : Fin Sd, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) ≤ M ^ 2 := by
      intro c
      have h := statopia_math_node_2581044022_973e09cb d hd A hA B hB e idx c
      simpa only [hcol, hval, hM] using h
    have e1 : (∑ r, (val r * w (col r)) ^ 2) = ∑ r, (val r) ^ 2 * (w (col r)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    have e2a : (∑ c, ∑ r, (if col r = c then (val r) ^ 2 * (w c) ^ 2 else 0))
        = ∑ r, (val r) ^ 2 * (w (col r)) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_eq_single (col r)
        (by intro b _ hb; rw [if_neg (by intro h; exact hb h.symm)])
        (by intro h; exact absurd (Finset.mem_univ _) h)]
      simp
    have e2b : (∑ c, ∑ r, (if col r = c then (val r) ^ 2 * (w c) ^ 2 else 0))
        = ∑ c, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) * (w c) ^ 2 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_filter, ← Finset.sum_mul]
    have e2 : (∑ r, (val r) ^ 2 * (w (col r)) ^ 2)
        = ∑ c, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) * (w c) ^ 2 := by
      rw [← e2a, e2b]
    have e3 : (∑ c, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) * (w c) ^ 2)
        ≤ M ^ 2 * ∑ c, (w c) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_right (hW c) (sq_nonneg (w c))
    rw [e1, e2]
    exact e3
  /- @proof-region region.target-node.session.6073dab2e67fbc41 end -/

end
end Statlib.Imported

