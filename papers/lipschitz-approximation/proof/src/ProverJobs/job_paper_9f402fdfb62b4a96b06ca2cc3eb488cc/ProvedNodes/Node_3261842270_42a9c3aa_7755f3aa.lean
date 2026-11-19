import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_1036250350_1f2f3d66_a6801311
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_2858162697_c5e3dd2b_27a90e77

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3261842270_42a9c3aa : ∀ (D : ℕ) (hD : 1 ≤ D),
    (let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
     let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
     let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
       Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
         if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
         else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
         else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
               else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
               else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
     let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
       fun (i : Fin (dimfun (l + 1))) =>
         if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
         else if l = D then - (a D) ^ 2
         else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
     let Θ : Net D := ⟨dimfun, Wt, bt⟩
     rho Θ ≤ Real.sqrt (2 * Real.exp 1)) := by
  /- @proof-region region.target-node.session.4ffccbfaf176ee3a begin -/
  intro D hD
  classical
  let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
  let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
  let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
       Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
         if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
         else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
         else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
               else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
               else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
  let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
       fun (i : Fin (dimfun (l + 1))) =>
         if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
         else if l = D then - (a D) ^ 2
         else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
  let Θ : Net D := ⟨dimfun, Wt, bt⟩
  change rho Θ ≤ Real.sqrt (2 * Real.exp 1)
  have hLNnonneg : ∀ l, 0 ≤ layerNorm Θ l := by
    intro l
    rw [layerNorm]
    exact Real.sSup_nonneg (by rintro x ⟨I, hI, J, hJ, rfl⟩; exact norm_nonneg _)
  have hfac0 : layerNorm Θ 0 ≤ Real.sqrt 2 := statopia_math_node_2858162697_c5e3dd2b D hD
  have hfac : ∀ l, 1 ≤ l → l ≤ D → layerNorm Θ l ≤ (Real.sqrt (4 + (a l) ^ 2) + a l) / 2 :=
    fun l h1 h2 => statopia_math_node_1036250350_1f2f3d66 D hD l h1 h2
  have hgen : ∀ x : ℝ, 0 ≤ x → (Real.sqrt (4 + x ^ 2) + x) / 2 ≤ Real.exp (x / 2) := by
    intro x hx
    have hsqrt : Real.sqrt (4 + x ^ 2) = 2 * Real.sqrt (1 + (x / 2) ^ 2) := by
      have h4 : (4 : ℝ) + x ^ 2 = 4 * (1 + (x / 2) ^ 2) := by ring
      rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h2 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
      rw [h2]
    rw [hsqrt, show (2 * Real.sqrt (1 + (x / 2) ^ 2) + x) / 2
        = Real.sqrt (1 + (x / 2) ^ 2) + x / 2 by ring]
    have hy : (0 : ℝ) ≤ x / 2 := by linarith
    have hsquare : (1 : ℝ) + (x / 2) ^ 2 ≤ (1 + (x / 2) ^ 2 / 2) ^ 2 := by
      nlinarith [sq_nonneg ((x / 2) ^ 2), sq_nonneg (x / 2)]
    have hs : Real.sqrt (1 + (x / 2) ^ 2) ≤ 1 + (x / 2) ^ 2 / 2 := by
      have h := Real.sqrt_le_sqrt hsquare
      rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + (x / 2) ^ 2 / 2)] at h
    have hq : 1 + x / 2 + (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) :=
      Real.quadratic_le_exp_of_nonneg hy
    linarith
  have hval : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 - (1 / 2) * ((1 / 2 : ℝ) ^ n) := by
    intro n
    have h1 : (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 2))
        = (1 / 2 : ℝ) ^ 2 * (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [← pow_add, show k + 2 = 2 + k by omega]
    rw [h1, geom_sum_eq (x := ((1 : ℝ) / 2)) (by norm_num)]
    field_simp
    ring
  have hprod : (∏ l ∈ Finset.range (D + 1), (if l = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a l) ^ 2) + a l) / 2)) ≤ Real.sqrt (2 * Real.exp 1) := by
    have hsplit : (∏ l ∈ Finset.range (D + 1), (if l = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a l) ^ 2) + a l) / 2))
        = (∏ k ∈ Finset.range D, (if k + 1 = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a (k + 1)) ^ 2) + a (k + 1)) / 2)) * Real.sqrt 2 := by
      rw [Finset.prod_range_succ']
      simp
    rw [hsplit]
    have hbound : (∏ k ∈ Finset.range D, (if k + 1 = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a (k + 1)) ^ 2) + a (k + 1)) / 2)) ≤ Real.exp (1 / 2) := by
      have hpt : ∀ k ∈ Finset.range D, (if k + 1 = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a (k + 1)) ^ 2) + a (k + 1)) / 2) ≤ Real.exp (a (k + 1) / 2) := by
        intro k hk
        rw [if_neg (by omega : ¬ (k + 1 = 0))]
        exact hgen (a (k + 1)) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1))
      have hnn : ∀ k ∈ Finset.range D, (0 : ℝ) ≤ (if k + 1 = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a (k + 1)) ^ 2) + a (k + 1)) / 2) := by
        intro k hk
        rw [if_neg (by omega : ¬ (k + 1 = 0))]
        have hS : (0 : ℝ) ≤ Real.sqrt (4 + (a (k + 1)) ^ 2) := Real.sqrt_nonneg _
        have hx : (0 : ℝ) ≤ a (k + 1) := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)
        linarith
      calc (∏ k ∈ Finset.range D, (if k + 1 = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a (k + 1)) ^ 2) + a (k + 1)) / 2))
          ≤ (∏ k ∈ Finset.range D, Real.exp (a (k + 1) / 2)) := Finset.prod_le_prod hnn hpt
        _ = Real.exp (∑ k ∈ Finset.range D, a (k + 1) / 2) := by rw [Real.exp_sum]
        _ ≤ Real.exp (1 / 2) := by
            apply Real.exp_le_exp.mpr
            have hsum : (∑ k ∈ Finset.range D, (1 / 2 : ℝ) ^ (k + 2)) ≤ 1 / 2 := by
              rw [hval D]
              have h : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ D := pow_nonneg (by norm_num) D
              linarith
            have heq : (∑ k ∈ Finset.range D, a (k + 1) / 2)
                = (∑ k ∈ Finset.range D, (1 / 2 : ℝ) ^ (k + 2)) := by
              apply Finset.sum_congr rfl
              intro k hk
              show (1 / 2 : ℝ) ^ (k + 1) / 2 = (1 / 2 : ℝ) ^ (k + 2)
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
              ring
            rw [heq]
            exact hsum
    calc (∏ k ∈ Finset.range D, (if k + 1 = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a (k + 1)) ^ 2) + a (k + 1)) / 2)) * Real.sqrt 2
        = Real.sqrt 2 * (∏ k ∈ Finset.range D, (if k + 1 = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a (k + 1)) ^ 2) + a (k + 1)) / 2)) := by ring
      _ ≤ Real.sqrt 2 * Real.exp (1 / 2) := by
          apply mul_le_mul_of_nonneg_left hbound
          positivity
      _ = Real.sqrt (2 * Real.exp 1) := by
          rw [Real.exp_half, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc rho Θ = ∏ l ∈ Finset.range (D + 1), layerNorm Θ l := rfl
    _ ≤ ∏ l ∈ Finset.range (D + 1), (if l = 0 then Real.sqrt 2 else (Real.sqrt (4 + (a l) ^ 2) + a l) / 2) := by
        refine Finset.prod_le_prod ?_ ?_
        · intro l hl
          exact hLNnonneg l
        · intro l hl
          simp only [Finset.mem_range] at hl
          by_cases h0 : l = 0
          · subst h0
            simpa using hfac0
          · simp only [if_neg h0]
            exact hfac l (by omega) (by omega)
    _ ≤ Real.sqrt (2 * Real.exp 1) := hprod
  /- @proof-region region.target-node.session.4ffccbfaf176ee3a end -/

end Statlib.Imported

