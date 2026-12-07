import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1654158370_8dbb5c2c : ∀ (ι : Type*) [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (K : ℝ) (hK : 0 < K) (hc : ∀ p : ι, |c p| ≤ K),
    ∃ lam : (ι → Bool) → ℝ,
      (∀ ρ : ι → Bool, 0 ≤ lam ρ) ∧
      (∑ ρ : ι → Bool, lam ρ) = 1 ∧
      (∀ p : ι, c p = K * ∑ ρ : ι → Bool, lam ρ * (if ρ p then (1 : ℝ) else -1)) := by
  /- @proof-region region.target-node.session.6c209feb2cdad9b9 begin -/
  intro ι _ _ c K hK hc
  set x : ι → ℝ := fun p => c p / K with hx
  set s : Bool → ℝ := fun b => if b then (1 : ℝ) else -1 with hs
  set g : ι → Bool → ℝ := fun p b => (1 + x p * s b) / 2 with hg
  have hKne : K ≠ 0 := ne_of_gt hK
  have hstrue : s true = 1 := by simp [hs]
  have hsfalse : s false = -1 := by simp [hs]
  have hxle : ∀ p : ι, |x p| ≤ 1 := by
    intro p
    simp only [hx]
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK, one_mul]
    exact hc p
  have sum_bool : ∀ f : Bool → ℝ, (∑ b : Bool, f b) = f true + f false := by
    intro f
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
    simp
  have hg_sum : ∀ p : ι, (∑ b : Bool, g p b) = 1 := by
    intro p
    simp only [sum_bool, hg, hstrue, hsfalse]
    ring
  have hg_mom : ∀ p : ι, (∑ b : Bool, g p b * s b) = x p := by
    intro p
    simp only [sum_bool, hg, hstrue, hsfalse]
    ring
  have key : ∀ (f : ι → Bool → ℝ), (∑ ρ : ι → Bool, ∏ p, f p (ρ p)) = ∏ p, ∑ b : Bool, f p b := by
    intro f
    have h := Finset.prod_univ_sum (fun (_ : ι) => (Finset.univ : Finset Bool)) (fun p b => f p b)
    rw [Fintype.piFinset_univ] at h
    exact h.symm
  have prod_ite_single : ∀ (q : ι) (v : ι → ℝ), (∏ p, (if p = q then v p else 1)) = v q := by
    intro q v
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ q) (fun p => if p = q then v p else 1)]
    have h1 : (∏ p ∈ Finset.univ \ {q}, (if p = q then v p else 1)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hp
      exact if_neg hp.2
    rw [h1, if_pos rfl, mul_one]
  have hGsum : ∀ (q p : ι), (∑ b : Bool, g p b * (if p = q then s b else 1)) = (if p = q then x p else 1) := by
    intro q p
    by_cases hp : p = q
    · simp only [if_pos hp]
      exact hg_mom p
    · simp only [if_neg hp, mul_one]
      exact hg_sum p
  have hmom : ∀ q : ι, (∑ ρ : ι → Bool, (∏ p, g p (ρ p)) * s (ρ q)) = x q := by
    intro q
    calc
      ∑ ρ : ι → Bool, (∏ p, g p (ρ p)) * s (ρ q)
          = ∑ ρ : ι → Bool, ∏ p, (g p (ρ p) * (if p = q then s (ρ p) else 1)) := by
            apply Finset.sum_congr rfl
            intro ρ _
            simp only [Finset.prod_mul_distrib, prod_ite_single]
      _ = ∏ p, ∑ b : Bool, g p b * (if p = q then s b else 1) :=
            key (fun p b => g p b * (if p = q then s b else 1))
      _ = x q := by
            simp only [hGsum]
            exact prod_ite_single q x
  refine ⟨fun ρ => ∏ p, g p (ρ p), ?_, ?_⟩
  · intro ρ
    show 0 ≤ ∏ p, g p (ρ p)
    apply Finset.prod_nonneg
    intro p _
    have hs1 : |s (ρ p)| = 1 := by
      simp only [hs]
      by_cases h : ρ p <;> simp [h]
    have hb : |x p * s (ρ p)| ≤ 1 := by
      rw [abs_mul, hs1, mul_one]
      exact hxle p
    simp only [hg]
    have h1 : -1 ≤ x p * s (ρ p) := (abs_le.mp hb).1
    apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  · refine ⟨?_, ?_⟩
    · show (∑ ρ : ι → Bool, ∏ p, g p (ρ p)) = 1
      rw [key g]
      simp only [hg_sum]
      simp
    · intro p
      show c p = K * ∑ ρ : ι → Bool, (∏ q, g q (ρ q)) * (if ρ p then (1 : ℝ) else -1)
      have hsum : (∑ ρ : ι → Bool, (∏ q, g q (ρ q)) * (if ρ p then (1 : ℝ) else -1)) = x p := by
        rw [← hmom p]
      rw [hsum]
      simp only [hx]
      rw [mul_comm, div_mul_cancel₀ (c p) hKne]
  /- @proof-region region.target-node.session.6c209feb2cdad9b9 end -/

end
end Statlib.Imported

