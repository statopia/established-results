import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem mask_finite_derivative_00004c2e : ∀ (n : ℕ) (t : ℝ) (rho : ℝ → ℝ) (g : Finset (Fin n) → ℝ → ℝ)
    (hrho : DifferentiableAt ℝ rho t)
    (hg : ∀ b : Finset (Fin n), DifferentiableAt ℝ (g b) t),
    HasDerivAt (fun v : ℝ => maskAverage (rho v) (fun b : Finset (Fin n) => g b v))
      (maskAverage (rho t) (fun b : Finset (Fin n) => deriv (g b) t) +
        deriv rho t * (∑ i : Fin n, maskAverage (rho t) (fun b : Finset (Fin n) =>
          g (insert i b) t - g (b.erase i) t))) t := by
  /- @proof-region region.target-node.session.3fff97776f7e6a53 begin -/
  intro n t rho g hrho hg
  let f (b : Finset (Fin n)) (i : Fin n) (v : ℝ) := if i ∈ b then rho v else 1 - rho v
  let W (i : Fin n) (b : Finset (Fin n)) := ∏ j ∈ Finset.univ.erase i, f b j t
  let S (i : Fin n) (b : Finset (Fin n)) : ℝ := if i ∈ b then 1 else -1
  have hfactor (b : Finset (Fin n)) (i : Fin n) :
      HasDerivAt (f b i) (deriv rho t * S i b) t := by
    by_cases h : i ∈ b
    · simpa [f, S, h] using hrho.hasDerivAt
    · simpa [f, S, h] using hrho.hasDerivAt.const_sub (1 : ℝ)
  have hweight (b : Finset (Fin n)) :
      HasDerivAt (fun v => maskWeight (rho v) b)
        (∑ i : Fin n, W i b * (deriv rho t * S i b)) t := by
    simpa only [maskWeight, W, smul_eq_mul, f] using
      (HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ => hfactor b i))
  have hpair (i : Fin n) :
      (∑ b : Finset (Fin n), W i b * S i b * g b t) =
        maskAverage (rho t) (fun b : Finset (Fin n) => g (insert i b) t - g (b.erase i) t) := by
    let P := (Finset.univ : Finset (Finset (Fin n))).filter (fun b => i ∈ b)
    let M := (Finset.univ : Finset (Finset (Fin n))).filter (fun b => i ∉ b)
    have transfer (F : Finset (Fin n) → ℝ) :
        (∑ b ∈ P, F b) = ∑ b ∈ M, F (insert i b) := by
      refine Finset.sum_bij' (fun b _ => b.erase i) (fun b _ => insert i b) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        simp [M, Finset.mem_erase]
      · intro b hb
        simp [P, Finset.mem_insert]
      · intro b hb
        exact Finset.insert_erase (Finset.mem_filter.mp hb).2
      · intro b hb
        exact Finset.erase_insert (Finset.mem_filter.mp hb).2
      · intro b hb
        rw [Finset.insert_erase (Finset.mem_filter.mp hb).2]
    have split (F : Finset (Fin n) → ℝ) :
        (∑ b : Finset (Fin n), F b) = ∑ b ∈ M, (F (insert i b) + F b) := by
      calc
        (∑ b : Finset (Fin n), F b) = (∑ b ∈ P, F b) + ∑ b ∈ M, F b :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => i ∈ b) F).symm
        _ = _ := by rw [transfer F, Finset.sum_add_distrib]
    have hW (b : Finset (Fin n)) : W i (insert i b) = W i b := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [f, Finset.mem_insert, hji]
    have hw (b : Finset (Fin n)) : maskWeight (rho t) b = f b i t * W i b := by
      exact (Finset.mul_prod_erase Finset.univ (fun j => f b j t) (Finset.mem_univ i)).symm
    unfold maskAverage
    rw [split (fun b => W i b * S i b * g b t), split (fun b => maskWeight (rho t) b * _)]
    apply Finset.sum_congr rfl
    intro b hb
    have hnot : i ∉ b := (Finset.mem_filter.mp hb).2
    have hin : i ∈ insert i b := Finset.mem_insert.mpr (Or.inl rfl)
    simp only [hw, hW, Finset.insert_eq_of_mem hin, Finset.erase_insert hnot,
      Finset.erase_eq_of_notMem hnot, f, S, hin, hnot, if_true, if_false]
    ring
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
    (hweight b).fun_mul (hg b).hasDerivAt)
  have heq :
      (∑ b : Finset (Fin n), ((∑ i : Fin n, W i b * (deriv rho t * S i b)) * g b t +
        maskWeight (rho t) b * deriv (g b) t)) =
      maskAverage (rho t) (fun b : Finset (Fin n) => deriv (g b) t) +
        deriv rho t * (∑ i : Fin n, maskAverage (rho t) (fun b : Finset (Fin n) =>
          g (insert i b) t - g (b.erase i) t)) := by
    rw [Finset.sum_add_distrib, add_comm, maskAverage]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, ← hpair]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [← heq]
  exact hd
  /- @proof-region region.target-node.session.3fff97776f7e6a53 end -/

end

end Statlib.Imported

