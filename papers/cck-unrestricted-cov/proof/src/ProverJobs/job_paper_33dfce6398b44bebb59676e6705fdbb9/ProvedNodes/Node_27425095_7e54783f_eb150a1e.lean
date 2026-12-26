import Lean
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Vocabulary
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Base

namespace PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem perturb_thresholds_7e54783f : ∀ {X : Type*} [Finite X] (m : ℕ) (hm : 0 < m)
    (v : Fin m → X → ℝ) (a : Fin m → ℝ) (rho : ℝ) (hRho : 0 < rho),
    ∃ a' : Fin m → ℝ,
      (∀ alpha : Fin m, |a' alpha - a alpha| < rho) ∧
      (∀ x : X, Function.Injective (fun alpha : Fin m => v alpha x - a' alpha)) := by
  /- @proof-region region.target-node.session.e01a84950be58ab1 begin -/
  intro X _ m hm v a rho hRho
  let r : Fin m → ℝ := fun i => i.val
  let bad : X × Fin m × Fin m → ℝ := fun p =>
    (v p.2.1 p.1 - v p.2.2 p.1 - (a p.2.1 - a p.2.2)) /
      (r p.2.1 - r p.2.2)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨d, hd, hdBad⟩ :=
    (Set.Ioo_infinite (div_pos hRho hmR)).exists_notMem_finite (Set.finite_range bad)
  have hd0 : 0 < d := hd.1
  have hd1 : d < rho / (m : ℝ) := hd.2
  refine ⟨fun i => a i + d * r i, ?_, ?_⟩
  · intro i
    have hri0 : 0 ≤ r i := by dsimp [r]; positivity
    have hri1 : r i < (m : ℝ) := by
      change (i.val : ℝ) < (m : ℝ)
      exact_mod_cast i.isLt
    change |a i + d * r i - a i| < rho
    rw [show a i + d * r i - a i = d * r i by ring,
      abs_of_nonneg (mul_nonneg hd0.le hri0)]
    calc
      d * r i < d * (m : ℝ) := mul_lt_mul_of_pos_left hri1 hd0
      _ < rho := (lt_div_iff₀ hmR).mp hd1
  · intro x i j hij
    change v i x - (a i + d * r i) = v j x - (a j + d * r j) at hij
    by_contra hne
    have hr : r i - r j ≠ 0 := by
      intro he
      apply hne
      apply Fin.val_injective
      exact Nat.cast_inj.mp (sub_eq_zero.mp he)
    have he : d * (r i - r j) = v i x - v j x - (a i - a j) := by
      rw [mul_sub]
      linarith only [hij]
    apply hdBad
    exact ⟨(x, i, j), ((eq_div_iff hr).2 he).symm⟩
  /- @proof-region region.target-node.session.e01a84950be58ab1 end -/

end Statlib.Imported

