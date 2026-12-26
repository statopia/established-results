import Lean
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Vocabulary
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Base

namespace PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem label14_empirical_cutoff_bracket_19924552 : ∀ {n : ℕ}
    (I : Finset (Fin n)) (v w : Fin n → ℝ) (t b eps beta : ℝ)
    (hb : 0 < b) (heps : 0 ≤ eps) (hbeta_pos : 0 < beta) (hbeta_lt : beta < 1)
    (herror : ∀ i : Fin n, i ∈ I → |w i - v i| ≤ eps)
    (hlower : (∑ i ∈ I, ((if v i < t - 2 * b then (1 : ℝ) else 0) - beta)) < 0)
    (hupper : 0 < (∑ i ∈ I, ((if v i < t + 2 * b then (1 : ℝ) else 0) - beta))),
    ∃ h : I.Nonempty,
      let q := label14EmpiricalCutoff I h w beta
      t - 2 * b - eps ≤ q ∧ q ≤ t + 2 * b + eps := by
  /- @proof-region region.target-node.session.b8f7cfa56a8734d1 begin -/
  intro n I v w t b eps beta hb heps hbeta_pos hbeta_lt herror hlower hupper
  classical
  have hI : I.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    simpa [h] using hupper
  have hcard : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlower hupper
  have hscaled (u : ℝ) :
      1 - beta ≤ label14EmpiricalCoverage I hI w u ↔
        (I.card : ℝ) - (I.card : ℝ) * beta ≤
          ∑ i ∈ I, if u ≤ w i then (1 : ℝ) else 0 := by
    rw [label14EmpiricalCoverage, le_div_iff₀ hcard, sub_mul, one_mul,
      mul_comm beta (I.card : ℝ)]
  let F : Set ℝ := {u | 1 - beta ≤ label14EmpiricalCoverage I hI w u}
  have hlo : t - 2 * b - eps ∈ F := by
    apply (hscaled _).mpr
    have hs : (∑ _i ∈ I, (1 : ℝ)) ≤
        ∑ i ∈ I, ((if v i < t - 2 * b then (1 : ℝ) else 0) +
          (if t - 2 * b - eps ≤ w i then (1 : ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hv : v i < t - 2 * b
      · by_cases hw : t - 2 * b - eps ≤ w i <;> norm_num [hv, hw]
      · have hw : t - 2 * b - eps ≤ w i := by
          have ha := (abs_le.mp (herror i hi)).1
          linarith [le_of_not_gt hv]
        simp [hv, hw]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    linarith
  have hbound : ∀ u ∈ F, u ≤ t + 2 * b + eps := by
    intro u hu
    by_contra! hlt
    have hcov := (hscaled u).mp hu
    have hs : (∑ i ∈ I, ((if v i < t + 2 * b then (1 : ℝ) else 0) +
          (if u ≤ w i then (1 : ℝ) else 0))) ≤ ∑ _i ∈ I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hv : v i < t + 2 * b
      · have hw : ¬ u ≤ w i := by
          have ha := (abs_le.mp (herror i hi)).2
          intro huw
          linarith
        simp [hv, hw]
      · by_cases hw : u ≤ w i <;> norm_num [hv, hw]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
    linarith
  refine ⟨hI, ?_⟩
  change t - 2 * b - eps ≤ sSup F ∧ sSup F ≤ t + 2 * b + eps
  exact ⟨le_csSup ⟨t + 2 * b + eps, hbound⟩ hlo, csSup_le ⟨_, hlo⟩ hbound⟩
  /- @proof-region region.target-node.session.b8f7cfa56a8734d1 end -/

end Statlib.Imported

