import Lean
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Vocabulary
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Base

namespace PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Statlib.Imported

open MeasureTheory ProbabilityTheory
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
theorem empirical_strict_mass_8c38b8f1 : ∀ {n : ℕ}
    (w scores : Fin (n + 1) → ℝ) (hw : ∀ j : Fin (n + 1), 0 ≤ w j),
    ∀ a v : ℝ,
      (v : EReal) ≤ lcpQuantile a (lcpEmpiricalLaw w (fun j => (scores j : EReal))) ↔
        (∑ j : Fin (n + 1), if scores j < v then w j else 0) < a := by
  /- @proof-region region.target-node.session.d1762df1468f46e5 begin -/
  classical
  intro n w scores hw a v
  let μ := lcpEmpiricalLaw w (fun j => (scores j : EReal))
  let D := ∑ j : Fin (n + 1), if scores j < v then w j else 0
  change (v : EReal) ≤ lcpQuantile a μ ↔ D < a
  have hCDF (t : EReal) : μ.real (Set.Iic t) =
      ∑ j : Fin (n + 1), if (scores j : EReal) ≤ t then w j else 0 := by
    have hterm (j : Fin (n + 1)) :
        (ENNReal.ofReal (w j) • Measure.dirac (scores j : EReal)) (Set.Iic t) =
          ENNReal.ofReal (if (scores j : EReal) ≤ t then w j else 0) := by
      rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
      by_cases hj : (scores j : EReal) ≤ t <;> simp [Set.indicator, Set.mem_Iic, hj]
    rw [Measure.real_def]
    change ((∑ j : Fin (n + 1), ENNReal.ofReal (w j) •
      Measure.dirac (scores j : EReal)) (Set.Iic t)).toReal = _
    rw [Measure.finset_sum_apply]
    simp_rw [hterm]
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    apply Finset.sum_congr rfl
    intro j _
    apply ENNReal.toReal_ofReal
    split_ifs
    · exact hw j
    · exact le_rfl
  have hbound (t : EReal) (ht : t < (v : EReal)) : μ.real (Set.Iic t) ≤ D := by
    rw [hCDF]
    unfold D
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : (scores j : EReal) ≤ t
    · have hlt := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hj ht)
      simp [hj, hlt]
    · by_cases hlt : scores j < v <;> simp [hj, hlt, hw j]
  have hattain : ∃ t : ℝ, t < v ∧ ∀ j, scores j < v → scores j ≤ t := by
    let S : Finset ℝ := ((Finset.univ : Finset (Fin (n + 1))).filter
      (fun j => scores j < v)).image scores
    by_cases hS : S.Nonempty
    · refine ⟨S.max' hS, ?_, ?_⟩
      · have hm := Finset.max'_mem S hS
        change S.max' hS ∈ ((Finset.univ : Finset (Fin (n + 1))).filter
          (fun j => scores j < v)).image scores at hm
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
        rw [← heq]
        exact (Finset.mem_filter.mp hj).2
      · intro j hj
        have hm : scores j ∈ S := Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩
        exact Finset.le_max' S (scores j) hm
    · refine ⟨v - 1, by linarith, ?_⟩
      intro j hj
      have hm : scores j ∈ S := Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩
      exact (hS ⟨scores j, hm⟩).elim
  obtain ⟨t, ht, htall⟩ := hattain
  have heval : μ.real (Set.Iic (t : EReal)) = D := by
    rw [hCDF]
    unfold D
    apply Finset.sum_congr rfl
    intro j _
    have hj : scores j ≤ t ↔ scores j < v :=
      ⟨fun hj => lt_of_le_of_lt hj ht, htall j⟩
    simp only [EReal.coe_le_coe_iff, hj]
  unfold lcpQuantile
  constructor
  · intro h
    by_contra! ha
    have hmem : (t : EReal) ∈ {x : EReal | a ≤ μ.real (Set.Iic x)} := by
      change a ≤ μ.real (Set.Iic (t : EReal))
      rw [heval]
      exact ha
    exact (not_lt_of_ge (h.trans (sInf_le hmem))) (EReal.coe_lt_coe_iff.mpr ht)
  · intro h
    apply le_sInf
    intro x hx
    change a ≤ μ.real (Set.Iic x) at hx
    by_contra! hxv
    exact (not_lt_of_ge (hx.trans (hbound x hxv))) h
  /- @proof-region region.target-node.session.d1762df1468f46e5 end -/

end

end Statlib.Imported

