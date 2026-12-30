import Lean
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Vocabulary
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Base

import Mathlib.MeasureTheory.Measure.RegularityCompacts

namespace PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df
open Filter MeasureTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported

open Filter MeasureTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_398662667_1517845e : ∀ {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (rho : Measure Z) [IsFiniteMeasure rho]
    (A : Set Z) (hA : MeasurableSet A) (eps : ℝ) (heps : 0 < eps),
    ∃ F G : Set Z, IsClosed F ∧ IsOpen G ∧ F ⊆ A ∧ A ⊆ G ∧ rho.real (G \ F) < eps := by
  /- @proof-region region.external.adf2594fb652f11b83e656d39c82399f begin -/
  intro Z _ _ _ _ rho _ A hA eps heps
  have hh : 0 < eps / 2 := by linarith
  have inner : ∀ S : Set Z, MeasurableSet S →
      ∃ K : Set Z, IsClosed K ∧ K ⊆ S ∧ rho.real (S \ K) < eps / 2 := by
    intro S hS
    obtain ⟨K, hKS, hK, hlt⟩ :=
      (innerRegular_isCompact_isClosed_measurableSet_of_finite rho).exists_subset_lt_add
        ⟨isCompact_empty, isClosed_empty⟩ hS (measure_ne_top rho S)
        (ENNReal.ofReal_ne_zero_iff.mpr hh)
    refine ⟨K, hK.2, hKS, ?_⟩
    have hreal : rho.real S < rho.real K + eps / 2 := by
      have hfinite : rho K + ENNReal.ofReal (eps / 2) ≠ ⊤ := by finiteness
      have h := (ENNReal.toReal_lt_toReal (measure_ne_top rho S) hfinite).2 hlt
      rw [ENNReal.toReal_add (measure_ne_top rho K) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hh.le] at h
      exact h
    exact measureReal_diff_lt_of_lt_add hK.2.measurableSet hKS (eps / 2) hreal
      (measure_ne_top rho S)
  obtain ⟨F, hF, hFA, hF'⟩ := inner A hA
  obtain ⟨H, hH, hHA, hH'⟩ := inner Aᶜ hA.compl
  refine ⟨F, Hᶜ, hF, hH.isOpen_compl, hFA, ?_, ?_⟩
  · intro x hx hxH
    exact ((Set.mem_compl_iff A x).1 (hHA hxH)) hx
  · have hsplit : Hᶜ \ F = (A \ F) ∪ (Aᶜ \ H) := by
      ext x
      change (x ∉ H ∧ x ∉ F) ↔ (x ∈ A ∧ x ∉ F) ∨ (x ∉ A ∧ x ∉ H)
      by_cases hx : x ∈ A
      · have hnH : x ∉ H := fun h => (hHA h) hx
        simp [hx, hnH]
      · have hnF : x ∉ F := fun h => hx (hFA h)
        simp [hx, hnF]
    rw [hsplit]
    have hle := measureReal_union_le (μ := rho) (A \ F) (Aᶜ \ H)
    linarith
  /- @proof-region region.external.adf2594fb652f11b83e656d39c82399f end -/

end Statlib.Imported

