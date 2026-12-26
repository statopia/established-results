import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1708514471_67b86552_514f6dcd
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3887621609_961565fa_69b91a94

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem standard_gaussian_sample_tv_shift_tendsto_6bfaddf2 : ∀ (d : ℕ) (n : ℕ) (hn : 1 ≤ n) (u : Vec d),
    Tendsto
      (fun s : ℝ =>
        sSup { r : ℝ |
          ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
            r = |(sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A -
                  (sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)).real A| })
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.fae009c98fc000fc begin -/
  intro d n hn u
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  let ν : ℝ → Measure (Vec d) := fun s =>
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (s • u) I
  let D : ℝ → ℝ := fun s =>
    sSup { r : ℝ | ∃ B : Set (Vec d), MeasurableSet B ∧
      r = |(ν s).real B - (ν 0).real B| }
  have hsingle : Tendsto D (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := gaussian_vector_shift_tv_tendsto_961565fa d u
    simpa [D, ν, I] using h
  have hprob : ∀ s : ℝ, IsProbabilityMeasure (ν s) := by
    intro s
    rw [MeasureTheory.isProbabilityMeasure_iff]
    dsimp [ν, I, Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
    have hcond : ((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin d) (Fin d) ℝ).transpose)).PosSemidef := by
      have hmat : ((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
          (1 : Matrix (Fin d) (Fin d) ℝ).transpose)) = 1 := by
        ext i j
        simp [Matrix.one_apply]
        split_ifs <;> norm_num
      rw [hmat]
      exact Matrix.PosSemidef.one
    rw [dif_pos hcond]
    have hcont : Continuous (fun y : Vec d => hcond.sqrt.mulVec y) :=
      continuous_const.matrix_mulVec continuous_id
    have hcont' : Continuous (fun y : Vec d => s • u + hcond.sqrt.mulVec y) :=
      continuous_const.add hcont
    rw [MeasureTheory.Measure.map_apply hcont'.measurable MeasurableSet.univ]
    simp
  have hpoint : ∀ (s : ℝ) (A : Set (Fin n → Vec d)), MeasurableSet A →
      |(sampleMeasure n (s • u) I).real A -
       (sampleMeasure n (0 : Vec d) I).real A| ≤ (n : ℝ) * D s := by
    intro s A hA
    haveI := hprob s
    haveI := hprob 0
    have h := (pi_probability_measure_tv_bound_67b86552 (α := Vec d) n (ν s) (ν 0)).1 A hA
    simpa [D, ν, I, sampleMeasure, zero_smul] using h
  have hbdd : ∀ s : ℝ,
      BddAbove { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(sampleMeasure n (s • u) I).real A -
              (sampleMeasure n (0 : Vec d) I).real A| } := by
    intro s
    refine ⟨(n : ℝ) * D s, ?_⟩
    rintro r ⟨A, hA, rfl⟩
    exact hpoint s A hA
  have hnonneg : ∀ s : ℝ,
      0 ≤ sSup { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(sampleMeasure n (s • u) I).real A -
              (sampleMeasure n (0 : Vec d) I).real A| } := by
    intro s
    apply le_csSup (hbdd s)
    exact ⟨∅, MeasurableSet.empty, by simp⟩
  have hsup_le : ∀ s : ℝ,
      sSup { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
        r = |(sampleMeasure n (s • u) I).real A -
              (sampleMeasure n (0 : Vec d) I).real A| } ≤ (n : ℝ) * D s := by
    intro s
    apply csSup_le
    · exact ⟨0, ∅, MeasurableSet.empty, by simp⟩
    · rintro r ⟨A, hA, rfl⟩
      exact hpoint s A hA
  have hrhs : Tendsto (fun s : ℝ => (n : ℝ) * D s) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using Filter.Tendsto.const_mul (n : ℝ) hsingle
  exact squeeze_zero hnonneg hsup_le hrhs
  /- @proof-region region.target-node.session.fae009c98fc000fc end -/

end Statlib.Imported

