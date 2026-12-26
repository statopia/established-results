import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2968650627_00c08625_6319d0bf
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_315235799_2edf5f82_9b56154d

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem local_cdf_density_representation_be2878eb : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ)
    (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 2 ≤ m)
    (h_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h_smooth : ContDiffOn ℝ (m : ℕ∞)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))),
    ∃ ρ : ℝ, ∃ L : ℝ,
      0 < ρ ∧ ρ ≤ δ ∧ 0 ≤ L ∧
      (∀ t ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ),
        DifferentiableWithinAt ℝ
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) t ∧
        |derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) t -
          derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) x| ≤ L * |t - x|) ∧
      (∀ q : ℝ → ℝ, Measurable q →
        (∃ M : ℝ, ∀ t : ℝ, |q t| ≤ M) →
        Function.support q ⊆ Set.Ioo (x - ρ) (x + ρ) →
        Integrable q ν ∧
        IntegrableOn
          (fun t : ℝ => q t *
            derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) t)
          (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ))
          volume ∧
        ∫ t : ℝ, q t ∂ν =
          ∫ t in (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ)),
            q t *
              derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) t ∂volume) := by
  /- @proof-region region.target-node.session.1aa293df4915cf8a begin -/
  intro ν hν x hx_support hF_cont δ hδ m hm h_ord h_smooth
  obtain ⟨ρ₁, L, hρ₁pos, hρ₁le, hLnonneg, hderiv⟩ :=
    local_cdf_derivative_lipschitz_00c08625 ν x hx_support hF_cont δ hδ m hm h_ord h_smooth
  obtain ⟨ρ₂, hρ₂pos, hρ₂le, hdens⟩ :=
    local_cdf_density_integral_identity_2edf5f82 ν hF_cont x hx_support δ hδ m hm h_ord h_smooth
  set ρ : ℝ := min ρ₁ ρ₂ with hρ_def
  have hρpos : 0 < ρ := lt_min hρ₁pos hρ₂pos
  have hρle₁ : ρ ≤ ρ₁ := min_le_left _ _
  have hρle₂ : ρ ≤ ρ₂ := min_le_right _ _
  have hρle : ρ ≤ δ := le_trans hρle₁ hρ₁le
  use ρ, L
  refine ⟨hρpos, hρle, hLnonneg, ?_, ?_⟩
  · intro t ht
    have ht₁ : t ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ₁) (x + ρ₁) := by
      refine ⟨ht.1, ?_⟩
      constructor <;> linarith [ht.2.1, ht.2.2, hρle₁]
    exact hderiv t ht₁
  · intro q hq hbound hqsupp
    have hqsupp₂ : Function.support q ⊆ Set.Ioo (x - ρ₂) (x + ρ₂) := by
      intro s hs
      have hs' : s ∈ Set.Ioo (x - ρ) (x + ρ) := hqsupp hs
      constructor <;> linarith [hs'.1, hs'.2, hρle₂]
    obtain ⟨hqν, hqInt₂, hEq₂⟩ := hdens q hq hbound hqsupp₂
    refine ⟨hqν, ?_, ?_⟩
    · exact hqInt₂.mono_set (by
        intro t ht
        refine ⟨ht.1, ?_⟩
        constructor <;> linarith [ht.2.1, ht.2.2, hρle₂])
    · rw [hEq₂]
      refine MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero
        (s := MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ))
        (t := MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ₂) (x + ρ₂))
        ?_ ?_ ?_
      · exact (MeasureTheory.Measure.isClosed_support (μ := ν)).measurableSet.inter measurableSet_Ioo
      · intro t ht
        refine ⟨ht.1, ?_⟩
        constructor <;> linarith [ht.2.1, ht.2.2, hρle₂]
      · intro t ht
        have ht_not_small : t ∉ Set.Ioo (x - ρ) (x + ρ) := by
          intro hsmall
          exact ht.2 ⟨ht.1.1, hsmall⟩
        have hqt : q t = 0 := by
          by_contra hneq
          exact ht_not_small (hqsupp hneq)
        simp [hqt]
  /- @proof-region region.target-node.session.1aa293df4915cf8a end -/

end Statlib.Imported

