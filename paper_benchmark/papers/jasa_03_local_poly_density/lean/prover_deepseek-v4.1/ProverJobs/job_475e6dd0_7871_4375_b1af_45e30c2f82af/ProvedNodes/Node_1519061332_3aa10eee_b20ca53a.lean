import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_321175589_4051a884_10436ae8
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3965706682_88862c48_11016875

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
theorem one_sided_support_density_estimate_3aa10eee : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hF_smooth : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x)
    (hf_pos : 0 < densityAt ν x)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ((∀ ε : ℝ, 0 < ε →
        ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + ε) →
      Filter.Tendsto
        (fun n : ℕ =>
          volume (Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n)))
        Filter.atTop (nhds (0 : ENNReal))) ∧
    ((∀ ε : ℝ, 0 < ε →
        ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x - ε < y ∧ y < x) →
      Filter.Tendsto
        (fun n : ℕ =>
          volume (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n)))
        Filter.atTop (nhds (0 : ENNReal))) := by
  /- @proof-region region.target-node.session.f2683d4c54d3a44a begin -/
  intro ν _ p hp x hx_support hF_cont hF_smooth hf_pos h hh_pos hh_zero
  constructor
  · intro hright
    have hscale (n : ℕ) :
        volume (Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n))
          = ENNReal.ofReal ((h n)⁻¹) *
              volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν) := by
      set T : Set ℝ := Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν with hT
      have hset : (fun u : ℝ => x + h n * u) ⁻¹' T
          = Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n) := by
        ext u
        simp only [T, scaledSupport, Set.mem_preimage, Set.mem_diff, Set.mem_Icc]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hnot⟩
          refine ⟨⟨?_, ?_⟩, hnot⟩ <;> nlinarith [hh_pos n]
        · rintro ⟨⟨h0, h1⟩, hnot⟩
          refine ⟨⟨?_, ?_⟩, hnot⟩ <;> nlinarith [hh_pos n]
      rw [← hset]
      calc
        volume ((fun u : ℝ => x + h n * u) ⁻¹' T)
            = volume ((fun u : ℝ => h n * u) ⁻¹' ((fun v : ℝ => x + v) ⁻¹' T)) := rfl
        _ = ENNReal.ofReal |(h n)⁻¹| * volume ((fun v : ℝ => x + v) ⁻¹' T) :=
              Real.volume_preimage_mul_left (ne_of_gt (hh_pos n)) _
        _ = ENNReal.ofReal |(h n)⁻¹| * volume T :=
              congrArg (fun m => ENNReal.ofReal |(h n)⁻¹| * m)
                (MeasureTheory.measure_preimage_add (volume : Measure ℝ) x T)
        _ = ENNReal.ofReal ((h n)⁻¹) * volume T := by
              rw [abs_of_pos (inv_pos.mpr (hh_pos n))]
    have hratio_right :
        Filter.Tendsto
          (fun n : ℕ =>
            (volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν)).toReal / h n)
          Filter.atTop (nhds (0 : ℝ)) := by
      exact (right_missing_support_volume_ratio_zero_88862c48 ν p hp x hx_support
        hF_cont hF_smooth hf_pos hright).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh_zero
          (Filter.Eventually.of_forall hh_pos))
    have hvol_eq (n : ℕ) :
        volume (Set.Icc (0 : ℝ) 1 \ scaledSupport ν x (h n))
          = ENNReal.ofReal
              ((volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν)).toReal / h n) := by
      have hfin : volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν) ≠ ⊤ := by
        apply ne_of_lt
        exact lt_of_le_of_lt (measure_mono (fun z hz => hz.1))
          (measure_Icc_lt_top (μ := (volume : MeasureTheory.Measure ℝ)))
      rw [hscale n]
      calc
        ENNReal.ofReal ((h n)⁻¹) *
            volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν)
            = ENNReal.ofReal ((h n)⁻¹) *
                ENNReal.ofReal
                  (volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν)).toReal := by
              rw [ENNReal.ofReal_toReal hfin]
        _ = ENNReal.ofReal
              ((h n)⁻¹ *
                (volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν)).toReal) := by
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (hh_pos n)))]
        _ = ENNReal.ofReal
              ((volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν)).toReal / h n) := by
              congr 1
              ring
    have hENNreal :
        Filter.Tendsto
          (fun n : ℕ =>
            ENNReal.ofReal
              ((volume (Set.Icc x (x + h n) \ MeasureTheory.Measure.support ν)).toReal /
                h n))
          Filter.atTop (nhds (0 : ENNReal)) := by
      simpa using ENNReal.tendsto_ofReal hratio_right
    exact Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => (hvol_eq n).symm) hENNreal
  · intro hleft
    have hscale (n : ℕ) :
        volume (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n))
          = ENNReal.ofReal ((h n)⁻¹) *
              volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν) := by
      set T : Set ℝ := Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν with hT
      have hset : (fun u : ℝ => x + h n * u) ⁻¹' T
          = Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n) := by
        ext u
        simp only [T, scaledSupport, Set.mem_preimage, Set.mem_diff, Set.mem_Icc]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hnot⟩
          refine ⟨⟨?_, ?_⟩, hnot⟩ <;> nlinarith [hh_pos n]
        · rintro ⟨⟨h0, h1⟩, hnot⟩
          refine ⟨⟨?_, ?_⟩, hnot⟩ <;> nlinarith [hh_pos n]
      rw [← hset]
      calc
        volume ((fun u : ℝ => x + h n * u) ⁻¹' T)
            = volume ((fun u : ℝ => h n * u) ⁻¹' ((fun v : ℝ => x + v) ⁻¹' T)) := rfl
        _ = ENNReal.ofReal |(h n)⁻¹| * volume ((fun v : ℝ => x + v) ⁻¹' T) :=
              Real.volume_preimage_mul_left (ne_of_gt (hh_pos n)) _
        _ = ENNReal.ofReal |(h n)⁻¹| * volume T :=
              congrArg (fun m => ENNReal.ofReal |(h n)⁻¹| * m)
                (MeasureTheory.measure_preimage_add (volume : Measure ℝ) x T)
        _ = ENNReal.ofReal ((h n)⁻¹) * volume T := by
              rw [abs_of_pos (inv_pos.mpr (hh_pos n))]
    have hratio_left :
        Filter.Tendsto
          (fun n : ℕ =>
            (volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν)).toReal / h n)
          Filter.atTop (nhds (0 : ℝ)) := by
      exact (left_missing_support_volume_ratio_zero_from_4051a884 ν p hp x hx_support
        hF_cont hF_smooth hf_pos hleft).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh_zero
          (Filter.Eventually.of_forall hh_pos))
    have hvol_eq (n : ℕ) :
        volume (Set.Icc (-1 : ℝ) 0 \ scaledSupport ν x (h n))
          = ENNReal.ofReal
              ((volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν)).toReal / h n) := by
      have hfin : volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν) ≠ ⊤ := by
        apply ne_of_lt
        exact lt_of_le_of_lt (measure_mono (fun z hz => hz.1))
          (measure_Icc_lt_top (μ := (volume : MeasureTheory.Measure ℝ)))
      rw [hscale n]
      calc
        ENNReal.ofReal ((h n)⁻¹) *
            volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν)
            = ENNReal.ofReal ((h n)⁻¹) *
                ENNReal.ofReal
                  (volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν)).toReal := by
              rw [ENNReal.ofReal_toReal hfin]
        _ = ENNReal.ofReal
              ((h n)⁻¹ *
                (volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν)).toReal) := by
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt (hh_pos n)))]
        _ = ENNReal.ofReal
              ((volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν)).toReal / h n) := by
              congr 1
              ring
    have hENNreal :
        Filter.Tendsto
          (fun n : ℕ =>
            ENNReal.ofReal
              ((volume (Set.Icc (x - h n) x \ MeasureTheory.Measure.support ν)).toReal /
                h n))
          Filter.atTop (nhds (0 : ENNReal)) := by
      simpa using ENNReal.tendsto_ofReal hratio_left
    simpa using Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => (hvol_eq n).symm) hENNreal
  /- @proof-region region.target-node.session.f2683d4c54d3a44a end -/

end Statlib.Imported

