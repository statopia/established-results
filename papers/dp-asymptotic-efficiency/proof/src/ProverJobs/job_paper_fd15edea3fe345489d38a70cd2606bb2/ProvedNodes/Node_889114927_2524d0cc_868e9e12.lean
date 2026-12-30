import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem statopia_math_node_889114927_2524d0cc : ∀ {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (mus : ℕ → ProbabilityMeasure Z) (mu : ProbabilityMeasure Z)
    (hweak : Tendsto mus atTop (𝓝 mu))
    (g : Z → ℝ≥0∞) (hg : LowerSemicontinuous g),
    (∫⁻ z, g z ∂(mu : Measure Z)) ≤
      Filter.liminf (fun j : ℕ => ∫⁻ z, g z ∂(mus j : Measure Z)) atTop := by
  /- @proof-region region.external.5d95c01c73682e6898770cd0731b06dc begin -/
  intro Z _ _ _ mus mu hweak g hg
  have hopen (s : Set Z) (hs : IsOpen s) :
      (mu : Measure Z) s ≤ Filter.liminf (fun j => (mus j : Measure Z) s) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hs
  have hfinite (f : Z → ℝ≥0∞) (hf : LowerSemicontinuous f) (hft : ∀ z, f z ≠ ⊤) :
      (∫⁻ z, f z ∂(mu : Measure Z)) ≤
        Filter.liminf (fun j => ∫⁻ z, f z ∂(mus j : Measure Z)) atTop := by
    let tail (ν : Measure Z) (t : ℝ) := ν {z | ENNReal.ofReal t < f z}
    have htail (ν : Measure Z) : Measurable (tail ν) := by
      apply Antitone.measurable
      intro a b hab
      exact measure_mono (fun z hz => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hz)
    have hlayer (ν : Measure Z) :
        (∫⁻ z, f z ∂ν) = ∫⁻ t in Set.Ioi (0 : ℝ), tail ν t := by
      calc
        (∫⁻ z, f z ∂ν) = ∫⁻ z, ENNReal.ofReal ((f z).toReal) ∂ν := by
          simp only [ENNReal.ofReal_toReal (hft _)]
        _ = ∫⁻ t in Set.Ioi (0 : ℝ), ν {z | t < (f z).toReal} :=
          lintegral_eq_lintegral_meas_lt ν
            (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
            hf.measurable.ennreal_toReal.aemeasurable
        _ = ∫⁻ t in Set.Ioi (0 : ℝ), tail ν t := by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro t ht
          change 0 < t at ht
          change ν {z | t < (f z).toReal} = ν {z | ENNReal.ofReal t < f z}
          congr 1
          ext z
          change (t < (f z).toReal) ↔ ENNReal.ofReal t < f z
          simpa only [ENNReal.toReal_ofReal ht.le] using
            (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hft z) :
              (ENNReal.ofReal t).toReal < (f z).toReal ↔ ENNReal.ofReal t < f z)
    calc
      (∫⁻ z, f z ∂(mu : Measure Z)) = ∫⁻ t in Set.Ioi (0 : ℝ), tail (mu : Measure Z) t :=
        hlayer _
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          Filter.liminf (fun j => tail (mus j : Measure Z) t) atTop :=
        lintegral_mono (fun t => hopen _ (hf.isOpen_preimage (ENNReal.ofReal t)))
      _ ≤ Filter.liminf (fun j => ∫⁻ t in Set.Ioi (0 : ℝ), tail (mus j : Measure Z) t) atTop :=
        lintegral_liminf_le (fun j => htail (mus j : Measure Z))
      _ = _ := by simp only [← hlayer]
  let trunc (n : ℕ) (z : Z) := min (g z) (n : ℝ≥0∞)
  have htrunc (n : ℕ) : LowerSemicontinuous (trunc n) :=
    hg.inf lowerSemicontinuous_const
  have hmono : Monotone trunc := by
    intro n m hnm z
    exact min_le_min_left (g z) (by exact_mod_cast hnm)
  have hsup (z : Z) : (⨆ n, trunc n z) = g z := by
    apply le_antisymm (iSup_le (fun n => min_le_left _ _))
    by_cases hz : g z = ⊤
    · simp only [trunc, hz, min_eq_right le_top, ENNReal.iSup_natCast, le_top]
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hz
      calc
        g z = trunc n z := (min_eq_left hn.le).symm
        _ ≤ ⨆ m, trunc m z := le_iSup (fun m => trunc m z) n
  calc
    (∫⁻ z, g z ∂(mu : Measure Z)) = ∫⁻ z, ⨆ n, trunc n z ∂(mu : Measure Z) :=
      lintegral_congr (fun z => (hsup z).symm)
    _ = ⨆ n, ∫⁻ z, trunc n z ∂(mu : Measure Z) :=
      lintegral_iSup (fun n => (htrunc n).measurable) hmono
    _ ≤ _ := by
      apply iSup_le
      intro n
      refine (hfinite (trunc n) (htrunc n) (fun z => ?_)).trans ?_
      · exact ne_of_lt ((min_le_right (g z) _).trans_lt
          (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top n)))
      · exact liminf_le_liminf (Eventually.of_forall (fun j =>
          lintegral_mono (fun z => min_le_left (g z) _)))
  /- @proof-region region.external.5d95c01c73682e6898770cd0731b06dc end -/

end Statlib.Imported

