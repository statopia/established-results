import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_1570593603_83d74ca8_84f6ffbe

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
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
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem threshold_integral_determines_pushforward_law_152a1f03 : ∀ {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (R : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (L : Ω → ℝ≥0∞) (L' : Ω' → ℝ≥0∞)
    (hL : Measurable L) (hL' : Measurable L')
    (hL_inf : P {ω : Ω | L ω = (⊤ : ℝ≥0∞)} = 0)
    (hL'_inf : R {ω' : Ω' | L' ω' = (⊤ : ℝ≥0∞)} = 0)
    (hL_int : MeasureTheory.lintegral P (fun x : Ω => L x) < (⊤ : ℝ≥0∞))
    (hL'_int : MeasureTheory.lintegral R (fun y : Ω' => L' y) < (⊤ : ℝ≥0∞)),
    (∀ t : ℝ, 0 ≤ t →
      MeasureTheory.lintegral P
          (fun x : Ω => max (L x - ENNReal.ofReal t) (0 : ℝ≥0∞)) =
        MeasureTheory.lintegral R
          (fun y : Ω' => max (L' y - ENNReal.ofReal t) (0 : ℝ≥0∞)))
    ↔ Measure.map L P = Measure.map L' R := by
  /- @proof-region region.target-node.session.e6f9c2ef16c352c9 begin -/
  intro Ω Ω' mΩ mΩ' P R hP hR L L' hL hL' hL_inf hL'_inf hL_int hL'_int
  constructor
  · intro hF
    let ν : Measure ℝ≥0∞ := Measure.map L P
    let ν' : Measure ℝ≥0∞ := Measure.map L' R
    haveI : IsProbabilityMeasure ν :=
      MeasureTheory.Measure.isProbabilityMeasure_map hL.aemeasurable
    haveI : IsProbabilityMeasure ν' :=
      MeasureTheory.Measure.isProbabilityMeasure_map hL'.aemeasurable
    have hν_top : ν {⊤} = 0 := by
      dsimp [ν]
      rw [MeasureTheory.Measure.map_apply hL
        (MeasurableSet.singleton (⊤ : ℝ≥0∞))]
      simpa [Set.preimage] using hL_inf
    have hν'_top : ν' {⊤} = 0 := by
      dsimp [ν']
      rw [MeasureTheory.Measure.map_apply hL'
        (MeasurableSet.singleton (⊤ : ℝ≥0∞))]
      simpa [Set.preimage] using hL'_inf
    have hν_mom : ∫⁻ z : ℝ≥0∞, z ∂ν < ⊤ := by
      dsimp [ν]
      rw [MeasureTheory.lintegral_map (f := fun z : ℝ≥0∞ => z) measurable_id hL]
      exact hL_int
    have hν'_mom : ∫⁻ z : ℝ≥0∞, z ∂ν' < ⊤ := by
      dsimp [ν']
      rw [MeasureTheory.lintegral_map (f := fun z : ℝ≥0∞ => z) measurable_id hL']
      exact hL'_int
    have hthreshold : ∀ t : ℝ, 0 ≤ t →
        ∫⁻ z : ℝ≥0∞, max (z - ENNReal.ofReal t) 0 ∂ν =
          ∫⁻ z : ℝ≥0∞, max (z - ENNReal.ofReal t) 0 ∂ν' := by
      intro t ht
      have hft : Measurable (fun z : ℝ≥0∞ => max (z - ENNReal.ofReal t) 0) :=
        (measurable_id.sub measurable_const).max measurable_const
      dsimp [ν, ν']
      rw [MeasureTheory.lintegral_map
            (f := fun z : ℝ≥0∞ => max (z - ENNReal.ofReal t) 0) hft hL,
          MeasureTheory.lintegral_map
            (f := fun z : ℝ≥0∞ => max (z - ENNReal.ofReal t) 0) hft hL']
      exact hF t ht
    exact threshold_integral_measure_ext_83d74ca8 ν ν' hν_top hν'_top hν_mom hν'_mom hthreshold
  · intro hmap t ht
    let f : ℝ≥0∞ → ℝ≥0∞ := fun z => max (z - ENNReal.ofReal t) 0
    have hf : Measurable f :=
      (measurable_id.sub measurable_const).max measurable_const
    calc
      MeasureTheory.lintegral P (fun x : Ω => max (L x - ENNReal.ofReal t) (0 : ℝ≥0∞))
          = ∫⁻ x : Ω, f (L x) ∂P := rfl
      _ = ∫⁻ z : ℝ≥0∞, f z ∂Measure.map L P :=
        (MeasureTheory.lintegral_map hf hL).symm
      _ = ∫⁻ z : ℝ≥0∞, f z ∂Measure.map L' R := by rw [hmap]
      _ = MeasureTheory.lintegral R (fun y : Ω' => f (L' y)) :=
        MeasureTheory.lintegral_map hf hL'
      _ = MeasureTheory.lintegral R
          (fun y : Ω' => max (L' y - ENNReal.ofReal t) (0 : ℝ≥0∞)) := rfl
  /- @proof-region region.target-node.session.e6f9c2ef16c352c9 end -/

end Statlib.Imported

