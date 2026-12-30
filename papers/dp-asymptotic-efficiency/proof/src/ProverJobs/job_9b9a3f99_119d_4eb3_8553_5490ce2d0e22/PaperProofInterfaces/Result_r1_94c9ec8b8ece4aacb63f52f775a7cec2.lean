import Lean
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Vocabulary
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.ProvedNodes
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Base

namespace PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df

open Filter MeasureTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_aa287005286d4281ab8cc578f24831df
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (muSeq nuSeq : ℕ → ProbabilityMeasure Z) (mu nu : ProbabilityMeasure Z)
    (cSeq bSeq : ℕ → ℝ) (c b : ℝ)
    (hmu : Tendsto muSeq atTop (𝓝 mu))
    (hnu : Tendsto nuSeq atTop (𝓝 nu))
    (hcSeq : ∀ n : ℕ, 1 ≤ cSeq n)
    (hbSeq : ∀ n : ℕ, 0 ≤ bSeq n)
    (hc : 1 ≤ c) (hb : 0 ≤ b)
    (hcLim : Tendsto cSeq atTop (𝓝 c))
    (hbLim : Tendsto bSeq atTop (𝓝 b))
    (hprofile : ∀ (n : ℕ) (A : Set Z), MeasurableSet A →
      (muSeq n : Measure Z).real A ≤ cSeq n * (nuSeq n : Measure Z).real A + bSeq n) :
    ∀ A : Set Z, MeasurableSet A →
      (mu : Measure Z).real A ≤ c * (nu : Measure Z).real A + b
:= by
  /- @proof-region region.root.1f80369fee1c begin -/
  intro A hA
  have htest (phi : BoundedContinuousFunction Z ℝ)
      (hphi : ∀ z, 0 ≤ phi z ∧ phi z ≤ 1) :
      (∫ z, phi z ∂(mu : Measure Z)) ≤ c * (∫ z, phi z ∂(nu : Measure Z)) + b := by
    have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction phi
    have hm : Tendsto (fun n => ∫ z, phi z ∂(muSeq n : Measure Z)) atTop
        (𝓝 (∫ z, phi z ∂(mu : Measure Z))) :=
      (hcont.tendsto mu).comp hmu
    have hn : Tendsto (fun n => ∫ z, phi z ∂(nuSeq n : Measure Z)) atTop
        (𝓝 (∫ z, phi z ∂(nu : Measure Z))) :=
      (hcont.tendsto nu).comp hnu
    have hr : Tendsto (fun n => cSeq n * (∫ z, phi z ∂(nuSeq n : Measure Z)) + bSeq n)
        atTop (𝓝 (c * (∫ z, phi z ∂(nu : Measure Z)) + b)) := by
      have hadd : Continuous (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
      exact (hadd.tendsto _).comp ((hcLim.mul hn).prodMk_nhds hbLim)
    exact le_of_tendsto_of_tendsto hm hr (Eventually.of_forall fun n =>
      event_profile_to_continuous_tests_700faf3d (muSeq n) (nuSeq n) (cSeq n) (bSeq n)
        (zero_le_one.trans (hcSeq n)) (hprofile n) phi hphi)
  by_contra! hfail
  let eta := (mu : Measure Z).real A - c * (nu : Measure Z).real A - b
  have heta : 0 < eta := by
    dsimp [eta]
    linarith
  obtain ⟨phi, hphi, hclose⟩ :=
    approximate_borel_event_expression_00a1fff1 mu nu c (zero_le_one.trans hc) A hA eta heta
  have hub := (abs_lt.mp hclose).2
  have hbound := htest phi hphi
  dsimp [eta] at hub
  linarith
  /- @proof-region region.root.1f80369fee1c end -/

end Statlib.Imported

