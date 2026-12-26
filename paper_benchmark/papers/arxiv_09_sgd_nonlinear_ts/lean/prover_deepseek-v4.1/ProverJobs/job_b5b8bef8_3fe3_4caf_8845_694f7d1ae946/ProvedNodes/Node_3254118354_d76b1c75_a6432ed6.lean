import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_2390799583_508307ea_7807623b
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_3004195637_e9339f65_5f192277

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem unique_stationary_law_and_weak_convergence_d76b1c75 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k, Measure.map (X k) μΩ = dataDist)
    (G : Vec d → 𝒳 → Vec d)
    (hG_meas : Measurable (fun q : Vec d × 𝒳 => G q.1 q.2))
    (θs : Vec d)
    (p : ℝ) (hp : 1 < p)
    (hp_moment : eLpNorm (fun x => G θs x) (ENNReal.ofReal p) dataDist < ⊤)
    (γ : ℝ) (hγ : 0 < γ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlip : ∀ θ θ' : Vec d,
      eLpNorm (fun x => sgdUpdate G γ x θ - sgdUpdate G γ x θ')
          (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖)),
    ∃ π : Measure (Vec d),
      IsStationary dataDist G γ π ∧
      (∀ π' : Measure (Vec d), IsStationary dataDist G γ π' → π' = π) ∧
      pMoment π p < ⊤ ∧
      (∀ θ0 : Vec d,
        WeakConvergesToMeasure μΩ (fun k => sgdIter G γ X θ0 k) π) := by
  /- @proof-region region.target-node.session.a59917f085bac6bf begin -/
  intros d hd 𝒳 _ Ω _ dataDist _ μΩ _ X hX_indep hX_meas hX_law G hG_meas θs p hp hp_moment
    γ hγ r hr0 hr1 hlip
  obtain ⟨π, hstat, hmom, hconv⟩ :=
    existence_stationary_law_and_weak_convergence_e9339f65
      hd dataDist μΩ X hX_indep hX_meas hX_law G hG_meas θs p hp hp_moment
      γ hγ r hr0 hr1 hlip
  refine ⟨π, hstat, ?_, hmom, hconv⟩
  intro π' hπ'
  exact unique_stationary_law_from_weak_contraction_508307ea
    hd dataDist μΩ X hX_indep hX_meas hX_law G hG_meas γ hγ p hp r hr0 hr1 hlip
    π (hconv (0 : Vec d)) π' hπ'
  /- @proof-region region.target-node.session.a59917f085bac6bf end -/

end Statlib.Imported

