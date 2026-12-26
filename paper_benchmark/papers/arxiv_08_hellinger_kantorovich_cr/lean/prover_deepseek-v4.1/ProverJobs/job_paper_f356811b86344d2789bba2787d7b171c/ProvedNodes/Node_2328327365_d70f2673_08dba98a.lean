import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1494356740_95199bab_5c1bbd35

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem parameterized_slice_lintegral_measurable_d70f2673 : ∀ {m : ℕ}
    (lam : ℝ)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hsol : SolvesTransportSource lam μ ξ v),
    (∀ (Φ : Set.Icc (0 : ℝ) 1 → DataSpace m → ENNReal),
      Measurable (Function.uncurry Φ) →
      Measurable (fun r : Set.Icc (0 : ℝ) 1 =>
        ∫⁻ x, Φ r x ∂(μ (r : ℝ)))) ∧
    (∀ (Φ : ℝ → DataSpace m → ENNReal),
      Measurable (Function.uncurry Φ) →
      AEStronglyMeasurable (fun r : ℝ =>
        ∫⁻ x, Φ r x ∂(μ r)) (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  /- @proof-region region.target-node.session.bddcc1aeee2c7c82 begin -/
  intro m lam μ ξ v hprob hsol
  obtain ⟨κ, hκmarkov, hκeq⟩ :=
    measurable_probability_kernel_of_solves_95199bab (m := m) lam μ ξ v hprob hsol
  haveI : ProbabilityTheory.IsMarkovKernel κ := hκmarkov
  have hslice : ∀ (Φ : Set.Icc (0 : ℝ) 1 → DataSpace m → ENNReal),
      Measurable (Function.uncurry Φ) →
      Measurable (fun r : Set.Icc (0 : ℝ) 1 =>
        ∫⁻ x, Φ r x ∂(μ (r : ℝ))) := by
    intro Φ hΦ
    have heq : (fun r : Set.Icc (0 : ℝ) 1 =>
        ∫⁻ x, Φ r x ∂(μ (r : ℝ))) =
        (fun r : Set.Icc (0 : ℝ) 1 => ∫⁻ x, Φ r x ∂(κ r)) := by
      funext r
      rw [hκeq r]
    rw [heq]
    exact Measurable.lintegral_kernel_prod_right hΦ
  constructor
  · exact hslice
  · intro Φ hΦ
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let ΦI : I → DataSpace m → ENNReal := fun r x => Φ (r : ℝ) x
    have hmap : Measurable (fun p : I × DataSpace m => ((p.1 : ℝ), p.2)) :=
      Measurable.prodMap measurable_subtype_coe measurable_id
    have hΦI : Measurable (Function.uncurry ΦI) := hΦ.comp hmap
    let gI : I → ENNReal := fun r => ∫⁻ x, Φ (r : ℝ) x ∂(μ (r : ℝ))
    have hgI : Measurable gI := hslice ΦI hΦI
    let g : ℝ → ENNReal := fun r => if hr : r ∈ I then gI ⟨r, hr⟩ else 0
    have hImeas : MeasurableSet I := measurableSet_Icc
    have hg : Measurable g := by
      refine measurable_of_restrict_of_restrict_compl (f := g) (s := I) hImeas ?_ ?_
      · have hres : I.restrict g = gI := by
          funext r
          change (if h : (r : ℝ) ∈ I then gI ⟨r, h⟩ else 0) = gI r
          rw [dif_pos r.2]
        rw [hres]
        exact hgI
      · have hcompl : Iᶜ.restrict g = fun _ => (0 : ENNReal) := by
          funext r
          change (if h : (r : ℝ) ∈ I then gI ⟨r, h⟩ else 0) = 0
          rw [dif_neg r.2]
        rw [hcompl]
        exact measurable_const
    have hg_ae : AEStronglyMeasurable g (volume.restrict I) :=
      hg.aestronglyMeasurable
    have heq_ae : g =ᶠ[ae (volume.restrict I)]
        (fun r : ℝ => ∫⁻ x, Φ r x ∂(μ r)) := by
      filter_upwards [ae_restrict_mem hImeas] with r hr
      change (if h : r ∈ I then gI ⟨r, h⟩ else 0) =
        ∫⁻ x, Φ r x ∂(μ r)
      rw [dif_pos hr]
    exact hg_ae.congr heq_ae
  /- @proof-region region.target-node.session.bddcc1aeee2c7c82 end -/

end Statlib.Imported

