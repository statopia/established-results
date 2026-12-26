import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_402080875_f19164ba_df71cce8

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem locally_lipschitz_pderiv_ae_eq_of_ae_eq_7f18c77f : ∀ (d : ℕ) (μ : Measure (DataSpace d))
    (hμ_prob : IsProbabilityMeasure μ)
    (hμ_ac : μ ≪ (volume : Measure (DataSpace d)))
    (f g : DataSpace d → ℝ)
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hfg : f =ᵐ[μ] g),
    ∀ᵐ x ∂μ, ∀ a : Fin d,
      HasDerivAt (fun t : ℝ => f (x + t • (Pi.single a (1 : ℝ) : DataSpace d)))
        (pderiv f x a) (0 : ℝ) ∧
      HasDerivAt (fun t : ℝ => g (x + t • (Pi.single a (1 : ℝ) : DataSpace d)))
        (pderiv g x a) (0 : ℝ) ∧
      pderiv f x a = pderiv g x a := by
  /- @proof-region region.target-node.session.143584f6b016b818 begin -/
  intro d μ hμ_prob hμ_ac f g hf hg hfg
  have hvol_diff : ∀ {u : DataSpace d → ℝ}, LocallyLipschitz u →
      ∀ᵐ x ∂(volume : Measure (DataSpace d)), DifferentiableAt ℝ u x := by
    intro u hu
    have hbad : ∀ n : ℕ,
        (volume : Measure (DataSpace d))
          (Metric.ball (0 : DataSpace d) (n : ℝ) ∩ {x | ¬ DifferentiableAt ℝ u x}) = 0 := by
      intro n
      let s : Set (DataSpace d) := Metric.closedBall (0 : DataSpace d) (n : ℝ)
      have hs : IsCompact s := ProperSpace.isCompact_closedBall (0 : DataSpace d) (n : ℝ)
      obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := u) hs
        (hu.locallyLipschitzOn (s := s))
      have hsmeas : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
      have hKae : ∀ᵐ x ∂(volume : Measure (DataSpace d)).restrict s,
          DifferentiableWithinAt ℝ u s x :=
        hK.ae_differentiableWithinAt hsmeas
      have hKae' : ∀ᵐ x ∂(volume : Measure (DataSpace d)), x ∈ s →
          DifferentiableWithinAt ℝ u s x :=
        (MeasureTheory.ae_restrict_iff' hsmeas).mp hKae
      have hae_ball : ∀ᵐ x ∂(volume : Measure (DataSpace d)),
          x ∈ Metric.ball (0 : DataSpace d) (n : ℝ) → DifferentiableAt ℝ u x := by
        filter_upwards [hKae'] with x hx hxball
        have hxs : x ∈ s := Metric.ball_subset_closedBall hxball
        have hs_nhds : s ∈ nhds x :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxball)
            Metric.ball_subset_closedBall
        exact (hx hxs).differentiableAt hs_nhds
      have hset : Metric.ball (0 : DataSpace d) (n : ℝ) ∩ {x | ¬ DifferentiableAt ℝ u x} =
          {x | ¬ (x ∈ Metric.ball (0 : DataSpace d) (n : ℝ) → DifferentiableAt ℝ u x)} := by
        ext x
        simp
      rw [hset, ← MeasureTheory.ae_iff]
      exact hae_ball
    have hcover : {x : DataSpace d | ¬ DifferentiableAt ℝ u x} ⊆
        ⋃ n : ℕ,
          Metric.ball (0 : DataSpace d) (n : ℝ) ∩ {x | ¬ DifferentiableAt ℝ u x} := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact Set.mem_iUnion.2 ⟨n, by
        refine ⟨?_, hx⟩
        rw [Metric.mem_ball]
        simpa using hn⟩
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null hcover (MeasureTheory.measure_iUnion_null hbad)
  have hf_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x :=
    Filter.Eventually.filter_mono hμ_ac.ae_le (hvol_diff hf)
  have hg_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x :=
    Filter.Eventually.filter_mono hμ_ac.ae_le (hvol_diff hg)
  have hfdiff_eq : ∀ᵐ x ∂μ, fderiv ℝ f x = fderiv ℝ g x := by
    haveI : IsProbabilityMeasure μ := hμ_prob
    let h : DataSpace d → ℝ := fun y => f y - g y
    have hh : LocallyLipschitz h := hf.sub hg
    have hz : ∀ᵐ x ∂μ, h x = 0 := by
      filter_upwards [hfg] with x hx
      simp [h, hx]
    have hzero := locally_lipschitz_fderiv_zero_ae_of_ae_zero_f19164ba d μ hμ_ac h hh hz
    filter_upwards [hzero, hf_diff, hg_diff] with x hx hfx hgx
    have hsub : fderiv ℝ h x = fderiv ℝ f x - fderiv ℝ g x := by
      simpa [h] using fderiv_sub hfx hgx
    exact sub_eq_zero.mp (by simpa [hsub] using hx)
  filter_upwards [hf_diff, hg_diff, hfdiff_eq] with x hfx hgx hfgd
  intro a
  set v : DataSpace d := (Pi.single a (1 : ℝ) : DataSpace d)
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfdir : HasDerivAt (fun t : ℝ => f (x + t • v)) (pderiv f x a) (0 : ℝ) := by
    have hfx' : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x + t • v) 0) := by
      simpa using hfx.hasFDerivAt
    have hcomp := hfx'.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def, pderiv, v] using hcomp
  have hgdir : HasDerivAt (fun t : ℝ => g (x + t • v)) (pderiv g x a) (0 : ℝ) := by
    have hgx' : HasFDerivAt g (fderiv ℝ g x) ((fun t : ℝ => x + t • v) 0) := by
      simpa using hgx.hasFDerivAt
    have hcomp := hgx'.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def, pderiv, v] using hcomp
  have hp : pderiv f x a = pderiv g x a := by
    simp [pderiv, hfgd]
  simpa [v] using ⟨hfdir, hgdir, hp⟩
  /- @proof-region region.target-node.session.143584f6b016b818 end -/

end Statlib.Imported

