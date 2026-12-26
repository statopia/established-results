import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem locally_lipschitz_pderiv_integrable_on_compact_9dcc3478 : ∀ (d : ℕ) (a : Fin d) (μ : Measure (DataSpace d)) (hμ : InP2ac μ)
    (f : DataSpace d → ℝ) (hf : LocallyLipschitz f)
    (C : Set (DataSpace d)) (hC : IsCompact C),
    Integrable f (μ.restrict C) ∧
      Integrable (fun x => pderiv f x a) (μ.restrict C) := by
  /- @proof-region region.target-node.session.90ce6bb25590a8fd begin -/
  intro d a μ hμ f hf C hC
  constructor
  · have hCmeas : MeasurableSet C := hC.isClosed.measurableSet
    have hCfin : μ C < ⊤ := by
      calc μ C ≤ μ Set.univ := measure_mono (Set.subset_univ C)
        _ = 1 := hμ.1.measure_univ
        _ < ⊤ := ENNReal.one_lt_top
    have hcont : Continuous f := hf.continuous
    rcases hC.exists_bound_of_continuousOn hcont.continuousOn with ⟨M, hM⟩
    have hae_mem : ∀ᵐ x ∂(μ.restrict C), x ∈ C := MeasureTheory.ae_restrict_mem hCmeas
    have hae_bound : ∀ᵐ x ∂(μ.restrict C), ‖f x‖ ≤ M :=
      hae_mem.mono (fun x hx => hM x hx)
    exact MeasureTheory.IntegrableOn.of_bound hCfin hcont.aestronglyMeasurable M hae_bound
  · have hCmeas : MeasurableSet C := hC.isClosed.measurableSet
    have hCfin : μ C < ⊤ := by
      calc μ C ≤ μ Set.univ := measure_mono (Set.subset_univ C)
        _ = 1 := hμ.1.measure_univ
        _ < ⊤ := ENNReal.one_lt_top
    have hae_mem : ∀ᵐ x ∂(μ.restrict C), x ∈ C := MeasureTheory.ae_restrict_mem hCmeas
    have hμC_ac : μ.restrict C ≪ (volume : Measure (DataSpace d)) := by
      intro s hs
      have hμs : μ s = 0 := hμ.2.1 hs
      have hle : (μ.restrict C) s ≤ μ s :=
        MeasureTheory.Measure.restrict_apply_le (μ := μ) C s
      exact le_antisymm (le_trans hle (le_of_eq hμs)) (zero_le _)
    rcases (Metric.isBounded_iff_subset_closedBall (0 : DataSpace d)).mp hC.isBounded with ⟨r, hr⟩
    let R : ℝ := r + 1
    let K : Set (DataSpace d) := Metric.closedBall (0 : DataSpace d) R
    have hCK_ball : C ⊆ Metric.ball (0 : DataSpace d) R := by
      intro x hx
      have hxr : dist x 0 ≤ r := by
        simpa [Metric.mem_closedBall] using hr hx
      exact Metric.mem_ball.mpr (lt_of_le_of_lt hxr (by dsimp [R]; linarith))
    have hKcompact : IsCompact K := by
      dsimp [K, R]
      exact ProperSpace.isCompact_closedBall (0 : DataSpace d) (r + 1)
    have hKlip : ∃ L : NNReal, LipschitzOnWith L f K :=
      LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hf.locallyLipschitzOn
    rcases hKlip with ⟨L, hL⟩
    rcases hL.extend_real with ⟨g, hgLip, hgEq⟩
    have hg_diff : ∀ᵐ x ∂(volume : Measure (DataSpace d)), DifferentiableAt ℝ g x :=
      hgLip.ae_differentiableAt
    have hlocal_eq : ∀ x ∈ C, f =ᶠ[nhds x] g := by
      intro x hx
      have hxball : x ∈ Metric.ball (0 : DataSpace d) R := hCK_ball hx
      have hK_mem : K ∈ nhds x := by
        refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxball) ?_
        dsimp [K]
        exact Metric.ball_subset_closedBall
      exact Filter.mem_of_superset hK_mem (fun y hy => hgEq hy)
    have hderiv_bound : ∀ x ∈ C, ‖fderiv ℝ f x‖ ≤ (L : ℝ) := by
      intro x hx
      have heq := hlocal_eq x hx
      rw [heq.fderiv_eq]
      refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
      exact Filter.Eventually.of_forall (fun y => hgLip.norm_sub_le y x)
    have hpderiv_bound : ∀ᵐ x ∂(μ.restrict C), ‖pderiv f x a‖ ≤ (L : ℝ) := by
      refine hae_mem.mono ?_
      intro x hx
      have hnorm_e : ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ = 1 := by
        simpa using (Pi.norm_single (G := fun _ : Fin d => ℝ) (i := a) (1 : ℝ))
      calc
        ‖pderiv f x a‖ = ‖fderiv ℝ f x (Pi.single a (1 : ℝ))‖ := by rw [pderiv]
        _ ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single a (1 : ℝ) : DataSpace d)‖ :=
          ContinuousLinearMap.le_opNorm (fderiv ℝ f x) _
        _ = ‖fderiv ℝ f x‖ := by rw [hnorm_e, mul_one]
        _ ≤ (L : ℝ) := hderiv_bound x hx
    let e : DataSpace d := Pi.single a (1 : ℝ)
    let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let q : ℕ → DataSpace d → ℝ := fun n x => (t n)⁻¹ * (f (x + t n • e) - f x)
    have ht_pos : ∀ n, 0 < t n := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact div_pos zero_lt_one hn
    have ht_tendsto : Tendsto t atTop (nhds (0 : ℝ)) := by
      simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht_within : Tendsto t atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨ht_tendsto, Filter.Eventually.of_forall ht_pos⟩
    have hq_cont : ∀ n, Continuous (q n) := by
      intro n
      have hshift : Continuous (fun x : DataSpace d => x + t n • e) :=
        continuous_id.add continuous_const
      have hsub : Continuous (fun x : DataSpace d => f (x + t n • e) - f x) :=
        (hf.continuous.comp hshift).sub hf.continuous
      simpa [q] using (continuous_const.mul hsub : Continuous (fun x : DataSpace d =>
        (t n)⁻¹ * (f (x + t n • e) - f x)))
    have hq_tendsto : ∀ x, DifferentiableAt ℝ f x →
        Tendsto (fun n => q n x) atTop (nhds (pderiv f x a)) := by
      intro x hxdiff
      have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e)
        simpa using h1.const_add x
      have hcomp : HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f x e) 0 := by
        have hfd0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
          simpa using hxdiff.hasFDerivAt
        have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := f) (l' := fderiv ℝ f x)
          (f := fun s : ℝ => x + s • e) (f' := e) hfd0 hline
        simpa [Function.comp] using h
      have hslope := hcomp.tendsto_slope_zero_right
      have hseq := hslope.comp ht_within
      simpa [q, e, pderiv, smul_eq_mul] using hseq
    have hg_diff_muC : ∀ᵐ x ∂(μ.restrict C), DifferentiableAt ℝ g x := by
      have haele := MeasureTheory.Measure.ae_le_iff_absolutelyContinuous.mpr hμC_ac
      exact haele hg_diff
    have hf_diff_muC : ∀ᵐ x ∂(μ.restrict C), DifferentiableAt ℝ f x := by
      filter_upwards [hg_diff_muC, hae_mem] with x hxg hxC
      exact DifferentiableAt.congr_of_eventuallyEq hxg (hlocal_eq x hxC)
    have hq_asm : ∀ n, AEStronglyMeasurable (q n) (μ.restrict C) :=
      fun n => (hq_cont n).aestronglyMeasurable
    have hq_limit_ae : ∀ᵐ x ∂(μ.restrict C), ∃ l : ℝ,
        Tendsto (fun n => q n x) atTop (nhds l) := by
      filter_upwards [hf_diff_muC] with x hxdiff
      exact ⟨pderiv f x a, hq_tendsto x hxdiff⟩
    rcases exists_stronglyMeasurable_limit_of_tendsto_ae (f := q) hq_asm hq_limit_ae with
      ⟨f_lim, hf_lim_sm, hf_lim_tendsto⟩
    have hpderiv_eq : (fun x => pderiv f x a) =ᵐ[μ.restrict C] f_lim := by
      filter_upwards [hf_diff_muC, hf_lim_tendsto] with x hxdiff hxlim
      exact tendsto_nhds_unique (hq_tendsto x hxdiff) hxlim
    have hpderiv_asm : AEStronglyMeasurable (fun x => pderiv f x a) (μ.restrict C) := by
      have hsm : AEStronglyMeasurable f_lim (μ.restrict C) := hf_lim_sm.aestronglyMeasurable
      exact hsm.congr hpderiv_eq.symm
    exact MeasureTheory.IntegrableOn.of_bound hCfin hpderiv_asm (L : ℝ) hpderiv_bound
  /- @proof-region region.target-node.session.90ce6bb25590a8fd end -/

end Statlib.Imported

