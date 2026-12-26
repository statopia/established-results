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
theorem scalar_factor_integrability_under_t_01c647a6 : ∀ (d : ℕ)
    (μ : ℝ → Measure (DataSpace d))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (μ t))
    (hreg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[μ t] psiTilde t),
    ∀ f g : DataSpace d → ℝ,
      SmoothCompactSupport f → SmoothCompactSupport g →
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          Integrable (fun x : DataSpace d => gradInner g (psiTilde t) x) (μ t) ∧
          Integrable (fun x : DataSpace d => f x * psi t x) (μ t) := by
  /- @proof-region region.target-node.session.38a08b998129b962 begin -/
  intro d μ psi psiTilde hμ hreg f g hf hg
  filter_upwards [hreg, ae_restrict_mem measurableSet_Icc] with t htreg htI
  have hμt : InP2ac (μ t) := hμ t htI
  have hgrad : Integrable (fun x : DataSpace d => gradInner g (psiTilde t) x) (μ t) := by
    haveI : IsProbabilityMeasure (μ t) := hμt.1
    have hgc : Continuous g := hg.1.continuous
    have hK : IsCompact (tsupport g) := hg.2
    have hKclosed : IsClosed (tsupport g) := hK.isClosed
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
      (f := fun x : DataSpace d => x) continuous_id.continuousOn
    let S : Set (DataSpace d) := Metric.closedBall (0 : DataSpace d) (R + 1)
    have hScompact : IsCompact S := isCompact_closedBall (0 : DataSpace d) (R + 1)
    have hKS : tsupport g ⊆ S := by
      intro x hx
      rw [Metric.mem_closedBall]
      have hxnorm : ‖x‖ ≤ R := hR x hx
      have hx0 : dist x 0 = ‖x‖ := by simp
      rw [hx0]
      linarith
    have hSnhds : ∀ x ∈ tsupport g, S ∈ nhds x := by
      intro x hx
      have hxnorm : ‖x‖ ≤ R := hR x hx
      rw [Metric.mem_nhds_iff]
      refine ⟨1, zero_lt_one, ?_⟩
      intro y hy
      rw [Metric.mem_closedBall]
      have hxy : dist y x < 1 := by simpa [Metric.mem_ball] using hy
      have hx0 : dist x 0 = ‖x‖ := by simp
      exact le_of_lt (by
        calc
          dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
          _ = dist y x + ‖x‖ := by rw [hx0]
          _ < 1 + ‖x‖ := by linarith
          _ ≤ R + 1 := by linarith)
    obtain ⟨C, hLipS⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      hScompact (htreg.1.locallyLipschitzOn (s := S))
    have hdiffVol : ∀ᵐ x ∂(volume : Measure (DataSpace d)),
        x ∈ S → DifferentiableWithinAt ℝ (psiTilde t) S x :=
      hLipS.ae_differentiableWithinAt_of_mem
    have hdiffMu : ∀ᵐ x ∂(μ t),
        x ∈ S → DifferentiableWithinAt ℝ (psiTilde t) S x :=
      (Measure.ae_le_iff_absolutelyContinuous.mpr hμt.2.1) hdiffVol
    have hterm : ∀ a : Fin d,
        Integrable (fun x : DataSpace d => pderiv g x a * pderiv (psiTilde t) x a) (μ t) := by
      intro a
      let v : DataSpace d := Pi.single a (1 : ℝ)
      have hψcont : Continuous (psiTilde t) := htreg.1.continuous
      have hpcont : Continuous (fun x : DataSpace d => pderiv g x a) := by
        have hfdc : Continuous (fun p : DataSpace d × DataSpace d =>
            (fderiv ℝ g p.1) p.2) := hg.1.continuous_fderiv_apply (by simp)
        have hpair : Continuous (fun x : DataSpace d => (x, v)) :=
          continuous_id.prodMk continuous_const
        have hcomp := hfdc.comp hpair
        simpa [pderiv, v] using hcomp
      have hpzero : ∀ x : DataSpace d, x ∉ tsupport g → pderiv g x a = 0 := by
        intro x hx
        simp [pderiv, fderiv_of_notMem_tsupport ℝ hx]
      let F : DataSpace d → ℝ := fun x => pderiv g x a * pderiv (psiTilde t) x a
      let Ft : ℝ → DataSpace d → ℝ := fun s x =>
        pderiv g x a * (s⁻¹ • (psiTilde t (x + s • v) - psiTilde t x))
      have hFt_cont : ∀ s : ℝ, Continuous (Ft s) := by
        intro s
        have harg : Continuous (fun x : DataSpace d => x + s • v) :=
          continuous_id.add continuous_const
        have hdiff : Continuous (fun x : DataSpace d =>
            psiTilde t (x + s • v) - psiTilde t x) :=
          (hψcont.comp harg).sub hψcont
        exact hpcont.mul (continuous_const.smul hdiff)
      have hmeas : ∀ s : ℝ, AEMeasurable (Ft s) (μ t) := by
        intro s
        exact (hFt_cont s).measurable.aemeasurable
      let l : Filter ℝ := nhdsWithin (0 : ℝ) ({0}ᶜ)
      have hconv : ∀ᵐ x ∂(μ t), Tendsto (fun s => Ft s x) l (nhds (F x)) := by
        filter_upwards [hdiffMu] with x hdx
        by_cases hxK : x ∈ tsupport g
        · have hdiffAt : DifferentiableAt ℝ (psiTilde t) x :=
            (hdx (hKS hxK)).differentiableAt (hSnhds x hxK)
          have hline : HasLineDerivAt ℝ (psiTilde t)
              ((fderiv ℝ (psiTilde t) x) v) x v :=
            hdiffAt.hasFDerivAt.hasLineDerivAt v
          have hslope := hasLineDerivAt_iff_tendsto_slope_zero.mp hline
          have hq : Tendsto (fun s =>
              s⁻¹ • (psiTilde t (x + s • v) - psiTilde t x)) l
              (nhds (pderiv (psiTilde t) x a)) := by
            simpa [pderiv, v] using hslope
          have hmul := hq.const_mul (pderiv g x a)
          simpa [Ft, F] using hmul
        · have hp0 := hpzero x hxK
          simp [Ft, F, hp0]
      have hFmeas : AEMeasurable F (μ t) :=
        aemeasurable_of_tendsto_metrizable_ae l hmeas hconv
      have hFstrong : AEStronglyMeasurable F (μ t) := hFmeas.aestronglyMeasurable
      obtain ⟨Bp0, hBp0⟩ := hK.exists_bound_of_continuousOn hpcont.continuousOn
      let Bp : ℝ := max Bp0 0
      have hBp_nonneg : 0 ≤ Bp := le_max_right _ _
      have hBp : ∀ x : DataSpace d, ‖pderiv g x a‖ ≤ Bp := by
        intro x
        by_cases hx : x ∈ tsupport g
        · exact le_trans (hBp0 x hx) (le_max_left _ _)
        · rw [hpzero x hx]
          simpa using hBp_nonneg
      have hFbound : ∀ᵐ x ∂(μ t), ‖F x‖ ≤ Bp * ((C : ℝ) * ‖v‖) := by
        filter_upwards [hdiffMu] with x hdx
        by_cases hxK : x ∈ tsupport g
        · have hdiffAt : DifferentiableAt ℝ (psiTilde t) x :=
            (hdx (hKS hxK)).differentiableAt (hSnhds x hxK)
          have hline : HasLineDerivAt ℝ (psiTilde t)
              ((fderiv ℝ (psiTilde t) x) v) x v :=
            hdiffAt.hasFDerivAt.hasLineDerivAt v
          have hslope := hasLineDerivAt_iff_tendsto_slope_zero.mp hline
          have hline_cont : Continuous (fun s : ℝ => x + s • v) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hSev : ∀ᶠ s in l, x + s • v ∈ S := by
            have hpre : ∀ᶠ s in nhds (0 : ℝ), x + s • v ∈ S := by
              have hxS : S ∈ nhds (x + (0 : ℝ) • v) := by simpa using hSnhds x hxK
              exact hline_cont.continuousAt.preimage_mem_nhds hxS
            exact hpre.filter_mono nhdsWithin_le_nhds
          have hne : ∀ᶠ s in l, s ≠ 0 := by
            simpa [Set.mem_compl_iff] using (self_mem_nhdsWithin : ({0}ᶜ : Set ℝ) ∈ l)
          have hqev : ∀ᶠ s in l, ‖s⁻¹ • (psiTilde t (x + s • v) - psiTilde t x)‖ ≤
              (C : ℝ) * ‖v‖ := by
            filter_upwards [hSev, hne] with s hsS hsne
            have hLip := hLipS.norm_sub_le hsS (hKS hxK)
            have hnormdiff : ‖x + s • v - x‖ = |s| * ‖v‖ := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            have hsabs : 0 < |s| := abs_pos.mpr hsne
            rw [norm_smul, norm_inv, Real.norm_eq_abs]
            calc
              |s|⁻¹ * ‖psiTilde t (x + s • v) - psiTilde t x‖
                  ≤ |s|⁻¹ * ((C : ℝ) * ‖x + s • v - x‖) :=
                    mul_le_mul_of_nonneg_left hLip (inv_nonneg.mpr (le_of_lt hsabs))
              _ = |s|⁻¹ * ((C : ℝ) * (|s| * ‖v‖)) := by rw [hnormdiff]
              _ = (C : ℝ) * ‖v‖ := by
                have hs0 : |s| ≠ 0 := ne_of_gt hsabs
                field_simp [hs0]
          have hnorm_tend : Tendsto (fun s =>
              ‖s⁻¹ • (psiTilde t (x + s • v) - psiTilde t x)‖) l
              (nhds ‖pderiv (psiTilde t) x a‖) := by
            have hq : Tendsto (fun s =>
                s⁻¹ • (psiTilde t (x + s • v) - psiTilde t x)) l
                (nhds (pderiv (psiTilde t) x a)) := by
              simpa [pderiv, v] using hslope
            exact hq.norm
          have hderivbd : ‖pderiv (psiTilde t) x a‖ ≤ (C : ℝ) * ‖v‖ :=
            le_of_tendsto hnorm_tend hqev
          dsimp [F]
          have h1 : |pderiv g x a| ≤ Bp := by
            simpa [Real.norm_eq_abs] using hBp x
          have h2 : |pderiv (psiTilde t) x a| ≤ (C : ℝ) * ‖v‖ := by
            simpa [Real.norm_eq_abs] using hderivbd
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) hBp_nonneg
        · have hp0 := hpzero x hxK
          dsimp [F]
          rw [hp0, zero_mul, abs_zero]
          exact mul_nonneg hBp_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg v))
      exact Integrable.of_bound hFstrong (Bp * ((C : ℝ) * ‖v‖)) hFbound
    have hsum : Integrable (fun x : DataSpace d =>
        ∑ a : Fin d, pderiv g x a * pderiv (psiTilde t) x a) (μ t) := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
      · simp
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    simpa [gradInner] using hsum
  have hsource : Integrable (fun x : DataSpace d => f x * psi t x) (μ t) := by
    haveI : IsProbabilityMeasure (μ t) := hμt.1
    have hψcont : Continuous (psiTilde t) := htreg.1.continuous
    have hψloc : LocallyIntegrable (psiTilde t) (μ t) := hψcont.locallyIntegrable
    have hfcont : Continuous f := hf.1.continuous
    have hintTilde : Integrable (fun x : DataSpace d => f x * psiTilde t x) (μ t) := by
      simpa [smul_eq_mul] using
        hψloc.integrable_smul_left_of_hasCompactSupport hfcont hf.2
    have h_ae : (fun x : DataSpace d => f x * psi t x) =ᵐ[μ t]
        fun x : DataSpace d => f x * psiTilde t x := by
      filter_upwards [htreg.2] with x hx
      rw [hx]
    exact hintTilde.congr h_ae.symm
  exact ⟨hgrad, hsource⟩
  /- @proof-region region.target-node.session.38a08b998129b962 end -/

end Statlib.Imported

