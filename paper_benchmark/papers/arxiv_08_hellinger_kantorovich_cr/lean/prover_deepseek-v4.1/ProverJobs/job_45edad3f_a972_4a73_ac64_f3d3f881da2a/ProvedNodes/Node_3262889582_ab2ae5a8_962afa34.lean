import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1001647856_a11fff20_1d87fa71
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3809582637_e78b5420_cb298dd8

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem mollified_gradient_energy_tendsto_ab2ae5a8 : ∀ (d : ℕ) (hd : 0 < d)
    (μ : Measure (DataSpace d))
    (hμ_prob : IsProbabilityMeasure μ)
    (hμ_ac : μ ≪ (volume : Measure (DataSpace d)))
    (h : DataSpace d → ℝ)
    (hh_lip : LocallyLipschitz h)
    (hh_comp : HasCompactSupport h)
    (ρ : DataSpace d → ℝ)
    (hρ_nonneg : ∀ z : DataSpace d, 0 ≤ ρ z)
    (hρ_smooth : SmoothCompactSupport ρ)
    (hρ_int : ∫ z, ρ z ∂(volume : Measure (DataSpace d)) = 1)
    (hρ_supp : ∀ z : DataSpace d, ρ z ≠ 0 → euclidNormSq z ≤ 1),
    let ε : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
    let ρn : ℕ → DataSpace d → ℝ :=
      fun n z => ((ε n) ^ d)⁻¹ * ρ ((ε n)⁻¹ • z)
    let f : ℕ → DataSpace d → ℝ := fun n x =>
      ∫ y, h y * ρn n (x - y) ∂(volume : Measure (DataSpace d))
    (∀ n : ℕ, SmoothCompactSupport (f n)) ∧
    (∀ n : ℕ, ∀ a : Fin d, ∀ᵐ x ∂μ,
      pderiv (f n) x a =
        ∫ y, pderiv h y a * ρn n (x - y) ∂(volume : Measure (DataSpace d))) ∧
    Filter.Tendsto (fun n : ℕ => ∫ x, gradSq (fun z => f n z - h z) x ∂μ)
      Filter.atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.f2634cad2ecbe42d begin -/
  intro d hd μ hμ_prob hμ_ac h hh_lip hh_comp ρ hρ_nonneg hρ_smooth hρ_int hρ_supp
  intro ε ρn f
  have h1 : ∀ n : ℕ, SmoothCompactSupport (f n) := by
    intro n
    have hεpos : (0 : ℝ) < ε n := by
      simp only [ε]
      positivity
    have hconv : f n = MeasureTheory.convolution h (ρn n) (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure (DataSpace d)) := by
      funext x
      rw [MeasureTheory.convolution_def]
      simp only [f]
      apply integral_congr_ae
      filter_upwards with t
      rfl
    have hscale : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : DataSpace d => (ε n)⁻¹ • z) := by
      simpa using ContDiff.const_smul (ε n)⁻¹ (contDiff_id (𝕜 := ℝ) (E := DataSpace d) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)))
    have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : DataSpace d => ρ ((ε n)⁻¹ • z)) :=
      hρ_smooth.1.comp hscale
    have hρn_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρn n) := by
      have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : DataSpace d => ((ε n) ^ d)⁻¹ • ρ ((ε n)⁻¹ • z)) :=
        ContDiff.const_smul ((ε n) ^ d)⁻¹ hcomp
      simpa [ρn, smul_eq_mul] using h2
    have hbase : HasCompactSupport (fun z : DataSpace d => ρ ((ε n)⁻¹ • z)) :=
      hρ_smooth.2.comp_smul (inv_ne_zero (ne_of_gt hεpos))
    have hρn_supp : HasCompactSupport (ρn n) := by
      have hsm : HasCompactSupport ((fun _ : DataSpace d => ((ε n) ^ d)⁻¹) • (fun z : DataSpace d => ρ ((ε n)⁻¹ • z))) :=
        hbase.smul_left
      have heq : ((fun _ : DataSpace d => ((ε n) ^ d)⁻¹) • (fun z : DataSpace d => ρ ((ε n)⁻¹ • z))) = ρn n := by
        funext z
        simp [ρn, smul_eq_mul]
      rwa [heq] at hsm
    refine ⟨?_, ?_⟩
    · rw [hconv]
      exact HasCompactSupport.contDiff_convolution_right (n := (⊤ : ℕ∞)) (ContinuousLinearMap.mul ℝ ℝ) hρn_supp (hh_lip.continuous.locallyIntegrable) hρn_smooth
    · rw [hconv]
      exact HasCompactSupport.convolution _ hh_comp hρn_supp
  obtain ⟨M, q, hq_meas, hq_bound, hq_ae, hq_deriv⟩ :=
    mollified_pderiv_identity_ae_a11fff20 d hd h ρ hh_lip hh_comp hρ_nonneg hρ_smooth hρ_int hρ_supp
      ε (fun n => rfl) ρn (fun n z => rfl) f (fun n x => rfl) (fun n => (h1 n).1)
  have hq_ae_mu : ∀ᵐ x ∂μ, DifferentiableAt ℝ h x ∧ ∀ a : Fin d, pderiv h x a = q a x :=
    hμ_ac.ae_le hq_ae
  refine ⟨h1, ?_, ?_⟩
  · intro n a
    filter_upwards [hμ_ac.ae_le (hq_deriv n a), hq_ae_mu] with x hxder hxae
    rw [hxder]
    apply integral_congr_ae
    filter_upwards [hq_ae] with y hy
    rw [hy.2 a]
  · let K : Fin d → ℕ → DataSpace d → ℝ := fun a n x =>
      ∫ y : DataSpace d, q a y * ρn n (x - y) ∂(volume : Measure (DataSpace d))
    have hK_prop : ∀ a : Fin d,
        (∀ n : ℕ, Integrable (fun x : DataSpace d => (K a n x - q a x)^2) μ) ∧
        Tendsto (fun n : ℕ => ∫ x : DataSpace d, (K a n x - q a x)^2 ∂μ) atTop (𝓝 0) := by
      intro a
      exact mollify_tendsto_integral_sq_prob_e78b5420 d hd μ hμ_prob hμ_ac (q a) (hq_meas a) M (hq_bound a)
        ρ hρ_nonneg hρ_smooth hρ_int hρ_supp ε (fun n => rfl) ρn (fun n z => rfl) (K a) (fun n x => rfl)
    have hK_int : ∀ (a : Fin d) (n : ℕ), Integrable (fun x : DataSpace d => (K a n x - q a x)^2) μ :=
      fun a n => (hK_prop a).1 n
    have hK_tend : ∀ a : Fin d, Tendsto (fun n : ℕ => ∫ x : DataSpace d, (K a n x - q a x)^2 ∂μ) atTop (𝓝 0) :=
      fun a => (hK_prop a).2
    have hderiv_all : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (DataSpace d)), ∀ a : Fin d, pderiv (f n) x a = K a n x := by
      intro n
      exact MeasureTheory.ae_all_iff.mpr (fun a => hq_deriv n a)
    have hfdiff : ∀ (n : ℕ) (x : DataSpace d), DifferentiableAt ℝ (f n) x := by
      intro n x
      exact ((h1 n).1.differentiable (by simp)).differentiableAt
    have hgrad : ∀ n : ℕ,
        ∫ x : DataSpace d, gradSq (fun z => f n z - h z) x ∂μ
          = ∑ a : Fin d, ∫ x : DataSpace d, (K a n x - q a x)^2 ∂μ := by
      intro n
      have hae : ∀ᵐ x ∂μ, gradSq (fun z => f n z - h z) x = ∑ a : Fin d, (K a n x - q a x)^2 := by
        filter_upwards [hμ_ac.ae_le (hderiv_all n), hq_ae_mu] with x hxder hxae
        have hsub : ∀ a : Fin d, pderiv (fun z => f n z - h z) x a = K a n x - q a x := by
          intro a
          have h1' : pderiv (fun z => f n z - h z) x a = pderiv (f n) x a - pderiv h x a := by
            have hfs : fderiv ℝ (fun z => f n z - h z) x = fderiv ℝ (f n) x - fderiv ℝ h x :=
              fderiv_sub (hfdiff n x) hxae.1
            simp only [pderiv, hfs, ContinuousLinearMap.sub_apply]
          rw [h1', hxder a, hxae.2 a]
        simp only [gradSq, hsub]
      calc ∫ x : DataSpace d, gradSq (fun z => f n z - h z) x ∂μ
          = ∫ x : DataSpace d, (∑ a : Fin d, (K a n x - q a x)^2) ∂μ := integral_congr_ae hae
        _ = ∑ a : Fin d, ∫ x : DataSpace d, (K a n x - q a x)^2 ∂μ :=
            integral_finset_sum Finset.univ (fun a _ => hK_int a n)
    have hseq : (fun n : ℕ => ∫ x : DataSpace d, gradSq (fun z => f n z - h z) x ∂μ)
        = fun n : ℕ => ∑ a : Fin d, ∫ x : DataSpace d, (K a n x - q a x)^2 ∂μ := funext hgrad
    rw [hseq]
    have hlim : Tendsto (fun n : ℕ => ∑ a : Fin d, ∫ x : DataSpace d, (K a n x - q a x)^2 ∂μ)
        atTop (𝓝 (∑ a : Fin d, (0 : ℝ))) :=
      tendsto_finset_sum Finset.univ (fun a _ => hK_tend a)
    simpa using hlim
  /- @proof-region region.target-node.session.f2634cad2ecbe42d end -/

end Statlib.Imported

