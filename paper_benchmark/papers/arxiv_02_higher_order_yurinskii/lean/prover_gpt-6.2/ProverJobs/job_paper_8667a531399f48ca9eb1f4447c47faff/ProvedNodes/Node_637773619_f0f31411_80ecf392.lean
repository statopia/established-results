import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem yurinskii_std_gaussian_volume_density_f0f31411 : ∀ (d : ℕ),
    yurinskiiStdGaussian d =
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity
        (fun z : Fin d → ℝ => ENNReal.ofReal
          (∏ i : Fin d, (1 / Real.sqrt (2 * Real.pi)) *
            Real.exp (-((z i) ^ (2 : ℕ)) / 2))) := by
  /- @proof-region region.target-node.session.d44a1f55934334f3 begin -/
  intro d
  classical
  unfold yurinskiiStdGaussian
  apply Measure.pi_eq
  intro s hs
  let f : ℝ → ℝ := fun t => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2)
  have hf (t : ℝ) : 0 ≤ f t := by
    dsimp [f]
    positivity
  have hg : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (f t)) := by
    rw [gaussianReal_of_var_ne_zero 0 (v := (1 : NNReal)) (by norm_num)]
    congr 1
    funext t
    simp [gaussianPDF, gaussianPDFReal, f]
  change ((Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).withDensity
    (fun z => ENNReal.ofReal (∏ i : Fin d, f (z i)))) (Set.univ.pi s) = _
  rw [hg]
  have hrect : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  rw [withDensity_apply _ hrect, Measure.restrict_pi_pi]
  simp_rw [withDensity_apply _ (hs _)]
  have hfmeas : Measurable f := by
    have hc : Continuous f := by
      dsimp [f]
      fun_prop
    exact hc.measurable
  have hm (n : ℕ) : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i, f (z i))) :=
    (Finset.measurable_prod Finset.univ (fun i _ => hfmeas.comp (measurable_pi_apply i))).ennreal_ofReal
  have hfactor (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
      (∫⁻ z : Fin n → ℝ, ENNReal.ofReal (∏ i, f (z i)) ∂Measure.pi μ) =
        ∏ i, ∫⁻ t, ENNReal.ofReal (f t) ∂μ i := by
    induction n with
    | zero =>
      simp only [Fin.prod_univ_zero, ENNReal.ofReal_one, lintegral_const,
        Measure.pi_univ, one_mul]
    | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi fun i => μ i.succ)) := by
        simpa only [Fin.succAbove_zero] using measurePreserving_piFinSuccAbove μ 0
      let g : ℝ × (Fin n → ℝ) → ENNReal := fun p =>
        ENNReal.ofReal (f p.1) * ENNReal.ofReal (∏ i, f (p.2 i))
      have hgm : Measurable g :=
        (hfmeas.ennreal_ofReal.comp measurable_fst).mul ((hm n).comp measurable_snd)
      have he (z : Fin (n + 1) → ℝ) : ENNReal.ofReal (∏ i, f (z i)) = g (e z) := by
        simp only [g, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.removeNth_apply, Fin.succAbove_zero, Fin.prod_univ_succ, ENNReal.ofReal_mul (hf _)]
      simp_rw [he]
      rw [hp.lintegral_comp hgm]
      change (∫⁻ p : ℝ × (Fin n → ℝ), ENNReal.ofReal (f p.1) *
        ENNReal.ofReal (∏ i, f (p.2 i)) ∂(μ 0).prod (Measure.pi fun i => μ i.succ)) = _
      rw [lintegral_prod_mul hfmeas.ennreal_ofReal.aemeasurable (hm n).aemeasurable,
        ih (fun i => μ i.succ), Fin.prod_univ_succ]
  exact hfactor d (fun i => (volume : Measure ℝ).restrict (s i))
  /- @proof-region region.target-node.session.d44a1f55934334f3 end -/

end Statlib.Imported

