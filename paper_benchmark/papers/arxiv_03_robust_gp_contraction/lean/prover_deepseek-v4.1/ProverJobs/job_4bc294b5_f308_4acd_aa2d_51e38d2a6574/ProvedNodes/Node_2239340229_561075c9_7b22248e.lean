import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem observation_law_with_density_561075c9 : ∀ (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (f0 f : (Fin d → ℝ) → ℝ) (hf0 : Continuous f0) (hf : Continuous f),
    let u : (Fin d → ℝ) × ℝ → ℝ :=
      fun z => Real.exp (((z.2 - f0 z.1) ^ 2 - (z.2 - f z.1) ^ 2) / (2 * sigma ^ 2));
    Continuous u ∧ Measurable u ∧ (∀ z, 0 < u z) ∧
      (observationLaw P_X f sigma =
        (observationLaw P_X f0 sigma).withDensity
          (fun z => ENNReal.ofReal (u z))) ∧
      (∀ h : (Fin d → ℝ) × ℝ → ENNReal, Measurable h →
        ∫⁻ z, h z ∂(observationLaw P_X f sigma) =
          ∫⁻ z, (h z * ENNReal.ofReal (u z)) ∂(observationLaw P_X f0 sigma)) ∧
      (observationLaw P_X f sigma ≪ observationLaw P_X f0 sigma) := by
  /- @proof-region region.target-node.session.4fe746e44aeef8fb begin -/
  intro d P_X _ sigma hsigma f0 f hf0 hf
  dsimp only
  let u : (Fin d → ℝ) × ℝ → ℝ :=
    fun z => Real.exp (((z.2 - f0 z.1) ^ 2 - (z.2 - f z.1) ^ 2) / (2 * sigma ^ 2))
  change Continuous u ∧ Measurable u ∧ (∀ z, 0 < u z) ∧
    (observationLaw P_X f sigma =
      (observationLaw P_X f0 sigma).withDensity
        (fun z => ENNReal.ofReal (u z))) ∧
    (∀ h : (Fin d → ℝ) × ℝ → ENNReal, Measurable h →
      ∫⁻ z, h z ∂(observationLaw P_X f sigma) =
        ∫⁻ z, (h z * ENNReal.ofReal (u z)) ∂(observationLaw P_X f0 sigma)) ∧
    (observationLaw P_X f sigma ≪ observationLaw P_X f0 sigma)
  have hu_cont : Continuous u := by
    fun_prop
  have hu_meas : Measurable u := hu_cont.measurable
  have hu_pos : ∀ z, 0 < u z := by
    intro z
    exact Real.exp_pos _
  have hmap_gauss (a : ℝ) :
      Measure.map (fun z : ℝ => a + sigma * z)
          (gaussianReal (0 : ℝ) (1 : ℝ≥0)) =
        gaussianReal a (sigma ^ 2).toNNReal := by
    have hmul : Measurable (fun z : ℝ => z * sigma) := by fun_prop
    have hadd : Measurable (fun z : ℝ => z + a) := by fun_prop
    calc
      Measure.map (fun z : ℝ => a + sigma * z) (gaussianReal (0 : ℝ) (1 : ℝ≥0))
          = Measure.map (fun z : ℝ => z * sigma + a) (gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
              congr 1
              ext z
              ring
      _ = Measure.map (fun w : ℝ => w + a)
            (Measure.map (fun z : ℝ => z * sigma) (gaussianReal (0 : ℝ) (1 : ℝ≥0))) := by
              rw [Measure.map_map hadd hmul]
              rfl
      _ = Measure.map (fun w : ℝ => w + a)
            (gaussianReal (sigma * 0) (⟨sigma ^ 2, sq_nonneg sigma⟩ * 1)) := by
              rw [gaussianReal_map_mul_const]
      _ = gaussianReal (sigma * 0 + a) (⟨sigma ^ 2, sq_nonneg sigma⟩ * 1) := by
              rw [gaussianReal_map_add_const]
      _ = gaussianReal a (sigma ^ 2).toNNReal := by
              simp only [mul_zero, zero_add, mul_one]
              apply congrArg (fun v : NNReal => gaussianReal a v)
              ext
              simp [sq_nonneg sigma]
  have hmeasure_at_x (x : Fin d → ℝ) :
      gaussianReal (f x) (sigma ^ 2).toNNReal =
        (gaussianReal (f0 x) (sigma ^ 2).toNNReal).withDensity
          (fun y : ℝ => ENNReal.ofReal (u (x, y))) := by
    have hshift :=
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
        (sigma ^ 2) (by positivity) (f0 x) (f x)
    refine hshift.2.1.trans ?_
    apply congrArg (fun dens : ℝ → ENNReal =>
      (gaussianReal (f0 x) (sigma ^ 2).toNNReal).withDensity dens)
    funext y
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    dsimp only
    field_simp [hsigma.ne']
    ring
  have hinner (x : Fin d → ℝ) (H : ℝ → ENNReal) (hH : Measurable H) :
      ∫⁻ z : ℝ, H (f x + sigma * z) ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) =
        ∫⁻ z : ℝ, (H (f0 x + sigma * z) *
          ENNReal.ofReal (u (x, f0 x + sigma * z))) ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
    have hgx : Measurable (fun z : ℝ => f x + sigma * z) := by fun_prop
    have hg0 : Measurable (fun z : ℝ => f0 x + sigma * z) := by fun_prop
    have hG : Measurable (fun y : ℝ => H y * ENNReal.ofReal (u (x, y))) := by
      fun_prop
    calc
      ∫⁻ z : ℝ, H (f x + sigma * z) ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0))
          = ∫⁻ y : ℝ, H y ∂Measure.map (fun z : ℝ => f x + sigma * z)
              (gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
              rw [lintegral_map hH hgx]
      _ = ∫⁻ y : ℝ, H y ∂gaussianReal (f x) (sigma ^ 2).toNNReal := by
              rw [hmap_gauss (f x)]
      _ = ∫⁻ y : ℝ, H y ∂(gaussianReal (f0 x) (sigma ^ 2).toNNReal).withDensity
              (fun y : ℝ => ENNReal.ofReal (u (x, y))) := by
              rw [hmeasure_at_x x]
      _ = ∫⁻ y : ℝ, (ENNReal.ofReal (u (x, y)) * H y)
              ∂gaussianReal (f0 x) (sigma ^ 2).toNNReal := by
              rw [lintegral_withDensity_eq_lintegral_mul
                (gaussianReal (f0 x) (sigma ^ 2).toNNReal) (by fun_prop) hH]
              simp only [Pi.mul_apply]
      _ = ∫⁻ y : ℝ, (H y * ENNReal.ofReal (u (x, y)))
              ∂gaussianReal (f0 x) (sigma ^ 2).toNNReal := by
              apply lintegral_congr
              intro y
              rw [mul_comm]
      _ = ∫⁻ y : ℝ, (H y * ENNReal.ofReal (u (x, y)))
              ∂Measure.map (fun z : ℝ => f0 x + sigma * z)
                (gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
              rw [hmap_gauss (f0 x)]
      _ = ∫⁻ z : ℝ, (H (f0 x + sigma * z) *
              ENNReal.ofReal (u (x, f0 x + sigma * z)))
              ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
              rw [lintegral_map hG hg0]
  have hweighted (h : (Fin d → ℝ) × ℝ → ENNReal) (hh : Measurable h) :
      ∫⁻ z, h z ∂(observationLaw P_X f sigma) =
        ∫⁻ z, (h z * ENNReal.ofReal (u z)) ∂(observationLaw P_X f0 sigma) := by
    have hTf : Measurable (fun p : (Fin d → ℝ) × ℝ => (p.1, f p.1 + sigma * p.2)) := by
      fun_prop
    have hTf0 : Measurable (fun p : (Fin d → ℝ) × ℝ => (p.1, f0 p.1 + sigma * p.2)) := by
      fun_prop
    have hFf : Measurable (fun p : (Fin d → ℝ) × ℝ =>
        h (p.1, f p.1 + sigma * p.2)) := hh.comp hTf
    have hF0 : Measurable (fun p : (Fin d → ℝ) × ℝ =>
        h (p.1, f0 p.1 + sigma * p.2) *
          ENNReal.ofReal (u (p.1, f0 p.1 + sigma * p.2))) := by
      fun_prop
    have hG : Measurable (fun z : (Fin d → ℝ) × ℝ =>
        h z * ENNReal.ofReal (u z)) := by
      fun_prop
    calc
      ∫⁻ z, h z ∂(observationLaw P_X f sigma)
          = ∫⁻ p : (Fin d → ℝ) × ℝ, h (p.1, f p.1 + sigma * p.2)
              ∂(P_X.prod (gaussianReal (0 : ℝ) (1 : ℝ≥0))) := by
              rw [observationLaw, lintegral_map hh hTf]
      _ = ∫⁻ x : Fin d → ℝ, ∫⁻ z : ℝ, h (x, f x + sigma * z)
              ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) ∂P_X := by
              rw [lintegral_prod _ hFf.aemeasurable]
      _ = ∫⁻ x : Fin d → ℝ, ∫⁻ z : ℝ,
              (h (x, f0 x + sigma * z) *
                ENNReal.ofReal (u (x, f0 x + sigma * z)))
              ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) ∂P_X := by
              apply lintegral_congr
              intro x
              apply hinner x (fun y => h (x, y))
              fun_prop
      _ = ∫⁻ p : (Fin d → ℝ) × ℝ,
              (h (p.1, f0 p.1 + sigma * p.2) *
                ENNReal.ofReal (u (p.1, f0 p.1 + sigma * p.2)))
              ∂(P_X.prod (gaussianReal (0 : ℝ) (1 : ℝ≥0))) := by
              rw [lintegral_prod _ hF0.aemeasurable]
      _ = ∫⁻ z, (h z * ENNReal.ofReal (u z))
              ∂(observationLaw P_X f0 sigma) := by
              rw [observationLaw, lintegral_map hG hTf0]
  have hwith :
      observationLaw P_X f sigma =
        (observationLaw P_X f0 sigma).withDensity
          (fun z => ENNReal.ofReal (u z)) := by
    apply Measure.ext
    intro s hs
    have h_ind_meas : Measurable
        (s.indicator (1 : (Fin d → ℝ) × ℝ → ENNReal)) :=
      measurable_const.indicator hs
    have hval := hweighted
      (s.indicator (1 : (Fin d → ℝ) × ℝ → ENNReal)) h_ind_meas
    rw [lintegral_indicator_one hs] at hval
    refine hval.trans ?_
    calc
      ∫⁻ z, (s.indicator (1 : (Fin d → ℝ) × ℝ → ENNReal) z *
            ENNReal.ofReal (u z)) ∂(observationLaw P_X f0 sigma)
          = ∫⁻ z, s.indicator (fun z => ENNReal.ofReal (u z)) z
                ∂(observationLaw P_X f0 sigma) := by
              apply lintegral_congr
              intro z
              by_cases hz : z ∈ s <;> simp [Set.indicator, hz]
      _ = ∫⁻ z in s, ENNReal.ofReal (u z) ∂(observationLaw P_X f0 sigma) := by
              rw [lintegral_indicator hs]
      _ = (observationLaw P_X f0 sigma).withDensity
            (fun z => ENNReal.ofReal (u z)) s := by
              rw [withDensity_apply _ hs]
  refine ⟨hu_cont, hu_meas, hu_pos, hwith, ?_, ?_⟩
  · intro h hh
    exact hweighted h hh
  · rw [hwith]
    exact withDensity_absolutelyContinuous (observationLaw P_X f0 sigma)
      (fun z => ENNReal.ofReal (u z))
  /- @proof-region region.target-node.session.4fe746e44aeef8fb end -/

end

end Statlib.Imported

