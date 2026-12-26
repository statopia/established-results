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
theorem observation_law_eq_with_density_gaussian_ratio_6c89441a : ∀ (d : ℕ) (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (f f0 : (Fin d → ℝ) → ℝ) (hf : Continuous f) (hf0 : Continuous f0),
    observationLaw P_X f sigma =
      (observationLaw P_X f0 sigma).withDensity
        (fun p : (Fin d → ℝ) × ℝ =>
          ENNReal.ofReal
            (Real.exp (((p.2 - f0 p.1) ^ 2 - (p.2 - f p.1) ^ 2) / (2 * sigma ^ 2)))) ∧
    observationLaw P_X f sigma ≪ observationLaw P_X f0 sigma ∧
    (fun p : (Fin d → ℝ) × ℝ =>
        Measure.rnDeriv (observationLaw P_X f sigma) (observationLaw P_X f0 sigma) p)
      =ᵐ[observationLaw P_X f0 sigma]
    (fun p : (Fin d → ℝ) × ℝ =>
      ENNReal.ofReal
        (Real.exp (((p.2 - f0 p.1) ^ 2 - (p.2 - f p.1) ^ 2) / (2 * sigma ^ 2)))) := by
  /- @proof-region region.target-node.session.e2453b8810626665 begin -/
  classical
  intro d P_X _ sigma hsigma f f0 hf hf0
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : ℝ≥0)
  let T : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ :=
    fun g p => (p.1, g p.1 + sigma * p.2)
  let rho : (Fin d → ℝ) × ℝ → ENNReal := fun p =>
    ENNReal.ofReal
      (Real.exp (((p.2 - f0 p.1) ^ 2 - (p.2 - f p.1) ^ 2) / (2 * sigma ^ 2)))
  have hTmeas (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) : Measurable (T g) := by
    exact (continuous_fst.prodMk
      ((hg.comp continuous_fst).add (continuous_const.mul continuous_snd))).measurable
  have hrho_meas : Measurable rho := by
    unfold rho
    fun_prop
  have hmap (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) (x : Fin d → ℝ) :
      Measure.map (fun ξ : ℝ => g x + sigma * ξ) γ
        = gaussianReal (g x) ((sigma ^ 2).toNNReal) := by
    have h1 : Measurable (fun ξ : ℝ => ξ * sigma) := measurable_id.mul_const sigma
    have h2 : Measurable (fun y : ℝ => g x + y) := measurable_const.add measurable_id
    have hcomp : (fun ξ : ℝ => g x + sigma * ξ) =
        (fun y : ℝ => g x + y) ∘ (fun ξ : ℝ => ξ * sigma) := by
      funext ξ
      change g x + sigma * ξ = g x + ξ * sigma
      ring
    calc
      Measure.map (fun ξ : ℝ => g x + sigma * ξ) γ
          = Measure.map ((fun y : ℝ => g x + y) ∘ (fun ξ : ℝ => ξ * sigma)) γ := by
              rw [hcomp]
      _ = Measure.map (fun y : ℝ => g x + y)
            (Measure.map (fun ξ : ℝ => ξ * sigma) γ) := by
              rw [Measure.map_map h2 h1]
      _ = Measure.map (fun y : ℝ => g x + y)
            (gaussianReal 0 ((sigma ^ 2).toNNReal)) := by
              rw [gaussianReal_map_mul_const (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) sigma]
              simp [Real.toNNReal_of_nonneg (sq_nonneg sigma)]
      _ = gaussianReal (0 + g x) ((sigma ^ 2).toNNReal) := by
              rw [gaussianReal_map_const_add]
      _ = gaussianReal (g x) ((sigma ^ 2).toNNReal) := by
              simp
  have hpoint (x : Fin d → ℝ) :
      Measure.map (fun ξ : ℝ => f x + sigma * ξ) γ
        = (Measure.map (fun ξ : ℝ => f0 x + sigma * ξ) γ).withDensity
            (fun y : ℝ => rho (x, y)) := by
    rw [hmap f hf x, hmap f0 hf0 x]
    have hshift := (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
      (sigma ^ 2) (pow_pos hsigma 2) (f0 x) (f x)).2.1
    rw [hshift]
    congr 1
    funext y
    simp only [rho]
    congr 1
    field_simp [(pow_pos hsigma 2).ne']
    ring
  have hmeasure :
      observationLaw P_X f sigma =
        (observationLaw P_X f0 sigma).withDensity rho := by
    apply Measure.ext
    intro s hs
    let Sx : (Fin d → ℝ) → Set ℝ := fun x => {y : ℝ | (x, y) ∈ s}
    have hSx : ∀ x, MeasurableSet (Sx x) := by
      intro x
      exact hs.preimage
        ((continuous_const : Continuous (fun _ : ℝ => x)).prodMk continuous_id).measurable
    have hu (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
        Measurable (fun ξ : ℝ => g x + sigma * ξ) := by
      fun_prop
    have hrhof (x : Fin d → ℝ) : Measurable (fun y : ℝ => rho (x, y)) := by
      exact hrho_meas.comp (measurable_const.prodMk measurable_id)
    have hpre_f : MeasurableSet (T f ⁻¹' s) := (hTmeas f hf) hs
    have hpre_0 : MeasurableSet (T f0 ⁻¹' s) := (hTmeas f0 hf0) hs
    have hinner (x : Fin d → ℝ) :
        ∫⁻ ξ, (T f0 ⁻¹' s).indicator (fun p => rho (T f0 p)) (x, ξ) ∂γ
          = ∫⁻ ξ in (fun ξ : ℝ => f0 x + sigma * ξ) ⁻¹' Sx x,
              rho (x, f0 x + sigma * ξ) ∂γ := by
      rw [← lintegral_indicator ((hu f0 x) (hSx x))
        (fun ξ : ℝ => rho (x, f0 x + sigma * ξ))]
      apply lintegral_congr
      intro ξ
      by_cases h : (x, f0 x + sigma * ξ) ∈ s
      · simp [T, Sx, Set.indicator, h]
      · simp [T, Sx, Set.indicator, h]
    have hL :
        observationLaw P_X f sigma s
          = ∫⁻ x, ∫⁻ ξ in (fun ξ : ℝ => f0 x + sigma * ξ) ⁻¹' Sx x,
              rho (x, f0 x + sigma * ξ) ∂γ ∂P_X := by
      calc
        observationLaw P_X f sigma s
            = (P_X.prod γ) (T f ⁻¹' s) := by
                change (Measure.map (T f) (P_X.prod γ)) s = _
                rw [Measure.map_apply (hTmeas f hf) hs]
        _ = ∫⁻ x, γ (Prod.mk x ⁻¹' (T f ⁻¹' s)) ∂P_X := by
                rw [Measure.prod_apply hpre_f]
        _ = ∫⁻ x, (Measure.map (fun ξ : ℝ => f x + sigma * ξ) γ) (Sx x) ∂P_X := by
                apply lintegral_congr
                intro x
                change γ ((fun ξ : ℝ => f x + sigma * ξ) ⁻¹' Sx x) =
                  (Measure.map (fun ξ : ℝ => f x + sigma * ξ) γ) (Sx x)
                rw [Measure.map_apply (hu f x) (hSx x)]
        _ = ∫⁻ x, (∫⁻ y in Sx x,
                rho (x, y) ∂Measure.map (fun ξ : ℝ => f0 x + sigma * ξ) γ) ∂P_X := by
                apply lintegral_congr
                intro x
                rw [hpoint x, withDensity_apply _ (hSx x)]
        _ = ∫⁻ x, ∫⁻ ξ in (fun ξ : ℝ => f0 x + sigma * ξ) ⁻¹' Sx x,
                rho (x, f0 x + sigma * ξ) ∂γ ∂P_X := by
                apply lintegral_congr
                intro x
                rw [setLIntegral_map (hSx x) (hrhof x) (hu f0 x)]
    have hR :
        (observationLaw P_X f0 sigma).withDensity rho s
          = ∫⁻ x, ∫⁻ ξ in (fun ξ : ℝ => f0 x + sigma * ξ) ⁻¹' Sx x,
              rho (x, f0 x + sigma * ξ) ∂γ ∂P_X := by
      calc
        (observationLaw P_X f0 sigma).withDensity rho s
            = ∫⁻ q in s, rho q ∂observationLaw P_X f0 sigma := by
                rw [withDensity_apply rho hs]
        _ = ∫⁻ p in (T f0) ⁻¹' s, rho (T f0 p) ∂P_X.prod γ := by
                change ∫⁻ q in s, rho q ∂(Measure.map (T f0) (P_X.prod γ)) = _
                rw [setLIntegral_map hs hrho_meas (hTmeas f0 hf0)]
        _ = ∫⁻ p, (T f0 ⁻¹' s).indicator (fun p => rho (T f0 p)) p ∂P_X.prod γ := by
                rw [← lintegral_indicator hpre_0 (fun p => rho (T f0 p))]
        _ = ∫⁻ x, ∫⁻ ξ,
                (T f0 ⁻¹' s).indicator (fun p => rho (T f0 p)) (x, ξ) ∂γ ∂P_X := by
                exact lintegral_prod (fun p => (T f0 ⁻¹' s).indicator (fun p => rho (T f0 p)) p)
                  (by measurability)
        _ = ∫⁻ x, ∫⁻ ξ in (fun ξ : ℝ => f0 x + sigma * ξ) ⁻¹' Sx x,
                rho (x, f0 x + sigma * ξ) ∂γ ∂P_X := by
                apply lintegral_congr
                intro x
                exact hinner x
    rw [hL, hR]
  refine ⟨hmeasure, ?_, ?_⟩
  · rw [hmeasure]
    exact withDensity_absolutelyContinuous _ _
  · haveI : SigmaFinite (observationLaw P_X f0 sigma) := by
      unfold observationLaw
      infer_instance
    rw [hmeasure]
    simpa [rho] using
      (Measure.rnDeriv_withDensity (ν := observationLaw P_X f0 sigma) hrho_meas)
  /- @proof-region region.target-node.session.e2453b8810626665 end -/

end

end Statlib.Imported

