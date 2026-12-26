import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_101674607_3acc4630_ff9a94f9
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_1865486078_337e386b_25d53243

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7
open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem gaussian_convolution_bounded_measurable_analytic_bbe9b583 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (σ : ℝ) (hσ : 0 < σ)
    (h : (Fin d → ℝ) → ℝ) (hmeas : Measurable h)
    (M : ℝ) (hM : 0 ≤ M) (hbdd : ∀ u : Fin d → ℝ, |h u| ≤ M),
    ContDiff ℝ ⊤
      (fun y : Fin d → ℝ =>
        ∫ u : Fin d → ℝ,
          h u * ∏ j : Fin d,
            ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-((y j - u j) ^ 2 / (2 * σ ^ 2))))
          ∂(volume : Measure (Fin d → ℝ))) := by
  /- @proof-region region.target-node.session.5dc70c84ea9720ef begin -/
  intro d hd σ hσ h hmeas M hM hbdd
  let K : ℝ → ℝ := fun t =>
    (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z => h (e.symm z)
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    1 / (σ ^ (d : ℝ) * (2 * Real.pi) ^ ((d : ℝ) / 2)) *
      Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
  let FE : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    ∫ z : EuclideanSpace ℝ (Fin d), g z * Φ (x - z) ∂volume
  have hExpIntegrable : ∀ (a : ℝ), 0 < a →
      Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        Real.exp (-a * ‖z‖ ^ 2)) volume := by
    intro a ha
    have hcomplex0 : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-((a : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2)) volume := by
      simpa only [zero_mul, add_zero]
        using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
          (b := ((a : ℝ) : ℂ)) (c := 0)
          (w := (0 : EuclideanSpace ℝ (Fin d))) (by
            exact_mod_cast ha)
    have hre : (fun v : EuclideanSpace ℝ (Fin d) =>
        RCLike.re (Complex.exp (-((a : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2))) =
        fun v : EuclideanSpace ℝ (Fin d) =>
          Real.exp (-a * ‖v‖ ^ 2) := by
      funext v
      have harg : -((a : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2 =
          (((-a * ‖v‖ ^ 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, ← Complex.ofReal_exp]
      exact Complex.ofReal_re _
    have hreal := hcomplex0.re
    rw [hre] at hreal
    exact hreal
  let δ : ℝ := 1 / (8 * σ ^ 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hPolyBound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ r ≤ C * Real.exp (δ * t ^ 2) := by
    intro r
    refine ⟨(2 : ℝ) ^ r * (1 + (r.factorial : ℝ) / δ ^ r), ?_, ?_⟩
    · positivity
    · intro t ht
      by_cases ht1 : t ≤ 1
      · have h1t : 1 + t ≤ 2 := by linarith
        have hp : (1 + t) ^ r ≤ (2 : ℝ) ^ r :=
          pow_le_pow_left₀ (by positivity) h1t r
        have hexp1 : (1 : ℝ) ≤ Real.exp (δ * t ^ 2) := Real.one_le_exp (by positivity)
        have hratio : 0 ≤ (r.factorial : ℝ) / δ ^ r := by positivity
        have h2pow : 0 ≤ (2 : ℝ) ^ r := by positivity
        calc
          (1 + t) ^ r ≤ (2 : ℝ) ^ r := hp
          _ ≤ (2 : ℝ) ^ r * (1 + (r.factorial : ℝ) / δ ^ r) := by
            nlinarith
          _ = (2 : ℝ) ^ r * (1 + (r.factorial : ℝ) / δ ^ r) * 1 := by ring
          _ ≤ (2 : ℝ) ^ r * (1 + (r.factorial : ℝ) / δ ^ r) *
                Real.exp (δ * t ^ 2) := by
            exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
      · have ht_ge : 1 ≤ t := le_of_not_ge ht1
        have h1t : 1 + t ≤ 2 * t := by linarith
        have hp : (1 + t) ^ r ≤ (2 * t) ^ r :=
          pow_le_pow_left₀ (by positivity) h1t r
        have hp2 : (2 * t) ^ r = (2 : ℝ) ^ r * t ^ r := by rw [mul_pow]
        have htr : t ^ r ≤ t ^ (2 * r) := by
          apply pow_le_pow_right₀ ht_ge
          omega
        have hExpPow := Real.pow_div_factorial_le_exp (δ * t ^ 2) (by positivity) r
        have hδt : (δ * t ^ 2) ^ r = δ ^ r * t ^ (2 * r) := by
          rw [mul_pow, ← pow_mul]
        rw [hδt] at hExpPow
        have hfact : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        have hδpow : 0 < δ ^ r := pow_pos hδ r
        have hle : t ^ (2 * r) ≤
            ((r.factorial : ℝ) / δ ^ r) * Real.exp (δ * t ^ 2) := by
          calc
            t ^ (2 * r) = ((r.factorial : ℝ) / δ ^ r) *
                (δ ^ r * t ^ (2 * r) / (r.factorial : ℝ)) := by
              field_simp [ne_of_gt hfact, ne_of_gt hδpow]
            _ ≤ ((r.factorial : ℝ) / δ ^ r) * Real.exp (δ * t ^ 2) := by
              exact mul_le_mul_of_nonneg_left hExpPow (by positivity)
        have hE1 : 1 ≤ Real.exp (δ * t ^ 2) := Real.one_le_exp (by positivity)
        have hEpos : 0 ≤ Real.exp (δ * t ^ 2) := le_of_lt (Real.exp_pos _)
        have hratio : 0 ≤ (r.factorial : ℝ) / δ ^ r := by positivity
        calc
          (1 + t) ^ r ≤ (2 : ℝ) ^ r * t ^ r := by
            rw [hp2] at hp
            exact hp
          _ ≤ (2 : ℝ) ^ r * t ^ (2 * r) := by
            exact mul_le_mul_of_nonneg_left htr (by positivity)
          _ ≤ (2 : ℝ) ^ r *
                (((r.factorial : ℝ) / δ ^ r) * Real.exp (δ * t ^ 2)) := by
            exact mul_le_mul_of_nonneg_left hle (by positivity)
          _ ≤ (2 : ℝ) ^ r * (1 + (r.factorial : ℝ) / δ ^ r) *
                Real.exp (δ * t ^ 2) := by
            have h2pow : 0 ≤ (2 : ℝ) ^ r := by positivity
            nlinarith [mul_nonneg h2pow hratio, mul_nonneg h2pow hEpos]
  have hMajorantIntegrable : ∀ r : ℕ,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        (1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) volume := by
    intro r
    obtain ⟨C, hC0, hC⟩ := hPolyBound r
    have hbound : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        C * Real.exp (-δ * ‖z‖ ^ 2)) volume :=
      (hExpIntegrable δ hδ).const_mul C
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) =>
        (1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
      fun_prop
    have hle : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖(1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)‖ ≤
          C * Real.exp (-δ * ‖z‖ ^ 2) := by
      intro z
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      have h1 := hC ‖z‖ hz0
      have hExpNonneg : 0 ≤ Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := le_of_lt (Real.exp_pos _)
      have hleftNonneg : 0 ≤ (1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := by positivity
      have hnormEq : ‖(1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)‖ =
          (1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hleftNonneg]
      rw [hnormEq]
      calc
        (1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)
            ≤ (C * Real.exp (δ * ‖z‖ ^ 2)) *
                Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_right h1 hExpNonneg
        _ = C * (Real.exp (δ * ‖z‖ ^ 2) *
                Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by ring
        _ = C * Real.exp ((δ * ‖z‖ ^ 2) + (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
          rw [Real.exp_add]
        _ = C * Real.exp (-δ * ‖z‖ ^ 2) := by
          congr 2
          dsimp [δ]
          field_simp
          ring
    have hle' : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖(1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)‖ ≤
          ‖C * Real.exp (-δ * ‖z‖ ^ 2)‖ := by
      intro z
      have hnormL : ‖(1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)‖ =
          (1 + ‖z‖) ^ r * Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        positivity
      have hnormR : ‖C * Real.exp (-δ * ‖z‖ ^ 2)‖ = C * Real.exp (-δ * ‖z‖ ^ 2) := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        positivity
      rw [hnormL, hnormR]
      have hz := hle z
      rw [hnormL] at hz
      exact hz
    exact hbound.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall hle')
  have hΦ_smooth : ContDiff ℝ ⊤ Φ := by
    dsimp [Φ]
    have hq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) =>
        -‖x‖ ^ 2 / (2 * σ ^ 2)) := by
      have hq' : (fun x : EuclideanSpace ℝ (Fin d) =>
          -‖x‖ ^ 2 / (2 * σ ^ 2)) =
          fun x : EuclideanSpace ℝ (Fin d) =>
            (-(1 : ℝ) / (2 * σ ^ 2)) * ‖x‖ ^ 2 := by
        funext x
        ring
      rw [hq']
      exact contDiff_const.mul (contDiff_norm_sq ℝ)
    exact contDiff_const.mul (Real.contDiff_exp.comp hq)
  have hKernelBound :
      ∀ (r : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)),
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (x z : EuclideanSpace ℝ (Fin d)), ‖x - x₀‖ ≤ 1 →
            ‖iteratedFDeriv ℝ r Φ (x - z)‖ ≤
              C * (1 + ‖z‖) ^ r * Real.exp (-‖z‖ ^ 2 / (4 * σ ^ 2)) := by
    intro r x₀
    simpa [Φ] using
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianKernel_iteratedFDeriv_local_polynomial_exponential_bound
        (n := d) σ hσ r x₀)
  have hSC : ∀ r : ℕ, SecondCountableTopology
      (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := by
    intro r
    induction r with
    | zero =>
        let e0 := (continuousMultilinearCurryFin0 ℝ
          (EuclideanSpace ℝ (Fin d)) ℝ).toHomeomorph
        exact e0.secondCountableTopology
    | succ r ih =>
        haveI : SecondCountableTopology
            (EuclideanSpace ℝ (Fin d) →L[ℝ]
              ContinuousMultilinearMap ℝ
                (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := inferInstance
        let ecur := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ).toHomeomorph
        exact ecur.secondCountableTopology
  let A : (r : ℕ) → EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ :=
    fun r x =>
      ∫ z : EuclideanSpace ℝ (Fin d),
        g z • iteratedFDeriv ℝ r Φ (x - z) ∂volume
  have hA_integrable : ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        g z • iteratedFDeriv ℝ r Φ (x - z)) volume := by
    intro r x
    letI : MeasurableSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := borel _
    haveI : BorelSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := ⟨rfl⟩
    haveI : MeasurableSMul₂ ℝ (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) :=
      ContinuousSMul.measurableSMul₂
    obtain ⟨C, hC0, hC⟩ := hKernelBound r x
    have hg_meas : Measurable g := hmeas.comp e.symm.continuous.measurable
    have hIterDiff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ r Φ y) :=
      hΦ_smooth.differentiable_iteratedFDeriv (m := r) (by simp)
    have hIterCont : Continuous (fun z : EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ r Φ (x - z)) :=
      hIterDiff.continuous.comp (continuous_const.sub continuous_id)
    have hMeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) =>
        g z • iteratedFDeriv ℝ r Φ (x - z)) volume :=
      (hg_meas.smul hIterCont.measurable).aestronglyMeasurable
    have hboundInt : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        (M * C) * ((1 + ‖z‖) ^ r *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2))) volume :=
      (hMajorantIntegrable r).const_mul (M * C)
    have hle : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖g z • iteratedFDeriv ℝ r Φ (x - z)‖ ≤
          (M * C) * ((1 + ‖z‖) ^ r *
            Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
      intro z
      have hg_le : |g z| ≤ M := hbdd (e.symm z)
      have hkx : ‖iteratedFDeriv ℝ r Φ (x - z)‖ ≤
          C * (1 + ‖z‖) ^ r * Real.exp (-‖z‖ ^ 2 / (4 * σ ^ 2)) :=
        hC x z (by simp)
      have hiterNonneg : 0 ≤ ‖iteratedFDeriv ℝ r Φ (x - z)‖ := norm_nonneg _
      have hmul := mul_le_mul hg_le hkx hiterNonneg hM
      have hexpEq : Real.exp (-‖z‖ ^ 2 / (4 * σ ^ 2)) =
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := by
        congr 1
        ring
      calc
        ‖g z • iteratedFDeriv ℝ r Φ (x - z)‖ =
            |g z| * ‖iteratedFDeriv ℝ r Φ (x - z)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M * (C * (1 + ‖z‖) ^ r *
              Real.exp (-‖z‖ ^ 2 / (4 * σ ^ 2))) := hmul
        _ = M * (C * (1 + ‖z‖) ^ r *
              Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
          rw [hexpEq]
        _ = (M * C) * ((1 + ‖z‖) ^ r *
              Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
          ring
    have hle' : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖g z • iteratedFDeriv ℝ r Φ (x - z)‖ ≤
          ‖(M * C) * ((1 + ‖z‖) ^ r *
            Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2))‖ := by
      intro z
      have hRHS : ‖(M * C) * ((1 + ‖z‖) ^ r *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2))‖ =
          (M * C) * ((1 + ‖z‖) ^ r *
            Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        positivity
      rw [hRHS]
      exact hle z
    exact hboundInt.mono hMeas (Filter.Eventually.of_forall hle')
  have hA_hasFDerivAt : ∀ (r : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (A r)
        (∫ z : EuclideanSpace ℝ (Fin d),
          g z • ((continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ)
              (iteratedFDeriv ℝ (r + 1) Φ (x₀ - z))) ∂volume) x₀ := by
    intro r x₀
    letI : MeasurableSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := borel _
    haveI : BorelSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := ⟨rfl⟩
    haveI : SecondCountableTopology (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := hSC r
    haveI : MeasurableSMul₂ ℝ (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) :=
      ContinuousSMul.measurableSMul₂
    letI : MeasurableSpace
        (EuclideanSpace ℝ (Fin d) →L[ℝ]
          ContinuousMultilinearMap ℝ
            (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := borel _
    haveI : BorelSpace
        (EuclideanSpace ℝ (Fin d) →L[ℝ]
          ContinuousMultilinearMap ℝ
            (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := ⟨rfl⟩
    haveI : SecondCountableTopology
        (EuclideanSpace ℝ (Fin d) →L[ℝ]
          ContinuousMultilinearMap ℝ
            (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := inferInstance
    haveI : MeasurableSMul₂ ℝ
        (EuclideanSpace ℝ (Fin d) →L[ℝ]
          ContinuousMultilinearMap ℝ
            (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) :=
      ContinuousSMul.measurableSMul₂
    haveI : NormedSpace ℝ
        (EuclideanSpace ℝ (Fin d) →L[ℝ]
          ContinuousMultilinearMap ℝ
            (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := inferInstance
    let A' : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ]
          ContinuousMultilinearMap ℝ
            (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) :=
      fun y => (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ)
          (iteratedFDeriv ℝ (r + 1) Φ y)
    obtain ⟨C, hC0, hC⟩ := hKernelBound (r + 1) x₀
    have hboundInt : Integrable (fun z : EuclideanSpace ℝ (Fin d) =>
        (M * C) * ((1 + ‖z‖) ^ (r + 1) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2))) volume :=
      (hMajorantIntegrable (r + 1)).const_mul (M * C)
    have hg_meas : Measurable g := hmeas.comp e.symm.continuous.measurable
    have hA'_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) =>
        g z • A' (x₀ - z)) volume := by
      have hDiff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ (r + 1) Φ y) :=
        hΦ_smooth.differentiable_iteratedFDeriv (m := r + 1) (by simp)
      have hCont : Continuous (fun z : EuclideanSpace ℝ (Fin d) =>
          A' (x₀ - z)) := by
        exact ((continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ).continuous.comp
            hDiff.continuous).comp (continuous_const.sub continuous_id)
      exact (hg_meas.smul hCont.measurable).aestronglyMeasurable
    have hboundLe : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume,
        ∀ x ∈ Metric.closedBall x₀ 1,
          ‖g z • A' (x - z)‖ ≤
            (M * C) * ((1 + ‖z‖) ^ (r + 1) *
              Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
      refine Filter.Eventually.of_forall ?_
      intro z x hx
      have hg_le : |g z| ≤ M := hbdd (e.symm z)
      have hkx : ‖iteratedFDeriv ℝ (r + 1) Φ (x - z)‖ ≤
          C * (1 + ‖z‖) ^ (r + 1) *
            Real.exp (-‖z‖ ^ 2 / (4 * σ ^ 2)) := hC x z hx
      have hA'norm : ‖A' (x - z)‖ = ‖iteratedFDeriv ℝ (r + 1) Φ (x - z)‖ :=
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ).norm_map _
      have hmul := mul_le_mul hg_le hkx (norm_nonneg _) hM
      have hexpEq : Real.exp (-‖z‖ ^ 2 / (4 * σ ^ 2)) =
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2) := by
        congr 1
        ring
      have hsmulNorm : ‖g z • A' (x - z)‖ ≤ |g z| * ‖A' (x - z)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
        intro v
        calc
          ‖(g z • A' (x - z)) v‖ = ‖g z • (A' (x - z) v)‖ := by rfl
          _ = |g z| * ‖A' (x - z) v‖ := by
            rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |g z| * (‖A' (x - z)‖ * ‖v‖) := by
            exact mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm (A' (x - z)) v) (abs_nonneg _)
          _ = |g z| * ‖A' (x - z)‖ * ‖v‖ := by ring
      calc
        ‖g z • A' (x - z)‖ ≤ |g z| * ‖A' (x - z)‖ := hsmulNorm
        _ = |g z| * ‖iteratedFDeriv ℝ (r + 1) Φ (x - z)‖ := by rw [hA'norm]
        _ ≤ M * (C * (1 + ‖z‖) ^ (r + 1) *
              Real.exp (-‖z‖ ^ 2 / (4 * σ ^ 2))) := hmul
        _ = M * (C * (1 + ‖z‖) ^ (r + 1) *
              Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
          rw [hexpEq]
        _ = (M * C) * ((1 + ‖z‖) ^ (r + 1) *
              Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)) := by
          ring
    have hdiff : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume,
        ∀ x ∈ Metric.closedBall x₀ 1,
          HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) =>
            g z • iteratedFDeriv ℝ r Φ (x - z))
            (g z • A' (x - z)) x := by
      refine Filter.Eventually.of_forall ?_
      intro z x _
      have hIterDiff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ r Φ y) :=
        hΦ_smooth.differentiable_iteratedFDeriv (m := r) (by simp)
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ r Φ y) (A' (x - z)) (x - z) := by
        have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ r Φ y) (x - z) = A' (x - z) := by
          rw [fderiv_iteratedFDeriv]
          rfl
        rw [← hf]
        exact hIterDiff.differentiableAt.hasFDerivAt
      have hsub : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) => x' - z)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
        (hasFDerivAt_id x).sub_const z
      have hcomp := h1.comp x hsub
      simpa using hcomp.const_smul (g z)
    have hmeasNear : ∀ᶠ x in nhds x₀,
        AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) =>
          g z • iteratedFDeriv ℝ r Φ (x - z)) volume :=
      Filter.Eventually.of_forall (fun x => (hA_integrable r x).aestronglyMeasurable)
    have hclosed : Metric.closedBall x₀ (1 : ℝ) ∈ nhds x₀ :=
      Metric.closedBall_mem_nhds x₀ zero_lt_one
    exact Statlib.StatFoundation.RandomVariable.Gaussian.euclidean_convolution_hasFDerivAt_of_kernel_fderiv_dominated
      (n := d) (V := ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ)
      g (fun y => iteratedFDeriv ℝ r Φ y) A' x₀
      hmeasNear (hA_integrable r x₀) hA'_meas
      (fun z : EuclideanSpace ℝ (Fin d) =>
        (M * C) * ((1 + ‖z‖) ^ (r + 1) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ‖z‖ ^ 2)))
      hboundLe hboundInt hdiff
  let Ccurry : ∀ r : ℕ,
      ContinuousMultilinearMap ℝ
        (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ]
          ContinuousMultilinearMap ℝ
            (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) :=
    fun r =>
      { toLinearMap := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ).toLinearEquiv.toLinearMap,
        cont := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ).continuous }
  have hA_deriv : ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (A r) (Ccurry r (A (r + 1) x)) x := by
    intro r x
    letI : MeasurableSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ) := borel _
    haveI : BorelSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ) := ⟨rfl⟩
    haveI : SecondCountableTopology (ContinuousMultilinearMap ℝ
        (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ) := hSC (r + 1)
    letI : MeasurableSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := borel _
    haveI : BorelSpace (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := ⟨rfl⟩
    haveI : SecondCountableTopology (ContinuousMultilinearMap ℝ
        (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ) := hSC r
    have hcomm :
        (∫ z : EuclideanSpace ℝ (Fin d),
          g z • Ccurry r (iteratedFDeriv ℝ (r + 1) Φ (x - z)) ∂volume) =
        Ccurry r (A (r + 1) x) := by
      have hpoint : (fun z : EuclideanSpace ℝ (Fin d) =>
          g z • Ccurry r (iteratedFDeriv ℝ (r + 1) Φ (x - z))) =
          fun z : EuclideanSpace ℝ (Fin d) =>
            Ccurry r (g z • iteratedFDeriv ℝ (r + 1) Φ (x - z)) := by
        funext z
        change g z • (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ)
            (iteratedFDeriv ℝ (r + 1) Φ (x - z)) = _
        exact ((continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ).map_smul (g z) _).symm
      rw [hpoint]
      have hint : (∫ z : EuclideanSpace ℝ (Fin d),
          Ccurry r (g z • iteratedFDeriv ℝ (r + 1) Φ (x - z)) ∂volume) =
          Ccurry r (∫ z : EuclideanSpace ℝ (Fin d),
            g z • iteratedFDeriv ℝ (r + 1) Φ (x - z) ∂volume) :=
        ContinuousLinearMap.integral_comp_comm (μ := volume) (𝕜 := ℝ)
          (Fₗ := EuclideanSpace ℝ (Fin d) →L[ℝ]
            ContinuousMultilinearMap ℝ
              (fun _ : Fin r => EuclideanSpace ℝ (Fin d)) ℝ)
          (Ccurry r)
          (φ := fun z : EuclideanSpace ℝ (Fin d) =>
            g z • iteratedFDeriv ℝ (r + 1) Φ (x - z))
          (hA_integrable (r + 1) x)
      exact hint.trans (by rfl)
    have hderiv : (∫ z : EuclideanSpace ℝ (Fin d),
        g z • (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ)
            (iteratedFDeriv ℝ (r + 1) Φ (x - z))) =
        Ccurry r (A (r + 1) x) := by
      have hsame : (fun z : EuclideanSpace ℝ (Fin d) =>
          g z • (continuousMultilinearCurryLeftEquiv ℝ
            (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ)
              (iteratedFDeriv ℝ (r + 1) Φ (x - z))) =
          fun z : EuclideanSpace ℝ (Fin d) =>
            g z • Ccurry r (iteratedFDeriv ℝ (r + 1) Φ (x - z)) := rfl
      rw [hsame]
      exact hcomm
    have h := hA_hasFDerivAt r x
    exact h.congr_fderiv hderiv
  have hA_diff : ∀ r : ℕ, Differentiable ℝ (A r) := by
    intro r x
    exact (hA_deriv r x).differentiableAt
  have hIterEq : ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ r FE x = A r x := by
    intro r
    induction r with
    | zero =>
        intro x
        let e0 := continuousMultilinearCurryFin0 ℝ
          (EuclideanSpace ℝ (Fin d)) ℝ
        have hval : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ)
            (y : EuclideanSpace ℝ (Fin d)),
            e0 (iteratedFDeriv ℝ 0 f y) = f y := by
          intro f y
          change (iteratedFDeriv ℝ 0 f y) Fin.elim0 = f y
          exact iteratedFDeriv_zero_apply Fin.elim0
        let e0L : ContinuousMultilinearMap ℝ
            (fun _ : Fin 0 => EuclideanSpace ℝ (Fin d)) ℝ →L[ℝ] ℝ :=
          { toLinearMap := e0.toLinearEquiv.toLinearMap, cont := e0.continuous }
        apply e0.injective
        change e0 (iteratedFDeriv ℝ 0 FE x) = e0 (A 0 x)
        rw [hval]
        change FE x = e0L (∫ z : EuclideanSpace ℝ (Fin d),
          g z • iteratedFDeriv ℝ 0 Φ (x - z) ∂volume)
        rw [← ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
          (L := e0L)
          (φ := fun z : EuclideanSpace ℝ (Fin d) =>
            g z • iteratedFDeriv ℝ 0 Φ (x - z))
          (hA_integrable 0 x)]
        change (∫ z : EuclideanSpace ℝ (Fin d), g z * Φ (x - z) ∂volume) =
          ∫ z : EuclideanSpace ℝ (Fin d), e0L
            (g z • iteratedFDeriv ℝ 0 Φ (x - z)) ∂volume
        congr 1
    | succ r ih =>
        intro x
        have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ r FE y) x = Ccurry r (iteratedFDeriv ℝ (r + 1) FE x) := by
          rw [fderiv_iteratedFDeriv]
          rfl
        have h2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ r FE y) x = Ccurry r (A (r + 1) x) := by
          rw [show (fun y : EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ r FE y) = A r from funext ih]
          exact (hA_deriv r x).fderiv
        exact (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (r + 1) => EuclideanSpace ℝ (Fin d)) ℝ).injective
          (h1.symm.trans h2)
  have hFE_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) FE := by
    have hmain : ContDiff ℝ (↑(⊤ : ℕ∞)) FE := by
      apply (contDiff_iff_continuous_differentiable (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin d)) (F := ℝ) (f := FE)
        (n := (⊤ : ℕ∞))).2
      constructor
      · intro m hm
        have hdiff : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ m FE x) := by
          rw [show (fun x : EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ m FE x) = A m from funext (hIterEq m)]
          exact hA_diff m
        exact hdiff.continuous
      · intro m hm
        rw [show (fun x : EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ m FE x) = A m from funext (hIterEq m)]
        exact hA_diff m
    exact hmain
  let κ : ℂ → ℂ := fun w =>
    ((σ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(w ^ 2) / (2 * (σ : ℂ) ^ 2))
  let G : (Fin d → ℂ) → ℂ := fun z =>
    ∫ u : Fin d → ℝ,
      (h u : ℂ) * ∏ j : Fin d, κ (z j - (u j : ℂ))
        ∂(volume : Measure (Fin d → ℝ))
  have hcomplex := gaussian_complex_convolution_differentiable_337e386b
    d hd σ hσ M hM h hmeas.aemeasurable hbdd
  obtain ⟨hGint, hGdiff⟩ := hcomplex
  have hGreal : ContDiff ℝ ⊤ (fun y : Fin d → ℝ =>
      G (fun j : Fin d => (y j : ℂ))) :=
    complex_differentiable_real_restriction_contdiff_3acc4630 d hd G hGdiff
  have hcomp : ContDiff ℝ ⊤ (fun y : Fin d → ℝ =>
      Complex.re (G (fun j : Fin d => (y j : ℂ)))) :=
    Complex.reCLM.contDiff.comp hGreal
  have hk : ∀ t : ℝ, κ (t : ℂ) = (K t : ℂ) := by
    intro t
    simp only [κ, K, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hEq : (fun y : Fin d → ℝ =>
      Complex.re (G (fun j : Fin d => (y j : ℂ)))) =
      (fun y : Fin d → ℝ =>
        ∫ u : Fin d → ℝ, h u * ∏ j : Fin d, K (y j - u j)
          ∂(volume : Measure (Fin d → ℝ))) := by
    funext y
    let z : Fin d → ℂ := fun j => (y j : ℂ)
    change Complex.reCLM (∫ u : Fin d → ℝ,
      (h u : ℂ) * ∏ j : Fin d, κ (z j - (u j : ℂ))
        ∂(volume : Measure (Fin d → ℝ))) = _
    rw [← ContinuousLinearMap.integral_comp_comm (μ := volume)
      (L := Complex.reCLM)
      (φ := fun u : Fin d → ℝ =>
        (h u : ℂ) * ∏ j : Fin d, κ (z j - (u j : ℂ)))
      (hGint z)]
    congr 1
    funext u
    have hprod : (∏ j : Fin d, κ (z j - (u j : ℂ))) =
        ((∏ j : Fin d, K (y j - u j)) : ℂ) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show z j - (u j : ℂ) = ((y j - u j : ℝ) : ℂ) by
        simp [z]]
      exact hk (y j - u j)
    rw [hprod]
    change ((h u : ℂ) * ∏ j : Fin d, ((K (y j - u j) : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hEq]
  exact hcomp
  /- @proof-region region.target-node.session.5dc70c84ea9720ef end -/

end Statlib.Imported

