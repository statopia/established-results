import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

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
theorem gaussian_complex_convolution_differentiable_337e386b : ∀ (d : ℕ) (hd : 1 ≤ d)
    (σ : ℝ) (hσ : 0 < σ)
    (M : ℝ) (hM : 0 ≤ M)
    (h : (Fin d → ℝ) → ℝ)
    (hmeas : AEMeasurable h (volume : Measure (Fin d → ℝ)))
    (hbdd : ∀ u : Fin d → ℝ, |h u| ≤ M),
    let κ : ℂ → ℂ := fun w =>
      ((σ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(w ^ 2) / (2 * (σ : ℂ) ^ 2))
    let G : (Fin d → ℂ) → ℂ := fun z =>
      ∫ u : Fin d → ℝ,
        (h u : ℂ) * ∏ j : Fin d, κ (z j - (u j : ℂ))
          ∂(volume : Measure (Fin d → ℝ))
    (∀ z : Fin d → ℂ,
      Integrable (fun u : Fin d → ℝ =>
        (h u : ℂ) * ∏ j : Fin d, κ (z j - (u j : ℂ)))
        (volume : Measure (Fin d → ℝ))) ∧
    Differentiable ℂ G := by
  /- @proof-region region.target-node.session.7db0f02ef8504d95 begin -/
  intro d hd σ hσ M hM h hmeas hbdd
  dsimp only
  set c : ℂ := ((σ * Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ with hc
  set κ : ℂ → ℂ := fun w => c * Complex.exp (-(w ^ 2) / (2 * (σ : ℂ) ^ 2)) with hκ
  set G : (Fin d → ℂ) → ℂ := fun z =>
    ∫ u : Fin d → ℝ,
      (h u : ℂ) * ∏ j : Fin d, κ (z j - (u j : ℂ))
        ∂(volume : Measure (Fin d → ℝ)) with hG
  have h_one : ∀ (a : ℝ), 0 < a →
      Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) (volume : Measure ℝ) := by
    intro a ha
    exact integrable_exp_neg_mul_sq (b := a) ha
  have h_gauss : ∀ (a : ℝ), 0 < a →
      Integrable (fun u : Fin d → ℝ => ∏ j : Fin d, Real.exp (-a * (u j) ^ 2))
        (volume : Measure (Fin d → ℝ)) := by
    intro a ha
    have hprod : Integrable (fun u : Fin d → ℝ =>
        ∏ j : Fin d, Real.exp (-a * (u j) ^ 2))
        (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
      exact MeasureTheory.Integrable.fintype_prod
        (fun _ : Fin d => h_one a ha)
    rw [MeasureTheory.volume_pi]
    exact hprod
  have hκ_deriv : ∀ w : ℂ, HasDerivAt κ (κ w * (-w / (σ : ℂ) ^ 2)) w := by
    intro w
    have hw2 : HasDerivAt (fun x : ℂ => x ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_id w).pow 2
    have harg : HasDerivAt (fun x : ℂ => -(x ^ 2) / (2 * (σ : ℂ) ^ 2))
        (-(2 * w) / (2 * (σ : ℂ) ^ 2)) w := by
      exact (hw2.neg).div_const (2 * (σ : ℂ) ^ 2)
    have hexp := (Complex.hasDerivAt_exp _).comp w harg
    have hconst := hexp.const_mul c
    convert hconst using 1
    field_simp [hσ.ne']
    rw [hκ]
    ring_nf
  have hκ_norm : ∀ (R : ℝ), 0 ≤ R → ∀ (z : ℂ) (u : ℝ),
      |z.re| ≤ R → |z.im| ≤ R →
      ‖κ (z - (u : ℂ))‖ ≤ (‖c‖ * Real.exp (R ^ 2 / σ ^ 2)) *
        Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2) := by
    intro R hR z u hzre hzim
    set w : ℂ := z - (u : ℂ)
    have hre : (-(w ^ 2) / (2 * (σ : ℂ) ^ 2)).re =
        ((z.im) ^ 2 - (z.re - u) ^ 2) / (2 * σ ^ 2) := by
      have hD : (2 * (σ : ℂ) ^ 2) = ((2 * σ ^ 2 : ℝ) : ℂ) := by
        norm_cast
      rw [hD, Complex.div_ofReal]
      simp [w, pow_two, Complex.mul_re]
    have ha2 : (z.re) ^ 2 ≤ R ^ 2 := by
      have hb := abs_le.mp hzre
      have h1 : 0 ≤ R - z.re := by linarith
      have h2 : 0 ≤ R + z.re := by linarith
      nlinarith [mul_nonneg h1 h2]
    have hb2 : (z.im) ^ 2 ≤ R ^ 2 := by
      have hb := abs_le.mp hzim
      have h1 : 0 ≤ R - z.im := by linarith
      have h2 : 0 ≤ R + z.im := by linarith
      nlinarith [mul_nonneg h1 h2]
    have hquad : u ^ 2 / 2 - (z.re) ^ 2 ≤ (z.re - u) ^ 2 := by
      nlinarith [sq_nonneg (u - 2 * z.re)]
    have hexple : ((z.im) ^ 2 - (z.re - u) ^ 2) / (2 * σ ^ 2) ≤
        R ^ 2 / σ ^ 2 - u ^ 2 / (4 * σ ^ 2) := by
      field_simp [hσ.ne']
      nlinarith
    have hexp_le : Real.exp (((z.im) ^ 2 - (z.re - u) ^ 2) / (2 * σ ^ 2)) ≤
        Real.exp (R ^ 2 / σ ^ 2 - u ^ 2 / (4 * σ ^ 2)) :=
      Real.exp_le_exp.mpr hexple
    rw [hκ, norm_mul, Complex.norm_exp, hre]
    have hstep := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg c)
    refine le_trans hstep ?_
    have harg_eq : R ^ 2 / σ ^ 2 - u ^ 2 / (4 * σ ^ 2) =
        R ^ 2 / σ ^ 2 + (-(1 / (4 * σ ^ 2)) * u ^ 2) := by ring
    rw [harg_eq, Real.exp_add]
    apply le_of_eq
    ring
  let c2 : ℝ := 1 / (8 * σ ^ 2)
  have hc2 : 0 < c2 := by
    dsimp [c2]
    positivity
  have hκ_deriv_norm : ∀ (R : ℝ), 0 ≤ R → ∀ (z : ℂ) (u : ℝ),
      ‖z‖ ≤ R →
      ‖κ (z - (u : ℂ)) * (-(z - (u : ℂ)) / (σ : ℂ) ^ 2)‖ ≤
        ((‖c‖ * Real.exp (R ^ 2 / σ ^ 2)) *
            (2 * (R + 1) * (1 + 1 / c2)) / σ ^ 2) *
          Real.exp (-c2 * u ^ 2) := by
    intro R hR z u hzR
    have hzre : |z.re| ≤ R := le_trans (Complex.abs_re_le_norm z) hzR
    have hzim : |z.im| ≤ R := le_trans (Complex.abs_im_le_norm z) hzR
    have hk := hκ_norm R hR z u hzre hzim
    have hσsq_norm : ‖(σ : ℂ) ^ 2‖ = σ ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
    have hu_abs : |u| ≤ 1 + u ^ 2 := by
      nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have h_exp_lower : 1 + c2 * u ^ 2 ≤ Real.exp (c2 * u ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp (c2 * u ^ 2)
    have hcoeff : 1 ≤ (1 + 1 / c2) * c2 := by
      field_simp [hc2.ne']
      linarith
    have hconst_le : 1 ≤ 1 + 1 / c2 := by
      have : 0 < 1 / c2 := by positivity
      linarith
    have h_one_sq : 1 + u ^ 2 ≤ (1 + 1 / c2) * Real.exp (c2 * u ^ 2) := by
      have hcoeff_u : u ^ 2 ≤ ((1 + 1 / c2) * c2) * u ^ 2 :=
        by simpa using mul_le_mul_of_nonneg_right hcoeff (sq_nonneg u)
      have hmid : 1 + u ^ 2 ≤ (1 + 1 / c2) * (1 + c2 * u ^ 2) := by
        nlinarith
      refine le_trans hmid ?_
      exact mul_le_mul_of_nonneg_left h_exp_lower (by positivity)
    have h_Ru : R + |u| ≤ 2 * (R + 1) * (1 + u ^ 2) := by
      have hRu2 : 0 ≤ R * u ^ 2 := mul_nonneg hR (sq_nonneg u)
      nlinarith
    have h_Ru_exp : R + |u| ≤
        (2 * (R + 1) * (1 + 1 / c2)) * Real.exp (c2 * u ^ 2) := by
      calc
        R + |u| ≤ 2 * (R + 1) * (1 + u ^ 2) := h_Ru
        _ ≤ 2 * (R + 1) * ((1 + 1 / c2) * Real.exp (c2 * u ^ 2)) := by
          gcongr
        _ = (2 * (R + 1) * (1 + 1 / c2)) * Real.exp (c2 * u ^ 2) := by
          ring
    have habsorb : (R + |u|) * Real.exp (-(2 * c2) * u ^ 2) ≤
        (2 * (R + 1) * (1 + 1 / c2)) * Real.exp (-c2 * u ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right h_Ru_exp
        (Real.exp_nonneg (-(2 * c2) * u ^ 2))
      refine le_trans hmul ?_
      rw [mul_assoc]
      congr 1
      rw [← Real.exp_add]
      have hexpeq : c2 * u ^ 2 + -(2 * c2) * u ^ 2 = -c2 * u ^ 2 := by ring
      rw [hexpeq]
    have hnorm_w : ‖z - (u : ℂ)‖ ≤ R + |u| := by
      calc
        ‖z - (u : ℂ)‖ ≤ ‖z‖ + ‖(u : ℂ)‖ := norm_sub_le z (u : ℂ)
        _ = ‖z‖ + |u| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ R + |u| := by linarith
    have hder_eq : ‖κ (z - (u : ℂ)) * (-(z - (u : ℂ)) / (σ : ℂ) ^ 2)‖ =
        ‖κ (z - (u : ℂ))‖ * (‖z - (u : ℂ)‖ / σ ^ 2) := by
      rw [norm_mul, norm_div, norm_neg, hσsq_norm]
    rw [hder_eq]
    have hdiv_nonneg : 0 ≤ σ ^ 2 := sq_nonneg σ
    have hfactor_nonneg : 0 ≤ ‖κ (z - (u : ℂ))‖ := norm_nonneg _
    have hcR : -(1 / (4 * σ ^ 2)) * u ^ 2 = -(2 * c2) * u ^ 2 := by
      dsimp [c2]
      field_simp [hσ.ne']
      ring
    have habsorb' : (R + |u|) * Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2) ≤
        (2 * (R + 1) * (1 + 1 / c2)) * Real.exp (-c2 * u ^ 2) := by
      rw [hcR]
      exact habsorb
    calc
      ‖κ (z - (u : ℂ))‖ * (‖z - (u : ℂ)‖ / σ ^ 2)
          ≤ ‖κ (z - (u : ℂ))‖ * ((R + |u|) / σ ^ 2) := by
            gcongr
      _ ≤ (‖c‖ * Real.exp (R ^ 2 / σ ^ 2) *
            Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2)) * ((R + |u|) / σ ^ 2) := by
            gcongr
      _ = (‖c‖ * Real.exp (R ^ 2 / σ ^ 2)) / σ ^ 2 *
            ((R + |u|) * Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2)) := by
            ring
      _ ≤ (‖c‖ * Real.exp (R ^ 2 / σ ^ 2)) / σ ^ 2 *
            ((2 * (R + 1) * (1 + 1 / c2)) * Real.exp (-c2 * u ^ 2)) := by
            exact mul_le_mul_of_nonneg_left habsorb' (by positivity)
      _ = ((‖c‖ * Real.exp (R ^ 2 / σ ^ 2)) *
            (2 * (R + 1) * (1 + 1 / c2)) / σ ^ 2) *
            Real.exp (-c2 * u ^ 2) := by
            field_simp [hσ.ne']
  let A : ℝ → ℝ := fun R => ‖c‖ * Real.exp (R ^ 2 / σ ^ 2)
  let B : ℝ → ℝ := fun R =>
    A R * (2 * (R + 1) * (1 + 1 / c2)) / σ ^ 2
  let Cf : ℝ → ℝ := fun R => A R + B R
  have hA_nonneg : ∀ R, 0 ≤ A R := by
    intro R
    dsimp [A]
    positivity
  have hB_nonneg : ∀ R, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    dsimp [B]
    have hA := hA_nonneg R
    positivity
  have hCf_nonneg : ∀ R, 0 ≤ R → 0 ≤ Cf R := by
    intro R hR
    dsimp [Cf]
    linarith [hA_nonneg R, hB_nonneg R hR]
  have h_kernel_le : ∀ (R : ℝ), 0 ≤ R → ∀ (z : Fin d → ℂ) (j : Fin d) (u : ℝ),
      ‖z‖ ≤ R → ‖κ (z j - (u : ℂ))‖ ≤ Cf R * Real.exp (-c2 * u ^ 2) := by
    intro R hR z j u hzR
    have hzjR : ‖z j‖ ≤ R := le_trans (norm_le_pi_norm z j) hzR
    have hzre : |(z j).re| ≤ R := le_trans (Complex.abs_re_le_norm (z j)) hzjR
    have hzim : |(z j).im| ≤ R := le_trans (Complex.abs_im_le_norm (z j)) hzjR
    have hk := hκ_norm R hR (z j) u hzre hzim
    have hcR : -(1 / (4 * σ ^ 2)) * u ^ 2 = -(2 * c2) * u ^ 2 := by
      dsimp [c2]
      field_simp [hσ.ne']
      ring
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hexp_le : Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2) ≤
        Real.exp (-c2 * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [hcR]
      have : 0 ≤ c2 * u ^ 2 := mul_nonneg hc2.le hu2
      linarith
    calc
      ‖κ (z j - (u : ℂ))‖
          ≤ A R * Real.exp (-(1 / (4 * σ ^ 2)) * u ^ 2) := by
            simpa [A] using hk
      _ ≤ A R * Real.exp (-c2 * u ^ 2) := by
            exact mul_le_mul_of_nonneg_left hexp_le (hA_nonneg R)
      _ ≤ Cf R * Real.exp (-c2 * u ^ 2) := by
            have hAB : A R ≤ Cf R := by
              dsimp [Cf]
              linarith [hB_nonneg R hR]
            exact mul_le_mul_of_nonneg_right hAB (Real.exp_nonneg _)
  have h_kernel_deriv_le : ∀ (R : ℝ), 0 ≤ R →
      ∀ (z : Fin d → ℂ) (j : Fin d) (u : ℝ),
      ‖z‖ ≤ R →
      ‖κ (z j - (u : ℂ)) * (-(z j - (u : ℂ)) / (σ : ℂ) ^ 2)‖ ≤
        Cf R * Real.exp (-c2 * u ^ 2) := by
    intro R hR z j u hzR
    have hzjR : ‖z j‖ ≤ R := le_trans (norm_le_pi_norm z j) hzR
    have hk := hκ_deriv_norm R hR (z j) u hzjR
    have hBC : B R ≤ Cf R := by
      dsimp [Cf]
      linarith [hA_nonneg R]
    calc
      ‖κ (z j - (u : ℂ)) * (-(z j - (u : ℂ)) / (σ : ℂ) ^ 2)‖
          ≤ B R * Real.exp (-c2 * u ^ 2) := by
            simpa [B, A] using hk
      _ ≤ Cf R * Real.exp (-c2 * u ^ 2) := by
            exact mul_le_mul_of_nonneg_right hBC (Real.exp_nonneg _)
  let F : (Fin d → ℂ) → (Fin d → ℝ) → ℂ := fun z u =>
    (h u : ℂ) * ∏ j : Fin d, κ (z j - (u j : ℂ))
  let DF : (Fin d → ℂ) → (Fin d → ℝ) → ((Fin d → ℂ) →L[ℂ] ℂ) := fun z u =>
    (h u : ℂ) •
      (∑ j : Fin d,
        (∏ k ∈ Finset.univ.erase j, κ (z k - (u k : ℂ))) •
          ((κ (z j - (u j : ℂ)) * (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)) •
            ContinuousLinearMap.proj j))
  let DF0 : (Fin d → ℂ) → (Fin d → ℝ) → ((Fin d → ℂ) →L[ℂ] ℂ) := fun z u =>
    ∑ j : Fin d,
      (∏ k ∈ Finset.univ.erase j, κ (z k - (u k : ℂ))) •
        ((κ (z j - (u j : ℂ)) * (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)) •
          ContinuousLinearMap.proj j)
  have hκ_cont : Continuous κ := by
    refine continuous_iff_continuousAt.mpr ?_
    intro w
    exact (hκ_deriv w).differentiableAt.continuousAt
  have hFprod_cont : ∀ z : Fin d → ℂ,
      Continuous (fun u : Fin d → ℝ =>
        ∏ j : Fin d, κ (z j - (u j : ℂ))) := by
    intro z
    have hterm : ∀ j : Fin d, Continuous (fun u : Fin d → ℝ =>
        κ (z j - (u j : ℂ))) := by
      intro j
      exact hκ_cont.comp (by fun_prop)
    simpa using continuous_finset_prod (Finset.univ : Finset (Fin d))
      (fun j _ => hterm j)
  have hF_bound : ∀ (R : ℝ), 0 ≤ R → ∀ (z : Fin d → ℂ), ‖z‖ ≤ R →
      ∀ u : Fin d → ℝ,
      ‖F z u‖ ≤ M * (Cf R) ^ d * ∏ j : Fin d, Real.exp (-c2 * (u j) ^ 2) := by
    intro R hR z hzR u
    have hnorm_eq : ‖F z u‖ =
        |h u| * ∏ j : Fin d, ‖κ (z j - (u j : ℂ))‖ := by
      dsimp [F]
      rw [norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    have hprod_le : (∏ j : Fin d, ‖κ (z j - (u j : ℂ))‖) ≤
        ∏ j : Fin d, (Cf R * Real.exp (-c2 * (u j) ^ 2)) := by
      apply Finset.prod_le_prod
      · intro j _
        exact norm_nonneg _
      · intro j _
        exact h_kernel_le R hR z j (u j) hzR
    have hprodconst : (∏ j : Fin d, (Cf R * Real.exp (-c2 * (u j) ^ 2))) =
        (Cf R) ^ d * ∏ j : Fin d, Real.exp (-c2 * (u j) ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp
    have hmul := mul_le_mul (hbdd u) hprod_le
      (Finset.prod_nonneg (fun j _ => norm_nonneg _)) hM
    refine le_trans hmul ?_
    rw [hprodconst]
    apply le_of_eq
    ring
  have hF_integrable : ∀ z : Fin d → ℂ,
      Integrable (fun u : Fin d → ℝ => F z u)
        (volume : Measure (Fin d → ℝ)) := by
    intro z
    let R : ℝ := ‖z‖
    have hR : 0 ≤ R := norm_nonneg z
    have hzR : ‖z‖ ≤ R := le_rfl
    have hbound_int : Integrable (fun u : Fin d → ℝ =>
        M * (Cf R) ^ d * ∏ j : Fin d, Real.exp (-c2 * (u j) ^ 2))
        (volume : Measure (Fin d → ℝ)) := by
      exact (h_gauss c2 hc2).const_mul (M * (Cf R) ^ d)
    have hcast_ae : AEMeasurable (fun u : Fin d → ℝ => (h u : ℂ))
        (volume : Measure (Fin d → ℝ)) :=
      Complex.measurable_ofReal.comp_aemeasurable hmeas
    have hprod_ae : AEMeasurable (fun u : Fin d → ℝ =>
        ∏ j : Fin d, κ (z j - (u j : ℂ)))
        (volume : Measure (Fin d → ℝ)) :=
      (hFprod_cont z).aemeasurable
    have hF_ae : AEStronglyMeasurable (fun u : Fin d → ℝ => F z u)
        (volume : Measure (Fin d → ℝ)) := by
      dsimp [F]
      exact (hcast_ae.mul hprod_ae).aestronglyMeasurable
    exact hbound_int.mono' hF_ae
      (Filter.Eventually.of_forall (fun u => hF_bound R hR z hzR u))
  have hF_hasFDerivAt : ∀ (z : Fin d → ℂ) (u : Fin d → ℝ),
      HasFDerivAt (fun x : Fin d → ℂ => F x u) (DF z u) z := by
    intro z u
    let Pj : Fin d → ((Fin d → ℂ) →L[ℂ] ℂ) := fun j =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j
    have hgj : ∀ j : Fin d,
        HasFDerivAt (fun x : Fin d → ℂ => κ (x j - (u j : ℂ)))
          ((κ (z j - (u j : ℂ)) *
              (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)) • Pj j) z := by
      intro j
      have hcoord : HasFDerivAt (fun x : Fin d → ℂ => x j) (Pj j) z := by
        simpa [Pj] using hasFDerivAt_apply (𝕜 := ℂ) j z
      have hsub : HasFDerivAt (fun x : Fin d → ℂ => x j - (u j : ℂ))
          (Pj j) z := by
        simpa using hcoord.sub_const (u j : ℂ)
      have hcomp := (hκ_deriv (z j - (u j : ℂ))).comp_hasFDerivAt z hsub
      simpa [Function.comp] using hcomp
    have hprod : HasFDerivAt
        (fun x : Fin d → ℂ => ∏ j : Fin d, κ (x j - (u j : ℂ)))
        (∑ j : Fin d,
          (∏ k ∈ Finset.univ.erase j, κ (z k - (u k : ℂ))) •
            ((κ (z j - (u j : ℂ)) *
                (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)) • Pj j)) z := by
      have h := HasFDerivAt.finset_prod (u := Finset.univ)
        (g := fun j : Fin d => fun x : Fin d → ℂ => κ (x j - (u j : ℂ)))
        (g' := fun j : Fin d =>
          (κ (z j - (u j : ℂ)) *
              (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)) • Pj j)
        (x := z) (fun j _ => hgj j)
      simpa using h
    have hmul := hprod.const_mul (h u : ℂ)
    dsimp [DF]
    simpa [Pj] using hmul
  have hDF_bound : ∀ (R : ℝ), 0 ≤ R → ∀ (z : Fin d → ℂ), ‖z‖ ≤ R →
      ∀ u : Fin d → ℝ,
      ‖DF z u‖ ≤
        ((d : ℝ) * M * (Cf R + 1) ^ d *
          ∏ j : Fin d, Real.exp (-c2 * (u j) ^ 2)) := by
    intro R hR z hzR u
    let Prod : ℝ := ∏ j : Fin d, Real.exp (-c2 * (u j) ^ 2)
    let Ck : ℝ := Cf R + 1
    have hCk_nonneg : 0 ≤ Ck := by
      dsimp [Ck]
      linarith [hCf_nonneg R hR]
    have hProd_nonneg : 0 ≤ Prod := by
      dsimp [Prod]
      exact Finset.prod_nonneg (fun j _ => Real.exp_nonneg _)
    let L : Fin d → ((Fin d → ℂ) →L[ℂ] ℂ) := fun j =>
      (∏ k ∈ Finset.univ.erase j, κ (z k - (u k : ℂ))) •
        ((κ (z j - (u j : ℂ)) *
            (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)
    have hA_bound : ∀ j : Fin d,
        ‖∏ k ∈ Finset.univ.erase j, κ (z k - (u k : ℂ))‖ ≤
          Ck ^ (d - 1) *
            ∏ k ∈ Finset.univ.erase j, Real.exp (-c2 * (u k) ^ 2) := by
      intro j
      rw [norm_prod]
      have hle : (∏ k ∈ Finset.univ.erase j,
            ‖κ (z k - (u k : ℂ))‖) ≤
          ∏ k ∈ Finset.univ.erase j, (Ck * Real.exp (-c2 * (u k) ^ 2)) := by
        apply Finset.prod_le_prod
        · intro k _
          exact norm_nonneg _
        · intro k _
          have hk := h_kernel_le R hR z k (u k) hzR
          calc
            ‖κ (z k - (u k : ℂ))‖ ≤
                Cf R * Real.exp (-c2 * (u k) ^ 2) := hk
            _ ≤ Ck * Real.exp (-c2 * (u k) ^ 2) := by
                dsimp [Ck]
                exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      refine le_trans hle ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      have hcard : (Finset.univ.erase j).card = d - 1 := by simp
      rw [hcard]
    have hB_bound : ∀ j : Fin d,
        ‖κ (z j - (u j : ℂ)) * (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)‖ ≤
          Ck * Real.exp (-c2 * (u j) ^ 2) := by
      intro j
      have hk := h_kernel_deriv_le R hR z j (u j) hzR
      calc
        ‖κ (z j - (u j : ℂ)) * (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)‖
            ≤ Cf R * Real.exp (-c2 * (u j) ^ 2) := hk
        _ ≤ Ck * Real.exp (-c2 * (u j) ^ 2) := by
            dsimp [Ck]
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    have hL_bound : ∀ (v : Fin d → ℂ) (j : Fin d),
        ‖(L j) v‖ ≤ Ck ^ d * Prod * ‖v‖ := by
      intro v j
      have hvj : ‖v j‖ ≤ ‖v‖ := norm_le_pi_norm v j
      have happly : (L j) v =
          (∏ k ∈ Finset.univ.erase j, κ (z k - (u k : ℂ))) *
            ((κ (z j - (u j : ℂ)) *
                (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)) * v j) := by
        dsimp [L]
      rw [happly, norm_mul, norm_mul]
      have hBv : ‖κ (z j - (u j : ℂ)) *
              (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)‖ * ‖v j‖ ≤
          (Ck * Real.exp (-c2 * (u j) ^ 2)) * ‖v‖ := by
        exact mul_le_mul (hB_bound j) hvj (norm_nonneg _)
          (mul_nonneg hCk_nonneg (Real.exp_nonneg _))
      have hABv : ‖∏ k ∈ Finset.univ.erase j, κ (z k - (u k : ℂ))‖ *
            (‖κ (z j - (u j : ℂ)) *
                (-(z j - (u j : ℂ)) / (σ : ℂ) ^ 2)‖ * ‖v j‖) ≤
          (Ck ^ (d - 1) *
              ∏ k ∈ Finset.univ.erase j, Real.exp (-c2 * (u k) ^ 2)) *
            ((Ck * Real.exp (-c2 * (u j) ^ 2)) * ‖v‖) := by
        exact mul_le_mul (hA_bound j) hBv
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (pow_nonneg hCk_nonneg _)
            (Finset.prod_nonneg (fun k _ => Real.exp_nonneg _)))
      refine le_trans hABv ?_
      have hpow : Ck ^ (d - 1) * Ck = Ck ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      have hprodj : (∏ k ∈ Finset.univ.erase j,
            Real.exp (-c2 * (u k) ^ 2)) * Real.exp (-c2 * (u j) ^ 2) = Prod := by
        dsimp [Prod]
        rw [mul_comm]
        exact Finset.mul_prod_erase Finset.univ
          (fun k : Fin d => Real.exp (-c2 * (u k) ^ 2)) (Finset.mem_univ j)
      have hrearr :
          (Ck ^ (d - 1) *
              ∏ k ∈ Finset.univ.erase j, Real.exp (-c2 * (u k) ^ 2)) *
            ((Ck * Real.exp (-c2 * (u j) ^ 2)) * ‖v‖) =
          Ck ^ d * Prod * ‖v‖ := by
        calc
          (Ck ^ (d - 1) *
                ∏ k ∈ Finset.univ.erase j, Real.exp (-c2 * (u k) ^ 2)) *
              ((Ck * Real.exp (-c2 * (u j) ^ 2)) * ‖v‖)
              = (Ck ^ (d - 1) * Ck) *
                  ((∏ k ∈ Finset.univ.erase j, Real.exp (-c2 * (u k) ^ 2)) *
                    Real.exp (-c2 * (u j) ^ 2)) * ‖v‖ := by ring
          _ = Ck ^ d * Prod * ‖v‖ := by rw [hpow, hprodj]
      exact le_of_eq hrearr
    have hsum_v : ∀ v : Fin d → ℂ,
        ‖(∑ j : Fin d, L j) v‖ ≤ ((d : ℝ) * Ck ^ d * Prod) * ‖v‖ := by
      intro v
      calc
        ‖(∑ j : Fin d, L j) v‖ = ‖∑ j : Fin d, (L j) v‖ := by
          simp [ContinuousLinearMap.sum_apply]
        _ ≤ ∑ j : Fin d, ‖(L j) v‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, (Ck ^ d * Prod * ‖v‖) := by
          exact Finset.sum_le_sum (fun j _ => hL_bound v j)
        _ = ((d : ℝ) * Ck ^ d * Prod) * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ]
          simp
          ring
    have hcoeff_nonneg : 0 ≤
        (d : ℝ) * M * Ck ^ d * Prod := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM) (pow_nonneg hCk_nonneg d))
        hProd_nonneg
    have hpoint : ∀ v : Fin d → ℂ,
        ‖(DF z u) v‖ ≤ ((d : ℝ) * M * Ck ^ d * Prod) * ‖v‖ := by
      intro v
      have hDF_apply : (DF z u) v = (h u : ℂ) • ((∑ j : Fin d, L j) v) := by
        dsimp [DF, L]
      calc
        ‖(DF z u) v‖ = |h u| * ‖(∑ j : Fin d, L j) v‖ := by
          rw [hDF_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ M * (((d : ℝ) * Ck ^ d * Prod) * ‖v‖) := by
          exact mul_le_mul (hbdd u) (hsum_v v) (norm_nonneg _) hM
        _ = ((d : ℝ) * M * Ck ^ d * Prod) * ‖v‖ := by ring
    exact ContinuousLinearMap.opNorm_le_bound (DF z u) hcoeff_nonneg hpoint
  have hDF0_cont : ∀ z : Fin d → ℂ, Continuous (fun u : Fin d → ℝ => DF0 z u) := by
    intro z
    dsimp [DF0]
    fun_prop
  have hDF_ae : ∀ z : Fin d → ℂ,
      AEStronglyMeasurable (fun u : Fin d → ℝ => DF z u)
        (volume : Measure (Fin d → ℝ)) := by
    intro z
    have hcast_ae : AEMeasurable (fun u : Fin d → ℝ => (h u : ℂ))
        (volume : Measure (Fin d → ℝ)) :=
      Complex.measurable_ofReal.comp_aemeasurable hmeas
    have hDF0_ae : AEMeasurable (fun u : Fin d → ℝ => DF0 z u)
        (volume : Measure (Fin d → ℝ)) :=
      (hDF0_cont z).aemeasurable
    have hsmul_ae : AEMeasurable
        (fun u : Fin d → ℝ => (h u : ℂ) • DF0 z u)
        (volume : Measure (Fin d → ℝ)) :=
      hcast_ae.smul hDF0_ae
    have hEq : (fun u : Fin d → ℝ => DF z u) =
        fun u : Fin d → ℝ => (h u : ℂ) • DF0 z u := by
      funext u
      dsimp [DF, DF0]
    rw [hEq]
    exact hsmul_ae.aestronglyMeasurable
  have hG_eq : G = fun z : Fin d → ℂ =>
      ∫ u : Fin d → ℝ, F z u ∂(volume : Measure (Fin d → ℝ)) := by
    rw [hG]
  constructor
  · intro z
    exact hF_integrable z
  · intro z0
    let R : ℝ := ‖z0‖ + 1
    have hR : 0 ≤ R := by
      dsimp [R]
      positivity
    let bound : (Fin d → ℝ) → ℝ := fun u =>
      (d : ℝ) * M * (Cf R + 1) ^ d *
        ∏ j : Fin d, Real.exp (-c2 * (u j) ^ 2)
    have hbound_int : Integrable bound
        (volume : Measure (Fin d → ℝ)) := by
      dsimp [bound]
      exact (h_gauss c2 hc2).const_mul ((d : ℝ) * M * (Cf R + 1) ^ d)
    have hF_event : ∀ᶠ x in nhds z0,
        AEStronglyMeasurable (fun u : Fin d → ℝ => F x u)
          (volume : Measure (Fin d → ℝ)) :=
      Filter.Eventually.of_forall (fun x => (hF_integrable x).aestronglyMeasurable)
    have hs : Metric.ball z0 (1 : ℝ) ∈ nhds z0 :=
      Metric.ball_mem_nhds z0 (by norm_num)
    have hderiv_event : ∀ᵐ u : Fin d → ℝ ∂(volume : Measure (Fin d → ℝ)),
        ∀ x ∈ Metric.ball z0 (1 : ℝ),
          HasFDerivAt (fun y : Fin d → ℂ => F y u) (DF x u) x :=
      Filter.Eventually.of_forall (fun u x _hx => hF_hasFDerivAt x u)
    have hbound_event : ∀ᵐ u : Fin d → ℝ ∂(volume : Measure (Fin d → ℝ)),
        ∀ x ∈ Metric.ball z0 (1 : ℝ), ‖DF x u‖ ≤ bound u := by
      apply Filter.Eventually.of_forall
      intro u x hx
      have hxnorm : ‖x - z0‖ < 1 := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp hx
      have hxR : ‖x‖ ≤ R := by
        calc
          ‖x‖ ≤ ‖x - z0‖ + ‖z0‖ := by
            simpa using norm_add_le (x - z0) z0
          _ ≤ 1 + ‖z0‖ := by linarith
          _ = R := by
            dsimp [R]
            ring
      simpa [bound] using hDF_bound R hR x hxR u
    have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure (Fin d → ℝ)))
      (𝕜 := ℂ)
      (E := ℂ)
      (H := Fin d → ℂ)
      (F := F)
      (F' := DF)
      (x₀ := z0)
      (bound := bound)
      (s := Metric.ball z0 (1 : ℝ))
      hs hF_event (hF_integrable z0) (hDF_ae z0) hbound_event hbound_int hderiv_event
    rw [hG_eq]
    exact hderiv.differentiableAt
  /- @proof-region region.target-node.session.7db0f02ef8504d95 end -/

end Statlib.Imported

