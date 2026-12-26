import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Statlib.StatFoundation.RandomVariable.Gaussian.Standard

namespace PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PairedDerivatives then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PairedDerivatives))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives in

set_option autoImplicit false in
theorem statopia_math_node_2867053863_ef645a13 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (hr : 1 ≤ r) (G : Ω → Support r)
    (hG_meas : Measurable G) (hG_gaussian : IsGaussian (Measure.map G P))
    (hG_mean : (∫ omega, G omega ∂P) = 0)
    (hG_cov : ∀ k l : Fin r,
      covariance (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) k)
        (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) l) P =
          (1 : Matrix (Fin r) (Fin r) ℝ) k l)
    (z : Support r) (f : Support r → ℝ) (hf : ContDiff ℝ 1 f)
    (hDeriv : Integrable (fun omega => fderiv ℝ f (G omega) z) P)
    (hProd : Integrable (fun omega => @inner ℝ (Support r) _ (G omega) z * f (G omega)) P),
    (∫ omega, fderiv ℝ f (G omega) z ∂P) =
      ∫ omega, @inner ℝ (Support r) _ (G omega) z * f (G omega) ∂P := by
  /- @proof-region region.external.207d0f91d54c8f5559c311c5e2d1db69 begin -/
  intro Ω _ P _ r hr G hG_meas hG_gaussian hG_mean hG_cov z f hf hDeriv hProd
  by_cases hz : z = 0
  · simp [hz]
  have oneDim (u u' : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (u' t) t)
      (hd : Integrable u' (gaussianReal 0 1))
      (hp : Integrable (fun t => t * u t) (gaussianReal 0 1)) :
      (∫ t, u' t ∂gaussianReal 0 1) = ∫ t, t * u t ∂gaussianReal 0 1 := by
    let v := gaussianPDFReal 0 1
    have hv (t : ℝ) : HasDerivAt v (-t * v t) t :=
      Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal t
    let w : ℝ → NNReal := fun t => (v t).toNNReal
    have hw : Measurable w := (measurable_gaussianPDF 0 1).ennreal_toNNReal
    have hμ : gaussianReal 0 1 = volume.withDensity (fun t => (w t : ENNReal)) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      rfl
    have hmul (g : ℝ → ℝ) : Integrable g (gaussianReal 0 1) ↔
        Integrable (fun t => v t * g t) volume := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
      simpa only [toReal_gaussianPDF, smul_eq_mul] using
        (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
          (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top) (g := g))
    have hu'v : Integrable (u' * v) volume := by
      simpa [Pi.mul_apply, mul_comm] using (hmul u').mp hd
    have hpu := (hmul (fun t => t * u t)).mp hp
    have huv' : Integrable (u * fun t => -t * v t) volume := by
      convert hpu.neg using 1
      ext t
      change u t * (-t * v t) = -(v t * (t * u t))
      ring
    have hc : Continuous (u * v) :=
      (continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt).mul
        (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
    have htail : IntegrableOn (u * v) (Set.Icc (-1 : ℝ) 1)ᶜ volume := by
      exact Integrable.mono hpu.integrableOn hc.aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem (measurableSet_Icc.compl : MeasurableSet (Set.Icc (-1 : ℝ) 1)ᶜ)] with t ht
        have ht' : 1 ≤ |t| := by
          by_contra! h
          exact ht ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        calc
          |u t| * |v t| = |v t| * (1 * |u t|) := by ring
          _ ≤ |v t| * (|t| * |u t|) := by gcongr)
    have huv : Integrable (u * v) volume := by
      have hcompact : IntegrableOn (u * v) (Set.Icc (-1 : ℝ) 1) volume := hc.integrableOn_Icc
      simpa [integrableOn_univ] using hcompact.union htail
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
    have hW (t : ℝ) : (w t : ℝ) = v t := by
      change ((gaussianPDF 0 1 t).toReal) = v t
      exact toReal_gaussianPDF t
    rw [hμ, integral_withDensity_eq_integral_smul hw, integral_withDensity_eq_integral_smul hw]
    simp only [NNReal.smul_def, hW, smul_eq_mul]
    have he (t : ℝ) : u t * (-t * v t) = -(v t * (t * u t)) := by ring
    simp_rw [he, integral_neg, mul_comm (u' _) (v _)] at hibp
    linarith
  let μ := Measure.map G P
  letI : IsGaussian μ := hG_gaussian
  have hD : Continuous (fun x : Support r => fderiv ℝ f x z) := by
    exact (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hF : Continuous (fun x : Support r => @inner ℝ (Support r) _ x z * f x) := by
    exact (continuous_id.inner continuous_const).mul hf.continuous
  have hDμ : Integrable (fun x : Support r => fderiv ℝ f x z) μ := by
    exact (integrable_map_measure hD.aestronglyMeasurable hG_meas.aemeasurable).2 hDeriv
  have hFμ : Integrable (fun x : Support r => @inner ℝ (Support r) _ x z * f x) μ := by
    exact (integrable_map_measure hF.aestronglyMeasurable hG_meas.aemeasurable).2 hProd
  rw [← integral_map hG_meas.aemeasurable hD.aestronglyMeasurable,
      ← integral_map hG_meas.aemeasurable hF.aestronglyMeasurable]
  change (∫ x, fderiv ℝ f x z ∂μ) = ∫ x, @inner ℝ (Support r) _ x z * f x ∂μ
  have hm : (∫ x : Support r, id x ∂μ) = 0 := by
    rw [integral_map hG_meas.aemeasurable continuous_id.aestronglyMeasurable]
    exact hG_mean
  have hL : MemLp (id : Support r → Support r) 2 μ := IsGaussian.memLp_id μ 2 (by simp)
  have hc (a b : Support r) : covarianceBilin μ a b = @inner ℝ (Support r) _ a b := by
    let B := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
    have hb (i : Fin r) : B i = EuclideanSpace.single i 1 :=
      EuclideanSpace.basisFun_apply _ _ _
    have hs (i j : Fin r) : covarianceBilin μ (B i) (B j) = inner ℝ (B i) (B j) := by
      rw [covarianceBilin_apply_eq_cov hL]
      have hm_i (k : Fin r) : Continuous (fun x : Support r => inner ℝ (B k) x) :=
        continuous_const.inner continuous_id
      have hmap := covariance_map_fun (μ := P) (hm_i i).aestronglyMeasurable
        (hm_i j).aestronglyMeasurable hG_meas.aemeasurable
      change covariance (fun x : Support r => inner ℝ (B i) x)
        (fun x : Support r => inner ℝ (B j) x) (Measure.map G P) = _
      rw [hmap]
      simpa [hb, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, Matrix.one_apply, eq_comm] using hG_cov i j
    let J : Support r →L[ℝ] Support r →L[ℝ] ℝ := innerSL ℝ
    have hB (i : Fin r) : covarianceBilin μ (B i) = J (B i) := by
      apply ContinuousLinearMap.coe_injective
      apply B.ext
      intro j
      exact hs i j
    have H : covarianceBilin μ = J := by
      apply ContinuousLinearMap.coe_injective
      apply B.ext
      exact hB
    rw [H]
    rfl
  let c : ℝ := ‖z‖
  have hcpos : 0 < c := norm_pos_iff.mpr hz
  let e : Support r := c⁻¹ • z
  have hz' : c • e = z := by
    rw [show e = c⁻¹ • z from rfl, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  have he : ‖e‖ = 1 := by
    rw [show e = c⁻¹ • z from rfl, norm_smul]
    change ‖c⁻¹‖ * c = 1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos), inv_mul_cancel₀ hcpos.ne']
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  let T : StrongDual ℝ (Support r) := innerSL ℝ e
  let Y : Support r →L[ℝ] Support r := ContinuousLinearMap.id ℝ _ - T.smulRight e
  let M := Y.prod T
  let ν := Measure.map Y μ
  have hY (x : Support r) : Y x = x - T x • e := rfl
  have hT (x : Support r) : T x = inner ℝ e x := rfl
  have hzT (x : Support r) : inner ℝ x z = c * T x := by
    rw [← hz', real_inner_smul_right, hT, real_inner_comm e x]
  have hmean (L : StrongDual ℝ (Support r)) : (∫ x, L x ∂μ) = 0 := by
    rw [show (∫ x, L x ∂μ) = L (∫ x, id x ∂μ) from
      L.integral_comp_comm (hL.integrable (by norm_num)), hm, map_zero]
  have hvar (a : Support r) : variance (innerSL ℝ a) μ = inner ℝ a a := by
    rw [← covariance_self (innerSL ℝ a).continuous.measurable.aemeasurable]
    exact (covarianceBilin_apply_eq_cov hL a a).symm.trans (hc a a)
  have hTlaw : Measure.map T μ = gaussianReal 0 1 := by
    have htvar : variance T μ = 1 := (hvar e).trans hee
    rw [IsGaussian.map_eq_gaussianReal T, hmean, htvar]
    norm_num
  have hchar (a : Support r) : charFunDual μ (innerSL ℝ a) =
      Complex.exp (-(↑(inner ℝ a a) : ℂ) / 2) := by
    rw [IsGaussian.charFunDual_eq_of_forall_strongDual_eq_zero hmean, hvar]
  have hsplit : Measure.map M μ = ν.prod (gaussianReal 0 1) := by
    letI : IsFiniteMeasure (Measure.map M μ) := Measure.isFiniteMeasure_map μ M
    letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ Y
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_map, charFunDual_prod, ← hTlaw]
    change charFunDual μ (L.comp M) =
      charFunDual (Measure.map Y μ) (L.comp (ContinuousLinearMap.inl ℝ (Support r) ℝ)) * _
    rw [charFunDual_map, charFunDual_map]
    let L₀ := L.comp (ContinuousLinearMap.inl ℝ (Support r) ℝ)
    let L₁ := L.comp (ContinuousLinearMap.inr ℝ (Support r) ℝ)
    let b := (InnerProductSpace.toDual ℝ (Support r)).symm L₀
    let d : ℝ := L₁ 1
    have hb' (x : Support r) : L₀ x = inner ℝ b x := by
      have h : (InnerProductSpace.toDual ℝ (Support r)) b = L₀ :=
        (InnerProductSpace.toDual ℝ (Support r)).apply_symm_apply L₀
      rw [← h, InnerProductSpace.toDual_apply_apply]
    have h₀ : L₀.comp Y = innerSL ℝ (Y b) := by
      apply ContinuousLinearMap.ext
      intro x
      change L₀ (Y x) = inner ℝ (Y b) x
      rw [hb', hY, hY, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hT, hT, real_inner_comm e b]
      ring
    have h₁ : L₁.comp T = innerSL ℝ (d • e) := by
      apply ContinuousLinearMap.ext
      intro x
      change L₁ (T x) = inner ℝ (d • e) x
      have H : L₁ (T x) = T x * d := by
        simpa [d, smul_eq_mul] using L₁.map_smul (T x) (1 : ℝ)
      rw [H, real_inner_smul_left, hT, mul_comm]
    have hsum : L.comp M = innerSL ℝ (Y b + d • e) := by
      apply ContinuousLinearMap.ext
      intro x
      change L (Y x, T x) = inner ℝ (Y b + d • e) x
      have hadd : L (Y x, T x) = L₀ (Y x) + L₁ (T x) := by
        change L (Y x, T x) = L (Y x, 0) + L (0, T x)
        rw [← map_add]
        congr 1
        simp
      rw [hadd, inner_add_left]
      exact congrArg₂ (· + ·) (congrFun (congrArg DFunLike.coe h₀) x)
        (congrFun (congrArg DFunLike.coe h₁) x)
    have horth : inner ℝ (Y b) e = 0 := by
      rw [hY, inner_sub_left, real_inner_smul_left, hT, hee, mul_one, real_inner_comm e b, sub_self]
    have hsq : inner ℝ (Y b + d • e) (Y b + d • e) =
        inner ℝ (Y b) (Y b) + inner ℝ (d • e) (d • e) := by
      simp only [inner_add_left, inner_add_right]
      have h₁' : inner ℝ (Y b) (d • e) = 0 := by rw [real_inner_smul_right, horth, mul_zero]
      have h₂' : inner ℝ (d • e) (Y b) = 0 := (real_inner_comm (Y b) (d • e)).trans h₁'
      rw [h₁', h₂', add_zero, zero_add]
    change charFunDual μ (L.comp M) =
      charFunDual μ (L₀.comp Y) * charFunDual μ (L₁.comp T)
    rw [hsum, h₀, h₁, hchar, hchar, hchar, ← Complex.exp_add, hsq]
    push_cast
    congr 1
    ring
  let A : Support r × ℝ → Support r := fun p => p.1 + p.2 • e
  have hA : Continuous A := continuous_fst.add (continuous_snd.smul continuous_const)
  have hAM (x : Support r) : A (M x) = x := by
    change Y x + T x • e = x
    rw [hY, sub_add_cancel]
  have hTA (y : Support r) (t : ℝ) : T (y + t • e) = T y + t := by
    rw [map_add, T.map_smul]
    simp [show T e = 1 from hee, smul_eq_mul]
  have hTY (x : Support r) : T (Y x) = 0 := by
    rw [hY, map_sub, T.map_smul]
    simp [show T e = 1 from hee, smul_eq_mul]
  have hzν : ∀ᵐ y ∂ν, T y = 0 :=
    (ae_map_iff Y.measurable.aemeasurable (measurableSet_eq_fun T.measurable measurable_const)).2
      (Filter.Eventually.of_forall hTY)
  let γ := gaussianReal 0 1
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ Y
  have hAlaw : Measure.map A (ν.prod γ) = μ := by
    change Measure.map A (ν.prod (gaussianReal 0 1)) = μ
    rw [← hsplit, Measure.map_map hA.measurable M.measurable]
    have hi : A ∘ M = id := funext hAM
    rw [hi, Measure.map_id]
  let D : Support r → ℝ := fun x => fderiv ℝ f x e
  let F : Support r → ℝ := fun x => T x * f x
  have hDc (x : Support r) : fderiv ℝ f x z = c * D x := by
    rw [← hz', ContinuousLinearMap.map_smul]
    rfl
  have hFc (x : Support r) : inner ℝ x z * f x = c * F x := by
    rw [hzT, mul_assoc]
  have hD0 : Integrable D μ := (hDμ.const_mul c⁻¹).congr (Filter.Eventually.of_forall fun x => by
    change c⁻¹ * fderiv ℝ f x z = D x
    rw [hDc, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul])
  have hF0 : Integrable F μ := (hFμ.const_mul c⁻¹).congr (Filter.Eventually.of_forall fun x => by
    change c⁻¹ * (inner ℝ x z * f x) = F x
    rw [hFc, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul])
  have hCD : Continuous D := (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hCF : Continuous F := T.continuous.mul hf.continuous
  have hDP : Integrable (D ∘ A) (ν.prod γ) :=
    (integrable_map_measure hCD.aestronglyMeasurable hA.measurable.aemeasurable).1 (hAlaw ▸ hD0)
  have hFP : Integrable (F ∘ A) (ν.prod γ) :=
    (integrable_map_measure hCF.aestronglyMeasurable hA.measurable.aemeasurable).1 (hAlaw ▸ hF0)
  simp_rw [hDc, hFc, integral_const_mul]
  congr 1
  rw [← hAlaw, integral_map hA.measurable.aemeasurable hCD.aestronglyMeasurable,
    integral_map hA.measurable.aemeasurable hCF.aestronglyMeasurable]
  change (∫ p, (D ∘ A) p ∂ν.prod γ) = ∫ p, (F ∘ A) p ∂ν.prod γ
  rw [integral_prod (D ∘ A) hDP, integral_prod (F ∘ A) hFP]
  apply integral_congr_ae
  filter_upwards [hzν, hDP.prod_right_ae, hFP.prod_right_ae] with y hy hd hp
  let u : ℝ → ℝ := fun t => f (y + t • e)
  have hFy (t : ℝ) : F (A (y, t)) = t * u t := by
    change T (y + t • e) * f (y + t • e) = t * f (y + t • e)
    rw [hTA, hy, zero_add]
  have hu (t : ℝ) : HasDerivAt u (D (A (y, t))) t := by
    let E : ℝ →L[ℝ] Support r := (ContinuousLinearMap.id ℝ ℝ).smulRight e
    have hx : HasDerivAt (fun s : ℝ => y + s • e) e t := by
      have hE : HasDerivAt (fun s : ℝ => s • e) e t := by
        have h1 : E 1 = e := by change (1 : ℝ) • e = e; simp
        simpa only [h1] using (E.hasDerivAt (x := t))
      exact hE.const_add y
    exact ((hf.differentiable (by decide)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hx
  change (∫ t, D (A (y, t)) ∂γ) = ∫ t, F (A (y, t)) ∂γ
  simp_rw [hFy]
  apply oneDim u _ hu hd
  exact hp.congr (Filter.Eventually.of_forall hFy)
  /- @proof-region region.external.207d0f91d54c8f5559c311c5e2d1db69 end -/

end

end Statlib.Imported

