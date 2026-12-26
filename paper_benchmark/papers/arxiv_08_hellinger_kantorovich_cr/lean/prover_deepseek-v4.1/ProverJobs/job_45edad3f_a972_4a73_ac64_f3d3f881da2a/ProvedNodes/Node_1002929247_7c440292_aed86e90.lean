import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3037098411_d04beb23_b92e156a
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_896502892_b413c867_68e79352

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
theorem hk_score_centering_7c440292 : ∀ (d : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace d))
    (ψ : ℝ → DataSpace d → ℝ)
    (ψtilde : ℝ → DataSpace d → ℝ)
    (hprob : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ t))
    (hsecond : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable euclidNormSq (μ t))
    (hrep : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (ψtilde t) ∧ ψ t =ᵐ[μ t] ψtilde t ∧
        Integrable (fun x : DataSpace d =>
          lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t))
    (henergy : Integrable
      (fun t : ℝ => ∫ x, (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hweak : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x, f x ∂(μ t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x, f x ∂(μ s))
          ((1 - lam) * (∫ x, gradInner f (ψtilde t) x ∂(μ t)) +
            lam * (∫ x, f x * ψ t x ∂(μ t))) t),
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫ x, ψ t x ∂(μ t) = 0 := by
  /- @proof-region region.target-node.session.0946dc295bdcda25 begin -/
  intro d lam hlam_pos hlam_le μ ψ ψtilde hμ_prob hμ_mom hrep hweighted_int hweak
  have h_one_sub_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
  obtain ⟨Cχ, χ, hCχ, hχ_smooth, hχ_bounds, hχ_tendsto, hχ_grad⟩ :=
    smooth_radial_cutoff_sequence_d04beb23 d
  have gradSq_nonneg : ∀ (f : DataSpace d → ℝ) (x : DataSpace d), 0 ≤ gradSq f x := by
    intro f x
    unfold gradSq
    exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv f x a))
  have abs_gradInner_le : ∀ (f g : DataSpace d → ℝ) (x : DataSpace d),
      |gradInner f g x| ≤ (gradSq f x + gradSq g x) / 2 := by
    intro f g x
    unfold gradInner gradSq
    calc
      |∑ a : Fin d, pderiv f x a * pderiv g x a|
          ≤ ∑ a : Fin d, |pderiv f x a * pderiv g x a| :=
              Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin d, |pderiv f x a| * |pderiv g x a| := by simp [abs_mul]
      _ ≤ ∑ a : Fin d, ((pderiv f x a) ^ 2 + (pderiv g x a) ^ 2) / 2 := by
        refine Finset.sum_le_sum ?_
        intro a _
        have h1 := sq_abs (pderiv f x a)
        have h2 := sq_abs (pderiv g x a)
        nlinarith [sq_nonneg (|pderiv f x a| - |pderiv g x a|), h1, h2]
      _ = ((∑ a : Fin d, (pderiv f x a) ^ 2) +
            ∑ a : Fin d, (pderiv g x a) ^ 2) / 2 := by
        rw [← Finset.sum_div, ← Finset.sum_add_distrib]
  have abs_gradInner_le_weighted : ∀ (f g : DataSpace d → ℝ) (x : DataSpace d)
      (r : ℝ), 0 < r →
      |gradInner f g x| ≤
        (r ^ 2 * gradSq f x + (r⁻¹) ^ 2 * gradSq g x) / 2 := by
    intro f g x r hr
    unfold gradInner gradSq
    calc
      |∑ a : Fin d, pderiv f x a * pderiv g x a|
          ≤ ∑ a : Fin d, |pderiv f x a * pderiv g x a| :=
              Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin d, |pderiv f x a| * |pderiv g x a| := by simp [abs_mul]
      _ ≤ ∑ a : Fin d,
            (r ^ 2 * (pderiv f x a) ^ 2 + (r⁻¹) ^ 2 * (pderiv g x a) ^ 2) / 2 := by
        refine Finset.sum_le_sum ?_
        intro a _
        let u := pderiv f x a
        let v := pderiv g x a
        have h1 := sq_nonneg (r * |u| - r⁻¹ * |v|)
        have h2 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
        have hsq : (r * |u| - r⁻¹ * |v|) ^ 2 =
            r ^ 2 * u ^ 2 + (r⁻¹) ^ 2 * v ^ 2 - 2 * (|u| * |v|) := by
          have huu : |u| ^ 2 = u ^ 2 := sq_abs u
          have hvv : |v| ^ 2 = v ^ 2 := sq_abs v
          calc
            (r * |u| - r⁻¹ * |v|) ^ 2
                = r ^ 2 * |u| ^ 2 - 2 * (r * r⁻¹) * (|u| * |v|) +
                    (r⁻¹) ^ 2 * |v| ^ 2 := by ring
            _ = r ^ 2 * u ^ 2 + (r⁻¹) ^ 2 * v ^ 2 - 2 * (|u| * |v|) := by
                rw [h2, huu, hvv]
                ring
        nlinarith
      _ = (r ^ 2 * (∑ a : Fin d, (pderiv f x a) ^ 2) +
            (r⁻¹) ^ 2 * (∑ a : Fin d, (pderiv g x a) ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have abs_le_half_add_sq : ∀ z : ℝ, |z| ≤ (1 + z ^ 2) / 2 := by
    intro z
    nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  let F : ℕ → ℝ → ℝ := fun n t => ∫ x : DataSpace d, χ n x ∂(μ t)
  let D : ℕ → ℝ → ℝ := fun n t =>
    (1 - lam) * (∫ x : DataSpace d, gradInner (χ n) (ψtilde t) x ∂(μ t)) +
    lam * (∫ x : DataSpace d, χ n x * ψ t x ∂(μ t))
  let B0 : ℝ → ℝ := fun t => ∫ x : DataSpace d, ψ t x ∂(μ t)
  have hF_ac : ∀ n : ℕ, AbsolutelyContinuousOnInterval (F n) 0 1 := by
    intro n
    exact (hweak (χ n) (hχ_smooth n)).1
  have hD_deriv : ∀ n : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (F n) (D n t) t := by
    intro n
    exact (hweak (χ n) (hχ_smooth n)).2
  have hD_meas : ∀ n : ℕ,
      AEStronglyMeasurable (D n) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    intro n
    have hII := (hF_ac n).intervalIntegrable_deriv
    have hMesDeriv : AEStronglyMeasurable (deriv (F n))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have hIoc : AEStronglyMeasurable (deriv (F n))
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) := hII.aestronglyMeasurable
      rwa [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc] at hIoc
    refine hMesDeriv.congr ?_
    filter_upwards [hD_deriv n] with t ht
    exact ht.deriv
  have hD_eq_deriv : ∀ n : ℕ,
      (deriv (F n)) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) 1)] D n := by
    intro n
    have h := hD_deriv n
    have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by simp
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      ← huIoc] at h
    filter_upwards [h] with t ht
    exact ht.deriv
  have hD_iint : ∀ n : ℕ, IntervalIntegrable (D n) volume 0 1 := by
    intro n
    exact ((hF_ac n).intervalIntegrable_deriv).congr_ae (hD_eq_deriv n)
  let G : ℕ → ℝ → ℝ := fun n u => ∫ t in (0 : ℝ)..u, D n t
  have hG_ac : ∀ n : ℕ, AbsolutelyContinuousOnInterval (G n) 0 1 := by
    intro n
    simpa [G] using
      (hD_iint n).absolutelyContinuousOnInterval_intervalIntegral
        (by norm_num : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1)
  have hD_interval : ∀ (n : ℕ) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      (∫ t in (0 : ℝ)..u, D n t) = F n u - F n 0 := by
    intro n u hu
    have hsub : Set.uIcc (0 : ℝ) u ⊆ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro x hx
      exact ⟨hx.1, hx.2.trans hu.2⟩
    have hACu : AbsolutelyContinuousOnInterval (F n) 0 u := (hF_ac n).mono hsub
    have hchild := absolutely_continuous_integral_deriv_eq_sub_b413c867
      (F n) 0 u hu.1 hACu
    have hAE : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) u → deriv (F n) t = D n t := by
      have h := hD_deriv n
      have hIcc_meas : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
      rw [MeasureTheory.ae_restrict_iff' hIcc_meas] at h
      filter_upwards [h] with t ht htu
      have htu' : t ∈ Set.Ioc (0 : ℝ) u := by
        simpa [Set.uIoc_of_le hu.1] using htu
      have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt htu'.1, htu'.2.trans hu.2⟩
      exact (ht htI).deriv
    have hcongr : (∫ t in (0 : ℝ)..u, deriv (F n) t) =
        ∫ t in (0 : ℝ)..u, D n t := intervalIntegral.integral_congr_ae hAE
    exact hcongr.symm.trans hchild.2.2
  let E : ℝ → ℝ := fun t =>
    ∫ x : DataSpace d, (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t)
  have hE_int : Integrable E (volume.restrict (Set.Icc (0 : ℝ) 1)) := hweighted_int
  have hterm_int : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) ∧
      Integrable (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) := by
    filter_upwards [hrep, MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht htI
    rcases ht with ⟨hLL, hψeq, hIntW⟩
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
    have hψcont : Continuous (ψtilde t) := hLL.continuous
    have hmeasLam : AEStronglyMeasurable
        (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) :=
      (continuous_const.mul (hψcont.pow 2)).aestronglyMeasurable
    have hIntLam : Integrable (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) := by
      refine hIntW.mono' hmeasLam ?_
      filter_upwards with x
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hlam_pos.le (sq_nonneg (ψtilde t x)))]
      have hg : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
        mul_nonneg h_one_sub_nonneg (gradSq_nonneg _ _)
      nlinarith
    have hmeasG : AEStronglyMeasurable
        (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) := by
      have hsub := hIntW.aestronglyMeasurable.sub hmeasLam
      refine hsub.congr ?_
      filter_upwards with x
      simp only [Pi.sub_apply]
      ring
    have hIntG : Integrable (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) := by
      refine hIntW.mono' hmeasG ?_
      filter_upwards with x
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg h_one_sub_nonneg (gradSq_nonneg _ _))]
      have hg : 0 ≤ lam * (ψtilde t x) ^ 2 :=
        mul_nonneg hlam_pos.le (sq_nonneg (ψtilde t x))
      nlinarith
    exact ⟨hIntLam, hIntG⟩
  have hχ_gradSq_cont : ∀ n : ℕ, Continuous (fun x : DataSpace d => gradSq (χ n) x) := by
    intro n
    have hfd : Continuous (fderiv ℝ (χ n)) :=
      (hχ_smooth n).1.continuous_fderiv (by simp)
    unfold gradSq pderiv
    fun_prop
  have hgradχ_int_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ,
      Integrable (fun x : DataSpace d => gradSq (χ n) x) (μ t) ∧
      (∫ x : DataSpace d, gradSq (χ n) x ∂(μ t)) ≤ Cχ / ((n : ℝ) + 1) ^ 2 := by
    intro t ht n
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t ht
    have hInt : Integrable (fun x : DataSpace d => gradSq (χ n) x) (μ t) := by
      refine Integrable.of_bound (hχ_gradSq_cont n).aestronglyMeasurable
        (Cχ / ((n : ℝ) + 1) ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (gradSq_nonneg _ _)]
      exact hχ_grad n x
    have hConst : Integrable
        (fun _ : DataSpace d => Cχ / ((n : ℝ) + 1) ^ 2) (μ t) := integrable_const _
    have hle : (∫ x : DataSpace d, gradSq (χ n) x ∂(μ t)) ≤
        ∫ _x : DataSpace d, Cχ / ((n : ℝ) + 1) ^ 2 ∂(μ t) :=
      MeasureTheory.integral_mono_ae hInt hConst
        (by filter_upwards with x; exact hχ_grad n x)
    refine ⟨hInt, ?_⟩
    simpa [MeasureTheory.integral_const] using hle
  have hψ_int_bound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun x : DataSpace d => |ψtilde t x|) (μ t) ∧
      (∫ x : DataSpace d, |ψtilde t x| ∂(μ t)) ≤
        (1 / 2 : ℝ) + (1 / (2 * lam)) * E t := by
    filter_upwards [hrep, MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht htI
    rcases ht with ⟨hLL, hψeq, hIntW⟩
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
    have hψcont : Continuous (ψtilde t) := hLL.continuous
    let W : DataSpace d → ℝ := fun x =>
      lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x
    let B : DataSpace d → ℝ := fun x => (1 / (2 * lam)) * W x + (1 / 2 : ℝ)
    have hBint : Integrable B (μ t) := by
      have h1 : Integrable (fun x : DataSpace d => (1 / (2 * lam)) * W x) (μ t) :=
        hIntW.const_mul (1 / (2 * lam))
      have h2 : Integrable (fun _ : DataSpace d => (1 / 2 : ℝ)) (μ t) :=
        integrable_const _
      simpa [B] using h1.add h2
    have hmeasAbs : AEStronglyMeasurable
        (fun x : DataSpace d => |ψtilde t x|) (μ t) :=
      (continuous_abs.comp hψcont).aestronglyMeasurable
    have hpt : ∀ x : DataSpace d, |ψtilde t x| ≤ B x := by
      intro x
      have hbase := abs_le_half_add_sq (ψtilde t x)
      have hg : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
        mul_nonneg h_one_sub_nonneg (gradSq_nonneg _ _)
      have hWge : lam * (ψtilde t x) ^ 2 ≤ W x := by
        dsimp [W]
        linarith
      have hdiv : (ψtilde t x) ^ 2 ≤ W x / lam := by
        rw [le_div_iff₀ hlam_pos]
        nlinarith
      have hBeq : B x = (1 / 2 : ℝ) + (W x / lam) / 2 := by
        dsimp [B]
        field_simp [hlam_pos.ne']
        ring
      rw [hBeq]
      have hdiv2 : (W x / lam) / 2 = (W x / lam) * (1 / 2) := by ring
      nlinarith [hbase, hdiv]
    have hAbsInt : Integrable (fun x : DataSpace d => |ψtilde t x|) (μ t) :=
      hBint.mono' hmeasAbs (by
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_abs]
        exact hpt x)
    refine ⟨hAbsInt, ?_⟩
    calc
      (∫ x : DataSpace d, |ψtilde t x| ∂(μ t)) ≤ ∫ x : DataSpace d, B x ∂(μ t) :=
        MeasureTheory.integral_mono_ae hAbsInt hBint (by filter_upwards with x; exact hpt x)
      _ = (1 / 2 : ℝ) + (1 / (2 * lam)) * E t := by
        dsimp [B, W, E]
        rw [MeasureTheory.integral_add (hIntW.const_mul (1 / (2 * lam)))
          (integrable_const (1 / 2 : ℝ))]
        rw [MeasureTheory.integral_const_mul]
        simp [MeasureTheory.integral_const]
        ring
  have hgradψ_int_bound : 0 < 1 - lam →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) ∧
        (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) ≤
          (1 / (1 - lam)) * E t := by
    intro hsubpos
    filter_upwards [hrep, hterm_int, MeasureTheory.ae_restrict_mem measurableSet_Icc]
      with t ht hterm htI
    rcases ht with ⟨hLL, hψeq, hIntW⟩
    rcases hterm with ⟨_, hIntG⟩
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
    let W : DataSpace d → ℝ := fun x =>
      lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x
    have hGint : Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
      have h := hIntG.const_mul (1 / (1 - lam))
      refine h.congr ?_
      filter_upwards with x
      field_simp [hsubpos.ne']
    let B : DataSpace d → ℝ := fun x => (1 / (1 - lam)) * W x
    have hBint : Integrable B (μ t) := hIntW.const_mul (1 / (1 - lam))
    have hBeq : ∀ x : DataSpace d, B x = W x / (1 - lam) := by
      intro x
      dsimp [B]
      field_simp [hsubpos.ne']
    have hpt : ∀ x : DataSpace d, gradSq (ψtilde t) x ≤ B x := by
      intro x
      rw [hBeq x]
      rw [le_div_iff₀ hsubpos]
      have hWge : (1 - lam) * gradSq (ψtilde t) x ≤ W x := by
        dsimp [W]
        have hlam : 0 ≤ lam * (ψtilde t x) ^ 2 :=
          mul_nonneg hlam_pos.le (sq_nonneg (ψtilde t x))
        linarith
      nlinarith
    refine ⟨hGint, ?_⟩
    calc
      (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) ≤ ∫ x : DataSpace d, B x ∂(μ t) :=
        MeasureTheory.integral_mono_ae hGint hBint (by filter_upwards with x; exact hpt x)
      _ = (1 / (1 - lam)) * E t := by
        dsimp [B, W, E]
        exact MeasureTheory.integral_const_mul _ _
  have hB_limit : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto (fun n : ℕ => ∫ x : DataSpace d, χ n x * ψ t x ∂(μ t))
        atTop (nhds (B0 t)) := by
    filter_upwards [hψ_int_bound, hrep, MeasureTheory.ae_restrict_mem measurableSet_Icc]
      with t hAbs ht htI
    rcases ht with ⟨hLL, hψeq, hIntW⟩
    rcases hAbs with ⟨hAbsInt, _⟩
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
    have hψcont : Continuous (ψtilde t) := hLL.continuous
    have hAbsIntψ : Integrable (fun x : DataSpace d => |ψ t x|) (μ t) := by
      refine hAbsInt.congr ?_
      filter_upwards [hψeq] with x hx
      rw [hx]
    have hmeas_n : ∀ n : ℕ,
        AEStronglyMeasurable (fun x : DataSpace d => χ n x * ψ t x) (μ t) := by
      intro n
      have hcont : Continuous (fun x : DataSpace d => χ n x * ψtilde t x) :=
        ((hχ_smooth n).1.continuous).mul hψcont
      refine hcont.aestronglyMeasurable.congr ?_
      filter_upwards [hψeq] with x hx
      rw [hx]
    have hbound_n : ∀ n : ℕ,
        ∀ᵐ x ∂(μ t), ‖χ n x * ψ t x‖ ≤ |ψ t x| := by
      intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bounds n x).1]
      have hx := hχ_bounds n x
      have habs : 0 ≤ |ψ t x| := abs_nonneg _
      nlinarith
    have hptwise : ∀ᵐ x ∂(μ t),
        Tendsto (fun n : ℕ => χ n x * ψ t x) atTop (nhds (ψ t x)) := by
      filter_upwards with x
      simpa using (hχ_tendsto x).mul_const (ψ t x)
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μ t) (F := fun n x => χ n x * ψ t x) (f := fun x => ψ t x)
      (bound := fun x => |ψ t x|) hmeas_n hAbsIntψ hbound_n hptwise
    simpa [B0] using hlim
  let N : ℕ → ℕ := fun m => (m + 1) ^ 2
  have hN_tendsto : Tendsto N atTop atTop := by
    refine Filter.tendsto_atTop_mono (f := fun m : ℕ => m) ?_ Filter.tendsto_id
    intro m
    dsimp [N]
    have h : m + 1 ≤ (m + 1) ^ 2 := by nlinarith [Nat.succ_pos m]
    omega
  have hA_bound_general : 0 < 1 - lam →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ∀ (n : ℕ) (r : ℝ), 0 < r →
          |∫ x : DataSpace d, gradInner (χ n) (ψtilde t) x ∂(μ t)| ≤
            (r ^ 2 / 2) * (Cχ / ((n : ℝ) + 1) ^ 2) +
            ((r⁻¹) ^ 2 / 2) * ((1 / (1 - lam)) * E t) := by
    intro hsubpos
    filter_upwards [hrep, hgradψ_int_bound hsubpos,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht hgradψ htI
    rcases ht with ⟨hLL, hψeq, hIntW⟩
    rcases hgradψ with ⟨hGψint, hGψle⟩
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
    have hEnonneg : 0 ≤ E t := by
      have hzero : Integrable (fun _ : DataSpace d => (0 : ℝ)) (μ t) :=
        integrable_const (0 : ℝ)
      have hle : (∫ _x : DataSpace d, (0 : ℝ) ∂(μ t)) ≤ E t := by
        refine MeasureTheory.integral_mono_ae hzero hIntW ?_
        filter_upwards with x
        have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 :=
          mul_nonneg hlam_pos.le (sq_nonneg _)
        have h2 : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
          mul_nonneg h_one_sub_nonneg (gradSq_nonneg _ _)
        linarith
      simpa [E] using hle
    intro n r hr
    have hgradχ_n := hgradχ_int_le t htI n
    let f : DataSpace d → ℝ := fun x => gradInner (χ n) (ψtilde t) x
    let b : ℝ := (r ^ 2 / 2) * (Cχ / ((n : ℝ) + 1) ^ 2) +
      ((r⁻¹) ^ 2 / 2) * ((1 / (1 - lam)) * E t)
    have hb_nonneg : 0 ≤ b := by
      have hc1 : 0 ≤ r ^ 2 / 2 := by positivity
      have hc2 : 0 ≤ (r⁻¹) ^ 2 / 2 := by positivity
      have hb1 : 0 ≤ Cχ / ((n : ℝ) + 1) ^ 2 := by positivity
      have hb2 : 0 ≤ (1 / (1 - lam)) * E t :=
        mul_nonneg (by positivity) hEnonneg
      dsimp [b]
      nlinarith [mul_nonneg hc1 hb1, mul_nonneg hc2 hb2]
    by_cases hIntA : Integrable f (μ t)
    · have hIntAbs : Integrable (fun x => |f x|) (μ t) := by
        simpa [Real.norm_eq_abs] using hIntA.norm
      let rhs : DataSpace d → ℝ := fun x =>
        (r ^ 2 / 2) * gradSq (χ n) x + ((r⁻¹) ^ 2 / 2) * gradSq (ψtilde t) x
      have hIntRhs1 : Integrable
          (fun x : DataSpace d => (r ^ 2 / 2) * gradSq (χ n) x) (μ t) :=
        hgradχ_n.1.const_mul (r ^ 2 / 2)
      have hIntRhs2 : Integrable
          (fun x : DataSpace d => ((r⁻¹) ^ 2 / 2) * gradSq (ψtilde t) x) (μ t) :=
        hGψint.const_mul ((r⁻¹) ^ 2 / 2)
      have hIntRhs : Integrable rhs (μ t) := by
        dsimp [rhs]
        exact hIntRhs1.add hIntRhs2
      have hpoint : ∀ x : DataSpace d, |f x| ≤ rhs x := by
        intro x
        have habs := abs_gradInner_le_weighted (χ n) (ψtilde t) x r hr
        calc
          |f x| = |gradInner (χ n) (ψtilde t) x| := rfl
          _ ≤ (r ^ 2 * gradSq (χ n) x + (r⁻¹) ^ 2 * gradSq (ψtilde t) x) / 2 := habs
          _ = rhs x := by dsimp [rhs]; ring
      have h1 : |∫ x : DataSpace d, f x ∂(μ t)| ≤
          ∫ x : DataSpace d, |f x| ∂(μ t) := by
        simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm f
      have h2 : (∫ x : DataSpace d, |f x| ∂(μ t)) ≤
          ∫ x : DataSpace d, rhs x ∂(μ t) :=
        MeasureTheory.integral_mono_ae hIntAbs hIntRhs
          (by filter_upwards with x; exact hpoint x)
      have h3 : (∫ x : DataSpace d, rhs x ∂(μ t)) =
          (r ^ 2 / 2) * (∫ x : DataSpace d, gradSq (χ n) x ∂(μ t)) +
          ((r⁻¹) ^ 2 / 2) *
            (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
        dsimp [rhs]
        rw [MeasureTheory.integral_add hIntRhs1 hIntRhs2]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have h4 : (r ^ 2 / 2) * (∫ x : DataSpace d, gradSq (χ n) x ∂(μ t)) +
          ((r⁻¹) ^ 2 / 2) *
            (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) ≤ b := by
        have hc1 : 0 ≤ r ^ 2 / 2 := by positivity
        have hc2 : 0 ≤ (r⁻¹) ^ 2 / 2 := by positivity
        have m1 := mul_le_mul_of_nonneg_left hgradχ_n.2 hc1
        have m2 := mul_le_mul_of_nonneg_left hGψle hc2
        dsimp [b]
        nlinarith
      exact h1.trans (h2.trans (h3.trans_le h4))
    · have hzero : (∫ x : DataSpace d, f x ∂(μ t)) = 0 :=
        MeasureTheory.integral_undef hIntA
      rw [hzero, abs_zero]
      exact hb_nonneg
  have hA_tendsto_subseq : 0 < 1 - lam →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Tendsto (fun m : ℕ =>
          ∫ x : DataSpace d, gradInner (χ (N m)) (ψtilde t) x ∂(μ t))
          atTop (nhds 0) := by
    intro hsubpos
    filter_upwards [hA_bound_general hsubpos, hrep,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hAb ht htI
    rcases ht with ⟨hLL, hψeq, hIntW⟩
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
    have hEnonneg : 0 ≤ E t := by
      have hzero : Integrable (fun _ : DataSpace d => (0 : ℝ)) (μ t) :=
        integrable_const (0 : ℝ)
      have hle : (∫ _x : DataSpace d, (0 : ℝ) ∂(μ t)) ≤ E t := by
        refine MeasureTheory.integral_mono_ae hzero hIntW ?_
        filter_upwards with x
        have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 :=
          mul_nonneg hlam_pos.le (sq_nonneg _)
        have h2 : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
          mul_nonneg h_one_sub_nonneg (gradSq_nonneg _ _)
        linarith
      simpa [E] using hle
    let C0 : ℝ := Cχ / 2 + E t / (2 * (1 - lam))
    have hC0_nonneg : 0 ≤ C0 := by
      dsimp [C0]
      positivity
    let g : ℕ → ℝ := fun m => C0 / ((m : ℝ) + 1)
    have hlin_tend : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop := by
      refine Filter.tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ))
        (fun m => by linarith) ?_
      simpa using tendsto_natCast_atTop_atTop
    have hg_tend : Tendsto g atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop hlin_tend C0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Real.norm_eq_abs]
    refine squeeze_zero (fun m => abs_nonneg _) ?_ hg_tend
    intro m
    let r : ℝ := (m : ℝ) + 1
    let den : ℝ := (N m : ℝ) + 1
    have hrpos : 0 < r := by dsimp [r]; positivity
    have hrge1 : (1 : ℝ) ≤ r := by
      dsimp [r]
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hNcast : den = r ^ 2 + 1 := by
      dsimp [den, r, N]
      push_cast
      ring
    have hden_ge : r ^ 2 ≤ den := by rw [hNcast]; linarith
    have hden_sq_ge : (r ^ 2) ^ 2 ≤ den ^ 2 := by
      nlinarith [hden_ge, sq_nonneg (den - r ^ 2)]
    have hfrac : Cχ / den ^ 2 ≤ Cχ / (r ^ 2) ^ 2 := by
      gcongr
    have hterm1 : (r ^ 2 / 2) * (Cχ / den ^ 2) ≤ Cχ / (2 * r) := by
      calc
        (r ^ 2 / 2) * (Cχ / den ^ 2) ≤ (r ^ 2 / 2) * (Cχ / (r ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = Cχ / (2 * r ^ 2) := by
          field_simp [hrpos.ne']
        _ ≤ Cχ / (2 * r) := by
          field_simp [hrpos.ne']
          nlinarith [hCχ, hrge1, hrpos]
    have hterm2 : ((r⁻¹) ^ 2 / 2) * ((1 / (1 - lam)) * E t) ≤
        E t / (2 * (1 - lam) * r) := by
      field_simp [hrpos.ne', hsubpos.ne']
      nlinarith [hEnonneg, hrge1, hrpos]
    have hsum : (r ^ 2 / 2) * (Cχ / den ^ 2) +
        ((r⁻¹) ^ 2 / 2) * ((1 / (1 - lam)) * E t) ≤
        Cχ / (2 * r) + E t / (2 * (1 - lam) * r) :=
      add_le_add hterm1 hterm2
    have hEq : g m = Cχ / (2 * r) + E t / (2 * (1 - lam) * r) := by
      dsimp [g, C0, r]
      field_simp [hrpos.ne', hsubpos.ne']
    have hAbm := hAb (N m) r hrpos
    exact hAbm.trans (hsum.trans_eq hEq.symm)
  have hB_int_bound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ n : ℕ,
        |∫ x : DataSpace d, χ n x * ψ t x ∂(μ t)| ≤
          (1 / 2 : ℝ) + (1 / (2 * lam)) * E t := by
    filter_upwards [hψ_int_bound, hrep,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hAbs ht htI
    rcases hAbs with ⟨hAbsIntTilde, hAbsBound⟩
    rcases ht with ⟨hLL, hψeq, hIntW⟩
    haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
    have hψcont : Continuous (ψtilde t) := hLL.continuous
    have hψeq_abs : (fun x : DataSpace d => |ψ t x|) =ᵐ[μ t]
        (fun x : DataSpace d => |ψtilde t x|) := by
      filter_upwards [hψeq] with x hx
      rw [hx]
    have hAbsIntψ : Integrable (fun x : DataSpace d => |ψ t x|) (μ t) :=
      hAbsIntTilde.congr hψeq_abs.symm
    have hintAbsEq : (∫ x : DataSpace d, |ψ t x| ∂(μ t)) =
        ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) :=
      MeasureTheory.integral_congr_ae hψeq_abs
    intro n
    have hmeas_n : AEStronglyMeasurable
        (fun x : DataSpace d => χ n x * ψ t x) (μ t) := by
      have hcont : Continuous (fun x : DataSpace d => χ n x * ψtilde t x) :=
        ((hχ_smooth n).1.continuous).mul hψcont
      refine hcont.aestronglyMeasurable.congr ?_
      filter_upwards [hψeq] with x hx
      rw [hx]
    have hbound_n : ∀ᵐ x ∂(μ t), ‖χ n x * ψ t x‖ ≤ |ψ t x| := by
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bounds n x).1]
      have hx := hχ_bounds n x
      nlinarith [abs_nonneg (ψ t x)]
    have hIntProd : Integrable (fun x : DataSpace d => χ n x * ψ t x) (μ t) :=
      hAbsIntψ.mono' hmeas_n hbound_n
    have h1 : |∫ x : DataSpace d, χ n x * ψ t x ∂(μ t)| ≤
        ∫ x : DataSpace d, ‖χ n x * ψ t x‖ ∂(μ t) := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun x : DataSpace d => χ n x * ψ t x)
    have h2 : (∫ x : DataSpace d, ‖χ n x * ψ t x‖ ∂(μ t)) ≤
        ∫ x : DataSpace d, |ψ t x| ∂(μ t) :=
      MeasureTheory.integral_mono_ae hIntProd.norm hAbsIntψ hbound_n
    calc
      |∫ x : DataSpace d, χ n x * ψ t x ∂(μ t)|
          ≤ ∫ x : DataSpace d, ‖χ n x * ψ t x‖ ∂(μ t) := h1
      _ ≤ ∫ x : DataSpace d, |ψ t x| ∂(μ t) := h2
      _ = ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) := hintAbsEq
      _ ≤ (1 / 2 : ℝ) + (1 / (2 * lam)) * E t := hAbsBound
  have hD_pointwise_subseq : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto (fun m : ℕ => D (N m) t) atTop (nhds (lam * B0 t)) := by
    by_cases hsubpos : 0 < 1 - lam
    · filter_upwards [hA_tendsto_subseq hsubpos, hB_limit,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hAt hBt htI
      have hBsub := hBt.comp hN_tendsto
      have hAconst := Filter.Tendsto.const_mul (1 - lam) hAt
      have hBscaled := Filter.Tendsto.const_mul lam hBsub
      have hsum := hAconst.add hBscaled
      simpa [D, mul_zero, zero_add] using hsum
    · have hsubzero : 1 - lam = 0 :=
        le_antisymm (le_of_not_gt hsubpos) h_one_sub_nonneg
      have hlam_one : lam = 1 := by linarith
      filter_upwards [hB_limit, MeasureTheory.ae_restrict_mem measurableSet_Icc]
        with t hBt htI
      have hBsub := hBt.comp hN_tendsto
      simpa [D, hsubzero, hlam_one] using hBsub
  have hD_bound_subseq : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ m : ℕ, |D (N m) t| ≤ Cχ + 1 + E t := by
    by_cases hsubpos : 0 < 1 - lam
    · filter_upwards [hB_int_bound, hA_bound_general hsubpos, hrep,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hBt hAt ht htI
      rcases ht with ⟨hLL, hψeq, hIntW⟩
      haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
      have hEnonneg : 0 ≤ E t := by
        have hzero : Integrable (fun _ : DataSpace d => (0 : ℝ)) (μ t) :=
          integrable_const (0 : ℝ)
        have hle : (∫ _x : DataSpace d, (0 : ℝ) ∂(μ t)) ≤ E t := by
          refine MeasureTheory.integral_mono_ae hzero hIntW ?_
          filter_upwards with x
          have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 :=
            mul_nonneg hlam_pos.le (sq_nonneg _)
          have h2 : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
            mul_nonneg h_one_sub_nonneg (gradSq_nonneg _ _)
          linarith
        simpa [E] using hle
      intro m
      let Aint : ℝ := ∫ x : DataSpace d, gradInner (χ (N m)) (ψtilde t) x ∂(μ t)
      let Bint : ℝ := ∫ x : DataSpace d, χ (N m) x * ψ t x ∂(μ t)
      have hAr := hAt (N m) 1 (by norm_num : (0 : ℝ) < 1)
      have hAr' : |Aint| ≤
          (1 / 2 : ℝ) * (Cχ / ((N m : ℝ) + 1) ^ 2) +
          (1 / 2 : ℝ) * ((1 / (1 - lam)) * E t) := by
        simpa [Aint] using hAr
      have hden1 : (1 : ℝ) ≤ ((N m : ℝ) + 1) ^ 2 := by
        have hNnonneg : (0 : ℝ) ≤ (N m : ℝ) := Nat.cast_nonneg _
        nlinarith [hNnonneg]
      have hdenpos : 0 < ((N m : ℝ) + 1) ^ 2 := by positivity
      have hfrac : Cχ / ((N m : ℝ) + 1) ^ 2 ≤ Cχ := by
        rw [div_le_iff₀ hdenpos]
        nlinarith [hCχ, hden1]
      have hA_le : |Aint| ≤
          Cχ / 2 + E t / (2 * (1 - lam)) := by
        have m1 := mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h1 : (1 / 2 : ℝ) * (Cχ / ((N m : ℝ) + 1) ^ 2) ≤ Cχ / 2 := by
          nlinarith [m1]
        have h2 : (1 / 2 : ℝ) * ((1 / (1 - lam)) * E t) =
            E t / (2 * (1 - lam)) := by
          field_simp [hsubpos.ne']
        nlinarith
      have hB_le : |Bint| ≤ (1 / 2 : ℝ) + (1 / (2 * lam)) * E t := by
        simpa [Bint] using hBt (N m)
      have hD_abs : |D (N m) t| ≤ (1 - lam) * |Aint| + lam * |Bint| := by
        dsimp [D, Aint, Bint]
        calc
          |(1 - lam) * (∫ x : DataSpace d, gradInner (χ (N m)) (ψtilde t) x ∂(μ t)) +
              lam * (∫ x : DataSpace d, χ (N m) x * ψ t x ∂(μ t))|
              ≤ |(1 - lam) * (∫ x : DataSpace d, gradInner (χ (N m)) (ψtilde t) x ∂(μ t))| +
                |lam * (∫ x : DataSpace d, χ (N m) x * ψ t x ∂(μ t))| := abs_add_le _ _
          _ = (1 - lam) * |∫ x : DataSpace d, gradInner (χ (N m)) (ψtilde t) x ∂(μ t)| +
              lam * |∫ x : DataSpace d, χ (N m) x * ψ t x ∂(μ t)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h_one_sub_nonneg,
              abs_of_nonneg hlam_pos.le]
      have hcomb : |D (N m) t| ≤
          (1 - lam) * (Cχ / 2 + E t / (2 * (1 - lam))) +
          lam * ((1 / 2 : ℝ) + (1 / (2 * lam)) * E t) :=
        hD_abs.trans (add_le_add
          (mul_le_mul_of_nonneg_left hA_le h_one_sub_nonneg)
          (mul_le_mul_of_nonneg_left hB_le hlam_pos.le))
      have htermA : (1 - lam) * (Cχ / 2 + E t / (2 * (1 - lam))) =
          (1 - lam) * Cχ / 2 + E t / 2 := by
        field_simp [hsubpos.ne']
      have htermB : lam * ((1 / 2 : ℝ) + (1 / (2 * lam)) * E t) =
          lam / 2 + E t / 2 := by
        field_simp [hlam_pos.ne']
      have hfinal : (1 - lam) * Cχ / 2 + E t / 2 +
          (lam / 2 + E t / 2) ≤ Cχ + 1 + E t := by
        nlinarith [hCχ, hEnonneg, hlam_le, h_one_sub_nonneg]
      calc
        |D (N m) t| ≤ (1 - lam) * (Cχ / 2 + E t / (2 * (1 - lam))) +
            lam * ((1 / 2 : ℝ) + (1 / (2 * lam)) * E t) := hcomb
        _ = (1 - lam) * Cχ / 2 + E t / 2 + (lam / 2 + E t / 2) := by
            rw [htermA, htermB]
        _ ≤ Cχ + 1 + E t := hfinal
    · filter_upwards [hB_int_bound, hrep,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hBt ht htI
      rcases ht with ⟨hLL, hψeq, hIntW⟩
      haveI : IsProbabilityMeasure (μ t) := hμ_prob t htI
      have hEnonneg : 0 ≤ E t := by
        have hzero : Integrable (fun _ : DataSpace d => (0 : ℝ)) (μ t) :=
          integrable_const (0 : ℝ)
        have hle : (∫ _x : DataSpace d, (0 : ℝ) ∂(μ t)) ≤ E t := by
          refine MeasureTheory.integral_mono_ae hzero hIntW ?_
          filter_upwards with x
          have h1 : 0 ≤ lam * (ψtilde t x) ^ 2 :=
            mul_nonneg hlam_pos.le (sq_nonneg _)
          have h2 : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
            mul_nonneg h_one_sub_nonneg (gradSq_nonneg _ _)
          linarith
        simpa [E] using hle
      have hsubzero : 1 - lam = 0 :=
        le_antisymm (le_of_not_gt hsubpos) h_one_sub_nonneg
      have hlam_one : lam = 1 := by linarith
      intro m
      rw [show D (N m) t = ∫ x : DataSpace d, χ (N m) x * ψ t x ∂(μ t) by
        simp [D, hsubzero, hlam_one]]
      have hB := hBt (N m)
      have hB' : |∫ x : DataSpace d, χ (N m) x * ψ t x ∂(μ t)| ≤
          (1 / 2 : ℝ) + E t / 2 := by
        simpa [hlam_one, div_eq_mul_inv, mul_comm] using hB
      nlinarith [hB', hCχ, hEnonneg]
  have hF_tendsto : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => F n u) atTop (nhds 1) := by
    intro u hu
    haveI : IsProbabilityMeasure (μ u) := hμ_prob u hu
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μ u) (F := fun n x => χ n x) (f := fun _ => 1) (bound := fun _ => 1)
      (fun n => ((hχ_smooth n).1.continuous).aestronglyMeasurable)
      (by simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : DataSpace d => (1 : ℝ)) (μ u)))
      (by
        intro n
        filter_upwards with x
        have hx := hχ_bounds n x
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
        exact hx.2)
      (by
        filter_upwards with x
        exact hχ_tendsto x)
    simpa [F] using hlim
  have hinterval_zero : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..u, B0 t) = 0 := by
    intro u hu
    let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) u)
    have hsubIoc : Set.Ioc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨le_of_lt hx.1, hx.2.trans hu.2⟩
    have hν_le : ν ≤ volume.restrict (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.Measure.restrict_mono_set volume hsubIoc
    have hEν : Integrable E ν := hE_int.mono_measure hν_le
    have hvolfin : volume (Set.Ioc (0 : ℝ) u) < ⊤ := by
      have hsubIcc : Set.Ioc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) 1 := hsubIoc
      exact lt_of_le_of_lt (measure_mono hsubIcc)
        (by simpa using (isCompact_Icc.measure_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)))
    haveI : IsFiniteMeasure ν := ⟨by simpa [ν] using hvolfin⟩
    have hHν : Integrable (fun t : ℝ => Cχ + 1 + E t) ν := by
      have hc : Integrable (fun _ : ℝ => Cχ + 1) ν := integrable_const (Cχ + 1)
      simpa [add_assoc] using hc.add hEν
    have hmeas_sub : ∀ m : ℕ, AEStronglyMeasurable (D (N m)) ν :=
      fun m => (hD_meas (N m)).mono_measure hν_le
    have hbound_ae : ∀ m : ℕ,
        ∀ᵐ t ∂ν, ‖D (N m) t‖ ≤ Cχ + 1 + E t := by
      intro m
      have h := MeasureTheory.ae_mono hν_le hD_bound_subseq
      filter_upwards [h] with t ht
      rw [Real.norm_eq_abs]
      exact ht m
    have hpoint_ae : ∀ᵐ t ∂ν,
        Tendsto (fun m : ℕ => D (N m) t) atTop (nhds (lam * B0 t)) :=
      MeasureTheory.ae_mono hν_le hD_pointwise_subseq
    have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := ν) (F := fun m t => D (N m) t) (f := fun t => lam * B0 t)
      (bound := fun t => Cχ + 1 + E t) hmeas_sub hHν hbound_ae hpoint_ae
    have hFu : Tendsto (fun m : ℕ => F (N m) u) atTop (nhds 1) :=
      (hF_tendsto u hu).comp hN_tendsto
    have hF0 : Tendsto (fun m : ℕ => F (N m) 0) atTop (nhds 1) :=
      (hF_tendsto 0 ⟨le_refl 0, by norm_num⟩).comp hN_tendsto
    have hdiff : Tendsto (fun m : ℕ => F (N m) u - F (N m) 0) atTop (nhds 0) := by
      have := hFu.sub hF0
      simpa using this
    have hI_eq : ∀ m : ℕ, (∫ t : ℝ, D (N m) t ∂ν) = F (N m) u - F (N m) 0 := by
      intro m
      rw [← intervalIntegral.integral_of_le (μ := volume) hu.1]
      exact hD_interval (N m) u hu
    have hleft : Tendsto (fun m : ℕ => ∫ t : ℝ, D (N m) t ∂ν) atTop (nhds 0) := by
      simpa only [hI_eq] using hdiff
    have hlimval : (∫ t : ℝ, lam * B0 t ∂ν) = 0 :=
      tendsto_nhds_unique hDCT hleft
    have hB0ν : (∫ t : ℝ, B0 t ∂ν) = 0 := by
      rw [MeasureTheory.integral_const_mul] at hlimval
      exact (mul_eq_zero.mp hlimval).resolve_left hlam_pos.ne'
    rw [intervalIntegral.integral_of_le (μ := volume) hu.1]
    exact hB0ν
  have hlamB0_int : Integrable (fun t : ℝ => lam * B0 t)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hsubIoc : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨le_of_lt hx.1, hx.2⟩
    have hν_le : ν ≤ volume.restrict (Set.Icc (0 : ℝ) 1) :=
      MeasureTheory.Measure.restrict_mono_set volume hsubIoc
    have hEν : Integrable E ν := hE_int.mono_measure hν_le
    have hvolfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by
      exact lt_of_le_of_lt (measure_mono hsubIoc)
        (by simpa using (isCompact_Icc.measure_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)))
    haveI : IsFiniteMeasure ν := ⟨by simpa [ν] using hvolfin⟩
    have hHν : Integrable (fun t : ℝ => Cχ + 1 + E t) ν := by
      have hc : Integrable (fun _ : ℝ => Cχ + 1) ν := integrable_const (Cχ + 1)
      simpa [add_assoc] using hc.add hEν
    have hmeas_sub : ∀ m : ℕ, AEStronglyMeasurable (D (N m)) ν :=
      fun m => (hD_meas (N m)).mono_measure hν_le
    have hpoint_ae : ∀ᵐ t ∂ν,
        Tendsto (fun m : ℕ => D (N m) t) atTop (nhds (lam * B0 t)) :=
      MeasureTheory.ae_mono hν_le hD_pointwise_subseq
    have hmeas_lamB0 : AEStronglyMeasurable (fun t : ℝ => lam * B0 t) ν :=
      aestronglyMeasurable_of_tendsto_ae Filter.atTop hmeas_sub hpoint_ae
    have hbound_limit : ∀ᵐ t ∂ν, ‖lam * B0 t‖ ≤ Cχ + 1 + E t := by
      have hb := MeasureTheory.ae_mono hν_le hD_bound_subseq
      filter_upwards [hpoint_ae, hb] with t htlim htbound
      have habslim : Tendsto (fun m : ℕ => ‖D (N m) t‖) atTop
          (nhds ‖lam * B0 t‖) := htlim.norm
      exact le_of_tendsto habslim (Filter.Eventually.of_forall htbound)
    exact hHν.mono' hmeas_lamB0 hbound_limit
  have hB0_int : Integrable (fun t : ℝ => B0 t)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have hscale := hlamB0_int.const_mul (1 / lam)
    refine hscale.congr ?_
    filter_upwards with t
    field_simp [hlam_pos.ne']
  have hB0_iint : IntervalIntegrable B0 volume 0 1 := by
    have hIcc : IntegrableOn B0 (Set.Icc (0 : ℝ) 1) volume := by
      rw [MeasureTheory.IntegrableOn,
        ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
      exact hB0_int
    have hOn : IntegrableOn B0 (Set.uIcc (0 : ℝ) 1) volume := by
      have huIcc_eq : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      rwa [huIcc_eq]
    exact hOn.intervalIntegrable
  have hderiv_ae := IntervalIntegrable.ae_hasDerivAt_integral hB0_iint
  have hderiv_ae_restrict : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      u ∈ Set.uIcc (0 : ℝ) 1 →
        ∀ c ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => ∫ t in c..x, B0 t) (B0 u) u :=
    MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self hderiv_ae
  have hae_Ioo : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      u ∈ Set.Ioo (0 : ℝ) 1 := by
    have h : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        u ∈ Set.Ioo (0 : ℝ) 1 :=
      MeasureTheory.ae_restrict_mem measurableSet_Ioo
    rwa [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc] at h
  filter_upwards [hderiv_ae_restrict, hae_Ioo] with u hdu huIoo
  have huIcc : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_of_lt huIoo.1, le_of_lt huIoo.2⟩
  have hu_uIcc : u ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact huIcc
  have h0mem : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨le_refl 0, by norm_num⟩
  have hderiv_B0 : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, B0 t) (B0 u) u :=
    hdu hu_uIcc 0 h0mem
  have hev : (fun x : ℝ => ∫ t in (0 : ℝ)..x, B0 t) =ᶠ[nhds u] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds huIoo.1 huIoo.2] with x hx
    exact hinterval_zero x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hderiv_zero : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, B0 t) 0 u :=
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  exact hderiv_B0.unique hderiv_zero
  /- @proof-region region.target-node.session.0946dc295bdcda25 end -/

end Statlib.Imported

