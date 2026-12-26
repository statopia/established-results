import Lean
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Vocabulary
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Base

namespace PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_abs_rpow_recurrence_74450fff : ∀ (s : ℝ) (hs : 0 ≤ s),
    Integrable (fun x : ℝ => |x| ^ s) (ProbabilityTheory.gaussianReal 0 1) ∧
    Integrable (fun x : ℝ => |x| ^ (s + 2)) (ProbabilityTheory.gaussianReal 0 1) ∧
    ∫ x : ℝ, |x| ^ (s + 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      (s + 1) * ∫ x : ℝ, |x| ^ s ∂(ProbabilityTheory.gaussianReal 0 1) := by
  /- @proof-region region.target-node.session.a7ff6b24061405ac begin -/
  intro s hs
  have hAbsPow : ∀ a : ℝ, 0 ≤ a →
      Integrable (fun x : ℝ => |x| ^ a) (ProbabilityTheory.gaussianReal 0 1) := by
    intro a ha
    have hExp :=
      Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_abs_gaussianReal 0 1 a
    have hm : Measurable (fun x : ℝ => |x| ^ a) := by measurability
    refine hExp.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro x
    set t : ℝ := |x| with ht
    have ht0 : 0 ≤ t := by rw [ht]; exact abs_nonneg x
    have hlog : Real.log t ≤ t := by
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h]; simp
      · have hle := Real.log_le_sub_one_of_pos h
        linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 a)]
    calc t ^ a = |t ^ a| := (abs_of_nonneg (Real.rpow_nonneg ht0 a)).symm
      _ ≤ Real.exp (Real.log t * a) := Real.abs_rpow_le_exp_log_mul t a
      _ ≤ Real.exp (a * t) := by
        apply Real.exp_le_exp.mpr
        calc Real.log t * a = a * Real.log t := mul_comm _ _
          _ ≤ a * t := mul_le_mul_of_nonneg_left hlog ha
      _ = Real.exp (a * |x|) := by rw [ht]
  refine ⟨hAbsPow s hs, hAbsPow (s + 2) (by linarith), ?_⟩
  have hDensity :
      ProbabilityTheory.gaussianReal 0 1 =
        volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) := by
    ext A hA
    rw [ProbabilityTheory.gaussianReal_apply _ (by norm_num : (1 : NNReal) ≠ 0) A]
    rw [MeasureTheory.withDensity_apply]
    exact hA
  have hpdf_meas : Measurable (ProbabilityTheory.gaussianPDF 0 1) := by
    measurability
  have hpdf_lt : ∀ᵐ x : ℝ ∂volume, ProbabilityTheory.gaussianPDF 0 1 x < ⊤ := by
    refine Filter.Eventually.of_forall ?_
    intro x
    simp [ProbabilityTheory.gaussianPDF]
  have hpdf_nonneg : ∀ x : ℝ, 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 x := by
    intro x
    unfold ProbabilityTheory.gaussianPDFReal
    positivity
  have hVolPow : ∀ a : ℝ, 0 ≤ a →
      Integrable (fun x : ℝ => |x| ^ a * ProbabilityTheory.gaussianPDFReal 0 1 x)
        volume := by
    intro a ha
    have h := (MeasureTheory.integrable_withDensity_iff
      (μ := volume) (f := ProbabilityTheory.gaussianPDF 0 1) hpdf_meas hpdf_lt
      (g := fun x : ℝ => |x| ^ a)).mp ?_
    · have hh :
          (fun x : ℝ => |x| ^ a * (ProbabilityTheory.gaussianPDF 0 1 x).toReal) =
            (fun x : ℝ => |x| ^ a * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
        funext x
        simp [ProbabilityTheory.gaussianPDF, ENNReal.toReal_ofReal (hpdf_nonneg x)]
      rwa [hh] at h
    · rw [← hDensity]
      exact hAbsPow a ha
  let φ : ℝ → ℝ := fun x => ProbabilityTheory.gaussianPDFReal 0 1 x
  have hVolPow' : ∀ a : ℝ, 0 ≤ a →
      Integrable (fun x : ℝ => |x| ^ a * φ x) volume := by
    intro a ha
    simpa [φ] using hVolPow a ha
  have hφderiv : ∀ x : ℝ, HasDerivAt φ (-x * φ x) x := by
    intro x
    simpa [φ] using
      Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal x
  have hφcont : Continuous φ := by
    have hdiff : Differentiable ℝ φ := fun x => (hφderiv x).differentiableAt
    exact hdiff.continuous
  let f' : ℝ → ℝ := fun x =>
    (s + 1) * (|x| ^ s * φ x) - |x| ^ (s + 2) * φ x
  have hf'Int : Integrable f' volume := by
    have h1 : Integrable (fun x : ℝ => (s + 1) * (|x| ^ s * φ x)) volume :=
      (hVolPow' s hs).const_mul (s + 1)
    have h2 : Integrable (fun x : ℝ => |x| ^ (s + 2) * φ x) volume :=
      hVolPow' (s + 2) (by linarith)
    simpa [f'] using h1.sub h2
  let F : ℝ → ℝ := fun z => z ^ (s + 1) * φ z
  have hFderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f' x) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hpow := Real.hasDerivAt_rpow_const (x := x) (p := s + 1) (Or.inl hxpos.ne')
    have hphi := hφderiv x
    have hder := hpow.mul hphi
    have hsub : s + 1 - 1 = s := by ring
    have hpowadd : x ^ (s + 1) * x = x ^ (s + 2) := by
      calc
        x ^ (s + 1) * x = x ^ ((s + 1) + 1) := (Real.rpow_add_one hxpos.ne' (s + 1)).symm
        _ = x ^ (s + 2) := by rw [show (s + 1) + 1 = s + 2 by ring]
    have hd :
        ((s + 1) * x ^ (s + 1 - 1)) * φ x + x ^ (s + 1) * (-x * φ x) =
          f' x := by
      rw [hsub]
      change ((s + 1) * x ^ s) * φ x + x ^ (s + 1) * (-x * φ x) =
        (s + 1) * (|x| ^ s * φ x) - |x| ^ (s + 2) * φ x
      rw [abs_of_pos hxpos]
      have htail : x ^ (s + 1) * (-x * φ x) = -(x ^ (s + 1) * x) * φ x := by
        ring
      rw [htail, hpowadd]
      ring
    rw [hd] at hder
    simpa [F] using hder
  have hFcont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hpow_cont : ContinuousAt (fun z : ℝ => z ^ (s + 1)) 0 :=
      ContinuousAt.rpow (f := fun z : ℝ => z) (g := fun _ : ℝ => s + 1)
        continuous_id.continuousAt continuous_const.continuousAt
        (Or.inr (by linarith))
    have hprod := hpow_cont.mul hφcont.continuousAt
    simpa [F] using hprod.continuousWithinAt
  have hFtend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hC : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      have hsqrt1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.pi_gt_three]
      exact inv_le_one_of_one_le₀ hsqrt1
    have hbase : Filter.Tendsto (fun z : ℝ => z ^ (s + 1) * Real.exp (-z))
        Filter.atTop (nhds 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + 1) 1 (by norm_num)
      simpa using h
    refine squeeze_zero' (f := F)
      (g := fun z : ℝ => z ^ (s + 1) * Real.exp (-z)) ?_ ?_ hbase
    · refine Filter.eventually_atTop.mpr ⟨0, fun z hz => ?_⟩
      have hzpow : 0 ≤ z ^ (s + 1) := Real.rpow_nonneg hz (s + 1)
      have hφ0 : 0 ≤ φ z := hpdf_nonneg z
      simpa [F] using mul_nonneg hzpow hφ0
    · refine Filter.eventually_atTop.mpr ⟨2, fun z hz => ?_⟩
      have hz0 : 0 ≤ z := by linarith
      have hzpow : 0 ≤ z ^ (s + 1) := Real.rpow_nonneg hz0 (s + 1)
      have hφle : φ z ≤ Real.exp (-z) := by
        dsimp [φ]
        unfold ProbabilityTheory.gaussianPDFReal
        simp only [NNReal.coe_one, sub_zero, mul_one, one_mul]
        calc
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
              ≤ 1 * Real.exp (-z ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
          _ = Real.exp (-z ^ 2 / 2) := one_mul _
          _ ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left hφle hzpow
  have hIoiIntegral : ∫ x in Set.Ioi (0 : ℝ), f' x = 0 := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := F) (f' := f') (a := 0) (m := 0)
      hFcont hFderiv hf'Int.integrableOn hFtend
    have hF0 : F 0 = 0 := by
      simp [F, show s + 1 ≠ 0 by linarith, Real.zero_rpow]
    simpa [hF0] using h
  have hPos1 : IntegrableOn (fun x : ℝ => |x| ^ s * φ x) (Set.Ioi (0 : ℝ)) volume :=
    (hVolPow' s hs).integrableOn
  have hPos2 : IntegrableOn (fun x : ℝ => |x| ^ (s + 2) * φ x)
      (Set.Ioi (0 : ℝ)) volume :=
    (hVolPow' (s + 2) (by linarith)).integrableOn
  have hPos1c : IntegrableOn (fun x : ℝ => (s + 1) * (|x| ^ s * φ x))
      (Set.Ioi (0 : ℝ)) volume :=
    ((hVolPow' s hs).const_mul (s + 1)).integrableOn
  have hIntegralFormula :
      ∫ x in Set.Ioi (0 : ℝ), f' x =
        (s + 1) * (∫ x in Set.Ioi (0 : ℝ), |x| ^ s * φ x) -
          ∫ x in Set.Ioi (0 : ℝ), |x| ^ (s + 2) * φ x := by
    rw [show f' = fun x : ℝ => (s + 1) * (|x| ^ s * φ x) -
        |x| ^ (s + 2) * φ x from rfl]
    rw [integral_sub hPos1c hPos2, integral_const_mul]
  have hPosRecurrence :
      ∫ x in Set.Ioi (0 : ℝ), |x| ^ (s + 2) * φ x =
        (s + 1) * (∫ x in Set.Ioi (0 : ℝ), |x| ^ s * φ x) := by
    have hzero := hIntegralFormula
    rw [hIoiIntegral] at hzero
    linarith
  have hphi_neg : ∀ x : ℝ, φ (-x) = φ x := by
    intro x
    simp [φ, ProbabilityTheory.gaussianPDFReal]
  have hSymm : ∀ a : ℝ, 0 ≤ a →
      (∫ x : ℝ, |x| ^ a * φ x) =
        2 * (∫ x in Set.Ioi (0 : ℝ), |x| ^ a * φ x) := by
    intro a ha
    have hint := hVolPow' a ha
    have hsplit := MeasureTheory.integral_add_compl
      (f := fun x : ℝ => |x| ^ a * φ x) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
    have hneg : ∫ x in Set.Iic (0 : ℝ), |x| ^ a * φ x =
        ∫ x in Set.Ioi (0 : ℝ), |x| ^ a * φ x := by
      have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ))
        (f := fun x : ℝ => |x| ^ a * φ x)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro x _
      simp [abs_neg, hphi_neg x]
    have hsplit' : (∫ x in Set.Ioi (0 : ℝ), |x| ^ a * φ x) +
        (∫ x in Set.Iic (0 : ℝ), |x| ^ a * φ x) =
          ∫ x : ℝ, |x| ^ a * φ x := by
      simpa [Set.compl_Ioi] using hsplit
    rw [hneg] at hsplit'
    linarith
  have hG_eq_vol : ∀ a : ℝ,
      (∫ x : ℝ, |x| ^ a ∂ProbabilityTheory.gaussianReal 0 1) =
        ∫ x : ℝ, |x| ^ a * φ x := by
    intro a
    have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
      (μ := 0) (v := 1) (f := fun x : ℝ => |x| ^ a)
      (by norm_num : (1 : NNReal) ≠ 0)
    simpa [φ, smul_eq_mul, mul_comm] using h
  have hFullRecurrence :
      (∫ x : ℝ, |x| ^ (s + 2) * φ x) =
        (s + 1) * (∫ x : ℝ, |x| ^ s * φ x) := by
    have hsym0 := hSymm s hs
    have hsym2 := hSymm (s + 2) (by linarith)
    calc
      (∫ x : ℝ, |x| ^ (s + 2) * φ x)
          = 2 * (∫ x in Set.Ioi (0 : ℝ), |x| ^ (s + 2) * φ x) := hsym2
      _ = 2 * ((s + 1) * (∫ x in Set.Ioi (0 : ℝ), |x| ^ s * φ x)) := by
            rw [hPosRecurrence]
      _ = (s + 1) * (2 * (∫ x in Set.Ioi (0 : ℝ), |x| ^ s * φ x)) := by ring
      _ = (s + 1) * (∫ x : ℝ, |x| ^ s * φ x) := by rw [← hsym0]
  rw [hG_eq_vol (s + 2), hG_eq_vol s]
  exact hFullRecurrence
  /- @proof-region region.target-node.session.a7ff6b24061405ac end -/

end Statlib.Imported

