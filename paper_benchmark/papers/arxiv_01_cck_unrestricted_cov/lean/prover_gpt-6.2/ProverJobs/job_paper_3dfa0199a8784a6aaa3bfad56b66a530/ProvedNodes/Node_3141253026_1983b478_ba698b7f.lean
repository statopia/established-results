import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem unit_gaussian_direction_exp_square_1983b478 : ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (r : ℕ) (G : Ω → Fin r → ℝ)
    (hG : Measurable G) (hGauss : IsGaussian (Measure.map G Q))
    (hmean : (∫ ω, G ω ∂Q) = 0)
    (hcov : ∀ a b : Fin r, covariance (fun ω => G ω a) (fun ω => G ω b) Q =
      (1 : Matrix (Fin r) (Fin r) ℝ) a b)
    (v : EuclideanSpace ℝ (Fin r)) (hv : ‖v‖ = 1),
    let X : Ω → EuclideanSpace ℝ (Fin r) := fun ω => WithLp.toLp 2 (G ω)
    let H : Ω → ℝ := fun ω =>
      Real.exp ((@inner ℝ (EuclideanSpace ℝ (Fin r)) _ v (X ω)) ^ (2 : ℕ) / 4)
    Integrable H Q ∧ (∫ ω, H ω ∂Q) ≤ 2 := by
  /- @proof-region region.target-node.session.959a39aa51a6b21d begin -/
  classical
  intro Ω _ Q _ r G hG hGauss hmean hcov v hv
  dsimp only
  let L : (Fin r → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin r, v.ofLp i • ContinuousLinearMap.proj i
  let Y : Ω → ℝ := L ∘ G
  have hY : Measurable Y := L.continuous.measurable.comp hG
  have hL (z : Fin r → ℝ) : L z = ∑ i, v.ofLp i * z i := by
    simp [L, ContinuousLinearMap.sum_apply, smul_eq_mul]
  have hinner (ω : Ω) : inner ℝ v (WithLp.toLp 2 (G ω)) = Y ω := by
    change _ = L (G ω)
    rw [hL, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply]
    simp [mul_comm]
  letI : IsGaussian (Measure.map G Q) := hGauss
  have hYGauss : IsGaussian (Measure.map Y Q) := by
    change IsGaussian (Measure.map (L ∘ G) Q)
    rw [← Measure.map_map L.continuous.measurable hG]
    exact isGaussian_map_of_measurable L.continuous.measurable
  have hcoord (i : Fin r) : MemLp (fun ω => G ω i) 2 Q := by
    let P : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (IsGaussian.memLp_dual (Measure.map G Q) P 2 (by simp)).comp_of_map hG.aemeasurable
  have hYmean : (∫ ω, Y ω ∂Q) = 0 := by
    have hGi : Integrable G Q := integrable_pi_iff.mpr fun i =>
      (hcoord i).integrable (by norm_num)
    change (∫ ω, L (G ω) ∂Q) = 0
    rw [L.integral_comp_comm hGi, hmean, map_zero]
  have hYvar : variance Y Q = 1 := by
    let F : Fin r → Ω → ℝ := fun i ω => v.ofLp i * G ω i
    have hF (i : Fin r) : MemLp (F i) 2 Q := (hcoord i).const_mul _
    letI : IsGaussian (Measure.map Y Q) := hYGauss
    have hYlp : MemLp Y 2 Q :=
      (IsGaussian.memLp_id (Measure.map Y Q) 2 (by simp)).comp_of_map hY.aemeasurable
    have hYsum : Y = fun ω => ∑ i, F i ω := funext fun ω => hL (G ω)
    rw [← covariance_self hY.aemeasurable, hYsum]
    rw [covariance_fun_sum_left hF (hYsum ▸ hYlp)]
    calc
      _ = ∑ i : Fin r, v.ofLp i * v.ofLp i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [covariance_fun_sum_right hF (hF i)]
        simp [F, covariance_const_mul_left, covariance_const_mul_right, hcov,
          Matrix.one_apply, mul_ite]
      _ = inner ℝ v v := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [RCLike.inner_apply]
        simp
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hlaw : Measure.map Y Q = gaussianReal 0 1 := by
    rw [IsGaussian.eq_gaussianReal _ hYGauss,
      integral_map hY.aemeasurable measurable_id.aestronglyMeasurable,
      variance_map measurable_id.aemeasurable hY.aemeasurable]
    change gaussianReal (∫ ω, Y ω ∂Q) (variance Y Q).toNNReal = _
    rw [hYmean, hYvar]
    norm_num
  let f : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 4)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * 2))⁻¹ := by
    rw [Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity)]
    field_simp <;> ring
  have hd (x : ℝ) : gaussianPDFReal 0 1 x * f x =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
    rw [gaussianPDFReal_def 0 1, gaussianPDFReal_def 0 2]
    dsimp [f]
    simp only [NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add,
      show -(x ^ 2) / 2 + x ^ 2 / 4 = -(x ^ 2) / (2 * 2) by ring,
      ← mul_assoc, ← hc]
  have hfi : Integrable f (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
    apply (integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 1).aemeasurable
      (Filter.Eventually.of_forall fun _ => lt_top_iff_ne_top.mpr gaussianPDF_ne_top)).mpr
    simpa only [toReal_gaussianPDF, smul_eq_mul, hd] using
      (integrable_gaussianPDFReal 0 2).const_mul (Real.sqrt 2)
  have hfin : (∫ x, f x ∂gaussianReal 0 1) = Real.sqrt 2 := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
    simp_rw [smul_eq_mul, hd]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 (by norm_num), mul_one]
  simp_rw [hinner]
  change Integrable (f ∘ Y) Q ∧ (∫ ω, f (Y ω) ∂Q) ≤ 2
  have hfi' : Integrable f (Measure.map Y Q) := hlaw.symm ▸ hfi
  refine ⟨hfi'.comp_measurable hY, ?_⟩
  rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable, hlaw, hfin]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]
  /- @proof-region region.target-node.session.959a39aa51a6b21d end -/

end Statlib.Imported

