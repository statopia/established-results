import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.ExternalNodes.Node_b6ce66dfd86e496f8846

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
theorem gaussian_map_eq_standard_pi_1513dab9 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (hr : 0 < r) (G : Ω → Support r) (hG : Measurable G)
    (hGaussian : IsGaussian (Measure.map G P))
    (hMean : (∫ omega, G omega ∂P) = 0)
    (hCov : ∀ j k : Fin r,
      covariance (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) j)
        (fun omega => EuclideanSpace.equiv (Fin r) ℝ (G omega) k) P =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k),
    Measure.map G P = Measure.map (EuclideanSpace.equiv (Fin r) ℝ).symm
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) := by
  /- @proof-region region.target-node.session.1f9bc5eb812be9a8 begin -/
  intro Ω _ P _ r hr G hG hGaussian hMean hCov
  let μ := Measure.map G P
  let ν := Measure.map (EuclideanSpace.equiv (Fin r) ℝ).symm
    (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
  change μ = ν
  letI : IsGaussian μ := hGaussian
  have hLp : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
  have hMeanμ : (∫ x, id x ∂μ) = 0 := by
    change (∫ x, id x ∂Measure.map G P) = 0
    rw [integral_map hG.aemeasurable]
    · exact hMean
    · fun_prop
  let π (j : Fin r) : StrongDual ℝ (Support r) := EuclideanSpace.proj j
  have hπ (j k : Fin r) : (covarianceBilinDual μ (π j)) (π k) =
      (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
    rw [covarianceBilinDual_apply hLp]
    change covariance (π j) (π k) μ = _
    change covariance (π j) (π k) (Measure.map G P) = _
    rw [covariance_map_fun (π j).continuous.aestronglyMeasurable
      (π k).continuous.aestronglyMeasurable hG.aemeasurable]
    exact hCov j k
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  have hexpand (L : StrongDual ℝ (Support r)) : L = ∑ j, L (b j) • π j := by
    ext x
    have hx : (∑ j, (π j) x • b j) = x := by
      simpa only [b, π, EuclideanSpace.basisFun_repr] using b.sum_repr x
    conv_lhs => rw [← hx]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]
  have hvar (L : StrongDual ℝ (Support r)) : variance L μ = ∑ j, (L (b j)) ^ 2 := by
    rw [← covarianceBilinDual_self_eq_variance hLp]
    conv_lhs =>
      arg 1
      rw [hexpand L]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hj : (covarianceBilinDual μ (π j)) L = L (b j) := by
      conv_lhs =>
        arg 2
        rw [hexpand L]
      simp only [map_sum, map_smul, smul_eq_mul, hπ, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hj, pow_two]
  have hmean (L : StrongDual ℝ (Support r)) : (∫ x, L x ∂μ) = 0 := by
    have hi : Integrable id μ := hLp.integrable (by norm_num)
    have he := L.integral_comp_comm hi
    rw [hMeanμ, map_zero] at he
    exact he
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)
  have he : Measurable (EuclideanSpace.equiv (Fin r) ℝ).symm := e.symm.continuous.measurable
  have hproj (L : StrongDual ℝ (Support r)) : Measure.map L μ = Measure.map L ν := by
    have hfun : (⇑L ∘ (EuclideanSpace.equiv (Fin r) ℝ).symm) =
        (fun z : Fin r → ℝ => ∑ j, L (b j) * z j) := by
      funext z
      change L ((EuclideanSpace.equiv (Fin r) ℝ).symm z) = _
      conv_lhs => rw [hexpand L]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rfl
    calc
      Measure.map L μ = gaussianReal 0 (variance L μ).toNNReal := by
        simpa only [hmean] using IsGaussian.map_eq_gaussianReal (μ := μ) L
      _ = gaussianReal 0 (∑ j, (⟨(L (b j)) ^ 2, sq_nonneg _⟩ : NNReal)) := by
        congr 1
        apply NNReal.eq
        rw [hvar, Real.toNNReal_of_nonneg (by positivity), NNReal.coe_sum]
        rfl
      _ = Measure.map L ν := by
        dsimp only [ν]
        rw [Measure.map_map L.continuous.measurable he, hfun]
        exact (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian
          r hr (fun j => L (b j))).symm
  letI : IsProbabilityMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
    infer_instance
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map he.aemeasurable
  apply Measure.ext_of_charFunDual
  funext L
  have hh := congrArg (fun m : Measure ℝ => charFunDual m (ContinuousLinearMap.id ℝ ℝ)) (hproj L)
  simpa only [charFunDual_map, ContinuousLinearMap.id_comp] using hh
  /- @proof-region region.target-node.session.1f9bc5eb812be9a8 end -/

end

end Statlib.Imported

