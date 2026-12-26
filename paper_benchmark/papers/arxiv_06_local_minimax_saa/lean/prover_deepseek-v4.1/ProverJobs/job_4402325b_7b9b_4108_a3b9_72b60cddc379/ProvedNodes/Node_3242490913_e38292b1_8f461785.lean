import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_875985578_8137b00e_f110899a

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_prior_posterior_risk_e38292b1 : ∀ (d : ℕ) (H Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hH_sym : H.transpose = H)
    (hH_psd : H.PosSemidef)
    (hSigma_sym : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef)
    (tau : ℝ) (htau : 0 < tau),
    posteriorRisk Sigma H
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2) • Sigma))
      = (tau ^ 2 / (1 + tau ^ 2)) * Matrix.trace (Sigma * H) := by
  /- @proof-region region.target-node.session.dce69536b6f2a167 begin -/
  intro d H Sigma hH_sym hH_psd hSigma_sym hSigma_pd tau htau
  let alpha : ℝ := tau ^ 2 / (1 + tau ^ 2)
  have hden : 1 + tau ^ 2 ≠ 0 := by positivity
  have h1α : 1 - alpha = 1 / (1 + tau ^ 2) := by
    simp only [alpha]
    field_simp [hden]
    ring
  have hcoef : (1 - alpha) ^ 2 * tau ^ 2 + alpha ^ 2 = tau ^ 2 / (1 + tau ^ 2) := by
    simp only [alpha]
    field_simp [hden]
    ring
  let prior : Measure (Vec d) :=
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d)
      ((tau ^ 2) • Sigma)
  let μjoint : Measure (Vec d × Vec d) := jointMeasure Sigma prior
  have hce :
      condExp (posteriorSigma d) μjoint (fun q : Vec d × Vec d => q.1)
        =ᵐ[μjoint] fun p : Vec d × Vec d => alpha • (p.1 + p.2) := by
    have h := gaussian_vector_cond_exp_linear_regression_8137b00e
      d Sigma hSigma_sym hSigma_pd tau htau
    simpa [prior, μjoint, alpha, jointMeasure, posteriorSigma] using h
  let hatT : Vec d × Vec d → Vec d :=
    condExp (posteriorSigma d) μjoint (fun q : Vec d × Vec d => q.1)
  let residual : Vec d × Vec d → Vec d :=
    fun p => p.1 - alpha • (p.1 + p.2)
  have hint_congr :
      ∫ p : Vec d × Vec d,
          eucDot (p.1 - hatT p) (H.mulVec (p.1 - hatT p)) ∂μjoint
        = ∫ p : Vec d × Vec d,
          eucDot (residual p) (H.mulVec (residual p)) ∂μjoint := by
    apply integral_congr_ae
    filter_upwards [hce] with p hp
    simp only [hatT, residual, hp]
  have h_moment :
      ∫ p : Vec d × Vec d,
          eucDot (residual p) (H.mulVec (residual p)) ∂μjoint
        = (tau ^ 2 / (1 + tau ^ 2)) * Matrix.trace (Sigma * H) := by
    let R : Vec d × Vec d → Vec d := residual
    have hcoord (i j : Fin d) :
        (∫ p : Vec d × Vec d, R p i * R p j ∂μjoint
          = (tau ^ 2 / (1 + tau ^ 2)) * Sigma i j)
        ∧ Integrable (fun p : Vec d × Vec d => R p i * R p j) μjoint := by
      simp only [μjoint, jointMeasure, prior, R, residual,
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
      by_cases hd : d = 0
      · subst d
        exact Fin.elim0 i
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
        let std : Measure (Vec d) :=
          Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
        have hX :=
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
            hdpos Sigma hSigma_pd.posSemidef
        have hμC : Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma
            = Measure.map
                (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Sigma)
                std := by
          have hCpart : (1 / 2 : ℝ) • (Sigma + Sigma.transpose) = Sigma := by
            rw [hSigma_sym, ← two_smul ℝ Sigma, smul_smul]
            norm_num
          simp only [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
          rw [hCpart, dif_pos hSigma_pd.posSemidef]
          simp only [zero_add, std,
            Statlib.StatFoundation.RandomVariable.Gaussian.standardPi,
            Statlib.StatFoundation.RandomVariable.Gaussian.standardReal]
          unfold Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
          have hHerm : Sigma.IsHermitian := by
            simpa [Matrix.IsHermitian] using hSigma_sym
          have hL : hSigma_pd.posSemidef.sqrt
              = hHerm.cfc (fun x : ℝ => Real.sqrt x) := by
            unfold Matrix.PosSemidef.sqrt Matrix.IsHermitian.cfc
            rfl
          have hnonneg : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Sigma := by
            dsimp [LE.le, Statlib.HighDim.MatrixAnalysis.matrixPartialOrder]
            simpa using hSigma_pd.posSemidef
          have hsqrt_cfc : CFC.sqrt Sigma
              = hHerm.cfc (fun x : ℝ => Real.sqrt x) := by
            rw [CFC.sqrt_eq_real_sqrt Sigma hnonneg]
            rw [cfcₙ_eq_cfc]
            exact hHerm.cfc_eq (fun x : ℝ => Real.sqrt x)
          rw [show hSigma_pd.posSemidef.sqrt = CFC.sqrt Sigma from hL.trans hsqrt_cfc.symm]
        have hstd : std = Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := by
          simp [std, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi,
            Statlib.StatFoundation.RandomVariable.Gaussian.standardReal]
        haveI : MeasureTheory.IsProbabilityMeasure std := by
          rw [hstd]
          infer_instance
        let X : Vec d → Vec d :=
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Sigma
        have hlin_meas (v : Fin d → ℝ) :
            Measurable (fun ω : Vec d => ∑ j : Fin d, v j * X ω j) := by
          refine Finset.measurable_sum Finset.univ fun j _ => ?_
          exact measurable_const.mul ((measurable_pi_apply j).comp hX.measurable)
        have hlin_map (v : Fin d → ℝ) :=
          Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector.map_linearCombination
            std X Sigma hX hSigma_pd.posSemidef v
        have hlin_mean (v : Fin d → ℝ) :
            ∫ ω : Vec d, (∑ j : Fin d, v j * X ω j) ∂std = 0 := by
          have hint := MeasureTheory.integral_map (μ := std)
            (φ := fun ω : Vec d => ∑ j : Fin d, v j * X ω j)
            (f := fun x : ℝ => x) (hlin_meas v).aemeasurable
            (measurable_id.aestronglyMeasurable)
          rw [← hint, hlin_map v]
          exact ProbabilityTheory.integral_id_gaussianReal
        have hlin_sq (v : Fin d → ℝ) :
            ∫ ω : Vec d, (∑ j : Fin d, v j * X ω j) ^ 2 ∂std
              = ∑ a : Fin d, ∑ b : Fin d, v a * Sigma a b * v b := by
          have hint := MeasureTheory.integral_map (μ := std)
            (φ := fun ω : Vec d => ∑ j : Fin d, v j * X ω j)
            (f := fun x : ℝ => x ^ 2) (hlin_meas v).aemeasurable
            (by fun_prop : Measurable fun x : ℝ => x ^ 2).aestronglyMeasurable
          rw [← hint, hlin_map v]
          rw [← ProbabilityTheory.variance_of_integral_eq_zero
            (X := fun x : ℝ => x) measurable_id.aemeasurable
            (by simp [ProbabilityTheory.integral_id_gaussianReal])]
          rw [ProbabilityTheory.variance_fun_id_gaussianReal]
          simp
        have hlin_integrable_sq (v : Fin d → ℝ) :
            Integrable (fun ω : Vec d => (∑ j : Fin d, v j * X ω j) ^ 2) std := by
          have hIntReal : Integrable (fun x : ℝ => x ^ 2)
              (Measure.map (fun ω : Vec d => ∑ j : Fin d, v j * X ω j) std) := by
            rw [hlin_map v]
            exact MeasureTheory.memLp_one_iff_integrable.mp
              (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
                2 (1 : ENNReal) (by simp))
          have hg_ae : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
              (Measure.map (fun ω : Vec d => ∑ j : Fin d, v j * X ω j) std) :=
            (by fun_prop : Measurable fun x : ℝ => x ^ 2).aestronglyMeasurable
          have htransport := (MeasureTheory.integrable_map_measure
            (μ := std) (f := fun ω : Vec d => ∑ j : Fin d, v j * X ω j)
            (g := fun x : ℝ => x ^ 2) hg_ae (hlin_meas v).aemeasurable).mp hIntReal
          simpa [Function.comp_def] using htransport
        have hmean_i :
            ∫ x : Vec d, x i
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) = 0 := by
          rw [hμC]
          rw [MeasureTheory.integral_map (φ := X)
            (f := fun x : Vec d => x i) hX.measurable.aemeasurable
            (measurable_pi_apply i).aestronglyMeasurable]
          let u : Fin d → ℝ := Pi.single i 1
          simpa [u, X, Pi.single_apply] using hlin_mean u
        have hsecond_sigma (i j : Fin d) :
            ∫ x : Vec d, x i * x j
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) = Sigma i j := by
          rw [hμC]
          rw [MeasureTheory.integral_map (φ := X)
            (f := fun x : Vec d => x i * x j) hX.measurable.aemeasurable
            (by fun_prop : Measurable fun x : Vec d => x i * x j).aestronglyMeasurable]
          let ei : Fin d → ℝ := Pi.single i 1
          let ej : Fin d → ℝ := Pi.single j 1
          let uP : Fin d → ℝ := ei + ej
          let uM : Fin d → ℝ := ei - ej
          have hsumP (ω : Vec d) :
              (∑ k : Fin d, uP k * X ω k) = X ω i + X ω j := by
            simp [uP, ei, ej, Pi.single_apply, add_mul, Finset.sum_add_distrib]
          have hsumM (ω : Vec d) :
              (∑ k : Fin d, uM k * X ω k) = X ω i - X ω j := by
            simp [uM, ei, ej, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
          have hpoint (ω : Vec d) :
              (∑ k : Fin d, uP k * X ω k) ^ 2 - (∑ k : Fin d, uM k * X ω k) ^ 2
                = 4 * (X ω i * X ω j) := by
            rw [hsumP, hsumM]
            ring
          have hInt4 :
              4 * (∫ ω : Vec d, X ω i * X ω j ∂std)
                = ∫ ω : Vec d,
                    ((∑ k : Fin d, uP k * X ω k) ^ 2
                      - (∑ k : Fin d, uM k * X ω k) ^ 2) ∂std := by
            rw [← MeasureTheory.integral_const_mul]
            apply MeasureTheory.integral_congr_ae
            filter_upwards with ω
            exact (hpoint ω).symm
          have hji : Sigma j i = Sigma i j := by
            simpa using congr_fun (congr_fun hSigma_sym i) j
          have hquadP :
              (∑ a : Fin d, ∑ b : Fin d, uP a * Sigma a b * uP b)
                = Sigma i i + Sigma i j + Sigma j i + Sigma j j := by
            simp only [uP, ei, ej, Pi.add_apply, Pi.single_apply]
            simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
            simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
            ring
          have hquadM :
              (∑ a : Fin d, ∑ b : Fin d, uM a * Sigma a b * uM b)
                = Sigma i i - Sigma i j - Sigma j i + Sigma j j := by
            simp only [uM, ei, ej, Pi.sub_apply, Pi.single_apply]
            simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
            simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
            ring
          have h4eq : (4 : ℝ) * (∫ ω : Vec d, X ω i * X ω j ∂std)
              = 4 * Sigma i j := by
            rw [hInt4]
            rw [MeasureTheory.integral_sub (hlin_integrable_sq uP) (hlin_integrable_sq uM)]
            rw [hlin_sq uP, hlin_sq uM, hquadP, hquadM, hji]
            ring
          simpa using mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h4eq
        have hstd_second (i j : Fin d) :
            ∫ ω : Vec d, X ω i * X ω j ∂std = Sigma i j := by
          have hint :
              ∫ x : Vec d, x i * x j
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (0 : Vec d) Sigma)
                = ∫ ω : Vec d, X ω i * X ω j ∂std := by
            rw [hμC]
            rw [MeasureTheory.integral_map (φ := X)
              (f := fun x : Vec d => x i * x j) hX.measurable.aemeasurable
              (by fun_prop : Measurable fun x : Vec d => x i * x j).aestronglyMeasurable]
          rw [← hint]
          exact hsecond_sigma i j
        let Ctau : Matrix (Fin d) (Fin d) ℝ := (tau ^ 2) • Sigma
        have hCtau_sym : Ctau.transpose = Ctau := by
          simp [Ctau, hSigma_sym]
        have hCtau_psd : Ctau.PosSemidef := by
          exact hSigma_pd.posSemidef.smul (sq_nonneg tau)
        have hμTau :
            Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Ctau
              = Measure.map
                  (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Ctau)
                  std := by
          have hCpart : (1 / 2 : ℝ) • (Ctau + Ctau.transpose) = Ctau := by
            rw [hCtau_sym, ← two_smul ℝ Ctau, smul_smul]
            norm_num
          simp only [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
          rw [hCpart, dif_pos hCtau_psd]
          simp only [zero_add, std,
            Statlib.StatFoundation.RandomVariable.Gaussian.standardPi,
            Statlib.StatFoundation.RandomVariable.Gaussian.standardReal]
          unfold Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
          have hHerm : Ctau.IsHermitian := by
            simpa [Matrix.IsHermitian] using hCtau_sym
          have hL : hCtau_psd.sqrt
              = hHerm.cfc (fun x : ℝ => Real.sqrt x) := by
            unfold Matrix.PosSemidef.sqrt Matrix.IsHermitian.cfc
            rfl
          have hnonneg : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Ctau := by
            dsimp [LE.le, Statlib.HighDim.MatrixAnalysis.matrixPartialOrder]
            simpa using hCtau_psd
          have hsqrt_cfc : CFC.sqrt Ctau
              = hHerm.cfc (fun x : ℝ => Real.sqrt x) := by
            rw [CFC.sqrt_eq_real_sqrt Ctau hnonneg]
            rw [cfcₙ_eq_cfc]
            exact hHerm.cfc_eq (fun x : ℝ => Real.sqrt x)
          rw [show hCtau_psd.sqrt = CFC.sqrt Ctau from hL.trans hsqrt_cfc.symm]
        have hXtau :=
          Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector.linearImage
            std X Sigma hX (tau • (1 : Matrix (Fin d) (Fin d) ℝ))
        have hXtau' :
            Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector std
              (fun ω : Vec d => tau • X ω) Ctau := by
          have hfun : (fun ω : Vec d =>
              (tau • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (X ω))
                = fun ω : Vec d => tau • X ω := by
            funext ω k
            change (∑ j : Fin d,
              (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) k j * X ω j) = tau • X ω k
            rw [Finset.sum_eq_single k]
            · simp [Matrix.smul_apply]
            · intro b _ hb
              have hkb : k ≠ b := Ne.symm hb
              simp [Matrix.one_apply, hkb]
            · intro hk
              simp at hk
          have hmat : (tau • (1 : Matrix (Fin d) (Fin d) ℝ)) * Sigma *
              (tau • (1 : Matrix (Fin d) (Fin d) ℝ)).transpose = Ctau := by
            simp [Ctau, pow_two, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.transpose_smul]
          rw [hfun, hmat] at hXtau
          exact hXtau
        have hXcan_tau :=
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
            hdpos Ctau hCtau_psd
        have hprior_eq_map :
            Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Ctau
              = Measure.map (fun ω : Vec d => tau • X ω) std := by
          rw [hμTau]
          exact (Statlib.StatFoundation.RandomVariable.Gaussian.map_eq_map_of_centeredGaussianVector
            std std (fun ω : Vec d => tau • X ω)
            (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Ctau)
            Ctau hXtau' hXcan_tau hCtau_psd).symm
        have hmean_tau (k : Fin d) :
            ∫ x : Vec d, x k
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Ctau) = 0 := by
          rw [hprior_eq_map]
          rw [MeasureTheory.integral_map (φ := fun ω : Vec d => tau • X ω)
            (f := fun x : Vec d => x k)
            ((hX.measurable.const_smul tau).aemeasurable)
            (measurable_pi_apply k).aestronglyMeasurable]
          have hbase := hlin_mean (Pi.single k (1 : ℝ))
          simp [Pi.smul_apply, Pi.single_apply] at hbase ⊢
          rw [MeasureTheory.integral_const_mul, hbase]
          simp
        have hmean_sigma (k : Fin d) :
            ∫ x : Vec d, x k
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) = 0 := by
          rw [hμC]
          rw [MeasureTheory.integral_map (φ := X) (f := fun x : Vec d => x k)
            hX.measurable.aemeasurable
            (measurable_pi_apply k).aestronglyMeasurable]
          have hbase := hlin_mean (Pi.single k (1 : ℝ))
          simp [X, Pi.single_apply] at hbase ⊢
          exact hbase
        have hsecond_tau (i j : Fin d) :
            ∫ x : Vec d, x i * x j
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Ctau)
              = (tau ^ 2) * Sigma i j := by
          rw [hprior_eq_map]
          rw [MeasureTheory.integral_map (φ := fun ω : Vec d => tau • X ω)
            (f := fun x : Vec d => x i * x j)
            ((hX.measurable.const_smul tau).aemeasurable)
            (by fun_prop : Measurable fun x : Vec d => x i * x j).aestronglyMeasurable]
          have hscale : ∫ ω : Vec d, (tau • X ω) i * (tau • X ω) j ∂std
              = (tau ^ 2) * ∫ ω : Vec d, X ω i * X ω j ∂std := by
            simp only [Pi.smul_apply, smul_eq_mul]
            rw [show (fun ω : Vec d => tau * X ω i * (tau * X ω j))
                = fun ω => (tau ^ 2) * (X ω i * X ω j) by
              funext ω; ring]
            rw [MeasureTheory.integral_const_mul]
          rw [hscale, hstd_second]
        have hlin_integrable (v : Fin d → ℝ) :
            Integrable (fun ω : Vec d => ∑ j : Fin d, v j * X ω j) std := by
          have hIntReal : Integrable (fun x : ℝ => x)
              (Measure.map (fun ω : Vec d => ∑ j : Fin d, v j * X ω j) std) := by
            rw [hlin_map v]
            exact MeasureTheory.memLp_one_iff_integrable.mp
              (ProbabilityTheory.memLp_id_gaussianReal 1)
          have htransport := (MeasureTheory.integrable_map_measure
            (μ := std) (f := fun ω : Vec d => ∑ j : Fin d, v j * X ω j)
            (g := fun x : ℝ => x) measurable_id.aestronglyMeasurable
            (hlin_meas v).aemeasurable).mp hIntReal
          simpa [Function.comp_def] using htransport
        have hstd_int_coord (i : Fin d) :
            Integrable (fun ω : Vec d => X ω i) std := by
          have h := hlin_integrable (Pi.single i (1 : ℝ))
          simpa [Pi.single_apply] using h
        have hstd_int_second (i j : Fin d) :
            Integrable (fun ω : Vec d => X ω i * X ω j) std := by
          let ei : Fin d → ℝ := Pi.single i 1
          let ej : Fin d → ℝ := Pi.single j 1
          let uP : Fin d → ℝ := ei + ej
          let uM : Fin d → ℝ := ei - ej
          have hsumP (ω : Vec d) :
              (∑ k : Fin d, uP k * X ω k) = X ω i + X ω j := by
            simp [uP, ei, ej, Pi.single_apply, add_mul, Finset.sum_add_distrib]
          have hsumM (ω : Vec d) :
              (∑ k : Fin d, uM k * X ω k) = X ω i - X ω j := by
            simp [uM, ei, ej, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
          have hdiff : Integrable (fun ω : Vec d =>
              (∑ k : Fin d, uP k * X ω k) ^ 2
                - (∑ k : Fin d, uM k * X ω k) ^ 2) std :=
            (hlin_integrable_sq uP).sub (hlin_integrable_sq uM)
          have hscaled : Integrable (fun ω : Vec d =>
              (1 / 4 : ℝ) * ((∑ k : Fin d, uP k * X ω k) ^ 2
                - (∑ k : Fin d, uM k * X ω k) ^ 2)) std :=
            hdiff.const_mul (1 / 4 : ℝ)
          convert hscaled using 1
          funext ω
          rw [hsumP, hsumM]
          ring
        haveI hFinSigma : MeasureTheory.IsFiniteMeasure
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) := by
          rw [hμC]
          infer_instance
        haveI hFinTau : MeasureTheory.IsFiniteMeasure
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Ctau) := by
          rw [hprior_eq_map]
          infer_instance
        have hSigma_int_coord (k : Fin d) :
            Integrable (fun x : Vec d => x k)
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) := by
          rw [hμC]
          exact (MeasureTheory.integrable_map_measure (μ := std) (f := X)
            (g := fun x : Vec d => x k) (measurable_pi_apply k).aestronglyMeasurable
            hX.measurable.aemeasurable).mpr (by simpa [X] using hstd_int_coord k)
        have hSigma_int_second (i j : Fin d) :
            Integrable (fun x : Vec d => x i * x j)
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) := by
          rw [hμC]
          exact (MeasureTheory.integrable_map_measure (μ := std) (f := X)
            (g := fun x : Vec d => x i * x j)
            (by fun_prop : Measurable fun x : Vec d => x i * x j).aestronglyMeasurable
            hX.measurable.aemeasurable).mpr (by simpa [X] using hstd_int_second i j)
        have hTau_int_coord (k : Fin d) :
            Integrable (fun x : Vec d => x k)
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Ctau) := by
          rw [hprior_eq_map]
          refine (MeasureTheory.integrable_map_measure (μ := std)
            (f := fun ω : Vec d => tau • X ω) (g := fun x : Vec d => x k)
            (measurable_pi_apply k).aestronglyMeasurable
            (hX.measurable.const_smul tau).aemeasurable).mpr ?_
          simpa [Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_comm]
            using (hstd_int_coord k).const_mul tau
        have hTau_int_second (i j : Fin d) :
            Integrable (fun x : Vec d => x i * x j)
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Ctau) := by
          rw [hprior_eq_map]
          refine (MeasureTheory.integrable_map_measure (μ := std)
            (f := fun ω : Vec d => tau • X ω) (g := fun x : Vec d => x i * x j)
            (by fun_prop : Measurable fun x : Vec d => x i * x j).aestronglyMeasurable
            (hX.measurable.const_smul tau).aemeasurable).mpr ?_
          have hbase := (hstd_int_second i j).const_mul (tau ^ 2)
          convert hbase using 1
          funext ω
          simp [Function.comp_def, Pi.smul_apply, smul_eq_mul]
          ring
        let μP : Measure (Vec d) :=
          Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Ctau
        let μZ : Measure (Vec d) :=
          Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma
        haveI hProbZ : MeasureTheory.IsProbabilityMeasure μZ := by
          constructor
          dsimp [μZ]
          rw [hμC, Measure.map_apply hX.measurable MeasurableSet.univ]
          simp
        haveI hProbP : MeasureTheory.IsProbabilityMeasure μP := by
          constructor
          dsimp [μP]
          rw [hprior_eq_map]
          calc
            (Measure.map (fun ω => tau • X ω) std) Set.univ
                = std ((fun ω => tau • X ω) ⁻¹' Set.univ) :=
                  Measure.map_apply (hX.measurable.const_smul tau) MeasurableSet.univ
            _ = 1 := by simp
        change (∫ p : Vec d × Vec d, R p i * R p j ∂(μP.prod μZ)
            = (tau ^ 2 / (1 + tau ^ 2)) * Sigma i j)
          ∧ Integrable (fun p : Vec d × Vec d => R p i * R p j) (μP.prod μZ)
        have hIntTT :
            ∫ p : Vec d × Vec d, p.1 i * p.1 j ∂(μP.prod μZ)
              = (tau ^ 2) * Sigma i j := by
          calc
            ∫ p : Vec d × Vec d, p.1 i * p.1 j ∂(μP.prod μZ)
                = (∫ t : Vec d, t i * t j ∂μP) * (∫ _ : Vec d, (1 : ℝ) ∂μZ) := by
                  simpa [mul_one] using
                    (MeasureTheory.integral_prod_mul (μ := μP) (ν := μZ)
                      (f := fun t : Vec d => t i * t j) (g := fun _ : Vec d => (1 : ℝ)))
            _ = (tau ^ 2 * Sigma i j) := by simp [μP, hsecond_tau i j]
        have hIntZZ :
            ∫ p : Vec d × Vec d, p.2 i * p.2 j ∂(μP.prod μZ)
              = Sigma i j := by
          calc
            ∫ p : Vec d × Vec d, p.2 i * p.2 j ∂(μP.prod μZ)
                = (∫ _ : Vec d, (1 : ℝ) ∂μP) * (∫ t : Vec d, t i * t j ∂μZ) := by
                  simpa [one_mul] using
                    (MeasureTheory.integral_prod_mul (μ := μP) (ν := μZ)
                      (f := fun _ : Vec d => (1 : ℝ)) (g := fun t : Vec d => t i * t j))
            _ = Sigma i j := by simp [μZ, hsecond_sigma i j]
        have hIntTZ :
            ∫ p : Vec d × Vec d, p.1 i * p.2 j ∂(μP.prod μZ) = 0 := by
          calc
            ∫ p : Vec d × Vec d, p.1 i * p.2 j ∂(μP.prod μZ)
                = (∫ t : Vec d, t i ∂μP) * (∫ t : Vec d, t j ∂μZ) :=
                  MeasureTheory.integral_prod_mul (μ := μP) (ν := μZ)
                    (f := fun t : Vec d => t i) (g := fun t : Vec d => t j)
            _ = 0 := by simp [μP, μZ, hmean_tau i, hmean_sigma j]
        have hIntZT :
            ∫ p : Vec d × Vec d, p.1 j * p.2 i ∂(μP.prod μZ) = 0 := by
          calc
            ∫ p : Vec d × Vec d, p.1 j * p.2 i ∂(μP.prod μZ)
                = (∫ t : Vec d, t j ∂μP) * (∫ t : Vec d, t i ∂μZ) :=
                  MeasureTheory.integral_prod_mul (μ := μP) (ν := μZ)
                    (f := fun t : Vec d => t j) (g := fun t : Vec d => t i)
            _ = 0 := by simp [μP, μZ, hmean_tau j, hmean_sigma i]
        have hIntTTi : Integrable (fun p : Vec d × Vec d => p.1 i * p.1 j) (μP.prod μZ) :=
          (hTau_int_second i j).comp_fst μZ
        have hIntZZi : Integrable (fun p : Vec d × Vec d => p.2 i * p.2 j) (μP.prod μZ) :=
          (hSigma_int_second i j).comp_snd μP
        have hIntTZi : Integrable (fun p : Vec d × Vec d => p.1 i * p.2 j) (μP.prod μZ) :=
          (hTau_int_coord i).mul_prod (hSigma_int_coord j)
        have hIntZTi : Integrable (fun p : Vec d × Vec d => p.1 j * p.2 i) (μP.prod μZ) :=
          (hTau_int_coord j).mul_prod (hSigma_int_coord i)
        have hIntBCi : Integrable (fun p : Vec d × Vec d =>
            p.1 i * p.2 j + p.1 j * p.2 i) (μP.prod μZ) :=
          hIntTZi.add hIntZTi
        let A : Vec d × Vec d → ℝ := fun p => p.1 i * p.1 j
        let B : Vec d × Vec d → ℝ := fun p => p.1 i * p.2 j
        let Cc : Vec d × Vec d → ℝ := fun p => p.1 j * p.2 i
        let D : Vec d × Vec d → ℝ := fun p => p.2 i * p.2 j
        have hAint : Integrable A (μP.prod μZ) := by simpa [A] using hIntTTi
        have hBint : Integrable B (μP.prod μZ) := by simpa [B] using hIntTZi
        have hCint : Integrable Cc (μP.prod μZ) := by simpa [Cc] using hIntZTi
        have hDint : Integrable D (μP.prod μZ) := by simpa [D] using hIntZZi
        have hBCint : Integrable (fun p => B p + Cc p) (μP.prod μZ) := hBint.add hCint
        have hAs : Integrable (fun p => (1 - alpha) ^ 2 * A p) (μP.prod μZ) :=
          hAint.const_mul _
        have hBCs : Integrable (fun p => (1 - alpha) * alpha * (B p + Cc p))
            (μP.prod μZ) := hBCint.const_mul _
        have hDs : Integrable (fun p => alpha ^ 2 * D p) (μP.prod μZ) :=
          hDint.const_mul _
        have hSubInt : Integrable (fun p =>
            (1 - alpha) ^ 2 * A p - (1 - alpha) * alpha * (B p + Cc p))
            (μP.prod μZ) := hAs.sub hBCs
        have hexpand : ∀ p : Vec d × Vec d,
            R p i * R p j
              = (1 - alpha) ^ 2 * A p - (1 - alpha) * alpha * (B p + Cc p)
                + alpha ^ 2 * D p := by
          intro p
          simp only [A, B, Cc, D, R, residual, Pi.sub_apply, Pi.smul_apply,
            Pi.add_apply, smul_eq_mul]
          ring
        have hIntExpanded :
            ∫ p : Vec d × Vec d, R p i * R p j ∂(μP.prod μZ)
              = (1 - alpha) ^ 2 * ((tau ^ 2) * Sigma i j)
                + alpha ^ 2 * Sigma i j := by
          rw [show (fun p : Vec d × Vec d => R p i * R p j)
              = fun p => ((1 - alpha) ^ 2 * A p
                  - (1 - alpha) * alpha * (B p + Cc p)) + alpha ^ 2 * D p by
            funext p; exact hexpand p]
          rw [MeasureTheory.integral_add hSubInt hDs]
          rw [MeasureTheory.integral_sub hAs hBCs]
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul]
          rw [MeasureTheory.integral_add hBint hCint]
          simp [A, B, Cc, D, hIntTT, hIntTZ, hIntZT, hIntZZ]
        have hRint : Integrable (fun p : Vec d × Vec d => R p i * R p j)
            (μP.prod μZ) := by
          rw [show (fun p : Vec d × Vec d => R p i * R p j)
              = fun p => ((1 - alpha) ^ 2 * A p
                  - (1 - alpha) * alpha * (B p + Cc p)) + alpha ^ 2 * D p by
            funext p; exact hexpand p]
          exact hSubInt.add hDs
        refine ⟨?_, hRint⟩
        calc
          ∫ p : Vec d × Vec d, R p i * R p j ∂(μP.prod μZ)
              = (1 - alpha) ^ 2 * ((tau ^ 2) * Sigma i j)
                + alpha ^ 2 * Sigma i j := hIntExpanded
          _ = ((1 - alpha) ^ 2 * tau ^ 2 + alpha ^ 2) * Sigma i j := by ring
          _ = (tau ^ 2 / (1 + tau ^ 2)) * Sigma i j := by rw [hcoef]
    have hterm_int (i j : Fin d) :
        Integrable (fun p : Vec d × Vec d => H i j * (R p i * R p j)) μjoint :=
      ((hcoord i j).2).const_mul (H i j)
    have hinner_int (i : Fin d) :
        Integrable (fun p : Vec d × Vec d =>
          ∑ j : Fin d, H i j * (R p i * R p j)) μjoint :=
      integrable_finset_sum (s := Finset.univ) (fun j _ => hterm_int i j)
    have hsum_int : Integrable (fun p : Vec d × Vec d =>
        ∑ i : Fin d, ∑ j : Fin d, H i j * (R p i * R p j)) μjoint :=
      integrable_finset_sum (s := Finset.univ) (fun i _ => hinner_int i)
    have hfun :
        (fun p : Vec d × Vec d => eucDot (R p) (H.mulVec (R p)))
          = fun p : Vec d × Vec d =>
              ∑ i : Fin d, ∑ j : Fin d, H i j * (R p i * R p j) := by
      funext p
      simp only [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hfactor :
        (∑ i : Fin d, ∑ j : Fin d,
            H i j * ((tau ^ 2 / (1 + tau ^ 2)) * Sigma i j))
          = (tau ^ 2 / (1 + tau ^ 2)) *
              (∑ i : Fin d, ∑ j : Fin d, H i j * Sigma i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have htrace :
        (∑ i : Fin d, ∑ j : Fin d, H i j * Sigma i j)
          = Matrix.trace (Sigma * H) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hij : H j i = H i j := by
        simpa using congr_fun (congr_fun hH_sym i) j
      rw [hij]
      ring
    rw [hfun]
    calc
      ∫ p : Vec d × Vec d,
          ∑ i : Fin d, ∑ j : Fin d, H i j * (R p i * R p j) ∂μjoint
          = ∑ i : Fin d, ∫ p : Vec d × Vec d,
              ∑ j : Fin d, H i j * (R p i * R p j) ∂μjoint :=
            MeasureTheory.integral_finset_sum (s := Finset.univ)
              (fun i _ => hinner_int i)
      _ = ∑ i : Fin d, ∑ j : Fin d,
            ∫ p : Vec d × Vec d, H i j * (R p i * R p j) ∂μjoint := by
            apply Finset.sum_congr rfl
            intro i hi
            exact MeasureTheory.integral_finset_sum (s := Finset.univ)
              (fun j _ => hterm_int i j)
      _ = ∑ i : Fin d, ∑ j : Fin d,
            H i j * ((tau ^ 2 / (1 + tau ^ 2)) * Sigma i j) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            rw [MeasureTheory.integral_const_mul, (hcoord i j).1]
      _ = (tau ^ 2 / (1 + tau ^ 2)) *
            Matrix.trace (Sigma * H) := by
            rw [hfactor, htrace]
  simpa [posteriorRisk, prior, μjoint] using hint_congr.trans h_moment
  /- @proof-region region.target-node.session.dce69536b6f2a167 end -/

end Statlib.Imported

