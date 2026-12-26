import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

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
theorem scaled_sample_mean_gaussian_law_4429797a : ∀ (d n : ℕ) (hn : 0 < n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef),
    Measure.map
      (fun x : Fin n → Vec d => Real.sqrt (n : ℝ) • sampleMean n x)
      (sampleMeasure n (0 : Vec d) Sigma) =
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Fin d → ℝ) Sigma := by
  /- @proof-region region.target-node.session.940c5f61aed4adcf begin -/
  intro d n hn Sigma hSigma_symm hSigma_psd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_n_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hSigma_half : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    simpa [hSigma_symm, ← two_smul ℝ Sigma, smul_smul] using hSigma_psd
  haveI hG : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    simp only [dif_pos hSigma_half]
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  haveI hP : IsProbabilityMeasure (sampleMeasure n (0 : Vec d) Sigma) := by
    unfold sampleMeasure
    infer_instance
  have hgamma_eq :
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma =
        Measure.map
          (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
            Sigma)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
      Statlib.StatFoundation.RandomVariable.Gaussian.standardReal
    rw [dif_pos hSigma_half]
    have hsqrt : hSigma_half.sqrt = CFC.sqrt Sigma := by
      have hB_sq : hSigma_half.sqrt * hSigma_half.sqrt =
          ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := by
        let H := hSigma_half.isHermitian
        let U : Matrix (Fin d) (Fin d) ℝ := ↑H.eigenvectorUnitary
        let D : Matrix (Fin d) (Fin d) ℝ :=
          Matrix.diagonal ((fun x => Real.sqrt x) ∘ H.eigenvalues)
        change (U * D * star U) * (U * D * star U) =
          ((1 / 2 : ℝ) • (Sigma + Sigma.transpose))
        have hU : star U * U = 1 := by
          exact Unitary.coe_star_mul_self H.eigenvectorUnitary
        have hDD : D * D = Matrix.diagonal H.eigenvalues := by
          simp only [D, Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          exact Real.mul_self_sqrt (hSigma_half.eigenvalues_nonneg i)
        have hspec : U * Matrix.diagonal H.eigenvalues * star U =
            ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := by
          have h' := H.spectral_theorem.symm
          rw [Unitary.conjStarAlgAut_apply] at h'
          simpa [U, H, Matrix.diagonal] using h'
        calc
          (U * D * star U) * (U * D * star U)
              = (U * D) * (star U * U) * (D * star U) := by noncomm_ring
          _ = (U * D) * 1 * (D * star U) := by rw [hU]
          _ = U * (D * D) * star U := by noncomm_ring
          _ = U * Matrix.diagonal H.eigenvalues * star U := by rw [hDD]
          _ = ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := hspec
      have hB_psd : hSigma_half.sqrt.PosSemidef := by
        let H := hSigma_half.isHermitian
        let U : Matrix (Fin d) (Fin d) ℝ := ↑H.eigenvectorUnitary
        let D : Matrix (Fin d) (Fin d) ℝ :=
          Matrix.diagonal ((fun x => Real.sqrt x) ∘ H.eigenvalues)
        change (U * D * star U).PosSemidef
        have hUstar_unit : IsUnit (star U) := by
          refine ⟨⟨star U, U, ?_, ?_⟩, rfl⟩
          · exact Unitary.coe_star_mul_self H.eigenvectorUnitary
          · exact Unitary.coe_mul_star_self H.eigenvectorUnitary
        have hD_psd : D.PosSemidef := by
          apply Matrix.PosSemidef.diagonal
          intro i
          exact Real.sqrt_nonneg _
        have hconj := (Matrix.IsUnit.posSemidef_star_left_conjugate_iff
          (U := star U) (x := D) hUstar_unit).mpr hD_psd
        simpa [U, D, star_star] using hconj
      have hAeq : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
        simpa [hSigma_symm, ← two_smul ℝ Sigma, smul_smul]
      have hB_eq : hSigma_half.sqrt =
          CFC.sqrt ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := by
        apply (Matrix.PosSemidef.eq_sqrt_iff_sq_eq hB_psd hSigma_half).mpr
        simpa [pow_two] using hB_sq
      exact hB_eq.trans (congrArg CFC.sqrt hAeq)
    rw [hsqrt]
    simp
  have hcanon :
      Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
        (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
          Sigma)
        Sigma := by
    by_cases hd : 0 < d
    · exact Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
        hd Sigma hSigma_psd
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst d
      haveI hprob0 : IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi 0) := by
        unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
        infer_instance
      refine ⟨?_, ?_, ?_⟩
      · have hconst :
            Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
              Sigma = fun _ : Fin 0 → ℝ => (0 : Fin 0 → ℝ) := by
          funext z i
          exact Fin.elim0 i
        rw [hconst]
        exact measurable_const
      · intro u
        simpa using (integrable_const (1 : ℝ)
          (μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi 0))
      · intro u
        simp
  have hGvec :
      Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)
        (id : Vec d → Vec d) Sigma := by
    let φ : Vec d → Vec d :=
      Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Sigma
    have hφ_meas : Measurable φ := hcanon.measurable
    refine ⟨measurable_id, ?_, ?_⟩
    · intro u
      let g : Vec d → ℝ := fun y => Real.exp (∑ j : Fin d, u j * y j)
      have hg_aes : AEStronglyMeasurable g
          (Measure.map φ
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
        exact (by fun_prop : Continuous g).aestronglyMeasurable
      have hcomp : Integrable (g ∘ φ)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
        simpa [g, Function.comp_def, φ, id] using hcanon.integrable_exp u
      rw [hgamma_eq]
      exact (MeasureTheory.integrable_map_measure hg_aes
        hφ_meas.aemeasurable).mpr hcomp
    · intro u
      let g : Vec d → ℝ := fun y => Real.exp (∑ j : Fin d, u j * y j)
      have hg_aes : AEStronglyMeasurable g
          (Measure.map φ
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
        exact (by fun_prop : Continuous g).aestronglyMeasurable
      calc
        (∫ y : Vec d, Real.exp (∑ j : Fin d, u j * (id y) j)
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma))
            = ∫ y : Vec d, g y
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) := by rfl
        _ = ∫ y : Vec d, g y ∂Measure.map φ
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
              rw [hgamma_eq]
        _ = ∫ z : Vec d, g (φ z)
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
              exact MeasureTheory.integral_map hφ_meas.aemeasurable hg_aes
        _ = Real.exp ((∑ i : Fin d, ∑ j : Fin d, u i * Sigma i j * u j) / 2) := by
              simpa [g, φ, Function.comp_def] using hcanon.mgf_eq u
  have hPvec :
      Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        (sampleMeasure n (0 : Vec d) Sigma)
        (fun x : Fin n → Vec d => Real.sqrt (n : ℝ) • sampleMean n x)
        Sigma := by
    let W : (Fin n → Vec d) → Vec d :=
      fun x => Real.sqrt (n : ℝ) • sampleMean n x
    have hcoef : Real.sqrt (n : ℝ) * (1 / (n : ℝ)) =
        1 / Real.sqrt (n : ℝ) := by
      field_simp [hn_pos.ne', hsqrt_n_ne]
      exact Real.sq_sqrt hn_pos.le
    have hW_apply (x : Fin n → Vec d) (j : Fin d) :
        W x j = (1 / Real.sqrt (n : ℝ)) * ∑ i : Fin n, x i j := by
      simp only [W, Pi.smul_apply, sampleMean, Finset.sum_apply, smul_eq_mul]
      rw [← mul_assoc, hcoef]
    have hsum (u : Fin d → ℝ) (x : Fin n → Vec d) :
        ∑ j : Fin d, u j * W x j =
          ∑ i : Fin n, ∑ j : Fin d, (u j / Real.sqrt (n : ℝ)) * x i j := by
      calc
        ∑ j : Fin d, u j * W x j
            = ∑ j : Fin d,
                u j * ((1 / Real.sqrt (n : ℝ)) * ∑ i : Fin n, x i j) := by
                exact Finset.sum_congr rfl fun j _ => by rw [hW_apply]
        _ = ∑ j : Fin d, ∑ i : Fin n,
                (u j / Real.sqrt (n : ℝ)) * x i j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [← mul_assoc, Finset.mul_sum]
                simp [div_eq_mul_inv]
        _ = ∑ i : Fin n, ∑ j : Fin d,
                (u j / Real.sqrt (n : ℝ)) * x i j := Finset.sum_comm
    have hexp (u : Fin d → ℝ) (x : Fin n → Vec d) :
        Real.exp (∑ j : Fin d, u j * W x j) =
          ∏ i : Fin n,
            Real.exp (∑ j : Fin d, (u j / Real.sqrt (n : ℝ)) * x i j) := by
      rw [hsum u x, Real.exp_sum]
    refine ⟨?_, ?_, ?_⟩
    · change Measurable W
      unfold W sampleMean
      fun_prop
    · intro u
      let v : Fin d → ℝ := fun j => u j / Real.sqrt (n : ℝ)
      have hfac : ∀ _ : Fin n,
          Integrable (fun y : Vec d => Real.exp (∑ j : Fin d, v j * y j))
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) :=
        fun _ => hGvec.integrable_exp v
      have hprod : Integrable
          (fun x : Fin n → Vec d =>
            ∏ i : Fin n, Real.exp (∑ j : Fin d, v j * x i j))
          (Measure.pi fun _ : Fin n =>
            Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) :=
        MeasureTheory.Integrable.fintype_prod hfac
      have hfun :
          (fun x : Fin n → Vec d => Real.exp (∑ j : Fin d, u j * W x j)) =
            (fun x : Fin n → Vec d =>
              ∏ i : Fin n, Real.exp (∑ j : Fin d, v j * x i j)) := by
        funext x
        exact hexp u x
      change Integrable
        (fun x : Fin n → Vec d => Real.exp (∑ j : Fin d, u j * W x j))
        (sampleMeasure n (0 : Vec d) Sigma)
      rw [hfun]
      unfold sampleMeasure
      exact hprod
    · intro u
      let v : Fin d → ℝ := fun j => u j / Real.sqrt (n : ℝ)
      have hfun :
          (fun x : Fin n → Vec d => Real.exp (∑ j : Fin d, u j * W x j)) =
            (fun x : Fin n → Vec d =>
              ∏ i : Fin n, Real.exp (∑ j : Fin d, v j * x i j)) := by
        funext x
        exact hexp u x
      have hinner (a b : Fin d) :
          v a * Sigma a b * v b =
            (u a * Sigma a b * u b) /
              (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
        simp only [v, div_eq_mul_inv]
        ring
      have hvsum :
          (∑ a : Fin d, ∑ b : Fin d, v a * Sigma a b * v b) =
            (∑ a : Fin d, ∑ b : Fin d, u a * Sigma a b * u b) /
              (n : ℝ) := by
        simp_rw [hinner]
        simp_rw [← Finset.sum_div]
        rw [Real.mul_self_sqrt hn_pos.le]
      have hscale :
          (n : ℝ) * (∑ a : Fin d, ∑ b : Fin d, v a * Sigma a b * v b) =
            ∑ a : Fin d, ∑ b : Fin d, u a * Sigma a b * u b := by
        rw [hvsum]
        field_simp [hn_pos.ne']
      have harg :
          (n : ℝ) * ((∑ a : Fin d, ∑ b : Fin d,
              v a * Sigma a b * v b) / 2) =
            (∑ a : Fin d, ∑ b : Fin d,
              u a * Sigma a b * u b) / 2 := by
        calc
          (n : ℝ) * ((∑ a : Fin d, ∑ b : Fin d,
              v a * Sigma a b * v b) / 2)
              = ((n : ℝ) * (∑ a : Fin d, ∑ b : Fin d,
                  v a * Sigma a b * v b)) / 2 := by ring
          _ = (∑ a : Fin d, ∑ b : Fin d,
                u a * Sigma a b * u b) / 2 := by rw [hscale]
      calc
        (∫ x : Fin n → Vec d,
            Real.exp (∑ j : Fin d, u j * W x j)
              ∂(sampleMeasure n (0 : Vec d) Sigma))
            = ∫ x : Fin n → Vec d,
                ∏ i : Fin n, Real.exp (∑ j : Fin d, v j * x i j)
                ∂(Measure.pi fun _ : Fin n =>
                  Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (0 : Vec d) Sigma) := by
                rw [hfun]
                unfold sampleMeasure
                rfl
        _ = ∏ _ : Fin n,
              ∫ y : Vec d, Real.exp (∑ j : Fin d, v j * y j)
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (0 : Vec d) Sigma) := by
                exact MeasureTheory.integral_fintype_prod_eq_prod
                  (fun (_ : Fin n) (y : Vec d) =>
                    Real.exp (∑ j : Fin d, v j * y j))
        _ = ∏ _ : Fin n,
              Real.exp ((∑ a : Fin d, ∑ b : Fin d,
                v a * Sigma a b * v b) / 2) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                exact hGvec.mgf_eq v
        _ = Real.exp (∑ _ : Fin n,
              ((∑ a : Fin d, ∑ b : Fin d,
                v a * Sigma a b * v b) / 2)) := by
                rw [← Real.exp_sum]
        _ = Real.exp ((n : ℝ) *
              ((∑ a : Fin d, ∑ b : Fin d,
                v a * Sigma a b * v b) / 2)) := by
                congr 1
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
        _ = Real.exp ((∑ a : Fin d, ∑ b : Fin d,
              u a * Sigma a b * u b) / 2) := by rw [harg]
  simpa using
    (Statlib.StatFoundation.RandomVariable.Gaussian.map_eq_map_of_centeredGaussianVector
      (sampleMeasure n (0 : Vec d) Sigma)
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma)
      (fun x : Fin n → Vec d => Real.sqrt (n : ℝ) • sampleMean n x)
      (id : Vec d → Vec d)
      Sigma hPvec hGvec hSigma_psd)
  /- @proof-region region.target-node.session.940c5f61aed4adcf end -/

end Statlib.Imported

