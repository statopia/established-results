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
theorem gaussian_covariance_tail_4c3d08c1 : ∀ (d : ℕ) (lamOver : ℝ) (hlam : 0 < lamOver)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (hSigma_le : (lamOver • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma).PosSemidef),
    (∃ A : Matrix (Fin d) (Fin d) ℝ,
      A.transpose = A ∧ A * A = Sigma ∧ A.PosSemidef ∧
      Measure.map (fun G : Vec d => A.mulVec G)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma ∧
      ∀ G : Vec d,
        eucNorm (A.mulVec G) ^ 2 = eucDot G (Sigma.mulVec G) ∧
        eucDot G (Sigma.mulVec G) ≤ lamOver * eucNorm G ^ 2) ∧
    (∀ a : ℝ, 0 < a →
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma).real {z : Vec d | a < eucNorm z} ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2) / (4 * lamOver))) := by
  /- @proof-region region.target-node.session.4a4a867d9dd7b039 begin -/
  intro d lamOver hlam Sigma hSigma_symm hSigma_psd hSigma_le
  have sqrt_psd : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef),
      hM.sqrt.PosSemidef := by
    intro M hM
    unfold Matrix.PosSemidef.sqrt
    apply (Matrix.IsUnit.posSemidef_star_right_conjugate_iff ?_).mpr
    · apply Matrix.PosSemidef.diagonal
      intro i
      exact Real.sqrt_nonneg _
    · refine isUnit_iff_exists.mpr ⟨star (↑hM.isHermitian.eigenvectorUnitary), ?_, ?_⟩
      · simpa using (Matrix.UnitaryGroup.star_mul_self
          (star hM.isHermitian.eigenvectorUnitary))
      · simpa using (Matrix.UnitaryGroup.star_mul_self
          hM.isHermitian.eigenvectorUnitary)
  have sqrt_sq : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef),
      hM.sqrt * hM.sqrt = M := by
    intro M hM
    let U : Matrix (Fin d) (Fin d) ℝ := ↑hM.isHermitian.eigenvectorUnitary
    have hUstar : U * star U = 1 := by
      simpa [U] using (Matrix.UnitaryGroup.star_mul_self
        (star hM.isHermitian.eigenvectorUnitary))
    have hstarU : star U * U = 1 := by
      simpa [U] using (Matrix.UnitaryGroup.star_mul_self
        hM.isHermitian.eigenvectorUnitary)
    have hdiag :=
      Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary hM.isHermitian
    rw [Unitary.conjStarAlgAut_apply] at hdiag
    have hdiag' : star U * M * U =
        Matrix.diagonal (fun i => hM.isHermitian.eigenvalues i) := by
      simpa [U] using hdiag
    have hrecon : M =
        U * Matrix.diagonal (fun i => hM.isHermitian.eigenvalues i) * star U := by
      calc
        M = (U * star U) * M * (U * star U) := by simp [hUstar]
        _ = U * (star U * M * U) * star U := by noncomm_ring
        _ = U * Matrix.diagonal (fun i => hM.isHermitian.eigenvalues i) * star U := by
          rw [hdiag']
    have hsqrtlen : (fun i => Real.sqrt (hM.isHermitian.eigenvalues i) *
        Real.sqrt (hM.isHermitian.eigenvalues i)) =
        fun i => hM.isHermitian.eigenvalues i := by
      funext i
      exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
    let D : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal ((fun x => Real.sqrt x) ∘ hM.isHermitian.eigenvalues)
    unfold Matrix.PosSemidef.sqrt
    change (U * D * star U) * (U * D * star U) = M
    calc
      (U * D * star U) * (U * D * star U)
          = U * D * (star U * U) * D * star U := by noncomm_ring
      _ = U * D * 1 * D * star U := by rw [hstarU]
      _ = U * (D * D) * star U := by noncomm_ring
      _ = U * Matrix.diagonal
            (fun i => Real.sqrt (hM.isHermitian.eigenvalues i) *
              Real.sqrt (hM.isHermitian.eigenvalues i)) * star U := by
          simp [D, Matrix.diagonal_mul_diagonal]
      _ = U * Matrix.diagonal (fun i => hM.isHermitian.eigenvalues i) * star U := by
          rw [hsqrtlen]
      _ = M := hrecon.symm
  have sqrt_eq_cfc : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.PosSemidef),
      hM.sqrt = CFC.sqrt M := by
    intro M hM
    symm
    apply (Matrix.PosSemidef.sqrt_eq_iff_eq_sq hM (sqrt_psd M hM)).mpr
    simpa [pow_two] using (sqrt_sq M hM).symm
  constructor
  · refine ⟨CFC.sqrt Sigma, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (Matrix.PosSemidef.isHermitian
        (Matrix.PosSemidef.posSemidef_sqrt (A := Sigma))).eq
    · exact Matrix.PosSemidef.sqrt_mul_self hSigma_psd
    · exact Matrix.PosSemidef.posSemidef_sqrt
    · unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      have hIeq : ((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
          (1 : Matrix (Fin d) (Fin d) ℝ).transpose)) = 1 := by
        rw [show (1 : Matrix (Fin d) (Fin d) ℝ).transpose = 1 by simp,
          ← two_smul ℝ (1 : Matrix (Fin d) (Fin d) ℝ), smul_smul]
        norm_num
      have hSeq : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
        rw [hSigma_symm, ← two_smul ℝ Sigma, smul_smul]
        norm_num
      rw [hIeq, hSeq]
      rw [dif_pos (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)), dif_pos hSigma_psd]
      have hIroot : (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)).sqrt = 1 := by
        rw [sqrt_eq_cfc _ (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)), CFC.sqrt_one]
      have hSroot : hSigma_psd.sqrt = CFC.sqrt Sigma := sqrt_eq_cfc Sigma hSigma_psd
      rw [hIroot, hSroot]
      simp only [Pi.add_apply, Pi.zero_apply, zero_add]
      have hid : (fun y : Vec d => (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ y) = id := by
        funext y
        simp
      rw [hid, Measure.map_id]
    · intro G
      have hnorm_sq : eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2 =
          eucDot ((CFC.sqrt Sigma).mulVec G) ((CFC.sqrt Sigma).mulVec G) := by
        unfold eucNorm
        rw [Real.sq_sqrt]
        apply Finset.sum_nonneg
        intro i _
        exact mul_self_nonneg _
      have hquad :=
        Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_quadratic
          Sigma hSigma_psd G
      constructor
      · rw [hnorm_sq, eucDot]
        simp only [pow_two] at hquad ⊢
        rw [hquad]
        simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      · have hnorm_sq_G : eucNorm G ^ 2 = eucDot G G := by
          unfold eucNorm
          rw [Real.sq_sqrt]
          apply Finset.sum_nonneg
          intro i _
          exact mul_self_nonneg _
        have hmv : ((lamOver • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma).mulVec G) =
            lamOver • G - Sigma.mulVec G := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hpsd := Matrix.PosSemidef.dotProduct_mulVec_nonneg hSigma_le G
        rw [hmv] at hpsd
        have hpsd' : 0 ≤ eucDot G (lamOver • G - Sigma.mulVec G) := by
          simpa [eucDot, dotProduct] using hpsd
        have hsplit : eucDot G (lamOver • G - Sigma.mulVec G) =
            lamOver * eucDot G G - eucDot G (Sigma.mulVec G) := by
          rw [eucDot, eucDot, eucDot, Finset.mul_sum, ← Finset.sum_sub_distrib]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hsplit] at hpsd'
        rw [hnorm_sq_G]
        linarith
  · intro a ha
    have hμS : Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma =
        Measure.map (fun G : Vec d => (CFC.sqrt Sigma).mulVec G)
          (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      have hSeq : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
        rw [hSigma_symm, ← two_smul ℝ Sigma, smul_smul]
        norm_num
      rw [hSeq, dif_pos hSigma_psd]
      have hSroot : hSigma_psd.sqrt = CFC.sqrt Sigma := sqrt_eq_cfc Sigma hSigma_psd
      rw [hSroot]
      simp only [Pi.add_apply, Pi.zero_apply, zero_add]
    have hscalar_int : ∫ x : ℝ, Real.exp (x ^ 2 / 4) ∂gaussianReal 0 1 =
        Real.sqrt 2 := by
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul
        (by norm_num : (1 : NNReal) ≠ 0)]
      have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (x ^ 2 / 4)) =
          fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        funext x
        rw [ProbabilityTheory.gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
        rw [mul_assoc, ← Real.exp_add]
        have harg : -(x ^ 2) / 2 + x ^ 2 / 4 = -(1 / 4 : ℝ) * x ^ 2 := by
          ring
        rw [harg]
      rw [hfun, MeasureTheory.integral_const_mul, integral_gaussian (1 / 4)]
      have h4 : Real.sqrt (Real.pi / (1 / 4)) = 2 * Real.sqrt Real.pi := by
        rw [show Real.pi / (1 / 4) = 4 * Real.pi by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      rw [h4]
      have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hsqrt2pi]
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
      have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hpi_ne, h2_ne]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hscalar_integrable : Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4))
        (gaussianReal 0 1) := by
      apply MeasureTheory.Integrable.of_integral_ne_zero
      rw [hscalar_int]
      positivity
    have hfun_prod : (fun G : Fin d → ℝ => Real.exp (eucNorm G ^ 2 / 4)) =
        fun G => ∏ i, Real.exp ((G i) ^ 2 / 4) := by
      funext G
      have hsq : eucNorm G ^ 2 = eucDot G G := by
        unfold eucNorm
        rw [Real.sq_sqrt]
        apply Finset.sum_nonneg
        intro i _
        exact mul_self_nonneg _
      rw [hsq, eucDot]
      simp only [Finset.sum_div, pow_two]
      rw [← Real.exp_sum]
    have hprod_integrable : Integrable (fun G : Fin d → ℝ => Real.exp (eucNorm G ^ 2 / 4))
        (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
      rw [hfun_prod]
      exact MeasureTheory.Integrable.fintype_prod (fun _ => hscalar_integrable)
    have hprod_int : ∫ G : Fin d → ℝ, Real.exp (eucNorm G ^ 2 / 4)
        ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) =
        (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [hfun_prod]
      rw [MeasureTheory.integral_fintype_prod_eq_pow
        (f := fun x : ℝ => Real.exp (x ^ 2 / 4)) (μ := gaussianReal 0 1)]
      simp only [Fintype.card_fin, hscalar_int]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    let ell : ℝ := 1 / (4 * lamOver)
    have hbound : ∀ G : Vec d,
        eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2 ≤ lamOver * eucNorm G ^ 2 := by
      intro G
      have hnorm_AG : eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2 =
          eucDot ((CFC.sqrt Sigma).mulVec G) ((CFC.sqrt Sigma).mulVec G) := by
        unfold eucNorm
        rw [Real.sq_sqrt]
        exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      have hnorm_AG_eq : eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2 =
          eucDot G (Sigma.mulVec G) := by
        have hquad :=
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_quadratic
            Sigma hSigma_psd G
        rw [hnorm_AG, eucDot]
        simp only [pow_two] at hquad ⊢
        rw [hquad]
        simp [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      have hnorm_G : eucNorm G ^ 2 = eucDot G G := by
        unfold eucNorm
        rw [Real.sq_sqrt]
        exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      have hmv : ((lamOver • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma).mulVec G) =
          lamOver • G - Sigma.mulVec G := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hpsd' : 0 ≤ eucDot G (lamOver • G - Sigma.mulVec G) := by
        have hpsd := Matrix.PosSemidef.dotProduct_mulVec_nonneg hSigma_le G
        rw [hmv] at hpsd
        simpa [eucDot, dotProduct] using hpsd
      have hsplit : eucDot G (lamOver • G - Sigma.mulVec G) =
          lamOver * eucDot G G - eucDot G (Sigma.mulVec G) := by
        rw [eucDot, eucDot, eucDot, Finset.mul_sum, ← Finset.sum_sub_distrib]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsplit] at hpsd'
      rw [hnorm_AG_eq, hnorm_G]
      linarith
    have hmeas_mulVec : Measurable (fun G : Vec d => (CFC.sqrt Sigma).mulVec G) := by
      measurability
    have hmeas_norm : Measurable (fun x : Vec d => eucNorm x) := by
      unfold eucNorm eucDot
      measurability
    have hmeas_exp : Measurable (fun z : Vec d => Real.exp (ell * eucNorm z ^ 2)) := by
      measurability
    have hdom : ∀ G : Vec d,
        Real.exp (ell * eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2) ≤
          Real.exp (eucNorm G ^ 2 / 4) := by
      intro G
      rw [Real.exp_le_exp]
      have hnonneg : 0 ≤ ell := by
        unfold ell
        positivity
      have hm := mul_le_mul_of_nonneg_left (hbound G) hnonneg
      have hcalc : ell * (lamOver * eucNorm G ^ 2) = eucNorm G ^ 2 / 4 := by
        unfold ell
        field_simp [hlam.ne']
      rwa [hcalc] at hm
    have hleft_int : Integrable
        (fun G : Vec d => Real.exp (ell * eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2))
        (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
      apply hprod_integrable.mono'
      · exact (hmeas_exp.comp hmeas_mulVec).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun G => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
          exact hdom G)
    have hint_pi_le :
        ∫ G : Vec d, Real.exp (ell * eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2)
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
      calc
        (∫ G : Vec d, Real.exp (ell * eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2)
            ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1))
            ≤ ∫ G : Vec d, Real.exp (eucNorm G ^ 2 / 4)
                ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
              exact MeasureTheory.integral_mono hleft_int hprod_integrable
                (fun G => hdom G)
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) := hprod_int
    have hint_mu :
        ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2)
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) =
        ∫ G : Vec d, Real.exp (ell * eucNorm ((CFC.sqrt Sigma).mulVec G) ^ 2)
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
      rw [hμS]
      exact MeasureTheory.integral_map
        (μ := Measure.pi fun _ : Fin d => gaussianReal 0 1)
        (φ := fun G : Vec d => (CFC.sqrt Sigma).mulVec G)
        (f := fun z : Vec d => Real.exp (ell * eucNorm z ^ 2))
        hmeas_mulVec.aemeasurable hmeas_exp.aestronglyMeasurable
    have hint_mu_le :
        ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2)
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [hint_mu]
      exact hint_pi_le
    have hleft_mu_int : Integrable (fun z : Vec d => Real.exp (ell * eucNorm z ^ 2))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
      rw [hμS]
      exact (MeasureTheory.integrable_map_measure
        (μ := Measure.pi fun _ : Fin d => gaussianReal 0 1)
        (f := fun G : Vec d => (CFC.sqrt Sigma).mulVec G)
        (g := fun z : Vec d => Real.exp (ell * eucNorm z ^ 2))
        hmeas_exp.aestronglyMeasurable hmeas_mulVec.aemeasurable).mpr hleft_int
    have hell_pos : 0 < ell := by
      unfold ell
      positivity
    haveI : MeasureTheory.IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
      rw [hμS]
      exact MeasureTheory.Measure.isProbabilityMeasure_map hmeas_mulVec.aemeasurable
    have hcher :=
      Statlib.StatFoundation.Concentration.MomentType.cramer_chernoff
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)
        (fun z : Vec d => eucNorm z ^ 2) (a ^ 2) ell hell_pos hleft_mu_int
    have hsubset : {z : Vec d | a < eucNorm z} ⊆
        {z : Vec d | a ^ 2 ≤ eucNorm z ^ 2} := by
      intro z hz
      exact pow_le_pow_left₀ ha.le (le_of_lt hz) 2
    let μS := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      (0 : Vec d) Sigma
    have hreal_sub : μS {z : Vec d | a < eucNorm z} ≤
        μS {z : Vec d | a ^ 2 ≤ eucNorm z ^ 2} := measure_mono hsubset
    have hreal_step1 : μS.real {z : Vec d | a < eucNorm z} ≤
        (μS {z : Vec d | a ^ 2 ≤ eucNorm z ^ 2}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μS _) hreal_sub
    have hreal_step2 : (μS {z : Vec d | a ^ 2 ≤ eucNorm z ^ 2}).toReal ≤
        (ENNReal.ofReal (Real.exp (-ell * a ^ 2) *
          ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcher
    have hint_nonneg : 0 ≤ ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS :=
      integral_nonneg (fun z => (Real.exp_pos _).le)
    have hC_nonneg : 0 ≤ Real.exp (-ell * a ^ 2) *
        ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS :=
      mul_nonneg (Real.exp_pos _).le hint_nonneg
    have htoReal_ofReal : (ENNReal.ofReal (Real.exp (-ell * a ^ 2) *
        ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS)).toReal =
        Real.exp (-ell * a ^ 2) *
          ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS :=
      ENNReal.toReal_ofReal hC_nonneg
    have hC_bound : Real.exp (-ell * a ^ 2) *
        ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS ≤
        Real.exp (-ell * a ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by simpa [μS] using hint_mu_le)
        (Real.exp_pos _).le
    have hell_eq : -ell * a ^ 2 = -(a ^ 2) / (4 * lamOver) := by
      unfold ell
      field_simp [hlam.ne']
    have hreal_chain : μS.real {z : Vec d | a < eucNorm z} ≤
        Real.exp (-ell * a ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) := by
      calc
        μS.real {z : Vec d | a < eucNorm z}
            ≤ (μS {z : Vec d | a ^ 2 ≤ eucNorm z ^ 2}).toReal := hreal_step1
        _ ≤ (ENNReal.ofReal (Real.exp (-ell * a ^ 2) *
              ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS)).toReal := hreal_step2
        _ = Real.exp (-ell * a ^ 2) *
              ∫ z : Vec d, Real.exp (ell * eucNorm z ^ 2) ∂μS := htoReal_ofReal
        _ ≤ Real.exp (-ell * a ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) := hC_bound
    calc
      μS.real {z : Vec d | a < eucNorm z}
          ≤ Real.exp (-ell * a ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) := hreal_chain
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2) / (4 * lamOver)) := by
        rw [mul_comm, hell_eq]
  /- @proof-region region.target-node.session.4a4a867d9dd7b039 end -/

end Statlib.Imported

