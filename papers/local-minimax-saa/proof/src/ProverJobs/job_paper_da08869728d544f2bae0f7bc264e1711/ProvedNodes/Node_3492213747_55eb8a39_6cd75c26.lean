import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.ProvedNodes.Node_3147341676_92745a6d_717356f3

namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

set_option autoImplicit false in
theorem local_gaussian_sample_density_55eb8a39 : ∀ (d n : ℕ) (hn : 1 ≤ n) (m : Vec d)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper)
    (A : Mat d) (hA : A ∈ covClass d lower upper),
    let sampleVolume : Measure (Fin n → Vec d) :=
      Measure.pi (fun _ : Fin n => (volume : Measure (Vec d)))
    let density (x : Fin n → Vec d) : ℝ :=
      ∏ i : Fin n,
        Real.exp (-(quadratic (A⁻¹) (x i - m)) / 2) /
          ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (Matrix.det A))
    IsProbabilityMeasure (sampleLaw n m A) ∧
      sampleLaw n m A = sampleVolume.withDensity (fun x : Fin n → Vec d =>
        ENNReal.ofReal (density x)) ∧
      (∀ x : Fin n → Vec d, 0 < density x) := by
  /- @proof-region region.target-node.session.187b5c0c0f3fc678 begin -/
  intro d n hn m lower upper hLower hBounds A hA
  change A.transpose = A ∧ (∀ x : Vec d, _ ∧ _) at hA
  have hpd : A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simpa [Matrix.conjTranspose, Matrix.transpose] using congrFun (congrFun hA.1 i) j
    · intro x hx
      let y : Vec d := WithLp.toLp 2 x
      have hy : y ≠ 0 := by
        intro h
        apply hx
        simpa [y] using congrArg WithLp.ofLp h
      have hq : 0 < quadratic A y :=
        lt_of_lt_of_le (mul_pos hLower (pow_pos (norm_pos_iff.mpr hy) _)) (hA.2 y).1
      simpa [quadratic, y, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hq
  have hDet : 0 < A.det := hpd.det_pos
  have hSymm : (1 / 2 : ℝ) • (A + A.transpose) = A := by
    rw [hA.1]
    ext i j
    change (1 / 2 : ℝ) * (A i j + A i j) = A i j
    ring
  have hLaw : gaussianLaw m A = Measure.map
      (fun z : Fin d → ℝ => (WithLp.toLp 2
        (m.ofLp + hpd.posSemidef.sqrt.mulVec z) : Vec d))
      (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := by
    unfold gaussianLaw Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [hSymm, dif_pos hpd.posSemidef]
    rw [Measure.map_map (by fun_prop) (by unfold Matrix.mulVec dotProduct; fun_prop)]
    rfl
  let f (y : Vec d) : ℝ :=
    Real.exp (-(quadratic (A⁻¹) (y - m)) / 2) /
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.sqrt (Matrix.det A))
  have hf (y : Vec d) : 0 < f y := by
    dsimp [f]
    positivity
  letI : IsProbabilityMeasure (gaussianLaw m A) := by
    rw [hLaw]
    apply Measure.isProbabilityMeasure_map
    apply Measurable.aemeasurable
    unfold Matrix.mulVec dotProduct
    fun_prop
  change IsProbabilityMeasure (sampleLaw n m A) ∧
    sampleLaw n m A = (Measure.pi (fun _ : Fin n => (volume : Measure (Vec d)))).withDensity
      (fun x : Fin n → Vec d => ENNReal.ofReal (∏ i : Fin n, f (x i))) ∧
    (∀ x : Fin n → Vec d, 0 < ∏ i : Fin n, f (x i))
  refine ⟨?_, ?_, fun x => Finset.prod_pos fun i _ => hf (x i)⟩
  · unfold sampleLaw
    infer_instance
  · have hmeas : Measurable f := by
      dsimp [f, quadratic]
      fun_prop
    have hOne : gaussianLaw m A = (volume : Measure (Vec d)).withDensity
        (fun y => ENNReal.ofReal (f y)) := by
      let S : Mat d := hpd.posSemidef.sqrt
      let g := ProbabilityTheory.gaussianPDF 0 1
      have hg : Measurable g := ProbabilityTheory.measurable_gaussianPDF 0 1
      have hgLaw : ProbabilityTheory.gaussianReal 0 1 = (volume : Measure ℝ).withDensity g :=
        ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero
      have hgNorm : (∫⁻ t, g t ∂(volume : Measure ℝ)) = 1 := by
        have hu := IsProbabilityMeasure.measure_univ (μ := ProbabilityTheory.gaussianReal 0 1)
        rw [hgLaw, withDensity_apply g MeasurableSet.univ] at hu
        simpa using hu
      have hPi : (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) =
          (volume : Measure (Fin d → ℝ)).withDensity (fun z => ∏ i : Fin d, g (z i)) := by
        simp_rw [hgLaw]
        exact finite_pi_probability_with_density_92745a6d d ℝ volume g hg hgNorm
      have hSC : S = CFC.sqrt A := by
        rw [CFC.sqrt_eq_real_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hpd.posSemidef),
          cfcₙ_eq_cfc (by fun_prop) Real.sqrt_zero, hpd.isHermitian.cfc_eq]
        rfl
      have hSS : S * S = A := by
        rw [hSC]
        exact hpd.posSemidef.sqrt_mul_self
      have hSD : S.det * S.det = A.det := by
        rw [← hSS, Matrix.det_mul]
      have hSD₀ : S.det ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hSD
        exact hDet.ne' hSD.symm
      have hJac : Measure.map (Matrix.toLin' S) (volume : Measure (Fin d → ℝ)) =
          ENNReal.ofReal |S.det⁻¹| • volume :=
        Real.map_matrix_volume_pi_eq_smul_volume_pi hSD₀
      have hSD' : S.det = Real.sqrt A.det := by
        rw [hSC, hpd.posSemidef.det_sqrt, RCLike.sqrt_real]
      have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSD₀)
      have hSt : S.transpose = S := by
        have hh : S.IsHermitian := by
          rw [hSC]
          exact (Matrix.PosSemidef.posSemidef_sqrt (A := A)).isHermitian
        ext i j
        simpa [Matrix.conjTranspose, Matrix.transpose] using congrFun (congrFun hh i) j
      let T (z : Fin d → ℝ) : Vec d := WithLp.toLp 2 (m.ofLp + S.mulVec z)
      have hTm : Measurable T := by
        dsimp [T, Matrix.mulVec, dotProduct]
        fun_prop
      have hTvol : Measure.map T (volume : Measure (Fin d → ℝ)) =
          ENNReal.ofReal |S.det⁻¹| • (volume : Measure (Vec d)) := by
        let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
        have he : MeasurePreserving e (volume : Measure (Fin d → ℝ)) (volume : Measure (Vec d)) :=
          MeasurePreserving.symm e.symm
            (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
        have ht := measurePreserving_add_left (volume : Measure (Fin d → ℝ)) m.ofLp
        have hlin : Measurable (Matrix.toLin' S : (Fin d → ℝ) → Fin d → ℝ) := by
          change Measurable (fun z : Fin d → ℝ => Matrix.toLin' S z)
          simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
          fun_prop
        have hcomp : T = e ∘ (fun u : Fin d → ℝ => m.ofLp + u) ∘ Matrix.toLin' S := by
          funext z
          simp only [T, Function.comp_apply, Matrix.toLin'_apply]
          rfl
        rw [hcomp, ← Measure.map_map he.measurable (ht.measurable.comp hlin),
          ← Measure.map_map ht.measurable hlin, hJac, Measure.map_smul, ht.map_eq,
          Measure.map_smul, he.map_eq]
      have hSrinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSD₀)
      have hAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hDet.ne')
      have hAS : A⁻¹ * S = S⁻¹ := by
        calc
          A⁻¹ * S = A⁻¹ * (A * S⁻¹) := by
            rw [← hSS, Matrix.mul_assoc, hSrinv, mul_one]
          _ = S⁻¹ := by rw [← Matrix.mul_assoc, hAinv, one_mul]
      have hQ (z : Fin d → ℝ) : quadratic (A⁻¹) (T z - m) = ∑ i : Fin d, (z i)^2 := by
        have hz : (T z - m).ofLp = S.mulVec z := by
          simp [T, WithLp.ofLp_sub]
        unfold quadratic
        rw [hz]
        change (∑ i : Fin d, ∑ j : Fin d, S.mulVec z i * (A⁻¹) i j * S.mulVec z j) = _
        have hdot : (∑ i : Fin d, ∑ j : Fin d, S.mulVec z i * (A⁻¹) i j * S.mulVec z j) =
            dotProduct (S.mulVec z) ((A⁻¹).mulVec (S.mulVec z)) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [hdot, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose S z, hSt,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hAS, hSrinv, Matrix.one_mulVec]
        simp [dotProduct, pow_two]
      have hStd (z : Fin d → ℝ) : (∏ i : Fin d, g (z i)) = ENNReal.ofReal
          (Real.exp (-(∑ i : Fin d, (z i)^2) / 2) / (2 * Real.pi) ^ ((d : ℝ) / 2)) := by
        have hpdf (t : ℝ) : ProbabilityTheory.gaussianPDFReal 0 1 t =
            Real.exp (-t^2 / 2) / Real.sqrt (2 * Real.pi) := by
          rw [ProbabilityTheory.gaussianPDFReal_def]
          simp [div_eq_mul_inv, mul_comm]
        simp only [g, ProbabilityTheory.gaussianPDF_def, hpdf]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_div_distrib]
        congr 1
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
          Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        rw [neg_div, Finset.sum_div]
        simp only [neg_div]
        rw [← Finset.sum_neg_distrib]
        congr 2 <;> ring
      let c := ENNReal.ofReal |S.det⁻¹|
      have hcPos : 0 < |S.det⁻¹| := by
        rw [hSD']
        positivity
      have hPoint (z : Fin d → ℝ) : c * (∏ i : Fin d, g (z i)) = ENNReal.ofReal (f (T z)) := by
        rw [hStd]
        dsimp only [c, f]
        rw [← ENNReal.ofReal_mul hcPos.le, hQ, hSD', abs_of_pos (by positivity)]
        congr 1
        have hbase : 0 < (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
        have hsqrt : 0 < Real.sqrt A.det := by positivity
        field_simp
      have hG : Measurable (fun z : Fin d → ℝ => ∏ i : Fin d, g (z i)) := by fun_prop
      rw [hLaw, hPi]
      change Measure.map T ((volume : Measure (Fin d → ℝ)).withDensity
        (fun z => ∏ i : Fin d, g (z i))) = _
      apply Measure.ext
      intro s hs
      rw [Measure.map_apply hTm hs, withDensity_apply _ (hTm hs), withDensity_apply _ hs]
      suffices eqscaled :
          c * (∫⁻ z in T ⁻¹' s, ∏ i : Fin d, g (z i) ∂(volume : Measure (Fin d → ℝ))) =
            c * (∫⁻ y in s, ENNReal.ofReal (f y) ∂(volume : Measure (Vec d))) by
        apply (ENNReal.mul_left_inj (c := c) (ENNReal.ofReal_ne_zero_iff.mpr hcPos)
          ENNReal.ofReal_ne_top).mp
        simpa only [mul_comm c] using eqscaled
      calc
        _ = ∫⁻ z in T ⁻¹' s, c * (∏ i : Fin d, g (z i)) ∂(volume : Measure (Fin d → ℝ)) :=
          (lintegral_const_mul c hG).symm
        _ = ∫⁻ z in T ⁻¹' s, ENNReal.ofReal (f (T z)) ∂(volume : Measure (Fin d → ℝ)) :=
          lintegral_congr hPoint
        _ = ∫⁻ y in s, ENNReal.ofReal (f y) ∂Measure.map T (volume : Measure (Fin d → ℝ)) :=
          (setLIntegral_map hs hmeas.ennreal_ofReal hTm).symm
        _ = _ := by
          rw [hTvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    have hprod : ∀ x : Fin n → Vec d,
        ENNReal.ofReal (∏ i : Fin n, f (x i)) = ∏ i : Fin n, ENNReal.ofReal (f (x i)) := by
      intro x
      exact ENNReal.ofReal_prod_of_nonneg fun i _ => (hf (x i)).le
    unfold sampleLaw
    simp_rw [hOne, hprod]
    apply finite_pi_probability_with_density_92745a6d n (Vec d) volume _ (by fun_prop)
    have hu := IsProbabilityMeasure.measure_univ (μ := gaussianLaw m A)
    rw [hOne, withDensity_apply _ MeasurableSet.univ] at hu
    simpa using hu
  /- @proof-region region.target-node.session.187b5c0c0f3fc678 end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
