import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base

open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem standard_gaussian_quadratic_exponential_integral_2d144599 : ∀ (d : ℕ),
    let mu : Measure (Vec d) := gaussianLaw (0 : Vec d) (1 : Mat d)
    let f : Vec d → ℝ := fun g => Real.exp (‖g‖ ^ (2 : ℕ) / 4)
    Integrable f mu ∧ (∫ g, f g ∂mu) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
  /- @proof-region region.target-node.session.a10f04dc80ff764a begin -/
  intro d
  dsimp only
  let F : Vec d → ℝ := fun g => Real.exp (‖g‖ ^ (2 : ℕ) / 4)
  let T : (Fin d → ℝ) → Vec d := WithLp.toLp 2
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hprod (x : Fin d → ℝ) : F (T x) = ∏ i, Real.exp (x i ^ 2 / 4) := by
    have hn : ‖T x‖ ^ 2 = ∑ i, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ i, ‖x i‖ ^ 2) = ∑ i, x i ^ 2
      simp [Real.norm_eq_abs, sq_abs]
    change Real.exp (‖T x‖ ^ 2 / 4) = _
    rw [hn, Finset.sum_div, Real.exp_sum]
  let μ := gaussianLaw (0 : Vec d) (1 : Mat d)
  change Integrable F μ ∧ (∫ g, F g ∂μ) = _
  have hP : Measurable (fun g => ENNReal.ofReal (F g)) := by fun_prop
  have hn (g : Vec d) : 0 ≤ F g := (Real.exp_pos _).le
  let ν : Measure (Fin d → ℝ) := Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0 1)
  have hμ : μ = Measure.map T ν := by
    change Measure.map T (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d).ofLp (1 : Mat d)) = _
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    congr 1
    have he : ((1 / 2 : ℝ) • ((1 : Mat d) + Matrix.transpose 1)) = 1 := by
      rw [Matrix.transpose_one, ← two_smul ℝ (1 : Mat d), smul_smul]
      norm_num
    have hp : ((1 / 2 : ℝ) • ((1 : Mat d) + Matrix.transpose 1)).PosSemidef :=
      by rw [he]; exact Matrix.PosSemidef.one
    rw [dif_pos hp]
    have hs : hp.sqrt = 1 := by
      change hp.isHermitian.cfc Real.sqrt = 1
      rw [← hp.isHermitian.cfc_eq, he, cfc_apply_one, Real.sqrt_one, map_one]
    rw [hs]
    simpa only [WithLp.ofLp_zero, zero_add, Matrix.one_mulVec] using
      (Measure.map_id (μ := ν))
  let γ := ProbabilityTheory.gaussianReal 0 1
  let w : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 4)
  have hw : Measurable (fun x => ENNReal.ofReal (w x)) := by
    dsimp [w]
    fun_prop
  have hw₀ (x : ℝ) : 0 ≤ w x := (Real.exp_pos _).le
  have h1 : (∫⁻ x, ENNReal.ofReal (w x) ∂γ) = ENNReal.ofReal (Real.sqrt 2) := by
    rw [show γ = volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) from
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1) hw]
    have ht (x : ℝ) : ProbabilityTheory.gaussianPDF 0 1 x * ENNReal.ofReal (w x) =
        ENNReal.ofReal (Real.sqrt 2) * ProbabilityTheory.gaussianPDF 0 2 x := by
      simp only [ProbabilityTheory.gaussianPDF_def]
      have hpdf : 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 x := by
        rw [ProbabilityTheory.gaussianPDFReal_def]
        positivity
      rw [← ENNReal.ofReal_mul hpdf, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      have htwo : ((2 : NNReal) : ℝ) = 2 := by norm_num
      simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, htwo, mul_one, w]
      rw [mul_assoc, ← Real.exp_add]
      have he : -(x ^ 2) / (2 : ℝ) + x ^ 2 / 4 = -(x ^ 2) / (2 * 2) := by ring
      have hs : Real.sqrt (2 * Real.pi * 2) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
        congr 1
        ring
      have hc : (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt 2 * (Real.sqrt (2 * Real.pi * 2))⁻¹ := by
        rw [hs]
        have ha : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
        have hb : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        field_simp
      rw [he, ← mul_assoc, ← hc]
    simp only [Pi.mul_apply, ht]
    rw [lintegral_const_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 2),
      ProbabilityTheory.lintegral_gaussianPDF_eq_one 0 (by norm_num), mul_one]
  have hpw (n : ℕ) : (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i, w (x i))
      ∂Measure.pi (fun _ => γ)) = (ENNReal.ofReal (Real.sqrt 2)) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      let G : (Fin n → ℝ) → ENNReal := fun x => ENNReal.ofReal (∏ i, w (x i))
      have hG : Measurable G := by
        apply Measurable.ennreal_ofReal
        apply Finset.measurable_prod
        intro i _
        dsimp [w]
        fun_prop
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have he : MeasurePreserving e (Measure.pi (fun _ => γ))
          (γ.prod (Measure.pi (fun _ : Fin n => γ))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => γ) 0
      calc
        _ = ∫⁻ x : Fin (n + 1) → ℝ, ENNReal.ofReal (w (e x).1) * G (e x).2
            ∂Measure.pi (fun _ => γ) := by
          apply lintegral_congr
          intro x
          rw [Fin.prod_univ_succ, ENNReal.ofReal_mul (hw₀ _)]
          rfl
        _ = ∫⁻ z : ℝ × (Fin n → ℝ), ENNReal.ofReal (w z.1) * G z.2
            ∂γ.prod (Measure.pi (fun _ => γ)) :=
          he.lintegral_comp ((hw.comp measurable_fst).mul (hG.comp measurable_snd))
        _ = _ := by
          rw [lintegral_prod_mul hw.aemeasurable hG.aemeasurable, h1]
          change ENNReal.ofReal (Real.sqrt 2) *
            (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i, w (x i)) ∂Measure.pi (fun _ => γ)) = _
          rw [ih, pow_succ']
  have hM : (∫⁻ g, ENNReal.ofReal (F g) ∂μ) = ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) := by
    rw [hμ, lintegral_map hP hT]
    simp only [hprod]
    change (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (∏ i, w (x i)) ∂Measure.pi (fun _ => γ)) = _
    rw [hpw, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 2
    ring
  have hFI : Integrable F μ := by
    refine ⟨hF.measurable.aestronglyMeasurable, (hasFiniteIntegral_def _ _).mpr ?_⟩
    convert ENNReal.ofReal_lt_top (r := (2 : ℝ) ^ ((d : ℝ) / 2)) using 1
    rw [← hM]
    congr 1
    funext g
    simp [Real.enorm_eq_ofReal, hn g]
  refine ⟨hFI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
    hFI.aestronglyMeasurable, hM, ENNReal.toReal_ofReal (by positivity)]
  /- @proof-region region.target-node.session.a10f04dc80ff764a end -/

end Statlib.Imported
