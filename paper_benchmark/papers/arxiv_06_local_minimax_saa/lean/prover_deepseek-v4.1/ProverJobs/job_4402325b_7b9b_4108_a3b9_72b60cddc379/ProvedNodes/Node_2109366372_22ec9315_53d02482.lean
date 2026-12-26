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
theorem standard_pi_gaussian_translation_uniform_22ec9315 : ∀ (d : ℕ) (hd : 1 ≤ d) (eps : ℝ) (heps : 0 < eps),
    let γ : Measure (Vec d) :=
      Measure.pi (fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))
    ∃ r : ℝ, 0 < r ∧
      ∀ (w : Vec d), eucNorm w < r →
        ∀ (g : Vec d → ℝ), Measurable g → (∀ x : Vec d, |g x| ≤ 1) →
          |(∫ x : Vec d, g x ∂(Measure.map (fun z : Vec d => z + w) γ)) -
            (∫ x : Vec d, g x ∂γ)| < eps := by
  /- @proof-region region.target-node.session.6b568d148a4f0a0e begin -/
  intro d hd eps heps
  let γ : Measure (Vec d) :=
    Measure.pi (fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))
  have hprob : IsProbabilityMeasure γ := by infer_instance
  have h1 : ∀ (a : ℝ) (f : ℝ → ℝ), Measurable f → (∀ y : ℝ, |f y| ≤ 1) →
      |(∫ y : ℝ, f y ∂gaussianReal a (1 : NNReal)) -
        (∫ y : ℝ, f y ∂gaussianReal (0 : ℝ) (1 : NNReal))| ≤
        Real.sqrt (Real.exp (a ^ 2) - 1) := by
    intro a f hf hbound
    have hm := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments (1 : ℝ) zero_lt_one (0 : ℝ) a
    let D : ℝ → ℝ := fun y => Real.exp (a * y - (1 / 2 : ℝ) * a ^ 2)
    have hDmeas : Measurable fun y : ℝ => ENNReal.ofReal (D y) := by
      simpa [D, sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm, pow_two] using hm.1
    have hμa : gaussianReal a (1 : NNReal) =
        (gaussianReal (0 : ℝ) (1 : NNReal)).withDensity (fun y => ENNReal.ofReal (D y)) := by
      simpa [D, sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm, pow_two] using hm.2.1
    have hL1 : ∫⁻ (y : ℝ), ENNReal.ofReal (D y) ∂gaussianReal (0 : ℝ) (1 : NNReal) = 1 := by
      simpa [D, sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm, pow_two] using hm.2.2.1
    have hL2 : ∫⁻ (y : ℝ), (ENNReal.ofReal (D y)) ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) =
        ENNReal.ofReal (Real.exp (a ^ 2)) := by
      simpa [D, sub_eq_add_neg, mul_assoc, mul_comm, mul_left_comm, pow_two] using hm.2.2.2
    have hDpos : ∀ y : ℝ, 0 < D y := fun y => Real.exp_pos _
    have hDnonneg : ∀ y : ℝ, 0 ≤ D y := fun y => (hDpos y).le
    have hDreal_meas : Measurable D := by
      dsimp [D]
      fun_prop
    have hD_intble : Integrable D (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      refine (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
        hDreal_meas.aestronglyMeasurable ?_).mp ?_
      · exact Filter.Eventually.of_forall hDnonneg
      · rw [hL1]
        simp
    have hD2_intble : Integrable (fun y : ℝ => D y ^ 2)
        (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      have hmeas2 : AEMeasurable (fun y : ℝ => (ENNReal.ofReal (D y)) ^ 2)
          (gaussianReal (0 : ℝ) (1 : NNReal)) := by
        apply Measurable.aemeasurable
        fun_prop
      have hint2 := MeasureTheory.integrable_toReal_of_lintegral_ne_top hmeas2 (by rw [hL2]; simp)
      convert hint2 using 1
      funext y
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (hDnonneg y)]
    have hD_integral : ∫ y : ℝ, D y ∂gaussianReal (0 : ℝ) (1 : NNReal) = 1 := by
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall hDnonneg) hDreal_meas.aestronglyMeasurable, hL1]
      simp
    have hD2_integral : ∫ y : ℝ, D y ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) =
        Real.exp (a ^ 2) := by
      have hnonneg2 : 0 ≤ᶠ[ae (gaussianReal (0 : ℝ) (1 : NNReal))] fun y : ℝ => D y ^ 2 :=
        Filter.Eventually.of_forall (fun y => sq_nonneg (D y))
      have hmeas2real : Measurable fun y : ℝ => D y ^ 2 := by
        fun_prop
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg2 hmeas2real.aestronglyMeasurable]
      have hcongr : ∫⁻ (y : ℝ), ENNReal.ofReal (D y ^ 2)
            ∂gaussianReal (0 : ℝ) (1 : NNReal) =
          ∫⁻ (y : ℝ), (ENNReal.ofReal (D y)) ^ 2
            ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
        apply lintegral_congr
        intro y
        rw [ENNReal.ofReal_pow (hDnonneg y)]
      rw [hcongr, hL2, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hf_int : Integrable f (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      refine MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun y => by
        simpa [Real.norm_eq_abs] using hbound y)
    have hDf_int : Integrable (fun y : ℝ => D y * f y)
        (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      refine hD_intble.mono' (hDreal_meas.mul hf).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall (fun y => ?_)
      have hb := mul_le_mul_of_nonneg_left (hbound y) (hDnonneg y)
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (hDpos y)] using hb
    have hInt_f_μa : ∫ y : ℝ, f y ∂gaussianReal a (1 : NNReal) =
        ∫ y : ℝ, D y * f y ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
      rw [hμa, integral_withDensity_eq_integral_toReal_smul
        hDmeas (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun y => ?_)
      change (ENNReal.ofReal (D y)).toReal • f y = D y * f y
      rw [ENNReal.toReal_ofReal (hDnonneg y), smul_eq_mul]
    have hDsub_one_intble : Integrable (fun y : ℝ => |D y - 1|)
        (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      exact (hD_intble.sub (integrable_const (1 : ℝ))).abs
    have h_abs_diff_le :
        |∫ y : ℝ, f y ∂gaussianReal a (1 : NNReal) -
            ∫ y : ℝ, f y ∂gaussianReal (0 : ℝ) (1 : NNReal)| ≤
          ∫ y : ℝ, |D y - 1| ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
      calc
        |∫ y : ℝ, f y ∂gaussianReal a (1 : NNReal) -
            ∫ y : ℝ, f y ∂gaussianReal (0 : ℝ) (1 : NNReal)|
            = |∫ y : ℝ, D y * f y ∂gaussianReal (0 : ℝ) (1 : NNReal) -
                ∫ y : ℝ, f y ∂gaussianReal (0 : ℝ) (1 : NNReal)| := by rw [hInt_f_μa]
        _ = |∫ y : ℝ, (D y * f y - f y)
                ∂gaussianReal (0 : ℝ) (1 : NNReal)| := by
              rw [MeasureTheory.integral_sub hDf_int hf_int]
        _ ≤ ∫ y : ℝ, |D y * f y - f y|
              ∂gaussianReal (0 : ℝ) (1 : NNReal) :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, |D y - 1|
              ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
              refine MeasureTheory.integral_mono (hDf_int.sub hf_int).abs hDsub_one_intble ?_
              intro y
              change |D y * f y - f y| ≤ |D y - 1|
              rw [show D y * f y - f y = f y * (D y - 1) by ring, abs_mul]
              nlinarith [abs_nonneg (D y - 1), abs_nonneg (f y), hbound y]
    let I : ℝ := ∫ y : ℝ, |D y - 1| ∂gaussianReal (0 : ℝ) (1 : NNReal)
    have hI_nonneg : 0 ≤ I := by
      dsimp [I]
      exact MeasureTheory.integral_nonneg (fun y => abs_nonneg (D y - 1))
    have hDm1_sq_intble : Integrable (fun y : ℝ => (D y - 1) ^ 2)
        (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      have htmp : Integrable (fun y : ℝ => D y ^ 2 - 2 * D y + 1)
          (gaussianReal (0 : ℝ) (1 : NNReal)) :=
        (hD2_intble.sub (hD_intble.const_mul 2)).add (integrable_const 1)
      convert htmp using 1
      funext y
      ring
    have hDm1_sq_integral :
        ∫ y : ℝ, (D y - 1) ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) =
          Real.exp (a ^ 2) - 1 := by
      have hpoly : (fun y : ℝ => (D y - 1) ^ 2) =
          fun y : ℝ => D y ^ 2 - 2 * D y + 1 := by
        funext y
        ring
      rw [hpoly]
      calc
        ∫ y : ℝ, (D y ^ 2 - 2 * D y + 1)
            ∂gaussianReal (0 : ℝ) (1 : NNReal)
            = (∫ y : ℝ, (D y ^ 2 - 2 * D y)
                  ∂gaussianReal (0 : ℝ) (1 : NNReal)) +
                ∫ _y : ℝ, (1 : ℝ) ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
              simpa only [Pi.add_apply] using
                (MeasureTheory.integral_add
                  (hD2_intble.sub (hD_intble.const_mul 2)) (integrable_const 1))
        _ = ((∫ y : ℝ, D y ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal)) -
                (∫ y : ℝ, 2 * D y ∂gaussianReal (0 : ℝ) (1 : NNReal))) + 1 := by
              rw [show (∫ y : ℝ, D y ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal)) -
                    (∫ y : ℝ, 2 * D y ∂gaussianReal (0 : ℝ) (1 : NNReal)) =
                  ∫ y : ℝ, D y ^ 2 - 2 * D y
                    ∂gaussianReal (0 : ℝ) (1 : NNReal) by
                simpa only [Pi.sub_apply] using
                  (MeasureTheory.integral_sub hD2_intble (hD_intble.const_mul 2)).symm]
              simp
        _ = (Real.exp (a ^ 2) - 2 * 1) + 1 := by
              rw [MeasureTheory.integral_const_mul, hD2_integral, hD_integral]
        _ = Real.exp (a ^ 2) - 1 := by ring
    have hshift_sq_intble : Integrable (fun y : ℝ => (|D y - 1| - I) ^ 2)
        (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      have htmp : Integrable
          (fun y : ℝ => (D y - 1) ^ 2 - (2 * I) * |D y - 1| + I ^ 2)
          (gaussianReal (0 : ℝ) (1 : NNReal)) :=
        (hDm1_sq_intble.sub (hDsub_one_intble.const_mul (2 * I))).add
          (integrable_const (I ^ 2))
      convert htmp using 1
      funext y
      rw [sub_sq, sq_abs]
      ring
    have hshift_sq_integral :
        ∫ y : ℝ, (|D y - 1| - I) ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) =
          Real.exp (a ^ 2) - 1 - I ^ 2 := by
      have hpoly : (fun y : ℝ => (|D y - 1| - I) ^ 2) =
          fun y : ℝ => (D y - 1) ^ 2 - (2 * I) * |D y - 1| + I ^ 2 := by
        funext y
        rw [sub_sq, sq_abs]
        ring
      rw [hpoly]
      calc
        ∫ y : ℝ, ((D y - 1) ^ 2 - (2 * I) * |D y - 1| + I ^ 2)
            ∂gaussianReal (0 : ℝ) (1 : NNReal)
            = (∫ y : ℝ, ((D y - 1) ^ 2 - (2 * I) * |D y - 1|)
                  ∂gaussianReal (0 : ℝ) (1 : NNReal)) +
                ∫ _y : ℝ, I ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
              simpa only [Pi.add_apply] using
                (MeasureTheory.integral_add
                  (hDm1_sq_intble.sub (hDsub_one_intble.const_mul (2 * I)))
                  (integrable_const (I ^ 2)))
        _ = ((∫ y : ℝ, (D y - 1) ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal)) -
                (∫ y : ℝ, (2 * I) * |D y - 1|
                  ∂gaussianReal (0 : ℝ) (1 : NNReal))) + I ^ 2 := by
              rw [show (∫ y : ℝ, (D y - 1) ^ 2
                      ∂gaussianReal (0 : ℝ) (1 : NNReal)) -
                    (∫ y : ℝ, (2 * I) * |D y - 1|
                      ∂gaussianReal (0 : ℝ) (1 : NNReal)) =
                  ∫ y : ℝ, (D y - 1) ^ 2 - (2 * I) * |D y - 1|
                    ∂gaussianReal (0 : ℝ) (1 : NNReal) by
                simpa only [Pi.sub_apply] using
                  (MeasureTheory.integral_sub hDm1_sq_intble
                    (hDsub_one_intble.const_mul (2 * I))).symm]
              simp
        _ = ((Real.exp (a ^ 2) - 1) - (2 * I) * I) + I ^ 2 := by
              rw [MeasureTheory.integral_const_mul, hDm1_sq_integral]
        _ = Real.exp (a ^ 2) - 1 - I ^ 2 := by ring
    have hshift_nonneg :
        0 ≤ ∫ y : ℝ, (|D y - 1| - I) ^ 2
          ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
      exact MeasureTheory.integral_nonneg (fun y => sq_nonneg (|D y - 1| - I))
    rw [hshift_sq_integral] at hshift_nonneg
    have hI_sq_le : I ^ 2 ≤ Real.exp (a ^ 2) - 1 := by linarith
    have hI_le_sqrt : I ≤ Real.sqrt (Real.exp (a ^ 2) - 1) := by
      rw [← Real.sqrt_sq hI_nonneg]
      exact Real.sqrt_le_sqrt hI_sq_le
    calc
      |∫ y : ℝ, f y ∂gaussianReal a (1 : NNReal) -
          ∫ y : ℝ, f y ∂gaussianReal (0 : ℝ) (1 : NNReal)| ≤ I := h_abs_diff_le
      _ ≤ Real.sqrt (Real.exp (a ^ 2) - 1) := hI_le_sqrt
  have hprod : ∀ (n : ℕ) (w : Vec n) (f : Vec n → ℝ),
      Measurable f → (∀ x : Vec n, |f x| ≤ 1) →
      |(∫ x : Vec n, f x
          ∂(Measure.pi fun i : Fin n => gaussianReal (w i) (1 : NNReal))) -
        (∫ x : Vec n, f x
          ∂(Measure.pi fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal)))| ≤
        ∑ i : Fin n, Real.sqrt (Real.exp ((w i) ^ 2) - 1) := by
    intro n
    induction n with
    | zero =>
        intro w f hf hbound
        have hpi : (Measure.pi fun i : Fin 0 => gaussianReal (w i) (1 : NNReal)) =
            (Measure.pi fun _ : Fin 0 => gaussianReal (0 : ℝ) (1 : NNReal)) := by
          congr 1
          funext i
          exact Fin.elim0 i
        rw [hpi]
        simp
    | succ n ih =>
        intro w f hf hbound
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
        let a0 : ℝ := w 0
        let wr : Vec n := fun j => w j.succ
        let νw : Measure (Vec n) :=
          Measure.pi (fun j : Fin n => gaussianReal (wr j) (1 : NNReal))
        let ν0 : Measure (Vec n) :=
          Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))
        let μw : Measure (Vec (n + 1)) :=
          Measure.pi (fun i : Fin (n + 1) => gaussianReal (w i) (1 : NNReal))
        let μ0 : Measure (Vec (n + 1)) :=
          Measure.pi (fun _ : Fin (n + 1) => gaussianReal (0 : ℝ) (1 : NNReal))
        let F : ℝ × Vec n → ℝ := fun p => f (e.symm p)
        let φw : Vec n → ℝ := fun z => ∫ x : ℝ, F (x, z) ∂gaussianReal a0 (1 : NNReal)
        let φ0 : Vec n → ℝ := fun z => ∫ x : ℝ, F (x, z) ∂gaussianReal (0 : ℝ) (1 : NNReal)
        let B0 : ℝ := Real.sqrt (Real.exp (a0 ^ 2) - 1)
        have hF_meas : Measurable F := hf.comp e.symm.measurable
        have hF_bound : ∀ p : ℝ × Vec n, |F p| ≤ 1 := fun p => hbound (e.symm p)
        have hmpw : MeasurePreserving e μw
            ((gaussianReal a0 (1 : NNReal)).prod νw) := by
          simpa [e, μw, νw, wr, a0] using
            (MeasureTheory.measurePreserving_piFinSuccAbove
              (α := fun _ : Fin (n + 1) => ℝ)
              (fun i : Fin (n + 1) => gaussianReal (w i) (1 : NNReal))
              (0 : Fin (n + 1)))
        have hmp0 : MeasurePreserving e μ0
            ((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0) := by
          simpa [e, μ0, ν0] using
            (MeasureTheory.measurePreserving_piFinSuccAbove
              (α := fun _ : Fin (n + 1) => ℝ)
              (fun _ : Fin (n + 1) => gaussianReal (0 : ℝ) (1 : NNReal))
              (0 : Fin (n + 1)))
        have hInt_w : ∫ x : Vec (n + 1), f x ∂μw =
            ∫ p : ℝ × Vec n, F p ∂((gaussianReal a0 (1 : NNReal)).prod νw) := by
          simpa [F] using hmpw.integral_comp' F
        have hInt_0 : ∫ x : Vec (n + 1), f x ∂μ0 =
            ∫ p : ℝ × Vec n, F p
              ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0) := by
          simpa [F] using hmp0.integral_comp' F
        have hFw_intble : Integrable F
            ((gaussianReal a0 (1 : NNReal)).prod νw) := by
          refine MeasureTheory.Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
          exact Filter.Eventually.of_forall (fun p => by
            simpa [Real.norm_eq_abs] using hF_bound p)
        have hF0w_intble : Integrable F
            ((gaussianReal (0 : ℝ) (1 : NNReal)).prod νw) := by
          refine MeasureTheory.Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
          exact Filter.Eventually.of_forall (fun p => by
            simpa [Real.norm_eq_abs] using hF_bound p)
        have hF00_intble : Integrable F
            ((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0) := by
          refine MeasureTheory.Integrable.of_bound hF_meas.aestronglyMeasurable 1 ?_
          exact Filter.Eventually.of_forall (fun p => by
            simpa [Real.norm_eq_abs] using hF_bound p)
        have hswap_meas : Measurable (fun p : Vec n × ℝ => F (p.2, p.1)) :=
          hF_meas.comp (measurable_snd.prodMk measurable_fst)
        have hφw_meas : Measurable φw := by
          have hs : StronglyMeasurable (fun z : Vec n =>
              ∫ x : ℝ, F (x, z) ∂gaussianReal a0 (1 : NNReal)) :=
            hswap_meas.stronglyMeasurable.integral_prod_right
          exact hs.measurable
        have hφ0_meas : Measurable φ0 := by
          have hs : StronglyMeasurable (fun z : Vec n =>
              ∫ x : ℝ, F (x, z) ∂gaussianReal (0 : ℝ) (1 : NNReal)) :=
            hswap_meas.stronglyMeasurable.integral_prod_right
          exact hs.measurable
        have hFfiber_meas : ∀ z : Vec n, Measurable (fun x : ℝ => F (x, z)) := by
          intro z
          exact hF_meas.comp (measurable_id.prodMk measurable_const)
        have hφw_bound : ∀ z : Vec n, |φw z| ≤ 1 := by
          intro z
          have hFz_intble : Integrable (fun x : ℝ => F (x, z))
              (gaussianReal a0 (1 : NNReal)) := by
            refine MeasureTheory.Integrable.of_bound (hFfiber_meas z).aestronglyMeasurable 1 ?_
            exact Filter.Eventually.of_forall (fun x => by
              simpa [Real.norm_eq_abs] using hF_bound (x, z))
          calc
            |∫ x : ℝ, F (x, z) ∂gaussianReal a0 (1 : NNReal)|
                ≤ ∫ x : ℝ, |F (x, z)| ∂gaussianReal a0 (1 : NNReal) :=
              MeasureTheory.abs_integral_le_integral_abs
            _ ≤ ∫ _x : ℝ, (1 : ℝ) ∂gaussianReal a0 (1 : NNReal) := by
              refine MeasureTheory.integral_mono hFz_intble.abs (integrable_const 1) ?_
              intro x
              exact hF_bound (x, z)
            _ = 1 := by simp
        have hφ0_bound : ∀ z : Vec n, |φ0 z| ≤ 1 := by
          intro z
          have hFz_intble : Integrable (fun x : ℝ => F (x, z))
              (gaussianReal (0 : ℝ) (1 : NNReal)) := by
            refine MeasureTheory.Integrable.of_bound (hFfiber_meas z).aestronglyMeasurable 1 ?_
            exact Filter.Eventually.of_forall (fun x => by
              simpa [Real.norm_eq_abs] using hF_bound (x, z))
          calc
            |∫ x : ℝ, F (x, z) ∂gaussianReal (0 : ℝ) (1 : NNReal)|
                ≤ ∫ x : ℝ, |F (x, z)| ∂gaussianReal (0 : ℝ) (1 : NNReal) :=
              MeasureTheory.abs_integral_le_integral_abs
            _ ≤ ∫ _x : ℝ, (1 : ℝ) ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
              refine MeasureTheory.integral_mono hFz_intble.abs (integrable_const 1) ?_
              intro x
              exact hF_bound (x, z)
            _ = 1 := by simp
        have hφw_intble_w : Integrable φw νw := by
          refine MeasureTheory.Integrable.of_bound hφw_meas.aestronglyMeasurable 1 ?_
          exact Filter.Eventually.of_forall (fun z => by
            simpa [Real.norm_eq_abs] using hφw_bound z)
        have hφ0_intble_w : Integrable φ0 νw := by
          refine MeasureTheory.Integrable.of_bound hφ0_meas.aestronglyMeasurable 1 ?_
          exact Filter.Eventually.of_forall (fun z => by
            simpa [Real.norm_eq_abs] using hφ0_bound z)
        have hφ0_intble_0 : Integrable φ0 ν0 := by
          refine MeasureTheory.Integrable.of_bound hφ0_meas.aestronglyMeasurable 1 ?_
          exact Filter.Eventually.of_forall (fun z => by
            simpa [Real.norm_eq_abs] using hφ0_bound z)
        have hsplit_w : ∫ p : ℝ × Vec n, F p
            ∂((gaussianReal a0 (1 : NNReal)).prod νw) = ∫ z : Vec n, φw z ∂νw :=
          MeasureTheory.integral_prod_symm F hFw_intble
        have hsplit_0w : ∫ p : ℝ × Vec n, F p
            ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod νw) =
            ∫ z : Vec n, φ0 z ∂νw :=
          MeasureTheory.integral_prod_symm F hF0w_intble
        have hsplit_00 : ∫ p : ℝ × Vec n, F p
            ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0) =
            ∫ z : Vec n, φ0 z ∂ν0 :=
          MeasureTheory.integral_prod_symm F hF00_intble
        have hfirst : |∫ z : Vec n, φw z ∂νw -
            ∫ z : Vec n, φ0 z ∂νw| ≤ B0 := by
          rw [← MeasureTheory.integral_sub hφw_intble_w hφ0_intble_w]
          calc
            |∫ z : Vec n, (φw z - φ0 z) ∂νw|
                ≤ ∫ z : Vec n, |φw z - φ0 z| ∂νw :=
              MeasureTheory.abs_integral_le_integral_abs
            _ ≤ ∫ _z : Vec n, B0 ∂νw := by
              refine MeasureTheory.integral_mono
                (hφw_intble_w.sub hφ0_intble_w).abs (integrable_const B0) ?_
              intro z
              exact h1 a0 (fun x : ℝ => F (x, z)) (hFfiber_meas z)
                (fun x => hF_bound (x, z))
            _ = B0 := by simp
        have hsecond : |∫ z : Vec n, φ0 z ∂νw -
            ∫ z : Vec n, φ0 z ∂ν0| ≤
            ∑ j : Fin n, Real.sqrt (Real.exp ((wr j) ^ 2) - 1) :=
          ih wr φ0 hφ0_meas hφ0_bound
        have hsumstep :
            |∫ p : ℝ × Vec n, F p
                ∂((gaussianReal a0 (1 : NNReal)).prod νw) -
              ∫ p : ℝ × Vec n, F p
                ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0)| ≤
            B0 + ∑ j : Fin n, Real.sqrt (Real.exp ((wr j) ^ 2) - 1) := by
          calc
            |∫ p : ℝ × Vec n, F p
                ∂((gaussianReal a0 (1 : NNReal)).prod νw) -
              ∫ p : ℝ × Vec n, F p
                ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0)|
                = |(∫ p : ℝ × Vec n, F p
                      ∂((gaussianReal a0 (1 : NNReal)).prod νw) -
                    ∫ p : ℝ × Vec n, F p
                      ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod νw)) +
                   (∫ p : ℝ × Vec n, F p
                      ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod νw) -
                    ∫ p : ℝ × Vec n, F p
                      ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0))| := by
                  congr 1
                  ring
            _ ≤ |∫ p : ℝ × Vec n, F p
                    ∂((gaussianReal a0 (1 : NNReal)).prod νw) -
                  ∫ p : ℝ × Vec n, F p
                    ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod νw)| +
                |∫ p : ℝ × Vec n, F p
                    ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod νw) -
                  ∫ p : ℝ × Vec n, F p
                    ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0)| :=
              abs_add_le _ _
            _ ≤ B0 + ∑ j : Fin n,
                  Real.sqrt (Real.exp ((wr j) ^ 2) - 1) := by
              refine add_le_add ?_ ?_
              · rw [hsplit_w, hsplit_0w]
                exact hfirst
              · rw [hsplit_0w, hsplit_00]
                exact hsecond
        calc
          |∫ x : Vec (n + 1), f x ∂μw -
              ∫ x : Vec (n + 1), f x ∂μ0|
              = |∫ p : ℝ × Vec n, F p
                    ∂((gaussianReal a0 (1 : NNReal)).prod νw) -
                  ∫ p : ℝ × Vec n, F p
                    ∂((gaussianReal (0 : ℝ) (1 : NNReal)).prod ν0)| := by
                rw [hInt_w, hInt_0]
          _ ≤ B0 + ∑ j : Fin n, Real.sqrt (Real.exp ((wr j) ^ 2) - 1) :=
            hsumstep
          _ = ∑ i : Fin (n + 1), Real.sqrt (Real.exp ((w i) ^ 2) - 1) := by
                rw [Fin.sum_univ_succ]
  have htrans : ∀ w : Vec d,
      Measure.map (fun z : Vec d => z + w) γ =
        Measure.pi (fun i : Fin d => gaussianReal (w i) (1 : NNReal)) := by
    intro w
    haveI : ∀ i : Fin d,
        SigmaFinite (Measure.map (fun y : ℝ => y + w i)
          (gaussianReal (0 : ℝ) (1 : NNReal))) := by
      intro i
      rw [ProbabilityTheory.gaussianReal_map_add_const]
      infer_instance
    have hpi := MeasureTheory.Measure.pi_map_pi
      (μ := fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))
      (f := fun i : Fin d => fun y : ℝ => y + w i)
      (by
        intro i
        exact (measurable_id.add (measurable_const (a := w i))).aemeasurable)
    change Measure.map (fun z : Vec d => fun i : Fin d => z i + w i) γ = _
    calc
      Measure.map (fun z : Vec d => fun i : Fin d => z i + w i) γ
          = Measure.pi (fun i : Fin d =>
              Measure.map (fun y : ℝ => y + w i)
                (gaussianReal (0 : ℝ) (1 : NNReal))) := hpi
      _ = Measure.pi (fun i : Fin d => gaussianReal (w i) (1 : NNReal)) := by
            apply congrArg Measure.pi
            funext i
            simpa using (ProbabilityTheory.gaussianReal_map_add_const
              (μ := (0 : ℝ)) (v := (1 : NNReal)) (w i))
  have hdpos_nat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
  let δ : ℝ := eps / (2 * (d : ℝ))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  let t : ℝ := Real.log (1 + δ ^ 2)
  have htpos : 0 < t := by
    dsimp [t]
    apply Real.log_pos
    have hδ2pos : 0 < δ ^ 2 := sq_pos_of_pos hδpos
    linarith
  let r : ℝ := Real.sqrt t
  have hrpos : 0 < r := Real.sqrt_pos.mpr htpos
  refine ⟨r, hrpos, ?_⟩
  intro w hw g hg hgbound
  have hr_sq : r ^ 2 = t := by
    dsimp [r]
    rw [Real.sq_sqrt (le_of_lt htpos)]
  have hargpos : 0 < 1 + δ ^ 2 := by
    have hδ2pos : 0 < δ ^ 2 := sq_pos_of_pos hδpos
    linarith
  have hexpt : Real.exp t = 1 + δ ^ 2 := by
    dsimp [t]
    rw [Real.exp_log hargpos]
  have hsqrt_bound : Real.sqrt (Real.exp (r ^ 2) - 1) = δ := by
    rw [hr_sq, hexpt]
    have hcancel : 1 + δ ^ 2 - 1 = δ ^ 2 := by ring
    rw [hcancel, Real.sqrt_sq (le_of_lt hδpos)]
  have hcoord_bound : ∀ i : Fin d,
      Real.sqrt (Real.exp ((w i) ^ 2) - 1) ≤ δ := by
    intro i
    have hterm_le : w i * w i ≤ ∑ j : Fin d, w j * w j :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin d => w j * w j)
        (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    have hwi_sq_le : (|w i|) ^ 2 ≤ eucDot w w := by
      simpa [sq_abs, eucDot, pow_two] using hterm_le
    have hwi_le : |w i| ≤ eucNorm w := by
      calc
        |w i| ≤ Real.sqrt (eucDot w w) := by
          rw [← Real.sqrt_sq (abs_nonneg (w i))]
          exact Real.sqrt_le_sqrt hwi_sq_le
        _ = eucNorm w := rfl
    have hwi_lt : |w i| < r := lt_of_le_of_lt hwi_le hw
    have hwi_sq_lt : (w i) ^ 2 < r ^ 2 := by
      have habs_sq_lt : (|w i|) ^ 2 < r ^ 2 := by
        nlinarith [abs_nonneg (w i)]
      simpa [sq_abs] using habs_sq_lt
    have h_exp_le : Real.exp ((w i) ^ 2) ≤ Real.exp (r ^ 2) :=
      Real.exp_le_exp.mpr (le_of_lt hwi_sq_lt)
    have h_exp_m1_le : Real.exp ((w i) ^ 2) - 1 ≤ Real.exp (r ^ 2) - 1 := by
      linarith
    calc
      Real.sqrt (Real.exp ((w i) ^ 2) - 1)
          ≤ Real.sqrt (Real.exp (r ^ 2) - 1) := Real.sqrt_le_sqrt h_exp_m1_le
      _ = δ := hsqrt_bound
  have hsum_le_delta :
      ∑ i : Fin d, Real.sqrt (Real.exp ((w i) ^ 2) - 1) ≤ (d : ℝ) * δ := by
    calc
      ∑ i : Fin d, Real.sqrt (Real.exp ((w i) ^ 2) - 1)
          ≤ ∑ _i : Fin d, δ := Finset.sum_le_sum (fun i _ => hcoord_bound i)
      _ = (d : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hd_delta : (d : ℝ) * δ = eps / 2 := by
    dsimp [δ]
    field_simp [ne_of_gt hdpos]
  have hsum_lt_eps :
      ∑ i : Fin d, Real.sqrt (Real.exp ((w i) ^ 2) - 1) < eps := by
    have hhalf : eps / 2 < eps := by linarith
    calc
      ∑ i : Fin d, Real.sqrt (Real.exp ((w i) ^ 2) - 1)
          ≤ (d : ℝ) * δ := hsum_le_delta
      _ = eps / 2 := hd_delta
      _ < eps := hhalf
  rw [htrans w]
  change |(∫ x : Vec d, g x
      ∂(Measure.pi fun i : Fin d => gaussianReal (w i) (1 : NNReal))) -
    (∫ x : Vec d, g x
      ∂(Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal)))| < eps
  exact lt_of_le_of_lt (hprod d w g hg hgbound) hsum_lt_eps
  /- @proof-region region.target-node.session.6b568d148a4f0a0e end -/

end Statlib.Imported

