import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1226262812_8dc5ee99_0bfc0548
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_2095220093_3a743607_50f429a1
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_590791680_75af0bb1_81aabfc0

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem one_step_contraction_9c40bb66 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (H : Vec d → 𝒳 → Vec d)
    (hH_meas : Measurable (fun q : Vec d × 𝒳 => H q.1 q.2))
    (p : ℝ) (hp : 1 < p)
    (hH_int : ∀ θ : Vec d, Integrable (fun x : 𝒳 => H θ x) ν)
    (μ : ℝ) (hμ : 0 < μ)
    (hμ_mono : ∀ θ θ' : Vec d,
      μ * ‖θ - θ'‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad ν H θ - meanGrad ν H θ') (θ - θ'))
    (L : ℝ) (hL : 0 < L)
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => H θ x - H θ' x) (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖))
    (γ : ℝ) (hγ : 0 < γ),
    ∀ θ θ' : Vec d,
      ∫ x : 𝒳, ‖sgdUpdate H γ x θ - sgdUpdate H γ x θ'‖ ^ p ∂ν
        ≤ rhoPow p μ L γ * ‖θ - θ'‖ ^ p := by
  /- @proof-region region.target-node.session.4d29a61fe37bf8b3 begin -/
  intro d hd 𝒳 _ ν _ H hH_meas p hp hH_int μ hμ hμ_mono L hL hL_lip γ hγ θ θ'
  let x0 : Vec d := θ - θ'
  let δ : 𝒳 → Vec d := fun x => H θ x - H θ' x
  let y : 𝒳 → Vec d := fun x => -(γ • δ x)
  have h_update : ∀ x : 𝒳,
      sgdUpdate H γ x θ - sgdUpdate H γ x θ' = x0 + y x := by
    intro x
    simp [sgdUpdate, x0, y, δ, smul_sub]
    abel
  have hδ_meas : Measurable δ := by
    have hmk : Measurable (fun x : 𝒳 => (θ, x)) :=
      Measurable.prodMk measurable_const measurable_id
    have hmk' : Measurable (fun x : 𝒳 => (θ', x)) :=
      Measurable.prodMk measurable_const measurable_id
    have hθ_meas : Measurable (fun x : 𝒳 => H θ x) :=
      hH_meas.comp hmk
    have hθ'_meas : Measurable (fun x : 𝒳 => H θ' x) :=
      hH_meas.comp hmk'
    exact hθ_meas.sub hθ'_meas
  have hp0 : 0 ≤ p := le_trans zero_le_one hp.le
  have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
  have hδ_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0
  have hδ_eLpNorm_lt_top : eLpNorm δ (ENNReal.ofReal p) ν < ⊤ := by
    have hle : eLpNorm δ (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (L * ‖x0‖) := by
      simpa [δ, x0] using hL_lip θ θ'
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hδ_memLp : MemLp δ (ENNReal.ofReal p) ν :=
    ⟨hδ_meas.aestronglyMeasurable, hδ_eLpNorm_lt_top⟩
  have hδ_pow_int : Integrable (fun x : 𝒳 => ‖δ x‖ ^ p) ν := by
    have h := hδ_memLp.integrable_norm_rpow' (μ := ν)
    simpa [hδ_toReal] using h
  have hδ_eLpNorm_eq : eLpNorm δ (ENNReal.ofReal p) ν =
      ENNReal.ofReal ((∫ x : 𝒳, ‖δ x‖ ^ p ∂ν) ^ p⁻¹) := by
    have h0 : ENNReal.ofReal p ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hp))
    have ht : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have h := hδ_memLp.eLpNorm_eq_integral_rpow_norm h0 ht
    simpa [hδ_toReal] using h
  have hδ_moment : ∫ x : 𝒳, ‖δ x‖ ^ p ∂ν ≤ (L * ‖x0‖) ^ p := by
    have hδ_enn_bound : eLpNorm δ (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (L * ‖x0‖) := by
      simpa [δ, x0] using hL_lip θ θ'
    have hrewrite : ENNReal.ofReal ((∫ x : 𝒳, ‖δ x‖ ^ p ∂ν) ^ p⁻¹) ≤
        ENNReal.ofReal (L * ‖x0‖) := by
      rw [← hδ_eLpNorm_eq]
      exact hδ_enn_bound
    have hbase_nonneg : 0 ≤ L * ‖x0‖ := mul_nonneg hL.le (norm_nonneg x0)
    have hroot_le : (∫ x : 𝒳, ‖δ x‖ ^ p ∂ν) ^ p⁻¹ ≤ L * ‖x0‖ :=
      (ENNReal.ofReal_le_ofReal_iff hbase_nonneg).mp hrewrite
    have hδ_integral_nonneg : 0 ≤ ∫ x : 𝒳, ‖δ x‖ ^ p ∂ν :=
      integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (δ x)) p)
    have hroot_nonneg : 0 ≤ (∫ x : 𝒳, ‖δ x‖ ^ p ∂ν) ^ p⁻¹ :=
      Real.rpow_nonneg hδ_integral_nonneg _
    have hpow_le := Real.rpow_le_rpow hroot_nonneg hroot_le hp0
    simpa [Real.rpow_inv_rpow hδ_integral_nonneg hp_ne_zero] using hpow_le
  have h_y_norm_eq : ∀ x : 𝒳, ‖y x‖ = γ * ‖δ x‖ := by
    intro x
    simp [y, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
  have h_y_pow_eq : ∀ x : 𝒳, ‖y x‖ ^ p = γ ^ p * ‖δ x‖ ^ p := by
    intro x
    rw [h_y_norm_eq x, Real.mul_rpow hγ.le (norm_nonneg (δ x))]
  have h_y_pow_int : Integrable (fun x : 𝒳 => ‖y x‖ ^ p) ν := by
    have h_eq : (fun x : 𝒳 => ‖y x‖ ^ p) =
        fun x : 𝒳 => γ ^ p * ‖δ x‖ ^ p := funext h_y_pow_eq
    rw [h_eq]
    exact hδ_pow_int.const_mul (γ ^ p)
  have h_y_moment : ∫ x : 𝒳, ‖y x‖ ^ p ∂ν ≤ (γ * (L * ‖x0‖)) ^ p := by
    calc
      ∫ x : 𝒳, ‖y x‖ ^ p ∂ν = ∫ x : 𝒳, γ ^ p * ‖δ x‖ ^ p ∂ν := by
        simp_rw [h_y_pow_eq]
      _ = γ ^ p * ∫ x : 𝒳, ‖δ x‖ ^ p ∂ν := by
        rw [integral_const_mul]
      _ ≤ γ ^ p * (L * ‖x0‖) ^ p := by
        exact mul_le_mul_of_nonneg_left hδ_moment (Real.rpow_nonneg hγ.le p)
      _ = (γ * (L * ‖x0‖)) ^ p := by
        rw [Real.mul_rpow hγ.le (mul_nonneg hL.le (norm_nonneg x0))]
  have hδ_int : Integrable δ ν := (hH_int θ).sub (hH_int θ')
  have h_inner_δ_int : Integrable (fun x : 𝒳 => inner ℝ x0 (δ x)) ν := by
    simpa [real_inner_comm] using hδ_int.inner_const (𝕜 := ℝ) x0
  have h_cross_y_eq : ∀ x : 𝒳,
      inner ℝ x0 (y x) = (-γ) * inner ℝ x0 (δ x) := by
    intro x
    simp [y, inner_smul_right]
  have h_cross_int : Integrable (fun x : 𝒳 => inner ℝ x0 (y x)) ν := by
    have h_eq : (fun x : 𝒳 => inner ℝ x0 (y x)) =
        fun x : 𝒳 => (-γ) * inner ℝ x0 (δ x) := funext h_cross_y_eq
    rw [h_eq]
    exact h_inner_δ_int.const_mul (-γ)
  have hδ_integral : ∫ x : 𝒳, δ x ∂ν = meanGrad ν H θ - meanGrad ν H θ' := by
    simpa [δ, meanGrad] using integral_sub (hH_int θ) (hH_int θ')
  have h_cross_eq : ∫ x : 𝒳, inner ℝ x0 (y x) ∂ν =
      (-γ) * inner ℝ x0 (meanGrad ν H θ - meanGrad ν H θ') := by
    have h_eq : (fun x : 𝒳 => inner ℝ x0 (y x)) =
        fun x : 𝒳 => (-γ) * inner ℝ x0 (δ x) := funext h_cross_y_eq
    rw [h_eq, integral_const_mul, integral_inner hδ_int x0, hδ_integral]
  have h_cross_le_nat : ∫ x : 𝒳, inner ℝ x0 (y x) ∂ν ≤
      - μ * γ * ‖x0‖ ^ (2 : ℕ) := by
    rw [h_cross_eq]
    have hmono : μ * ‖x0‖ ^ (2 : ℕ) ≤
        inner ℝ x0 (meanGrad ν H θ - meanGrad ν H θ') := by
      have h := hμ_mono θ θ'
      simpa [x0, real_inner_comm] using h
    calc
      (-γ) * inner ℝ x0 (meanGrad ν H θ - meanGrad ν H θ')
          ≤ (-γ) * (μ * ‖x0‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonpos_left hmono (by linarith)
      _ = - μ * γ * ‖x0‖ ^ (2 : ℕ) := by ring
  have h_cross_le : ∫ x : 𝒳, inner ℝ x0 (y x) ∂ν ≤
      - μ * γ * ‖x0‖ ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using h_cross_le_nat
  by_cases hp2 : p < 2
  · simp_rw [h_update]
    have hy_meas : Measurable y := by
      simpa [y] using (hδ_meas.const_smul γ).neg
    have hF_meas : Measurable (fun x : 𝒳 => ‖x0 + y x‖ ^ p) := by
      have hbase : Measurable (fun x : 𝒳 => ‖x0 + y x‖) :=
        (measurable_const.add hy_meas).norm
      exact (Real.continuous_rpow_const hp0).measurable.comp hbase
    have h_const_int : Integrable (fun _ : 𝒳 => ‖x0‖ ^ p) ν := integrable_const _
    have h_cross_scaled_int :
        Integrable (fun x : 𝒳 => (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x)) ν :=
      h_cross_int.const_mul (p * ‖x0‖ ^ (p - 2))
    have h_c2_nonneg : 0 ≤ (2 : ℝ) ^ (2 - p) :=
      (Real.rpow_pos_of_pos (by norm_num) _).le
    have h_ypow_scaled_int :
        Integrable (fun x : 𝒳 => (2 : ℝ) ^ (2 - p) * ‖y x‖ ^ p) ν :=
      h_y_pow_int.const_mul _
    have h_rhs_int : Integrable
        (fun x : 𝒳 => ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) +
          (2 : ℝ) ^ (2 - p) * ‖y x‖ ^ p) ν :=
      (h_const_int.add h_cross_scaled_int).add h_ypow_scaled_int
    have h_pt : ∀ x : 𝒳, ‖x0 + y x‖ ^ p ≤
        ‖x0‖ ^ p + (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) +
          (2 : ℝ) ^ (2 - p) * ‖y x‖ ^ p := by
      intro x
      have hb := (power_bound_between_1_2_3a743607 hd p hp hp2 x0 (y x)).2
      linarith
    have h_lhs_int : Integrable (fun x : 𝒳 => ‖x0 + y x‖ ^ p) ν := by
      refine h_rhs_int.mono' hF_meas.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact h_pt x
    have h_integral_le := integral_mono_ae h_lhs_int h_rhs_int
      (Filter.Eventually.of_forall h_pt)
    have hg_integral_eq :
        ∫ x : 𝒳, (‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) +
          (2 : ℝ) ^ (2 - p) * ‖y x‖ ^ p) ∂ν =
        ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * (∫ x : 𝒳, inner ℝ x0 (y x) ∂ν) +
          (2 : ℝ) ^ (2 - p) * (∫ x : 𝒳, ‖y x‖ ^ p ∂ν) := by
      have h_mid :
          ∫ x : 𝒳, (‖x0‖ ^ p +
            (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x)) ∂ν =
          ‖x0‖ ^ p +
            (p * ‖x0‖ ^ (p - 2)) * (∫ x : 𝒳, inner ℝ x0 (y x) ∂ν) := by
        have h := integral_add h_const_int h_cross_scaled_int
        simpa [Pi.add_apply, integral_const_mul, integral_const] using h
      have h_top :
          ∫ x : 𝒳, (‖x0‖ ^ p +
              (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) +
              (2 : ℝ) ^ (2 - p) * ‖y x‖ ^ p) ∂ν =
          (∫ x : 𝒳, (‖x0‖ ^ p +
              (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x)) ∂ν) +
            ∫ x : 𝒳, (2 : ℝ) ^ (2 - p) * ‖y x‖ ^ p ∂ν := by
        have h := integral_add (h_const_int.add h_cross_scaled_int) h_ypow_scaled_int
        simpa [Pi.add_apply] using h
      rw [h_top, h_mid, integral_const_mul]
    have h_factor_nonneg : 0 ≤ p * ‖x0‖ ^ (p - 2) :=
      mul_nonneg hp0 (Real.rpow_nonneg (norm_nonneg x0) _)
    have h_cross_scaled_le :
        (p * ‖x0‖ ^ (p - 2)) * (∫ x : 𝒳, inner ℝ x0 (y x) ∂ν) ≤
          (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_cross_le h_factor_nonneg
    have h_ypow_scaled_le :
        (2 : ℝ) ^ (2 - p) * (∫ x : 𝒳, ‖y x‖ ^ p ∂ν) ≤
          (2 : ℝ) ^ (2 - p) * (γ * (L * ‖x0‖)) ^ p :=
      mul_le_mul_of_nonneg_left h_y_moment h_c2_nonneg
    have h_combined :
        ∫ x : 𝒳, ‖x0 + y x‖ ^ p ∂ν ≤
          ‖x0‖ ^ p +
            (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) +
            (2 : ℝ) ^ (2 - p) * (γ * (L * ‖x0‖)) ^ p := by
      calc
        ∫ x : 𝒳, ‖x0 + y x‖ ^ p ∂ν ≤
            ∫ x : 𝒳, (‖x0‖ ^ p +
              (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) +
              (2 : ℝ) ^ (2 - p) * ‖y x‖ ^ p) ∂ν := h_integral_le
        _ = ‖x0‖ ^ p +
              (p * ‖x0‖ ^ (p - 2)) * (∫ x : 𝒳, inner ℝ x0 (y x) ∂ν) +
              (2 : ℝ) ^ (2 - p) * (∫ x : 𝒳, ‖y x‖ ^ p ∂ν) :=
          hg_integral_eq
        _ ≤ ‖x0‖ ^ p +
              (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) +
              (2 : ℝ) ^ (2 - p) * (γ * (L * ‖x0‖)) ^ p := by
          linarith [h_cross_scaled_le, h_ypow_scaled_le]
    have h_cross_power :
        ‖x0‖ ^ (p - 2) * ‖x0‖ ^ (2 : ℝ) = ‖x0‖ ^ p := by
      have h := Real.rpow_add' (x := ‖x0‖) (y := p - 2) (z := (2 : ℝ))
        (norm_nonneg x0) (by linarith [hp])
      rw [show p - 2 + (2 : ℝ) = p by ring] at h
      exact h.symm
    have h_ypow_factor :
        (γ * (L * ‖x0‖)) ^ p = γ ^ p * L ^ p * ‖x0‖ ^ p := by
      rw [Real.mul_rpow hγ.le (mul_nonneg hL.le (norm_nonneg x0)),
        Real.mul_rpow hL.le (norm_nonneg x0)]
      ring
    have h_cross_term :
        (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) =
          (- μ * p * γ) * (‖x0‖ ^ (p - 2) * ‖x0‖ ^ (2 : ℝ)) := by ring
    have h_scalar_eq :
        ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) +
          (2 : ℝ) ^ (2 - p) * (γ * (L * ‖x0‖)) ^ p =
        (1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p) * ‖x0‖ ^ p := by
      rw [h_cross_term, h_cross_power, h_ypow_factor]
      ring
    calc
      ∫ x : 𝒳, ‖x0 + y x‖ ^ p ∂ν ≤
          ‖x0‖ ^ p +
            (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) +
            (2 : ℝ) ^ (2 - p) * (γ * (L * ‖x0‖)) ^ p := h_combined
      _ = (1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p) *
            ‖x0‖ ^ p := h_scalar_eq
      _ = rhoPow p μ L γ * ‖θ - θ'‖ ^ p := by
        simp [rhoPow, hp2, x0]
  · have hp2ge : 2 ≤ p := le_of_not_gt hp2
    simp_rw [h_update]
    let R : 𝒳 → ℝ := fun x =>
      ‖x0 + y x‖ ^ p - ‖x0‖ ^ p -
        p * (‖x0‖ ^ (p - 2) * inner ℝ x0 (y x))
    have hy_meas : Measurable y := by
      simpa [y] using (hδ_meas.const_smul γ).neg
    have hf_meas : Measurable (fun x : 𝒳 => ‖y x‖) := hy_meas.norm
    have hr_nonneg : 0 ≤ γ * (L * ‖x0‖) :=
      mul_nonneg hγ.le (mul_nonneg hL.le (norm_nonneg x0))
    have hchild := rpow_second_order_increment_integral_bound_8dc5ee99
      ν p ‖x0‖ (γ * (L * ‖x0‖)) hp2ge (norm_nonneg x0) hr_nonneg
      (fun x : 𝒳 => ‖y x‖) hf_meas (fun _ => norm_nonneg _) h_y_pow_int h_y_moment
    have hQ_int : Integrable (fun x : 𝒳 =>
        (‖x0‖ + ‖y x‖) ^ p - ‖x0‖ ^ p - p * ‖x0‖ ^ (p - 1) * ‖y x‖) ν :=
      hchild.2.1
    have hR_nonneg : ∀ x : 𝒳, 0 ≤ R x := by
      intro x
      simpa [R] using (power_bound_ge2_75af0bb1 hd p hp2ge x0 (y x)).1
    have hR_le_Q : ∀ x : 𝒳, R x ≤
        (‖x0‖ + ‖y x‖) ^ p - ‖x0‖ ^ p - p * ‖x0‖ ^ (p - 1) * ‖y x‖ := by
      intro x
      simpa [R] using (power_bound_ge2_75af0bb1 hd p hp2ge x0 (y x)).2
    have hF_meas : Measurable (fun x : 𝒳 => ‖x0 + y x‖ ^ p) := by
      have hbase : Measurable (fun x : 𝒳 => ‖x0 + y x‖) :=
        (measurable_const.add hy_meas).norm
      exact (Real.continuous_rpow_const hp0).measurable.comp hbase
    have h_scaled_cross_int : Integrable
        (fun x : 𝒳 => (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x)) ν :=
      h_cross_int.const_mul (p * ‖x0‖ ^ (p - 2))
    have hR_ae : AEStronglyMeasurable R ν := by
      have hconst_ae : AEStronglyMeasurable (fun _ : 𝒳 => ‖x0‖ ^ p) ν :=
        measurable_const.aestronglyMeasurable
      have hcross_ae : AEStronglyMeasurable
          (fun x : 𝒳 => p * (‖x0‖ ^ (p - 2) * inner ℝ x0 (y x))) ν := by
        have h := h_scaled_cross_int.1
        simpa [mul_assoc] using h
      have h := (hF_meas.aestronglyMeasurable.sub hconst_ae).sub hcross_ae
      simpa [R] using h
    have hR_int : Integrable R ν := by
      refine hQ_int.mono' hR_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_nonneg x)]
      exact hR_le_Q x
    have hR_int_le : ∫ x : 𝒳, R x ∂ν ≤
        (‖x0‖ + γ * (L * ‖x0‖)) ^ p - ‖x0‖ ^ p -
          p * ‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖)) := by
      calc
        ∫ x : 𝒳, R x ∂ν ≤
            ∫ x : 𝒳, ((‖x0‖ + ‖y x‖) ^ p - ‖x0‖ ^ p -
              p * ‖x0‖ ^ (p - 1) * ‖y x‖) ∂ν :=
          integral_mono_ae hR_int hQ_int (Filter.Eventually.of_forall hR_le_Q)
        _ ≤ (‖x0‖ + γ * (L * ‖x0‖)) ^ p - ‖x0‖ ^ p -
              p * ‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖)) := hchild.2.2
    have hR_const_int : Integrable (fun x : 𝒳 => R x + ‖x0‖ ^ p) ν :=
      hR_int.add (integrable_const (‖x0‖ ^ p))
    have h_mid_integral :
        ∫ x : 𝒳, (R x + ‖x0‖ ^ p) ∂ν =
        ∫ x : 𝒳, R x ∂ν + ‖x0‖ ^ p := by
      have h := integral_add hR_int (integrable_const (‖x0‖ ^ p))
      simpa [Pi.add_apply, integral_const] using h
    have hF_decomp : ∀ x : 𝒳, ‖x0 + y x‖ ^ p =
        R x + ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) := by
      intro x
      dsimp [R]
      ring
    have h_top := integral_add hR_const_int h_scaled_cross_int
    have h_top_eq :
        ∫ x : 𝒳, (R x + ‖x0‖ ^ p +
            (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x)) ∂ν =
        (∫ x : 𝒳, (R x + ‖x0‖ ^ p) ∂ν) +
          ∫ x : 𝒳, (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) ∂ν := by
      simpa [Pi.add_apply] using h_top
    have h_decomp_integral :
        ∫ x : 𝒳, ‖x0 + y x‖ ^ p ∂ν =
        (∫ x : 𝒳, R x ∂ν) + ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * (∫ x : 𝒳, inner ℝ x0 (y x) ∂ν) := by
      calc
        ∫ x : 𝒳, ‖x0 + y x‖ ^ p ∂ν =
            ∫ x : 𝒳, (R x + ‖x0‖ ^ p +
              (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x)) ∂ν := by
          simp_rw [hF_decomp]
        _ = (∫ x : 𝒳, (R x + ‖x0‖ ^ p) ∂ν) +
              ∫ x : 𝒳, (p * ‖x0‖ ^ (p - 2)) * inner ℝ x0 (y x) ∂ν :=
          h_top_eq
        _ = (∫ x : 𝒳, R x ∂ν) + ‖x0‖ ^ p +
              (p * ‖x0‖ ^ (p - 2)) * (∫ x : 𝒳, inner ℝ x0 (y x) ∂ν) := by
          rw [h_mid_integral, integral_const_mul]
    have h_factor_nonneg : 0 ≤ p * ‖x0‖ ^ (p - 2) :=
      mul_nonneg hp0 (Real.rpow_nonneg (norm_nonneg x0) _)
    have h_scaled_cross_le :
        (p * ‖x0‖ ^ (p - 2)) * (∫ x : 𝒳, inner ℝ x0 (y x) ∂ν) ≤
          (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h_cross_le h_factor_nonneg
    have h_bound1 :
        ∫ x : 𝒳, ‖x0 + y x‖ ^ p ∂ν ≤
          ((‖x0‖ + γ * (L * ‖x0‖)) ^ p - ‖x0‖ ^ p -
            p * ‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖))) +
          ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) := by
      rw [h_decomp_integral]
      linarith [hR_int_le, h_scaled_cross_le]
    have h_power_sub_one :
        ‖x0‖ ^ (p - 1) * ‖x0‖ = ‖x0‖ ^ p := by
      have h := Real.rpow_add' (x := ‖x0‖) (y := p - 1) (z := (1 : ℝ))
        (norm_nonneg x0) (by linarith [hp])
      rw [show p - 1 + (1 : ℝ) = p by ring, Real.rpow_one] at h
      exact h.symm
    have h_linear :
        p * ‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖)) =
          p * γ * L * ‖x0‖ ^ p := by
      calc
        p * ‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖)) =
            p * (‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖))) := by ring
        _ = p * (γ * L * (‖x0‖ ^ (p - 1) * ‖x0‖)) := by ring
        _ = p * (γ * L * ‖x0‖ ^ p) := by rw [h_power_sub_one]
        _ = p * γ * L * ‖x0‖ ^ p := by ring
    have h_cross_power :
        ‖x0‖ ^ (p - 2) * ‖x0‖ ^ (2 : ℝ) = ‖x0‖ ^ p := by
      have h := Real.rpow_add' (x := ‖x0‖) (y := p - 2) (z := (2 : ℝ))
        (norm_nonneg x0) (by linarith [hp])
      rw [show p - 2 + (2 : ℝ) = p by ring] at h
      exact h.symm
    have h_cross_scalar :
        (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) =
          - p * μ * γ * ‖x0‖ ^ p := by
      calc
        (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) =
            (- p * μ * γ) * (‖x0‖ ^ (p - 2) * ‖x0‖ ^ (2 : ℝ)) := by ring
        _ = (- p * μ * γ) * ‖x0‖ ^ p := by rw [h_cross_power]
        _ = - p * μ * γ * ‖x0‖ ^ p := by ring
    have h_sum_power :
        (‖x0‖ + γ * (L * ‖x0‖)) ^ p =
          (1 + γ * L) ^ p * ‖x0‖ ^ p := by
      have hsum : ‖x0‖ + γ * (L * ‖x0‖) = (1 + γ * L) * ‖x0‖ := by ring
      rw [hsum, Real.mul_rpow (add_nonneg zero_le_one (mul_nonneg hγ.le hL.le))
        (norm_nonneg x0)]
    have h_scalar_eq :
        ((‖x0‖ + γ * (L * ‖x0‖)) ^ p - ‖x0‖ ^ p -
            p * ‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖))) +
          ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) =
        ((1 + γ * L) ^ p - p * γ * L - p * μ * γ) * ‖x0‖ ^ p := by
      rw [h_sum_power, h_linear, h_cross_scalar]
      ring
    calc
      ∫ x : 𝒳, ‖x0 + y x‖ ^ p ∂ν ≤
          ((‖x0‖ + γ * (L * ‖x0‖)) ^ p - ‖x0‖ ^ p -
            p * ‖x0‖ ^ (p - 1) * (γ * (L * ‖x0‖))) +
          ‖x0‖ ^ p +
          (p * ‖x0‖ ^ (p - 2)) * (- μ * γ * ‖x0‖ ^ (2 : ℝ)) := h_bound1
      _ = ((1 + γ * L) ^ p - p * γ * L - p * μ * γ) *
            ‖x0‖ ^ p := h_scalar_eq
      _ = rhoPow p μ L γ * ‖θ - θ'‖ ^ p := by
        simp [rhoPow, hp2, x0]
  /- @proof-region region.target-node.session.4d29a61fe37bf8b3 end -/

end Statlib.Imported

