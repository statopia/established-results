import Statlib.Nonparametric.Approximation.Metric
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1935500225_d82177ab : ∀ {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    {Ωs : Type*} [MeasurableSpace Ωs] (Px : Measure Ωs) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ (i : Fin n) (j : Fin m), μ.map (fun ω => X ω i j) = Px)
    (b1 : ℝ) (hb1 : 0 < b1)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0) (hf0_bound : ∀ x : Ωs, |f0 x| ≤ b1)
    (f : Ωs → ℝ) (hf_meas : Measurable f) (hf_bound : ∀ x : Ωs, |f x| ≤ b1)
    (r : ℝ) (hr : 0 < r),
    0 ≤ integratedSquaredError Px f f0 ∧
    integratedSquaredError Px f f0 ≤ 4 * b1 ^ 2 ∧
    (∀ p : Fin n × Fin m,
      Measurable (fun ω => (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) ∧
      Integrable (fun ω => (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) μ ∧
      Measurable (fun ω =>
        (integratedSquaredError Px f f0 - (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) /
          (integratedSquaredError Px f f0 + r)) ∧
      Integrable (fun ω =>
        (integratedSquaredError Px f f0 - (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) /
          (integratedSquaredError Px f f0 + r)) μ ∧
      (∫ ω, (integratedSquaredError Px f f0 - (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) /
          (integratedSquaredError Px f f0 + r) ∂μ) = 0 ∧
      (∀ ω, |(integratedSquaredError Px f f0 - (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) /
          (integratedSquaredError Px f f0 + r)| ≤ 4 * b1 ^ 2 / r) ∧
      (∫ ω, ((integratedSquaredError Px f f0 - (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) /
          (integratedSquaredError Px f f0 + r)) ^ 2 ∂μ) ≤ b1 ^ 2 / r ∧
      (integratedSquaredError Px f f0 = 0 →
        ∀ᵐ ω ∂μ, (integratedSquaredError Px f f0 - (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) /
          (integratedSquaredError Px f f0 + r) = 0)) ∧
    iIndepFun (fun (p : Fin n × Fin m) (ω : Ωp) =>
      (integratedSquaredError Px f f0 - (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) /
        (integratedSquaredError Px f f0 + r)) μ := by
  /- @proof-region region.target-node.session.8680f3641896e148 begin -/
  intro Ωp _ μ _ Ωs _ Px _ n m hn hm X hX_meas hX_indep hX_law b1 hb1 f0 hf0_meas hf0_bound f hf_meas hf_bound r hr
  have hA_nonneg : 0 ≤ integratedSquaredError Px f f0 :=
    Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
  have hpt : ∀ x : Ωs, |f x - f0 x| ≤ 2 * b1 := by
    intro x
    have h1 := abs_le.mp (hf_bound x)
    have h2 := abs_le.mp (hf0_bound x)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have huniv : (Px Set.univ).toReal = 1 := by rw [measure_univ, ENNReal.toReal_one]
  have hA_ub : integratedSquaredError Px f f0 ≤ 4 * b1 ^ 2 := by
    have h := Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_le_of_pointwise_bound
      Px f f0 hf_meas hf0_meas (2 * b1) (by positivity) hpt
    rw [huniv, one_mul] at h
    nlinarith [h]
  refine ⟨hA_nonneg, hA_ub, ?_, ?_⟩
  · intro p
    let A : ℝ := integratedSquaredError Px f f0
    let Zfun : Ωp → ℝ := fun ω => (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2
    let Wfun : Ωp → ℝ := fun ω => (A - Zfun ω) / (A + r)
    have hfX : Measurable (fun ω => f (X ω p.1 p.2)) := hf_meas.comp (hX_meas p.1 p.2)
    have hf0X : Measurable (fun ω => f0 (X ω p.1 p.2)) := hf0_meas.comp (hX_meas p.1 p.2)
    have hZ_meas : Measurable Zfun := by
      change Measurable (fun ω => (f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2)
      measurability
    have hZ_nonneg : ∀ ω, 0 ≤ Zfun ω := fun ω => sq_nonneg _
    have hZ_bound : ∀ ω, Zfun ω ≤ 4 * b1 ^ 2 := by
      intro ω
      have h := abs_le.mp (hpt (X ω p.1 p.2))
      nlinarith [h.1, h.2, sq_nonneg b1]
    have hZ_int : Integrable Zfun μ := by
      apply MeasureTheory.Integrable.of_bound hZ_meas.aestronglyMeasurable (4 * b1 ^ 2)
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg ω)]
      exact hZ_bound ω
    have hZ_integral : ∫ ω, Zfun ω ∂μ = A := by
      have hg_meas : Measurable (fun x => (f x - f0 x) ^ 2) := by measurability
      have hg_asm : AEStronglyMeasurable (fun x => (f x - f0 x) ^ 2)
          (Measure.map (fun ω => X ω p.1 p.2) μ) := by
        rw [hX_law p.1 p.2]; exact hg_meas.aestronglyMeasurable
      have hstep : ∫ ω, Zfun ω ∂μ = ∫ x, (f x - f0 x) ^ 2 ∂Px := by
        rw [← hX_law p.1 p.2]
        exact (MeasureTheory.integral_map (hX_meas p.1 p.2).aemeasurable hg_asm).symm
      rw [hstep]; rfl
    have hZsq_meas : Measurable (fun ω => Zfun ω ^ 2) := by
      change Measurable (fun ω => ((f (X ω p.1 p.2) - f0 (X ω p.1 p.2)) ^ 2) ^ 2)
      measurability
    have hZsq_bound : ∀ ω, Zfun ω ^ 2 ≤ (4 * b1 ^ 2) ^ 2 := by
      intro ω
      have h0 := hZ_nonneg ω
      have h1 := hZ_bound ω
      have hma : 0 ≤ 4 * b1 ^ 2 - Zfun ω := by linarith
      have hmb : 0 ≤ 4 * b1 ^ 2 + Zfun ω := by nlinarith [h0, sq_nonneg b1]
      have hprod : 0 ≤ (4 * b1 ^ 2 - Zfun ω) * (4 * b1 ^ 2 + Zfun ω) := mul_nonneg hma hmb
      nlinarith [hprod]
    have hZsq_int : Integrable (fun ω => Zfun ω ^ 2) μ := by
      apply MeasureTheory.Integrable.of_bound hZsq_meas.aestronglyMeasurable ((4 * b1 ^ 2) ^ 2)
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Zfun ω))]
      exact hZsq_bound ω
    have hpt_sq : ∀ ω, Zfun ω ^ 2 ≤ 4 * b1 ^ 2 * Zfun ω := by
      intro ω
      have h0 := hZ_nonneg ω
      have h1 := hZ_bound ω
      have hprod : 0 ≤ Zfun ω * (4 * b1 ^ 2 - Zfun ω) := mul_nonneg h0 (by linarith)
      nlinarith [hprod]
    have hW_meas : Measurable Wfun := by
      have hnum : Measurable (fun ω : Ωp => A - Zfun ω) := measurable_const.sub hZ_meas
      have hden : Measurable (fun _ : Ωp => A + r) := measurable_const
      exact hnum.div hden
    have hW_bound : ∀ ω, |Wfun ω| ≤ 4 * b1 ^ 2 / r := by
      intro ω
      have hAn : 0 ≤ A := hA_nonneg
      have hAu : A ≤ 4 * b1 ^ 2 := hA_ub
      have hZn := hZ_nonneg ω
      have hZu := hZ_bound ω
      have hden : 0 < A + r := by linarith
      have hAZ : |A - Zfun ω| ≤ 4 * b1 ^ 2 := by
        rw [abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩
      rw [show Wfun ω = (A - Zfun ω) / (A + r) from rfl, abs_div, abs_of_pos hden]
      calc |A - Zfun ω| / (A + r) ≤ 4 * b1 ^ 2 / (A + r) :=
            div_le_div_of_nonneg_right hAZ (le_of_lt hden)
        _ ≤ 4 * b1 ^ 2 / r := by
            rw [div_le_iff₀ hden]
            rw [show (4 * b1 ^ 2 / r) * (A + r) = 4 * b1 ^ 2 * (A + r) / r from by ring]
            rw [le_div_iff₀ hr]
            nlinarith [mul_nonneg (sq_nonneg b1) hAn]
    have hW_int : Integrable Wfun μ := by
      apply MeasureTheory.Integrable.of_bound hW_meas.aestronglyMeasurable (4 * b1 ^ 2 / r)
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact hW_bound ω
    have hmass_a : ∀ c : ℝ, ∫ _ : Ωp, c ∂μ = c := by
      intro c
      have h1 : μ.real Set.univ = 1 := by simp [Measure.real]
      rw [MeasureTheory.integral_const, smul_eq_mul, h1]
      simp
    have hW_mean : ∫ ω, Wfun ω ∂μ = 0 := by
      have hsplit : ∫ ω, (A - Zfun ω) ∂μ = 0 := by
        rw [MeasureTheory.integral_sub (integrable_const A) hZ_int, hmass_a A, hZ_integral]
        ring
      have hw : Wfun = (fun ω => (A - Zfun ω) * (A + r)⁻¹) := by
        funext ω
        show (A - Zfun ω) / (A + r) = (A - Zfun ω) * (A + r)⁻¹
        rw [div_eq_mul_inv]
      rw [hw, MeasureTheory.integral_mul_const, hsplit]
      simp
    have hIntZsq_le : ∫ ω, Zfun ω ^ 2 ∂μ ≤ 4 * b1 ^ 2 * A := by
      have hmono : ∫ ω, Zfun ω ^ 2 ∂μ ≤ ∫ ω, 4 * b1 ^ 2 * Zfun ω ∂μ :=
        MeasureTheory.integral_mono_ae hZsq_int (hZ_int.const_mul (4 * b1 ^ 2))
          (Filter.Eventually.of_forall hpt_sq)
      have heq : ∫ ω, 4 * b1 ^ 2 * Zfun ω ∂μ = 4 * b1 ^ 2 * A := by
        rw [MeasureTheory.integral_const_mul, hZ_integral]
      rw [heq] at hmono
      exact hmono
    have hInt_AminusZ : ∫ ω, (A - Zfun ω) ^ 2 ∂μ = ∫ ω, Zfun ω ^ 2 ∂μ - A ^ 2 := by
      have key : (∫ ω, (A - Zfun ω) ^ 2 ∂μ)
          = ∫ ω, Zfun ω ^ 2 - ((2 * A) * Zfun ω - A ^ 2) ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with ω
        ring
      rw [key]
      have hg_a : Integrable (fun ω => (2 * A) * Zfun ω - A ^ 2) μ :=
        (hZ_int.const_mul (2 * A)).sub (integrable_const (A ^ 2))
      rw [MeasureTheory.integral_sub (f := fun ω => Zfun ω ^ 2)
        (g := fun ω => (2 * A) * Zfun ω - A ^ 2) hZsq_int hg_a]
      rw [MeasureTheory.integral_sub (f := fun ω => (2 * A) * Zfun ω) (g := fun _ => A ^ 2)
        (hZ_int.const_mul (2 * A)) (integrable_const (A ^ 2))]
      rw [MeasureTheory.integral_const_mul, hZ_integral, hmass_a (A ^ 2)]
      ring
    have hW_sq_bound : ∫ ω, Wfun ω ^ 2 ∂μ ≤ b1 ^ 2 / r := by
      have hAn : 0 ≤ A := hA_nonneg
      have hWsq_eq : ∫ ω, Wfun ω ^ 2 ∂μ
          = (∫ ω, (A - Zfun ω) ^ 2 ∂μ) * ((A + r) ^ 2)⁻¹ := by
        have hW2 : (fun ω => Wfun ω ^ 2)
            = (fun ω => (A - Zfun ω) ^ 2 * ((A + r) ^ 2)⁻¹) := by
          funext ω
          rw [show Wfun ω = (A - Zfun ω) / (A + r) from rfl, div_pow, div_eq_mul_inv]
        rw [hW2, MeasureTheory.integral_mul_const]
      have hAZ2_le : ∫ ω, (A - Zfun ω) ^ 2 ∂μ ≤ 4 * b1 ^ 2 * A - A ^ 2 := by
        rw [hInt_AminusZ]; linarith [hIntZsq_le]
      have hstep2 : (∫ ω, (A - Zfun ω) ^ 2 ∂μ) * ((A + r) ^ 2)⁻¹
          ≤ (4 * b1 ^ 2 * A - A ^ 2) * ((A + r) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_right hAZ2_le
        positivity
      have hfinal : (4 * b1 ^ 2 * A - A ^ 2) * ((A + r) ^ 2)⁻¹ ≤ b1 ^ 2 / r := by
        have hAr : 0 < A + r := by linarith
        have hsqpos : 0 < (A + r) ^ 2 := by positivity
        rw [← div_eq_mul_inv, div_le_iff₀ hsqpos]
        rw [show (b1 ^ 2 / r) * ((A + r) ^ 2) = b1 ^ 2 * (A + r) ^ 2 / r from by ring]
        rw [le_div_iff₀ hr]
        nlinarith [mul_nonneg (sq_nonneg b1) (sq_nonneg (A - r)), mul_nonneg (sq_nonneg A) (le_of_lt hr)]
      rw [hWsq_eq]
      linarith [hstep2, hfinal]
    have hW_zero : A = 0 → ∀ᵐ ω ∂μ, (A - Zfun ω) / (A + r) = 0 := by
      intro hA0
      have hg_meas : Measurable (fun x => (f x - f0 x) ^ 2) := by measurability
      have hg_bound : ∀ x, (f x - f0 x) ^ 2 ≤ 4 * b1 ^ 2 := by
        intro x
        have h := abs_le.mp (hpt x)
        nlinarith [h.1, h.2, sq_nonneg b1]
      have hg_int : Integrable (fun x => (f x - f0 x) ^ 2) Px := by
        apply MeasureTheory.Integrable.of_bound hg_meas.aestronglyMeasurable (4 * b1 ^ 2)
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x - f0 x))]
        exact hg_bound x
      have hg_zero : ∫ x, (f x - f0 x) ^ 2 ∂Px = 0 := hA0
      have hg_ae : ∀ᵐ x ∂Px, (f x - f0 x) ^ 2 = 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hg_int).mp hg_zero
      have hset : MeasurableSet {x : Ωs | (f x - f0 x) ^ 2 = 0} := by
        have := hg_meas (measurableSet_singleton (0 : ℝ))
        simpa only [Set.mem_singleton_iff] using this
      have hZ_ae : ∀ᵐ ω ∂μ, Zfun ω = 0 := by
        have h' : ∀ᵐ x ∂Measure.map (fun ω => X ω p.1 p.2) μ, (f x - f0 x) ^ 2 = 0 := by
          rw [hX_law p.1 p.2]; exact hg_ae
        rw [MeasureTheory.ae_map_iff (hX_meas p.1 p.2).aemeasurable hset] at h'
        exact h'
      filter_upwards [hZ_ae] with ω hω
      rw [hA0, hω]
      simp
    exact ⟨hZ_meas, hZ_int, hW_meas, hW_int, hW_mean, hW_bound, hW_sq_bound, hW_zero⟩
  · let G : Ωs → ℝ := fun x =>
        (integratedSquaredError Px f f0 - (f x - f0 x) ^ 2) / (integratedSquaredError Px f f0 + r)
    have hG_meas : Measurable G := by
      change Measurable (fun x : Ωs =>
        (integratedSquaredError Px f f0 - (f x - f0 x) ^ 2) / (integratedSquaredError Px f f0 + r))
      measurability
    exact hX_indep.comp (fun (_ : Fin n × Fin m) => G) (fun _ => hG_meas)
  /- @proof-region region.target-node.session.8680f3641896e148 end -/

end
end Statlib.Imported

