import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_fixed_unit_small_ball_6276316e : ∃ C : ℝ, 0 < C ∧
      ∀ (n p : ℕ), 0 < n → 0 < p →
        ∀ (v : LassoVec p), Real.sqrt (∑ j : Fin p, (v j) ^ 2) = 1 →
          ∀ (b : ℝ), 0 < b →
            let G : Measure (LassoDesign n p) :=
              Measure.pi (fun _ : Fin n =>
                Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹)))
            G.real {A : LassoDesign n p |
              Real.sqrt (∑ i : Fin n, ((Matrix.mulVec A v) i) ^ 2) ≤ 2 * b} ≤
                (C * b) ^ n := by
  /- @proof-region region.target-node.session.a1cfdc0aada6496b begin -/
  refine ⟨2 * Real.exp (1 / 2), by positivity, ?_⟩
  intro n p hn hp v hv b hb
  dsimp only
  let s : ℝ≥0 := (n : ℝ≥0)⁻¹
  let R : Measure (LassoVec p) := Measure.pi (fun _ : Fin p => gaussianReal 0 s)
  let Y : LassoDesign n p → LassoVec n := fun A => Matrix.mulVec A v
  let f : LassoVec p → ℝ := fun x => ∑ j : Fin p, x j * v j
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hY : Y = fun A i => f (A i) := by
    rfl
  have hYm : Measurable Y := by
    rw [hY]
    exact measurable_pi_iff.mpr (fun _ => hf.comp (measurable_pi_apply _))
  have hv₂ : (∑ j : Fin p, (v j) ^ 2) = 1 := by
    have hnn : 0 ≤ ∑ j : Fin p, (v j) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h := Real.sq_sqrt hnn
    rw [hv] at h
    simpa using h.symm
  have hrow : Measure.map f R = gaussianReal 0 s := by
    letI : IsProbabilityMeasure R := by dsimp [R]; infer_instance
    letI : IsProbabilityMeasure (Measure.map f R) := Measure.isProbabilityMeasure_map hf.aemeasurable
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, integral_map hf.aemeasurable (by fun_prop)]
    have hexp (x : LassoVec p) :
        Complex.exp ((t : ℂ) * (f x : ℂ) * Complex.I) =
          ∏ j : Fin p, Complex.exp (((t * v j : ℝ) : ℂ) * (x j : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum]
      congr 1
      simp only [f, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hexp]
    change (∫ x : LassoVec p, ∏ j : Fin p,
      Complex.exp (((t * v j : ℝ) : ℂ) * (x j : ℂ) * Complex.I)
        ∂Measure.pi (fun _ : Fin p => gaussianReal 0 s)) = _
    rw [integral_fintype_prod_eq_prod
      (fun j : Fin p => fun x : ℝ => Complex.exp (((t * v j : ℝ) : ℂ) * (x : ℂ) * Complex.I))
      (μ := fun _ => gaussianReal 0 s)]
    simp_rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
      zero_mul, zero_sub, ← Complex.exp_sum]
    congr 1
    have hvC : (∑ j : Fin p, (v j : ℂ) ^ 2) = 1 := by exact_mod_cast hv₂
    calc
      _ = ∑ j : Fin p, (-(s : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 * (v j : ℂ) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      _ = _ := by rw [← Finset.mul_sum, hvC, mul_one]; push_cast; ring
  have hmap : Measure.map Y (Measure.pi (fun _ : Fin n => R)) =
      Measure.pi (fun _ : Fin n => gaussianReal 0 s) := by
    letI : IsProbabilityMeasure R := by dsimp [R]; infer_instance
    letI : IsProbabilityMeasure (Measure.map f R) := Measure.isProbabilityMeasure_map hf.aemeasurable
    rw [hY]
    calc
      _ = Measure.pi (fun _ : Fin n => Measure.map f R) :=
        Measure.pi_map_pi (μ := fun _ : Fin n => R) (f := fun _ => f) (fun _ => hf.aemeasurable)
      _ = _ := by rw [hrow]
  let S : Set (LassoVec n) := {y | Real.sqrt (∑ i : Fin n, (y i) ^ 2) ≤ 2 * b}
  have hS : MeasurableSet S := by
    dsimp [S]
    apply measurableSet_le _ measurable_const
    fun_prop
  change (Measure.pi (fun _ : Fin n => R)).real (Y ⁻¹' S) ≤ _
  have hpre := Measure.map_apply hYm hS (μ := Measure.pi (fun _ : Fin n => R))
  rw [hmap] at hpre
  change ((Measure.pi (fun _ : Fin n => R)) (Y ⁻¹' S)).toReal ≤ _
  rw [← hpre]
  let P : Measure (LassoVec n) := Measure.pi (fun _ : Fin n => gaussianReal 0 s)
  change P.real S ≤ _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsR : (s : ℝ) = (n : ℝ)⁻¹ := by simp [s]
  have hs : 0 < (s : ℝ) := by rw [hsR]; positivity
  have hs₀ : s ≠ 0 := by
    intro h
    simp [h] at hs
  let a : ℝ := (n : ℝ) / (8 * b ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  let g : ℝ → ℝ := fun x => Real.exp (-a * x ^ 2)
  let F : LassoVec n → ℝ := fun y => Real.exp ((n : ℝ) * (1 / 2)) * ∏ i : Fin n, g (y i)
  have hFexp (y : LassoVec n) : F y = Real.exp ((n : ℝ) * (1 / 2) - a * ∑ i : Fin n, (y i) ^ 2) := by
    dsimp [F, g]
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    ring
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hFi : Integrable F P := by
    apply Integrable.of_bound (C := Real.exp ((n : ℝ) * (1 / 2)))
    · apply Measurable.aestronglyMeasurable
      dsimp [F, g]
      fun_prop
    · filter_upwards [] with y
      rw [hFexp, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      have hnon : 0 ≤ ∑ i : Fin n, (y i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith [mul_nonneg ha.le hnon]
  have hIndicator : S.indicator (fun _ : LassoVec n => (1 : ℝ)) ≤ F := by
    intro y
    rw [hFexp]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      change Real.sqrt (∑ i : Fin n, (y i) ^ 2) ≤ 2 * b at hy
      have hnon : 0 ≤ ∑ i : Fin n, (y i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hsq := Real.sq_sqrt hnon
      have hy₂ : (∑ i : Fin n, (y i) ^ 2) ≤ 4 * b ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hy)
          (add_nonneg (Real.sqrt_nonneg (∑ i : Fin n, (y i) ^ 2)) (by positivity : 0 ≤ 2 * b))]
      have haB : a * (4 * b ^ 2) = (n : ℝ) * (1 / 2) := by
        dsimp [a]
        field_simp
        <;> ring
      have hle := mul_le_mul_of_nonneg_left hy₂ ha.le
      rw [haB] at hle
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (sub_nonneg.mpr hle)
    · rw [Set.indicator_of_notMem hy]
      exact Real.exp_nonneg _
  have hmono := integral_mono ((integrable_const (μ := P) (1 : ℝ)).indicator hS) hFi hIndicator
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at hmono
  have hFintegral : (∫ y, F y ∂P) = Real.exp ((n : ℝ) * (1 / 2)) * (∫ x, g x ∂gaussianReal 0 s) ^ n := by
    dsimp only [F, P]
    rw [integral_const_mul, integral_fintype_prod_eq_pow (ι := Fin n) g, Fintype.card_fin]
  have hgi : (∫ x, g x ∂gaussianReal 0 s) ≤ 2 * b := by
    let c : ℝ := 2 * Real.pi * (s : ℝ)
    let d : ℝ := a + 1 / (2 * (s : ℝ))
    have hc : 0 < c := by dsimp [c]; positivity
    have hd : a ≤ d := by
      dsimp only [d]
      have hpos : (0 : ℝ) ≤ 1 / (2 * (s : ℝ)) := by positivity
      linarith
    have hd₀ : 0 < d := lt_of_lt_of_le ha hd
    rw [integral_gaussianReal_eq_integral_smul hs₀]
    have hint (x : ℝ) : gaussianPDFReal 0 s x • g x = (Real.sqrt c)⁻¹ * Real.exp (-d * x ^ 2) := by
      rw [gaussianPDFReal_def, smul_eq_mul]
      dsimp [g, c, d]
      rw [sub_zero, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hint]
    rw [integral_const_mul, integral_gaussian]
    calc
      _ = Real.sqrt ((Real.pi / d) / c) := by
        rw [Real.sqrt_div (by positivity : 0 ≤ Real.pi / d) c]
        ring
      _ ≤ Real.sqrt ((Real.pi / a) / c) := by
        apply Real.sqrt_le_sqrt
        gcongr
      _ = 2 * b := by
        have hq : Real.pi / a / c = (2 * b) ^ 2 := by
          dsimp [a, c]
          rw [hsR]
          field_simp [ne_of_gt hnR, ne_of_gt hb, ne_of_gt Real.pi_pos]
          <;> ring
        rw [hq, Real.sqrt_sq (by positivity)]
  have hg₀ : 0 ≤ ∫ x, g x ∂gaussianReal 0 s := by
    exact integral_nonneg (fun x => Real.exp_nonneg _)
  calc
    P.real S ≤ ∫ y, F y ∂P := hmono
    _ = Real.exp ((n : ℝ) * (1 / 2)) * (∫ x, g x ∂gaussianReal 0 s) ^ n := hFintegral
    _ ≤ Real.exp ((n : ℝ) * (1 / 2)) * (2 * b) ^ n := by gcongr
    _ = _ := by rw [Real.exp_nat_mul, ← mul_pow]; congr 1; ring
  /- @proof-region region.target-node.session.a1cfdc0aada6496b end -/

end

end Statlib.Imported

