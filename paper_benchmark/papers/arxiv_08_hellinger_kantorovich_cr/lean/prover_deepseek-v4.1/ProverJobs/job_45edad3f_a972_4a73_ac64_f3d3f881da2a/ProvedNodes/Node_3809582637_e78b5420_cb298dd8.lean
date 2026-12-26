import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1001647856_a11fff20_1d87fa71

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem mollify_tendsto_integral_sq_prob_e78b5420 : ∀ (d : ℕ) (hd : 0 < d)
    (μ : Measure (DataSpace d))
    (hμ_prob : IsProbabilityMeasure μ)
    (hμ_ac : μ ≪ (volume : Measure (DataSpace d)))
    (q : DataSpace d → ℝ)
    (hq_meas : Measurable q)
    (M : ℝ)
    (hq_bound : ∀ x : DataSpace d, |q x| ≤ M)
    (rho : DataSpace d → ℝ)
    (hrho_nonneg : ∀ z : DataSpace d, 0 ≤ rho z)
    (hrho_smooth : SmoothCompactSupport rho)
    (hrho_int : (∫ z : DataSpace d, rho z ∂(volume : Measure (DataSpace d))) = 1)
    (hrho_supp : ∀ z : DataSpace d, rho z ≠ 0 → euclidNormSq z ≤ 1)
    (eps : ℕ → ℝ)
    (heps : ∀ n : ℕ, eps n = (1 : ℝ) / ((n : ℝ) + 1))
    (rhoN : ℕ → DataSpace d → ℝ)
    (hrhoN : ∀ (n : ℕ) (z : DataSpace d),
      rhoN n z = ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z))
    (K : ℕ → DataSpace d → ℝ)
    (hK : ∀ (n : ℕ) (x : DataSpace d),
      K n x = ∫ y : DataSpace d, q y * rhoN n (x - y) ∂(volume : Measure (DataSpace d))),
    (∀ n : ℕ, Integrable (fun x : DataSpace d => (K n x - q x) ^ 2) μ) ∧
      Tendsto (fun n : ℕ => ∫ x : DataSpace d, (K n x - q x) ^ 2 ∂μ)
        atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.ab2b2cdb617d8675 begin -/
  intro d hd μ hμ_prob hμ_ac q hq_meas M hq_bound rho hrho_nonneg hrho_smooth
    hrho_int hrho_supp eps heps rhoN hrhoN K hK
  have hε_pos : ∀ n : ℕ, 0 < eps n := by
    intro n
    rw [heps n]
    positivity
  have hε_tendsto0 : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert h using 1
    ext n
    exact heps n
  have hε_tendsto : Tendsto eps atTop (𝓝[Set.Ioi (0 : ℝ)] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hε_tendsto0, Filter.Eventually.of_forall (fun n => hε_pos n)⟩
  have hrho_cont : Continuous rho := hrho_smooth.1.continuous
  rcases hrho_cont.bounded_above_of_compact_support hrho_smooth.2 with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := (norm_nonneg (rho 0)).trans (hC 0)
  have hrho_le_C : ∀ z : DataSpace d, rho z ≤ C := by
    intro z
    have hz := hC z
    rwa [Real.norm_eq_abs, abs_of_nonneg (hrho_nonneg z)] at hz
  have hrho_integrable : Integrable rho (volume : Measure (DataSpace d)) :=
    hrho_cont.integrable_of_hasCompactSupport hrho_smooth.2
  have hrhoN_nonneg : ∀ (n : ℕ) (z : DataSpace d), 0 ≤ rhoN n z := by
    intro n z
    rw [hrhoN n z]
    have hden : 0 < (eps n) ^ d := pow_pos (hε_pos n) d
    exact mul_nonneg (inv_nonneg.mpr hden.le) (hrho_nonneg _)
  have hsq_smul : ∀ (c : ℝ) (z : DataSpace d),
      euclidNormSq (c • z) = c ^ 2 * euclidNormSq z := by
    intro c z
    simp [euclidNormSq, Finset.mul_sum, mul_pow, mul_left_comm, mul_comm]
  have hrhoN_supp_ball : ∀ (n : ℕ) (z : DataSpace d),
      rhoN n z ≠ 0 → z ∈ Metric.closedBall (0 : DataSpace d) (eps n) := by
    intro n z hz
    have hρ_ne : rho ((eps n)⁻¹ • z) ≠ 0 := by
      intro h0
      apply hz
      rw [hrhoN n z, h0, mul_zero]
    have hE : euclidNormSq ((eps n)⁻¹ • z) ≤ 1 := hrho_supp _ hρ_ne
    rw [hsq_smul] at hE
    have heps2pos : 0 < (eps n) ^ 2 := sq_pos_of_pos (hε_pos n)
    have hmul := mul_le_mul_of_nonneg_left hE heps2pos.le
    have hcalc : (eps n) ^ 2 * (((eps n)⁻¹) ^ 2 * euclidNormSq z) = euclidNormSq z := by
      field_simp [ne_of_gt (hε_pos n)]
    have hS : euclidNormSq z ≤ (eps n) ^ 2 := by
      nlinarith
    rw [Metric.mem_closedBall, dist_pi_le_iff (hε_pos n).le]
    intro i
    have hcoord : (z i) ^ 2 ≤ (eps n) ^ 2 := by
      have hsum := Finset.single_le_sum
        (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i : i ∈ (Finset.univ : Finset (Fin d)))
      exact hsum.trans hS
    have hzabs : |z i| ≤ eps n := by
      rw [abs_le]
      constructor <;> nlinarith [hcoord, hε_pos n]
    simpa using hzabs
  have hrhoN_int : ∀ n : ℕ, (∫ z : DataSpace d, rhoN n z) = 1 := by
    intro n
    have hinv_ne : (eps n)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hε_pos n))
    have hcomp : Integrable (fun z : DataSpace d => rho ((eps n)⁻¹ • z))
        (volume : Measure (DataSpace d)) :=
      hrho_integrable.comp_smul (R := (eps n)⁻¹) hinv_ne
    calc
      (∫ z : DataSpace d, rhoN n z)
          = ∫ z : DataSpace d, ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z) := by
              apply integral_congr_ae
              filter_upwards with z
              exact hrhoN n z
      _ = ((eps n) ^ d)⁻¹ * ∫ z : DataSpace d, rho ((eps n)⁻¹ • z) := by
              rw [integral_const_mul]
      _ = ((eps n) ^ d)⁻¹ *
            (|((((eps n)⁻¹) ^ Module.finrank ℝ (DataSpace d))⁻¹)| *
              ∫ z : DataSpace d, rho z) := by
              rw [MeasureTheory.Measure.integral_comp_smul, smul_eq_mul]
      _ = 1 := by
              simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos (hε_pos n),
                inv_pow, hrho_int, mul_one]
              field_simp [ne_of_gt (hε_pos n)]
  have hball_volume : ∀ (x : DataSpace d) (r : ℝ), 0 < r →
      (volume (Metric.closedBall x r)).toReal = (2 * r) ^ d := by
    intro x r hr
    have hset : Metric.closedBall x r =
        Set.univ.pi (fun i : Fin d => Set.Icc (x i - r) (x i + r)) := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_pi, Set.mem_univ, true_implies]
      rw [dist_pi_le_iff hr.le]
      constructor
      · intro h i
        have hdi : |y i - x i| ≤ r := by simpa [Real.dist_eq] using h i
        have hle := abs_le.mp hdi
        constructor <;> linarith
      · intro h i
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by have := (h i).1; linarith, by have := (h i).2; linarith⟩
    rw [hset, MeasureTheory.volume_pi_pi]
    have hlen : ∀ i : Fin d, x i + r - (x i - r) = 2 * r := by intro i; ring
    simp_rw [Real.volume_Icc, hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]
    exact ENNReal.toReal_ofReal (by positivity)
  have hrhoN_integrable : ∀ n : ℕ, Integrable (rhoN n) (volume : Measure (DataSpace d)) := by
    intro n
    have hinv_ne : (eps n)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hε_pos n))
    have hcomp : Integrable (fun z : DataSpace d => rho ((eps n)⁻¹ • z))
        (volume : Measure (DataSpace d)) :=
      hrho_integrable.comp_smul (R := (eps n)⁻¹) hinv_ne
    have hmul : Integrable
        (fun z : DataSpace d => ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z))
        (volume : Measure (DataSpace d)) :=
      hcomp.const_mul ((eps n) ^ d)⁻¹
    have hfun : rhoN n =
        fun z : DataSpace d => ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z) := by
      funext z
      exact hrhoN n z
    rw [hfun]
    exact hmul
  have hrhoN_supp_closedBall : ∀ (n : ℕ) (x y : DataSpace d),
      rhoN n (x - y) ≠ 0 → y ∈ Metric.closedBall x (eps n) := by
    intro n x y hy
    have h := hrhoN_supp_ball n (x - y) hy
    rw [Metric.mem_closedBall] at h ⊢
    have h1 : dist x y ≤ eps n := by simpa [dist_eq_norm] using h
    simpa [dist_comm] using h1
  have hrhoN_cont : ∀ n : ℕ, Continuous (rhoN n) := by
    intro n
    have hscalar : Continuous (fun z : DataSpace d => (eps n)⁻¹ • z) := by
      simpa using (continuous_const : Continuous (fun _ : DataSpace d => (eps n)⁻¹)).smul
        (continuous_id : Continuous (fun z : DataSpace d => z))
    have hmul : Continuous
        (fun z : DataSpace d => ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z)) :=
      continuous_const.mul (hrho_cont.comp hscalar)
    convert hmul using 1
    ext z
    exact hrhoN n z
  have hK_aes_vol : ∀ n : ℕ, AEStronglyMeasurable (K n)
      (volume : Measure (DataSpace d)) := by
    intro n
    have hjoint_meas : Measurable (fun p : DataSpace d × DataSpace d =>
        q p.2 * rhoN n (p.1 - p.2)) :=
      (hq_meas.comp measurable_snd).mul
        ((hrhoN_cont n).measurable.comp (measurable_fst.sub measurable_snd))
    have hjoint_aes : AEStronglyMeasurable
        (fun p : DataSpace d × DataSpace d => q p.2 * rhoN n (p.1 - p.2))
        ((volume : Measure (DataSpace d)).prod volume) :=
      hjoint_meas.aestronglyMeasurable
    have hint := MeasureTheory.AEStronglyMeasurable.integral_prod_right'
      (μ := (volume : Measure (DataSpace d))) (ν := (volume : Measure (DataSpace d)))
      (f := fun p : DataSpace d × DataSpace d => q p.2 * rhoN n (p.1 - p.2))
      hjoint_aes
    have hfun : K n =
        fun x : DataSpace d => ∫ y : DataSpace d, q y * rhoN n (x - y) := by
      funext x
      exact hK n x
    rw [hfun]
    exact hint
  have hK_aes_μ : ∀ n : ℕ, AEStronglyMeasurable (K n) μ := by
    intro n
    rcases hK_aes_vol n with ⟨g, hg, hfg⟩
    refine ⟨g, hg, ?_⟩
    exact (MeasureTheory.Measure.ae_le_iff_absolutelyContinuous.mpr hμ_ac) hfg
  have hM_nonneg : 0 ≤ M := (abs_nonneg (q 0)).trans (hq_bound 0)
  have hq_locint : LocallyIntegrable q (volume : Measure (DataSpace d)) := by
    rw [locallyIntegrable_iff]
    intro k hk
    refine MeasureTheory.IntegrableOn.of_bound hk.measure_lt_top ?_ M ?_
    · exact hq_meas.aestronglyMeasurable.restrict
    · filter_upwards with x
      simpa [Real.norm_eq_abs] using hq_bound x
  have havg_vol : ∀ᵐ x ∂(volume : Measure (DataSpace d)),
      Tendsto (fun n : ℕ =>
        ⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖ ∂(volume : Measure (DataSpace d)))
        atTop (𝓝 (0 : ℝ)) := by
    have h := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
      (μ := (volume : Measure (DataSpace d))) hq_locint (1 : ℝ)
    filter_upwards [h] with x hx
    refine hx (fun _ : ℕ => x) eps hε_tendsto ?_
    filter_upwards with n
    rw [Metric.mem_closedBall]
    simpa using (hε_pos n).le
  have havg_μ : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ =>
        ⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖ ∂(volume : Measure (DataSpace d)))
        atTop (𝓝 (0 : ℝ)) :=
    (MeasureTheory.Measure.ae_le_iff_absolutelyContinuous.mpr hμ_ac) havg_vol
  have hrhoN_le : ∀ (n : ℕ) (z : DataSpace d),
      rhoN n z ≤ C * ((eps n) ^ d)⁻¹ := by
    intro n z
    rw [hrhoN n z]
    have hden : 0 < (eps n) ^ d := pow_pos (hε_pos n) d
    calc
      ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z)
          ≤ ((eps n) ^ d)⁻¹ * C :=
            mul_le_mul_of_nonneg_left (hrho_le_C _) (inv_nonneg.mpr hden.le)
      _ = C * ((eps n) ^ d)⁻¹ := by rw [mul_comm]
  have hshift_rhoN_integrable : ∀ (n : ℕ) (x : DataSpace d),
      Integrable (fun y : DataSpace d => rhoN n (x - y))
        (volume : Measure (DataSpace d)) := by
    intro n x
    exact (hrhoN_integrable n).comp_sub_left x
  have hshift_rhoN_integral : ∀ (n : ℕ) (x : DataSpace d),
      (∫ y : DataSpace d, rhoN n (x - y) ∂(volume : Measure (DataSpace d))) = 1 := by
    intro n x
    rw [MeasureTheory.integral_sub_left_eq_self (rhoN n)
      (volume : Measure (DataSpace d)) x]
    exact hrhoN_int n
  have hq_rhoN_integrable : ∀ (n : ℕ) (x : DataSpace d),
      Integrable (fun y : DataSpace d => q y * rhoN n (x - y))
        (volume : Measure (DataSpace d)) := by
    intro n x
    exact (hshift_rhoN_integrable n x).bdd_mul hq_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => by
        simpa [Real.norm_eq_abs] using hq_bound y))
  have hconst_rhoN_integrable : ∀ (n : ℕ) (x : DataSpace d),
      Integrable (fun y : DataSpace d => q x * rhoN n (x - y))
        (volume : Measure (DataSpace d)) := by
    intro n x
    exact (hshift_rhoN_integrable n x).const_mul (q x)
  have hqdiff_rhoN_integrable : ∀ (n : ℕ) (x : DataSpace d),
      Integrable (fun y : DataSpace d => (q y - q x) * rhoN n (x - y))
        (volume : Measure (DataSpace d)) := by
    intro n x
    have hsub := (hq_rhoN_integrable n x).sub (hconst_rhoN_integrable n x)
    simpa [Pi.sub_apply, sub_mul] using hsub
  have hK_bound : ∀ (n : ℕ) (x : DataSpace d), |K n x| ≤ M := by
    intro n x
    have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
      (μ := (volume : Measure (DataSpace d)))
      (fun y : DataSpace d => q y * rhoN n (x - y))
    have hmono : (∫ y : DataSpace d, ‖q y * rhoN n (x - y)‖
          ∂(volume : Measure (DataSpace d))) ≤
        ∫ y : DataSpace d, M * rhoN n (x - y)
          ∂(volume : Measure (DataSpace d)) := by
      apply MeasureTheory.integral_mono_ae
      · exact (hq_rhoN_integrable n x).norm
      · exact (hshift_rhoN_integrable n x).const_mul M
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrhoN_nonneg n _)]
        exact mul_le_mul_of_nonneg_right (hq_bound y) (hrhoN_nonneg n _)
    calc
      |K n x| = ‖∫ y : DataSpace d, q y * rhoN n (x - y)
          ∂(volume : Measure (DataSpace d))‖ := by
            rw [hK n x, Real.norm_eq_abs]
      _ ≤ ∫ y : DataSpace d, ‖q y * rhoN n (x - y)‖
            ∂(volume : Measure (DataSpace d)) := hnorm_le
      _ ≤ ∫ y : DataSpace d, M * rhoN n (x - y)
            ∂(volume : Measure (DataSpace d)) := hmono
      _ = M := by
            rw [MeasureTheory.integral_const_mul, hshift_rhoN_integral n x, mul_one]
  have hK_sub_eq : ∀ (n : ℕ) (x : DataSpace d),
      K n x - q x = ∫ y : DataSpace d, (q y - q x) * rhoN n (x - y)
        ∂(volume : Measure (DataSpace d)) := by
    intro n x
    have h1 : (∫ y : DataSpace d, q x * rhoN n (x - y)
        ∂(volume : Measure (DataSpace d))) = q x := by
      rw [MeasureTheory.integral_const_mul, hshift_rhoN_integral n x, mul_one]
    calc
      K n x - q x
          = (∫ y : DataSpace d, q y * rhoN n (x - y)
              ∂(volume : Measure (DataSpace d))) -
            (∫ y : DataSpace d, q x * rhoN n (x - y)
              ∂(volume : Measure (DataSpace d))) := by
                rw [hK n x, h1]
      _ = ∫ y : DataSpace d,
            (q y * rhoN n (x - y) - q x * rhoN n (x - y))
            ∂(volume : Measure (DataSpace d)) := by
              rw [MeasureTheory.integral_sub (hq_rhoN_integrable n x)
                (hconst_rhoN_integrable n x)]
      _ = ∫ y : DataSpace d, (q y - q x) * rhoN n (x - y)
            ∂(volume : Measure (DataSpace d)) := by
              congr 1
              funext y
              ring
  have hK_diff_bound : ∀ (n : ℕ) (x : DataSpace d),
      |K n x - q x| ≤ C * (2 : ℝ) ^ d *
        (⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
          ∂(volume : Measure (DataSpace d))) := by
    intro n x
    let B : Set (DataSpace d) := Metric.closedBall x (eps n)
    have hBmeas : MeasurableSet B := measurableSet_closedBall
    have hdiff_bound : ∀ y : DataSpace d, |q y - q x| ≤ 2 * M := by
      intro y
      calc
        |q y - q x| ≤ |q y| + |q x| := by
          simpa [sub_eq_add_neg] using abs_add_le (q y) (-q x)
        _ ≤ M + M := add_le_add (hq_bound y) (hq_bound x)
        _ = 2 * M := by ring
    have hball_ne_top :
        (volume : Measure (DataSpace d)) (Metric.closedBall x (eps n)) ≠ ⊤ := by
      intro htop
      have hv := hball_volume x (eps n) (hε_pos n)
      rw [htop, ENNReal.toReal_top] at hv
      have hpos : 0 < (2 * eps n) ^ d :=
        pow_pos (by nlinarith [hε_pos n]) d
      linarith
    have hball_lt_top : (volume : Measure (DataSpace d)) B < ⊤ := by
      simpa [B] using lt_top_iff_ne_top.mpr hball_ne_top
    have hqdiff_abs_meas : Measurable (fun y : DataSpace d => |q y - q x|) :=
      continuous_abs.measurable.comp (hq_meas.sub measurable_const)
    have hqdiff_abs_on : IntegrableOn (fun y : DataSpace d => |q y - q x|)
        B (volume : Measure (DataSpace d)) := by
      apply MeasureTheory.IntegrableOn.of_bound hball_lt_top
      · exact hqdiff_abs_meas.aestronglyMeasurable.restrict
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_abs]
        exact hdiff_bound y
    have hindicator_integrable : Integrable
        (B.indicator (fun y : DataSpace d => |q y - q x|))
        (volume : Measure (DataSpace d)) :=
      (MeasureTheory.integrable_indicator_iff hBmeas).mpr hqdiff_abs_on
    have hfactor_nonneg : 0 ≤ C * ((eps n) ^ d)⁻¹ := by
      have hden : 0 < (eps n) ^ d := pow_pos (hε_pos n) d
      exact mul_nonneg hC_nonneg (inv_nonneg.mpr hden.le)
    have hpoint : ∀ y : DataSpace d,
        |(q y - q x) * rhoN n (x - y)| ≤
          (C * ((eps n) ^ d)⁻¹) * B.indicator (fun z : DataSpace d => |q z - q x|) y := by
      intro y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        rw [abs_mul, abs_of_nonneg (hrhoN_nonneg n _)]
        calc
          |q y - q x| * rhoN n (x - y)
              ≤ |q y - q x| * (C * ((eps n) ^ d)⁻¹) :=
                mul_le_mul_of_nonneg_left (hrhoN_le n (x - y)) (abs_nonneg _)
          _ = (C * ((eps n) ^ d)⁻¹) * |q y - q x| := by rw [mul_comm]
      · have hzero : rhoN n (x - y) = 0 := by
          by_contra hne
          exact hy (hrhoN_supp_closedBall n x y hne)
        simp [hy, hzero]
    have hprod_integrable : Integrable
        (fun y : DataSpace d => |(q y - q x) * rhoN n (x - y)|)
        (volume : Measure (DataSpace d)) := by
      have h := (hqdiff_rhoN_integrable n x).norm
      simpa [Real.norm_eq_abs] using h
    have hrhs_integrable : Integrable
        (fun y : DataSpace d =>
          (C * ((eps n) ^ d)⁻¹) * B.indicator (fun z : DataSpace d => |q z - q x|) y)
        (volume : Measure (DataSpace d)) :=
      hindicator_integrable.const_mul (C * ((eps n) ^ d)⁻¹)
    have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
      (μ := (volume : Measure (DataSpace d)))
      (fun y : DataSpace d => (q y - q x) * rhoN n (x - y))
    have hstep :
        |K n x - q x| ≤
          (C * ((eps n) ^ d)⁻¹) *

            (∫ y in B, ‖q y - q x‖ ∂(volume : Measure (DataSpace d))) := by
      calc
        |K n x - q x|
            = |∫ y : DataSpace d, (q y - q x) * rhoN n (x - y)
                ∂(volume : Measure (DataSpace d))| := by rw [hK_sub_eq n x]
        _ = ‖∫ y : DataSpace d, (q y - q x) * rhoN n (x - y)
              ∂(volume : Measure (DataSpace d))‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∫ y : DataSpace d,
              ‖(q y - q x) * rhoN n (x - y)‖
              ∂(volume : Measure (DataSpace d)) := hnorm_le
        _ = ∫ y : DataSpace d,
              |(q y - q x) * rhoN n (x - y)|
              ∂(volume : Measure (DataSpace d)) := by
                apply integral_congr_ae
                filter_upwards with y
                exact Real.norm_eq_abs _
        _ ≤ ∫ y : DataSpace d,
              (C * ((eps n) ^ d)⁻¹) *
                B.indicator (fun z : DataSpace d => |q z - q x|) y
              ∂(volume : Measure (DataSpace d)) := by
                apply MeasureTheory.integral_mono_ae hprod_integrable hrhs_integrable
                exact Filter.Eventually.of_forall hpoint
        _ = (C * ((eps n) ^ d)⁻¹) *
              ∫ y : DataSpace d,
                B.indicator (fun z : DataSpace d => |q z - q x|) y
                ∂(volume : Measure (DataSpace d)) := by
                  rw [MeasureTheory.integral_const_mul]
        _ = (C * ((eps n) ^ d)⁻¹) *
              ∫ y in B, |q y - q x| ∂(volume : Measure (DataSpace d)) := by
                  rw [MeasureTheory.integral_indicator hBmeas]
        _ = (C * ((eps n) ^ d)⁻¹) *
              ∫ y in B, ‖q y - q x‖ ∂(volume : Measure (DataSpace d)) := by
                  congr 2
    have hV : (volume (Metric.closedBall x (eps n))).toReal =
        (2 * eps n) ^ d := hball_volume x (eps n) (hε_pos n)
    have hVpos : 0 < (volume (Metric.closedBall x (eps n))).toReal := by
      rw [hV]
      exact pow_pos (by nlinarith [hε_pos n]) d
    have hA_avg :
        (∫ y in Metric.closedBall x (eps n), ‖q y - q x‖
            ∂(volume : Measure (DataSpace d))) =
          (volume (Metric.closedBall x (eps n))).toReal *
            (⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
              ∂(volume : Measure (DataSpace d))) := by
      rw [MeasureTheory.setAverage_eq, smul_eq_mul]
      simp only [Measure.real]
      rw [← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul]
    have hfactor :
        ((eps n) ^ d)⁻¹ * (2 * eps n) ^ d = (2 : ℝ) ^ d := by
      rw [mul_pow]
      have hpow : (eps n) ^ d ≠ 0 := ne_of_gt (pow_pos (hε_pos n) d)
      field_simp [hpow]
    calc
      |K n x - q x|
          ≤ (C * ((eps n) ^ d)⁻¹) *
              (∫ y in B, ‖q y - q x‖ ∂(volume : Measure (DataSpace d))) := hstep
      _ = (C * ((eps n) ^ d)⁻¹) *
              ((⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
                ∂(volume : Measure (DataSpace d))) *
                (volume (Metric.closedBall x (eps n))).toReal) := by
                have hA := hA_avg
                rw [show Metric.closedBall x (eps n) = B from rfl] at hA
                rw [hA]
                ring
      _ = (C * ((eps n) ^ d)⁻¹) *
              ((⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
                ∂(volume : Measure (DataSpace d))) * (2 * eps n) ^ d) := by
                rw [hV]
      _ = (C * (2 : ℝ) ^ d) *
              (⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
                ∂(volume : Measure (DataSpace d))) := by
                have hlin :
                    (C * ((eps n) ^ d)⁻¹) *
                      ((⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
                        ∂(volume : Measure (DataSpace d))) * (2 * eps n) ^ d)
                    = C * (((eps n) ^ d)⁻¹ * (2 * eps n) ^ d) *
                      (⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
                        ∂(volume : Measure (DataSpace d))) := by ring
                rw [hlin, hfactor]
  have hKdiff_bound_2M : ∀ (n : ℕ) (x : DataSpace d),
      |K n x - q x| ≤ 2 * M := by
    intro n x
    calc
      |K n x - q x| ≤ |K n x| + |q x| := by
        simpa [sub_eq_add_neg] using abs_add_le (K n x) (-q x)
      _ ≤ M + M := add_le_add (hK_bound n x) (hq_bound x)
      _ = 2 * M := by ring
  have hsq_aes_μ : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : DataSpace d => (K n x - q x) ^ 2) μ := by
    intro n
    exact ((hK_aes_μ n).sub hq_meas.aestronglyMeasurable).pow 2
  have hbound_sq_integrable :
      Integrable (fun _ : DataSpace d => (2 * M) ^ 2) μ := by
    exact integrable_const _
  have hpoint_ae : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ => (K n x - q x) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [havg_μ] with x hx
    have hg_tendsto : Tendsto
        (fun n : ℕ =>
          (C * (2 : ℝ) ^ d) *
            (⨍ y in Metric.closedBall x (eps n), ‖q y - q x‖
              ∂(volume : Measure (DataSpace d))))
        atTop (𝓝 (0 : ℝ)) := by
      have h := hx.const_mul (C * (2 : ℝ) ^ d)
      simpa using h
    have habs_tendsto : Tendsto (fun n : ℕ => |K n x - q x|) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero (fun n => abs_nonneg (K n x - q x))
        (fun n => hK_diff_bound n x) hg_tendsto
    have hdiff_tendsto : Tendsto (fun n : ℕ => K n x - q x) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_zero_iff_abs_tendsto_zero (fun n : ℕ => K n x - q x)).mpr habs_tendsto
    simpa [pow_two] using hdiff_tendsto.mul hdiff_tendsto
  have hint_tendsto :
      Tendsto (fun n : ℕ => ∫ x : DataSpace d, (K n x - q x) ^ 2 ∂μ)
        atTop (𝓝 (0 : ℝ)) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μ)
      (F := fun (n : ℕ) (x : DataSpace d) => (K n x - q x) ^ 2)
      (f := fun _ : DataSpace d => (0 : ℝ))
      (bound := fun _ : DataSpace d => (2 * M) ^ 2)
      hsq_aes_μ hbound_sq_integrable
      (fun n => Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg (K n x - q x))
          (hKdiff_bound_2M n x) 2))
      (by
        filter_upwards [hpoint_ae] with x hx
        simpa using hx)
    simpa using h
  constructor
  · intro n
    refine MeasureTheory.Integrable.of_bound (hsq_aes_μ n) ((2 * M) ^ 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (K n x - q x))
      (hKdiff_bound_2M n x) 2
  · exact hint_tendsto
  /- @proof-region region.target-node.session.ab2b2cdb617d8675 end -/

end Statlib.Imported

