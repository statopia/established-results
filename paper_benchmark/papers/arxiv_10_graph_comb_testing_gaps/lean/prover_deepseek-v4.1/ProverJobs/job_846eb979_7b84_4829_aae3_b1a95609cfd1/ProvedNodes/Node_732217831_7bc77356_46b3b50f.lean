import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_8eb6bebf45e6453b9238

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem eventual_scan_average_bounds_7bc77356 : ∀ (k : ℕ → ℕ)
    (hk_poly : PositivePolynomialOrder k)
    (hk_le : ∀ᶠ m in atTop, k m ≤ m)
    (μ : ℕ → ℝ)
    (hmu_pos : ∀ m, 0 < μ m)
    (hmu_gg : PolyGG μ (muStat k)),
    ∀ᶠ m in atTop,
      (2 ≤ m ∧ 2 ≤ k m ∧ k m ≤ m ∧ 1 ≤ Nat.choose (k m) 2) ∧
      (Real.sqrt (1 / (k m : ℝ)) ≤ (m : ℝ) / (k m : ℝ) ^ 2 →
        Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
            (Nat.choose (k m) 2 : ℝ)) +
          2 * Real.sqrt (2 * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ)) ≤ μ m) ∧
      ((m : ℝ) / (k m : ℝ) ^ 2 < Real.sqrt (1 / (k m : ℝ)) →
        Real.sqrt (8 * (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ) ^ 2) ≤ μ m) := by
  /- @proof-region region.target-node.session.e987ca9d2aa8d88e begin -/
  intro k hk_poly hk_le μ hmu_pos hmu_gg
  rcases hk_poly with ⟨α, hα, c, hc, hk_low⟩
  rcases hmu_gg with ⟨γ, hγ, C, hC, hmu_upper⟩
  have hk_ge_two : ∀ᶠ m in atTop, 2 ≤ k m := by
    have h_tend : Tendsto (fun m : ℕ => c * (m : ℝ) ^ α) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc
        ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
    have h_ge : ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ c * (m : ℝ) ^ α :=
      h_tend.eventually_ge_atTop 2
    filter_upwards [h_ge, hk_low] with m hm2 hlow
    exact_mod_cast le_trans hm2 hlow
  have hbase : ∀ᶠ m in atTop,
      2 ≤ m ∧ 2 ≤ k m ∧ k m ≤ m ∧ 1 ≤ Nat.choose (k m) 2 := by
    filter_upwards [hk_ge_two, hk_le] with m hk2 hkle
    have hm2 : 2 ≤ m := le_trans hk2 hkle
    have hK1 : 1 ≤ Nat.choose (k m) 2 := by
      have hpos := Nat.choose_pos hk2
      omega
    exact ⟨hm2, hk2, hkle, hK1⟩
  have hmu_lower : ∀ᶠ m : ℕ in atTop,
      C⁻¹ * (m : ℝ) ^ γ * muStat k m ≤ μ m := by
    filter_upwards [hmu_upper, Filter.eventually_ge_atTop (2 : ℕ)] with m hle hm2
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmγpos : 0 < (m : ℝ) ^ γ := Real.rpow_pos_of_pos hmpos γ
    have hneg : (m : ℝ) ^ (-γ) = ((m : ℝ) ^ γ)⁻¹ :=
      Real.rpow_neg (le_of_lt hmpos) γ
    rw [hneg] at hle
    have hfac_nonneg : 0 ≤ C⁻¹ * (m : ℝ) ^ γ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hle hfac_nonneg
    have hEq : C⁻¹ * (m : ℝ) ^ γ *
        (C * ((m : ℝ) ^ γ)⁻¹ * μ m) = μ m := by
      field_simp [hC.ne', hmγpos.ne']
    have h1' : C⁻¹ * (m : ℝ) ^ γ * muStat k m ≤ μ m := by
      rwa [hEq] at h1
    exact h1'
  have hlog_little : (fun m : ℕ => Real.log (m : ℝ) ^ (1 / 2 : ℝ)) =o[atTop]
      fun m : ℕ => (m : ℝ) ^ γ :=
    (isLittleO_log_rpow_rpow_atTop (s := γ) (r := (1 / 2 : ℝ)) hγ).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlog_bound : ∀ D : ℝ, 0 < D →
      ∀ᶠ m : ℕ in atTop, Real.sqrt (Real.log (m : ℝ)) ≤ D * (m : ℝ) ^ γ := by
    intro D hD
    have h_event := (Asymptotics.isLittleO_iff.mp hlog_little) hD
    filter_upwards [h_event, Filter.eventually_ge_atTop (2 : ℕ)] with m hle hm2
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ m by omega)
    have hrpow_nonneg : 0 ≤ (m : ℝ) ^ γ := Real.rpow_nonneg (by positivity) γ
    have hlogrpow_nonneg : 0 ≤ Real.log (m : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg hlog_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hlogrpow_nonneg, abs_of_nonneg hrpow_nonneg] at hle
    rwa [← Real.sqrt_eq_rpow] at hle
  have hlog2m_le : ∀ᶠ m : ℕ in atTop,
      Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with m hm2
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hpos : 0 < 2 * (m : ℝ) := by positivity
    have hle_sq : 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h := Real.log_le_log hpos hle_sq
    rw [Real.log_pow] at h
    simpa using h
  have hdom_scan : ∀ᶠ m : ℕ in atTop,
      12 * Real.sqrt (Real.log (m : ℝ)) ≤ C⁻¹ * (m : ℝ) ^ γ := by
    have h := hlog_bound (C⁻¹ / 12) (by positivity)
    filter_upwards [h] with m hm
    calc
      12 * Real.sqrt (Real.log (m : ℝ))
          ≤ 12 * ((C⁻¹ / 12) * (m : ℝ) ^ γ) := by gcongr
      _ = C⁻¹ * (m : ℝ) ^ γ := by ring
  have hdom_avg : ∀ᶠ m : ℕ in atTop,
      12 * Real.sqrt (Real.log (2 * (m : ℝ))) ≤ C⁻¹ * (m : ℝ) ^ γ := by
    have h := hlog_bound (C⁻¹ / (12 * Real.sqrt 2)) (by positivity)
    filter_upwards [h, hlog2m_le] with m hm hlogle
    have hsqrt_le : Real.sqrt (Real.log (2 * (m : ℝ))) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (m : ℝ)) := by
      have hsqrt := Real.sqrt_le_sqrt hlogle
      simpa [Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)] using hsqrt
    have hcoef_nonneg : 0 ≤ 12 * Real.sqrt 2 := by positivity
    calc
      12 * Real.sqrt (Real.log (2 * (m : ℝ)))
          ≤ 12 * (Real.sqrt 2 * Real.sqrt (Real.log (m : ℝ))) := by gcongr
      _ = (12 * Real.sqrt 2) * Real.sqrt (Real.log (m : ℝ)) := by ring
      _ ≤ (12 * Real.sqrt 2) *
            ((C⁻¹ / (12 * Real.sqrt 2)) * (m : ℝ) ^ γ) := by
          gcongr
      _ = C⁻¹ * (m : ℝ) ^ γ := by
          field_simp
  have hscan_bound : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
          (Nat.choose (k m) 2 : ℝ)) +
        2 * Real.sqrt (2 * Real.log (2 * (m : ℝ)) /
          (Nat.choose (k m) 2 : ℝ)) ≤
      12 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by
    filter_upwards [hbase, hlog2m_le] with m hbase_m hlog2m
    rcases hbase_m with ⟨hm2, hk2, hkle, hK1⟩
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hk2r : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hk2
    have hmpos : 0 < (m : ℝ) := by linarith
    have hkpos : 0 < (k m : ℝ) := by linarith
    have hKpos_nat : 0 < Nat.choose (k m) 2 := by omega
    have hKpos : 0 < (Nat.choose (k m) 2 : ℝ) := by exact_mod_cast hKpos_nat
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := le_of_lt hlogm_pos
    have hPpos_nat : 0 < Nat.choose m (k m) := Nat.choose_pos hkle
    have hPpos : 0 < (Nat.choose m (k m) : ℝ) := by exact_mod_cast hPpos_nat
    have hP1 : (1 : ℝ) ≤ (Nat.choose m (k m) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.choose m (k m) by omega)
    have hlogP_nonneg : 0 ≤ Real.log (Nat.choose m (k m) : ℝ) :=
      Real.log_nonneg hP1
    have hP_le : (Nat.choose m (k m) : ℝ) ≤ (m : ℝ) ^ (k m) := by
      exact_mod_cast (Nat.choose_le_pow m (k m))
    have hlogP_le : Real.log (Nat.choose m (k m) : ℝ) ≤
        (k m : ℝ) * Real.log (m : ℝ) := by
      have hlog := Real.log_le_log hPpos hP_le
      rw [Real.log_pow] at hlog
      simpa using hlog
    have hKquarter : (k m : ℝ) ^ 2 / 4 ≤ (Nat.choose (k m) 2 : ℝ) := by
      rw [Nat.cast_choose_two ℝ]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k m : ℝ))
        (by linarith : (0 : ℝ) ≤ (k m : ℝ) - 2)]
    have hfrac1 : 2 * Real.log (Nat.choose m (k m) : ℝ) /
        (Nat.choose (k m) 2 : ℝ) ≤ 8 * Real.log (m : ℝ) / (k m : ℝ) := by
      have hnum_nonneg : 0 ≤ 2 * Real.log (Nat.choose m (k m) : ℝ) :=
        mul_nonneg (by norm_num) hlogP_nonneg
      have hnum_le : 2 * Real.log (Nat.choose m (k m) : ℝ) ≤
          2 * ((k m : ℝ) * Real.log (m : ℝ)) := by linarith
      have h1 : 2 * Real.log (Nat.choose m (k m) : ℝ) /
          (Nat.choose (k m) 2 : ℝ) ≤
          2 * ((k m : ℝ) * Real.log (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ) := by
        gcongr
      have hnum1_nonneg : 0 ≤ 2 * ((k m : ℝ) * Real.log (m : ℝ)) := by
        positivity
      have h2 : 2 * ((k m : ℝ) * Real.log (m : ℝ)) /
          (Nat.choose (k m) 2 : ℝ) ≤
          2 * ((k m : ℝ) * Real.log (m : ℝ)) / ((k m : ℝ) ^ 2 / 4) := by
        gcongr
      have h3 : 2 * ((k m : ℝ) * Real.log (m : ℝ)) /
          ((k m : ℝ) ^ 2 / 4) = 8 * Real.log (m : ℝ) / (k m : ℝ) := by
        field_simp [hkpos.ne']
        try ring
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have ha_nonneg : 0 ≤ Real.sqrt (1 / (k m : ℝ)) := Real.sqrt_nonneg _
    have hsqrtlog_nonneg : 0 ≤ Real.sqrt (Real.log (m : ℝ)) := Real.sqrt_nonneg _
    have hterm1 : Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
        (Nat.choose (k m) 2 : ℝ)) ≤
        3 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by
      have htarget_nonneg : 0 ≤
          3 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by
        positivity
      apply (Real.sqrt_le_left htarget_nonneg).mpr
      have ha_sq : (Real.sqrt (1 / (k m : ℝ))) ^ 2 = 1 / (k m : ℝ) := by
        exact Real.sq_sqrt (by positivity)
      have hsqlog : (Real.sqrt (Real.log (m : ℝ))) ^ 2 = Real.log (m : ℝ) :=
        Real.sq_sqrt hlogm_nonneg
      have htarget_sq :
          (3 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ))) ^ 2 =
            9 * (Real.log (m : ℝ) / (k m : ℝ)) := by
        calc
          (3 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ))) ^ 2
              = 9 * (Real.sqrt (1 / (k m : ℝ))) ^ 2 *
                  (Real.sqrt (Real.log (m : ℝ))) ^ 2 := by ring
          _ = 9 * (1 / (k m : ℝ)) * Real.log (m : ℝ) := by
              rw [ha_sq, hsqlog]
          _ = 9 * (Real.log (m : ℝ) / (k m : ℝ)) := by ring
      rw [htarget_sq]
      have h8le9 : 8 * Real.log (m : ℝ) / (k m : ℝ) ≤
          9 * (Real.log (m : ℝ) / (k m : ℝ)) := by
        have hq_nonneg : 0 ≤ Real.log (m : ℝ) / (k m : ℝ) := by positivity
        have : (8 : ℝ) * (Real.log (m : ℝ) / (k m : ℝ)) ≤
            9 * (Real.log (m : ℝ) / (k m : ℝ)) := by
          nlinarith
        calc
          8 * Real.log (m : ℝ) / (k m : ℝ) =
              8 * (Real.log (m : ℝ) / (k m : ℝ)) := by ring
          _ ≤ 9 * (Real.log (m : ℝ) / (k m : ℝ)) := this
      exact le_trans hfrac1 h8le9
    have hfrac2 : 2 * Real.log (2 * (m : ℝ)) /
        (Nat.choose (k m) 2 : ℝ) ≤ 16 * (Real.log (m : ℝ) / (k m : ℝ)) := by
      have hlog2m_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) := by
        apply Real.log_nonneg
        nlinarith
      have hnum_le : 2 * Real.log (2 * (m : ℝ)) ≤
          4 * Real.log (m : ℝ) := by linarith
      have hnum_nonneg : 0 ≤ 2 * Real.log (2 * (m : ℝ)) := by positivity
      have h1 : 2 * Real.log (2 * (m : ℝ)) / (Nat.choose (k m) 2 : ℝ) ≤
          4 * Real.log (m : ℝ) / (Nat.choose (k m) 2 : ℝ) := by
        gcongr
      have h2 : 4 * Real.log (m : ℝ) / (Nat.choose (k m) 2 : ℝ) ≤
          4 * Real.log (m : ℝ) / ((k m : ℝ) ^ 2 / 4) := by
        have : 0 ≤ 4 * Real.log (m : ℝ) := by positivity
        gcongr
      have h3 : 4 * Real.log (m : ℝ) / ((k m : ℝ) ^ 2 / 4) =
          16 * (Real.log (m : ℝ) / (k m : ℝ) ^ 2) := by
        field_simp [hkpos.ne']
        try ring
      have hk_le_sq : (k m : ℝ) ≤ (k m : ℝ) ^ 2 := by nlinarith
      have h3' : 16 * (Real.log (m : ℝ) / (k m : ℝ) ^ 2) ≤
          16 * (Real.log (m : ℝ) / (k m : ℝ)) := by
        have hdiv_le : Real.log (m : ℝ) / (k m : ℝ) ^ 2 ≤
            Real.log (m : ℝ) / (k m : ℝ) := by
          gcongr
        exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      have h4 : 2 * Real.log (2 * (m : ℝ)) / (Nat.choose (k m) 2 : ℝ) ≤
          16 * (Real.log (m : ℝ) / (k m : ℝ)) :=
        le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) h3'))
      exact h4
    have hterm2 : 2 * Real.sqrt (2 * Real.log (2 * (m : ℝ)) /
        (Nat.choose (k m) 2 : ℝ)) ≤
        8 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by
      have hinside : Real.sqrt (2 * Real.log (2 * (m : ℝ)) /
          (Nat.choose (k m) 2 : ℝ)) ≤
          4 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by
        have htarget_nonneg : 0 ≤
            4 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ)) := by
          positivity
        apply (Real.sqrt_le_left htarget_nonneg).mpr
        have ha_sq : (Real.sqrt (1 / (k m : ℝ))) ^ 2 = 1 / (k m : ℝ) := by
          exact Real.sq_sqrt (by positivity)
        have hsqlog : (Real.sqrt (Real.log (m : ℝ))) ^ 2 = Real.log (m : ℝ) :=
          Real.sq_sqrt hlogm_nonneg
        have htarget_sq :
            (4 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ))) ^ 2 =
              16 * (Real.log (m : ℝ) / (k m : ℝ)) := by
          calc
            (4 * Real.sqrt (1 / (k m : ℝ)) * Real.sqrt (Real.log (m : ℝ))) ^ 2
                = 16 * (Real.sqrt (1 / (k m : ℝ))) ^ 2 *
                    (Real.sqrt (Real.log (m : ℝ))) ^ 2 := by ring
            _ = 16 * (1 / (k m : ℝ)) * Real.log (m : ℝ) := by
                rw [ha_sq, hsqlog]
            _ = 16 * (Real.log (m : ℝ) / (k m : ℝ)) := by ring
        rw [htarget_sq]
        exact hfrac2
      have hdouble := mul_le_mul_of_nonneg_left hinside (by norm_num : (0 : ℝ) ≤ 2)
      calc
        2 * Real.sqrt (2 * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ))
            ≤ 2 * (4 * Real.sqrt (1 / (k m : ℝ)) *
                Real.sqrt (Real.log (m : ℝ))) := hdouble
        _ = 8 * Real.sqrt (1 / (k m : ℝ)) *
            Real.sqrt (Real.log (m : ℝ)) := by ring
    nlinarith [hterm1, hterm2, ha_nonneg, hsqrtlog_nonneg]
  have havg_bound : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (8 * (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) /
          (Nat.choose (k m) 2 : ℝ) ^ 2) ≤
      12 * ((m : ℝ) / (k m : ℝ) ^ 2) *
          Real.sqrt (Real.log (2 * (m : ℝ))) := by
    filter_upwards [hbase] with m hbase_m
    rcases hbase_m with ⟨hm2, hk2, hkle, hK1⟩
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hk2r : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hk2
    have hmpos : 0 < (m : ℝ) := by linarith
    have hkpos : 0 < (k m : ℝ) := by linarith
    have hKpos_nat : 0 < Nat.choose (k m) 2 := by omega
    have hKpos : 0 < (Nat.choose (k m) 2 : ℝ) := by exact_mod_cast hKpos_nat
    have hKsq_pos : 0 < (Nat.choose (k m) 2 : ℝ) ^ 2 := by positivity
    have hlog2m_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ 2 * (m : ℝ) := by nlinarith
      exact this
    have hNle : (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast (Nat.choose_le_pow m 2)
    have hKquarter : (k m : ℝ) ^ 2 / 4 ≤ (Nat.choose (k m) 2 : ℝ) := by
      rw [Nat.cast_choose_two ℝ]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k m : ℝ))
        (by linarith : (0 : ℝ) ≤ (k m : ℝ) - 2)]
    have hKsq_ge : ((k m : ℝ) ^ 2 / 4) ^ 2 ≤
        (Nat.choose (k m) 2 : ℝ) ^ 2 := by
      gcongr
    have hsqrtlog_nonneg :
        0 ≤ Real.sqrt (Real.log (2 * (m : ℝ))) := Real.sqrt_nonneg _
    have hrhs_nonneg : 0 ≤
        12 * ((m : ℝ) / (k m : ℝ) ^ 2) *
          Real.sqrt (Real.log (2 * (m : ℝ))) := by positivity
    apply (Real.sqrt_le_left hrhs_nonneg).mpr
    have hsqlog :
        (Real.sqrt (Real.log (2 * (m : ℝ)))) ^ 2 = Real.log (2 * (m : ℝ)) :=
      Real.sq_sqrt hlog2m_nonneg
    have hrhs_sq :
        (12 * ((m : ℝ) / (k m : ℝ) ^ 2) *
            Real.sqrt (Real.log (2 * (m : ℝ)))) ^ 2 =
          144 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 * Real.log (2 * (m : ℝ)) := by
      calc
        (12 * ((m : ℝ) / (k m : ℝ) ^ 2) *
            Real.sqrt (Real.log (2 * (m : ℝ)))) ^ 2
            = 144 * ((m : ℝ) / (k m : ℝ) ^ 2) ^ 2 *
                (Real.sqrt (Real.log (2 * (m : ℝ)))) ^ 2 := by ring
        _ = 144 * ((m : ℝ) ^ 2 / ((k m : ℝ) ^ 2) ^ 2) *
              Real.log (2 * (m : ℝ)) := by
            rw [hsqlog]
            ring
        _ = 144 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 * Real.log (2 * (m : ℝ)) := by
            ring
    rw [hrhs_sq]
    have hNlog_le : (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) ≤
        (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hNle hlog2m_nonneg
    have hnum_le : 8 * (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) ≤
        8 * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hNlog_le (by norm_num : (0 : ℝ) ≤ 8)
      nlinarith [h]
    have hA1 :
        8 * (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ) ^ 2 ≤
          8 * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ) ^ 2 := by
      gcongr
    have hA2 :
        8 * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ) ^ 2 ≤
          8 * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) /
            ((k m : ℝ) ^ 2 / 4) ^ 2 := by
      have hnum_nonneg : 0 ≤ 8 * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) := by
        positivity
      gcongr
    have hA3 :
        8 * (m : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) /
            ((k m : ℝ) ^ 2 / 4) ^ 2 =
          128 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 * Real.log (2 * (m : ℝ)) := by
      field_simp [hkpos.ne']
      try ring
    have hk4pos : 0 < (k m : ℝ) ^ 4 := by positivity
    have hfac_nonneg : 0 ≤
        (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 * Real.log (2 * (m : ℝ)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (le_of_lt hk4pos)) hlog2m_nonneg
    have hA4 :
        128 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 * Real.log (2 * (m : ℝ)) ≤
          144 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 * Real.log (2 * (m : ℝ)) := by
      calc
        128 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 * Real.log (2 * (m : ℝ))
            = 128 * ((m : ℝ) ^ 2 / (k m : ℝ) ^ 4 *
                Real.log (2 * (m : ℝ))) := by ring
        _ ≤ 144 * ((m : ℝ) ^ 2 / (k m : ℝ) ^ 4 *
                Real.log (2 * (m : ℝ))) := by nlinarith [hfac_nonneg]
        _ = 144 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 *
                Real.log (2 * (m : ℝ)) := by ring
    exact le_trans hA1 (le_trans hA2 (le_trans (le_of_eq hA3) hA4))
  filter_upwards [hbase, hscan_bound, havg_bound, hdom_scan, hdom_avg, hmu_lower]
      with m hbase_m hscan_m havg_m hdom_scan_m hdom_avg_m hmulower_m
  refine ⟨hbase_m, ?_, ?_⟩
  · intro hbranch
    have ha_nonneg : 0 ≤ Real.sqrt (1 / (k m : ℝ)) := Real.sqrt_nonneg _
    have hmul_dom := mul_le_mul_of_nonneg_left hdom_scan_m ha_nonneg
    have hscan_dom :
        Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
            (Nat.choose (k m) 2 : ℝ)) +
          2 * Real.sqrt (2 * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ)) ≤
          C⁻¹ * (m : ℝ) ^ γ * Real.sqrt (1 / (k m : ℝ)) := by
      calc
        Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
              (Nat.choose (k m) 2 : ℝ)) +
            2 * Real.sqrt (2 * Real.log (2 * (m : ℝ)) /
              (Nat.choose (k m) 2 : ℝ))
            ≤ 12 * Real.sqrt (1 / (k m : ℝ)) *
                Real.sqrt (Real.log (m : ℝ)) := hscan_m
        _ = Real.sqrt (1 / (k m : ℝ)) *
              (12 * Real.sqrt (Real.log (m : ℝ))) := by ring
        _ ≤ Real.sqrt (1 / (k m : ℝ)) *
              (C⁻¹ * (m : ℝ) ^ γ) := hmul_dom
        _ = C⁻¹ * (m : ℝ) ^ γ * Real.sqrt (1 / (k m : ℝ)) := by ring
    have hmin : muStat k m = Real.sqrt (1 / (k m : ℝ)) := by
      unfold muStat
      exact min_eq_left hbranch
    rw [hmin] at hmulower_m
    exact le_trans hscan_dom hmulower_m
  · intro hbranch
    have hb_nonneg : 0 ≤ (m : ℝ) / (k m : ℝ) ^ 2 :=
      div_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
    have hmul_dom := mul_le_mul_of_nonneg_left hdom_avg_m hb_nonneg
    have havg_dom :
        Real.sqrt (8 * (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) /
            (Nat.choose (k m) 2 : ℝ) ^ 2) ≤
          C⁻¹ * (m : ℝ) ^ γ * ((m : ℝ) / (k m : ℝ) ^ 2) := by
      calc
        Real.sqrt (8 * (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) /
              (Nat.choose (k m) 2 : ℝ) ^ 2)
            ≤ 12 * ((m : ℝ) / (k m : ℝ) ^ 2) *
                Real.sqrt (Real.log (2 * (m : ℝ))) := havg_m
        _ = ((m : ℝ) / (k m : ℝ) ^ 2) *
              (12 * Real.sqrt (Real.log (2 * (m : ℝ)))) := by ring
        _ ≤ ((m : ℝ) / (k m : ℝ) ^ 2) *
              (C⁻¹ * (m : ℝ) ^ γ) := hmul_dom
        _ = C⁻¹ * (m : ℝ) ^ γ * ((m : ℝ) / (k m : ℝ) ^ 2) := by ring
    have hmin : muStat k m = (m : ℝ) / (k m : ℝ) ^ 2 := by
      unfold muStat
      exact min_eq_right (le_of_lt hbranch)
    rw [hmin] at hmulower_m
    exact le_trans havg_dom hmulower_m
  /- @proof-region region.target-node.session.e987ca9d2aa8d88e end -/

end Statlib.Imported

