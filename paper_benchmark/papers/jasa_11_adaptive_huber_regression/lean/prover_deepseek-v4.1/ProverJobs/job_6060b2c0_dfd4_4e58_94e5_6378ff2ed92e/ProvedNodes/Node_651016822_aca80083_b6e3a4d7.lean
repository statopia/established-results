import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem averaged_error_lp_monotonicity_aca80083 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (d : ℕ)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ) (betaStar : Fin d → ℝ)
    (hY : ∀ i : Fin n, Measurable (Y i)) (hX : ∀ i : Fin n, Measurable (X i))
    (p q : ℝ) (hp : 1 < p) (hpq : p ≤ q)
    (hq : avgErrMoment μ Y X betaStar q < ⊤),
    avgErrMoment μ Y X betaStar p < ⊤ ∧
      (avgErrMoment μ Y X betaStar p).toReal ^ ((1 : ℝ) / p) ≤
        (avgErrMoment μ Y X betaStar q).toReal ^ ((1 : ℝ) / q) := by
  /- @proof-region region.target-node.session.e47dffd7b1e7b893 begin -/
  intro Ω _ μ _ n hn d Y X betaStar hY hX p q hp hpq hq
  let f : Fin n → Ω → ℝ := fun i ω => resid (Y i ω) (X i ω) betaStar
  have hf_meas : ∀ i : Fin n, Measurable (f i) := by
    intro i
    unfold f resid
    simp only [dotProduct]
    fun_prop
  let g : Fin n → Ω → ℝ := fun i ω => |f i ω|
  have hg_meas : ∀ i : Fin n, Measurable (g i) := by
    intro i
    simpa [g] using (hf_meas i).abs
  have hMq_fin : ∀ i : Fin n, errMoment μ Y X betaStar i q < ⊤ := by
    intro i
    have hq' : (n : ℝ≥0∞)⁻¹ * (∑ j : Fin n, errMoment μ Y X betaStar j q) < ⊤ := by
      simpa only [avgErrMoment] using hq
    have hn_inv_ne_zero : (n : ℝ≥0∞)⁻¹ ≠ 0 := by
      rw [ENNReal.inv_ne_zero]
      simp
    have hsum_lt : (∑ j : Fin n, errMoment μ Y X betaStar j q) < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.mp hq' with h | h | h
      · exact h.2
      · exact False.elim (hn_inv_ne_zero h)
      · rw [h]
        simp
    exact (ENNReal.sum_lt_top.mp hsum_lt) i (Finset.mem_univ i)
  have hM_eq_norm (i : Fin n) (r : ℝ) (hr : 0 ≤ r) :
      errMoment μ Y X betaStar i r = ∫⁻ ω, ‖g i ω‖ₑ ^ r ∂μ := by
    unfold errMoment
    apply lintegral_congr
    intro ω
    have hnorm : ‖g i ω‖ₑ = ENNReal.ofReal |f i ω| := by
      simpa [g] using (Real.enorm_eq_ofReal (abs_nonneg (f i ω)))
    rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr]
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hq0 : 0 < q := lt_of_lt_of_le hp0 hpq
  have hM_eLp_eq (i : Fin n) (r : ℝ) (hr : 0 < r) :
      eLpNorm (g i) (ENNReal.ofReal r) μ =
        (errMoment μ Y X betaStar i r) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm
      (ENNReal.ofReal_ne_zero_iff.mpr hr) (ENNReal.ofReal_ne_top (r := r))]
    rw [ENNReal.toReal_ofReal (le_of_lt hr), ← hM_eq_norm i r (le_of_lt hr)]
  have hroot_le (i : Fin n) :
      (errMoment μ Y X betaStar i p) ^ (1 / p) ≤
        (errMoment μ Y X betaStar i q) ^ (1 / q) := by
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := g i)
      (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
      (ENNReal.ofReal_le_ofReal hpq) (hg_meas i).aestronglyMeasurable
    simpa only [hM_eLp_eq i p hp0, hM_eLp_eq i q hq0] using hle
  have hM_le_rpow (i : Fin n) :
      errMoment μ Y X betaStar i p ≤
        (errMoment μ Y X betaStar i q) ^ (p / q) := by
    have hpow := ENNReal.rpow_le_rpow (hroot_le i) hp0.le
    have hp_inv_mul : (1 / p) * p = 1 := by field_simp
    have hq_inv_mul : (1 / q) * p = p / q := by ring
    calc
      errMoment μ Y X betaStar i p =
          (errMoment μ Y X betaStar i p) ^ ((1 / p) * p) := by
            rw [hp_inv_mul, ENNReal.rpow_one]
      _ = ((errMoment μ Y X betaStar i p) ^ (1 / p)) ^ p := by
            rw [ENNReal.rpow_mul]
      _ ≤ ((errMoment μ Y X betaStar i q) ^ (1 / q)) ^ p := hpow
      _ = (errMoment μ Y X betaStar i q) ^ ((1 / q) * p) := by
            rw [ENNReal.rpow_mul]
      _ = (errMoment μ Y X betaStar i q) ^ (p / q) := by
            rw [hq_inv_mul]
  have hMq_eLp_fin (i : Fin n) :
      eLpNorm (g i) (ENNReal.ofReal q) μ < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (ENNReal.ofReal_ne_zero_iff.mpr hq0) (ENNReal.ofReal_ne_top (r := q))]
    rw [ENNReal.toReal_ofReal hq0.le, ← hM_eq_norm i q hq0.le]
    exact hMq_fin i
  have hMp_fin (i : Fin n) : errMoment μ Y X betaStar i p < ⊤ := by
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := g i)
      (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
      (ENNReal.ofReal_le_ofReal hpq) (hg_meas i).aestronglyMeasurable
    have hlp : eLpNorm (g i) (ENNReal.ofReal p) μ < ⊤ :=
      lt_of_le_of_lt hle (hMq_eLp_fin i)
    have hiff := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (p := ENNReal.ofReal p) (μ := μ) (f := g i)
      (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      (ENNReal.ofReal_ne_top (r := p))).mp hlp
    rw [ENNReal.toReal_ofReal hp0.le, ← hM_eq_norm i p hp0.le] at hiff
    exact hiff
  have hp_avg_fin : avgErrMoment μ Y X betaStar p < ⊤ := by
    rw [avgErrMoment]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top, ENNReal.inv_ne_top]
      exact_mod_cast hn.ne'
    · rw [ENNReal.sum_lt_top]
      intro i _
      exact hMp_fin i
  constructor
  · exact hp_avg_fin
  · let r : ℝ := p / q
    have hr_nonneg : 0 ≤ r := by
      dsimp [r]
      exact div_nonneg hp0.le hq0.le
    have hr_le_one : r ≤ 1 := by
      dsimp [r]
      rw [div_le_one hq0]
      exact hpq
    let a : Fin n → ℝ := fun i => (errMoment μ Y X betaStar i q).toReal
    have ha_nonneg : ∀ i : Fin n, 0 ≤ a i := by
      intro i
      dsimp [a]
      exact ENNReal.toReal_nonneg
    have hn_inv_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hsumw : (∑ i : Fin n, ((n : ℝ)⁻¹)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => - x ^ r) :=
      (Real.concaveOn_rpow hr_nonneg hr_le_one).neg
    have hj_raw := hconv.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := fun i : Fin n => a i)
      (fun _ _ => hn_inv_nonneg) hsumw
      (fun i _ => Set.mem_Ici.mpr (ha_nonneg i))
    have hjensen_sum :
        (∑ i : Fin n, ((n : ℝ)⁻¹) * a i ^ r) ≤
          (∑ i : Fin n, ((n : ℝ)⁻¹) * a i) ^ r := by
      have hneg' : -(∑ i : Fin n, ((n : ℝ)⁻¹) * a i) ^ r ≤
          -∑ i : Fin n, ((n : ℝ)⁻¹) * a i ^ r := by
        simpa [smul_eq_mul] using hj_raw
      linarith
    have hjensen_avg :
        (∑ i : Fin n, ((n : ℝ)⁻¹) * a i ^ r) ≤
          (((n : ℝ)⁻¹) * ∑ i : Fin n, a i) ^ r := by
      simpa [Finset.mul_sum] using hjensen_sum
    have hMp_toReal_le (i : Fin n) :
        (errMoment μ Y X betaStar i p).toReal ≤ a i ^ r := by
      have hqpow_ne_top : (errMoment μ Y X betaStar i q) ^ r ≠ ⊤ :=
        ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hr_nonneg (ne_of_lt (hMq_fin i)))
      have h := ENNReal.toReal_mono hqpow_ne_top (hM_le_rpow i)
      rw [← ENNReal.toReal_rpow] at h
      simpa [a] using h
    have hsum_mp_le :
        (∑ i : Fin n, (errMoment μ Y X betaStar i p).toReal) ≤
          ∑ i : Fin n, a i ^ r :=
      Finset.sum_le_sum (fun i _ => hMp_toReal_le i)
    have havgp_toReal :
        (avgErrMoment μ Y X betaStar p).toReal =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (errMoment μ Y X betaStar i p).toReal := by
      rw [avgErrMoment, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_sum (by intro i _; exact ne_of_lt (hMp_fin i))]
      simp
    have havgq_toReal :
        (avgErrMoment μ Y X betaStar q).toReal =
          (n : ℝ)⁻¹ * ∑ i : Fin n, a i := by
      rw [avgErrMoment, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_sum (by intro i _; exact ne_of_lt (hMq_fin i))]
      simp [a]
    have hVp_le_rpow :
        (avgErrMoment μ Y X betaStar p).toReal ≤
          (avgErrMoment μ Y X betaStar q).toReal ^ r := by
      rw [havgp_toReal, havgq_toReal]
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, (errMoment μ Y X betaStar i p).toReal
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ r :=
              mul_le_mul_of_nonneg_left hsum_mp_le hn_inv_nonneg
        _ = ∑ i : Fin n, (n : ℝ)⁻¹ * a i ^ r := by
              rw [Finset.mul_sum]
        _ ≤ (((n : ℝ)⁻¹) * ∑ i : Fin n, a i) ^ r := hjensen_avg
    have hq_nonneg : 0 ≤ (avgErrMoment μ Y X betaStar q).toReal := ENNReal.toReal_nonneg
    have hraise := Real.rpow_le_rpow ENNReal.toReal_nonneg hVp_le_rpow
      (div_nonneg zero_le_one hp0.le)
    calc
      (avgErrMoment μ Y X betaStar p).toReal ^ ((1 : ℝ) / p)
          ≤ ((avgErrMoment μ Y X betaStar q).toReal ^ r) ^ ((1 : ℝ) / p) := hraise
      _ = (avgErrMoment μ Y X betaStar q).toReal ^ (r * ((1 : ℝ) / p)) :=
            (Real.rpow_mul hq_nonneg r ((1 : ℝ) / p)).symm
      _ = (avgErrMoment μ Y X betaStar q).toReal ^ ((1 : ℝ) / q) := by
            have hexp : r * ((1 : ℝ) / p) = (1 : ℝ) / q := by
              dsimp [r]
              field_simp [hp0.ne', hq0.ne']
            rw [hexp]
  /- @proof-region region.target-node.session.e47dffd7b1e7b893 end -/

end Statlib.Imported

