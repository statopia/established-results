import Lean
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Vocabulary
import ProverJobs.job_paper_156c0183d48647038cb71783d616c931.Base

import Mathlib.Probability.Martingale.Convergence

namespace PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ScorePartitions then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ScorePartitions))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions
open ScorePartitions

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ScorePartitions then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ScorePartitions))
open _root_.PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions

set_option autoImplicit false in
theorem statopia_math_node_1106694203_9c5f4563 : ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ) (hX : MeasureTheory.Martingale X F μ)
    (p : ℝ) (hp : 1 < p)
    (hmoment : ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ) ≤ C),
    ∃ Y : Ω → ℝ, MemLp Y (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => X n ω) atTop (𝓝 (Y ω))) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω : Ω => X n ω - Y ω) (ENNReal.ofReal p) μ)
        atTop (𝓝 0) := by
  /- @proof-region region.external.232465bd43f8b65973944c0120c1541d begin -/
  intro Ω m μ hμ F X hX p hp hmoment
  rcases hmoment with ⟨C, hC, hmoment⟩
  have hp₀ : 0 < p := by linarith
  let q := ENNReal.ofReal p
  have hq₀ : q ≠ 0 := by positivity
  have hqT : q ≠ ⊤ := by simp [q]
  have hqp : q.toReal = p := by simp [q, hp₀.le]
  have hnorm (f : Ω → ℝ) : eLpNorm f q μ =
      (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hq₀ hqT, hqp]
    congr 1
    congr 1
    funext ω
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f ω)) hp₀.le]
    rw [Real.enorm_eq_ofReal_abs]
  have hbound (n : ℕ) : eLpNorm (X n) q μ ≤ C ^ (1 / p) := by
    rw [hnorm]
    gcongr
    exact hmoment n
  let R := (C ^ (1 / p)).toNNReal
  have hR : (R : ℝ≥0∞) = C ^ (1 / p) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC.ne).ne
  have hq₁ : 1 ≤ q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hsm (n : ℕ) : StronglyMeasurable (X n) := hX.stronglyAdapted.stronglyMeasurable
  have hbound₁ (n : ℕ) : eLpNorm (X n) 1 μ ≤ (R : ℝ≥0∞) := by
    rw [hR]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hq₁ (hsm n).aestronglyMeasurable).trans (hbound n)
  let Y := F.limitProcess X μ
  have hY : MemLp Y q μ := hX.submartingale.memLp_limitProcess (fun n => hR ▸ hbound n)
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => X n ω) atTop (𝓝 (Y ω)) :=
    hX.submartingale.ae_tendsto_limitProcess hbound₁
  have hqdiff : 0 < 1 - 1 / p := by
    have h : 1 / p < 1 := (div_lt_iff₀ hp₀).2 (by simpa using hp)
    linarith
  have hsmall (s : Set Ω) (hs : MeasurableSet s) (n : ℕ) :
      eLpNorm (s.indicator (X n)) 1 μ ≤ C ^ (1 / p) * μ s ^ (1 - 1 / p) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s) hq₁
      (f := X n) (hsm n).aestronglyMeasurable
    have hsub : eLpNorm (X n) q (μ.restrict s) ≤ C ^ (1 / p) :=
      (eLpNorm_mono_measure (X n) Measure.restrict_le_self).trans (hbound n)
    rw [Measure.restrict_apply_univ, hqp] at h
    simp only [ENNReal.toReal_one, div_one] at h
    exact h.trans (mul_le_mul_right' hsub _)
  have hsmall_lim : Tendsto (fun t : ℝ≥0∞ => C ^ (1 / p) * t ^ (1 - 1 / p))
      (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ≥0∞ => t ^ (1 - 1 / p)) (𝓝 0) (𝓝 0) := by
      have hc : Tendsto (fun t : ℝ≥0∞ => t ^ (1 - 1 / p)) (𝓝 0)
          (𝓝 ((0 : ℝ≥0∞) ^ (1 - 1 / p))) :=
        ENNReal.continuous_rpow_const.continuousAt
      rwa [ENNReal.zero_rpow_of_pos hqdiff] at hc
    simpa using ENNReal.Tendsto.const_mul (a := C ^ (1 / p)) ht
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC.ne).ne)
  have hui : UniformIntegrable X 1 μ := by
    refine ⟨fun n => (hsm n).aestronglyMeasurable, ?_, ⟨R, hbound₁⟩⟩
    intro ε hε
    have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    have hnear := hsmall_lim.eventually_lt_const hε'
    have hd : ∃ δ : ℝ, 0 < δ ∧ C ^ (1 / p) * (ENNReal.ofReal δ) ^ (1 - 1 / p) <
        ENNReal.ofReal ε := by
      have ht : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) :=
          ENNReal.continuous_ofReal.continuousAt
        simpa using hc
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hnear)
      refine ⟨r / 2, by positivity, hr' ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < r / 2)]
      linarith
    obtain ⟨δ, hδ, hlt⟩ := hd
    refine ⟨δ, hδ, fun n s hs hμs => (hsmall s hs n).trans ?_⟩
    exact (mul_le_mul_left' (ENNReal.rpow_le_rpow hμs hqdiff.le) _).trans hlt.le
  have hce (n : ℕ) : X n =ᶠ[ae μ] μ[Y | F n] := hX.ae_eq_condExp_limitProcess hui n
  have hYp : Integrable (fun ω => ‖Y ω‖ ^ p) μ := by
    simpa only [hqp] using hY.integrable_norm_rpow hq₀ hqT
  let H : Ω → ℝ := fun ω => |Y ω| ^ p
  have hH : Integrable H μ := by simpa only [H, Real.norm_eq_abs] using hYp
  let r := p.conjExponent
  have hpr : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp
  have hlin (n : ℕ) (b : ℝ) : ∀ᵐ ω ∂μ,
      p * b * X n ω + -(p * (|b| ^ r / r)) ≤ μ[H | F n] ω := by
    let c : ℝ := -(p * (|b| ^ r / r))
    let f : Ω → ℝ := (p * b) • Y
    let g : Ω → ℝ := fun _ => c
    have hY₁ : Integrable Y μ := MemLp.integrable hq₁ hY
    have hf : Integrable f μ := hY₁.smul (p * b)
    have hg : Integrable g μ := integrable_const c
    have hle : f + g ≤ᶠ[ae μ] H := by
      filter_upwards [] with ω
      have hh := Real.young_inequality (Y ω) b hpr
      have hm := mul_le_mul_of_nonneg_left hh hp₀.le
      have hx : p * (|Y ω| ^ p / p) = |Y ω| ^ p := by field_simp
      rw [mul_add, hx] at hm
      change p * b * Y ω + -(p * (|b| ^ r / r)) ≤ |Y ω| ^ p
      nlinarith only [hm]
    filter_upwards [condExp_mono (m := F n) (hf.add hg) hH hle,
      condExp_add hf hg (F n), condExp_smul (μ := μ) (p * b) Y (F n), hce n]
      with ω hm ha hb hc
    have hg' : μ[g | F n] = g := by exact condExp_const (by exact F.le n) c
    rw [ha, hg'] at hm
    change μ[(p * b) • Y | F n] ω + c ≤ μ[H | F n] ω at hm
    rw [hb] at hm
    change p * b * μ[Y | F n] ω + c ≤ μ[H | F n] ω at hm
    rwa [← hc] at hm
  have hJ (n : ℕ) : ∀ᵐ ω ∂μ, |X n ω| ^ p ≤ μ[H | F n] ω := by
    have hl : ∀ᵐ ω ∂μ, ∀ b : ℚ,
        p * (b : ℝ) * X n ω + -(p * (|(b : ℝ)| ^ r / r)) ≤ μ[H | F n] ω :=
      ae_all_iff.mpr fun b => hlin n b
    filter_upwards [hl] with ω hω
    have hrdef : r = p / (p - 1) := (Real.holderConjugate_iff_eq_conjExponent hp).mp hpr
    have hp' : 0 < p - 1 := sub_pos.mpr hp
    have hr₀ : 0 < r := by rw [hrdef]; exact div_pos hp₀ hp'
    let x := X n ω
    have hall (b : ℝ) : p * b * x + -(p * (|b| ^ r / r)) ≤ μ[H | F n] ω := by
      have hc : Continuous (fun y : ℝ => |y| ^ r) :=
        (Real.continuous_rpow_const hr₀.le).comp continuous_id.abs
      exact (Rat.denseRange_cast (𝕜 := ℝ)).induction_on
        (p := fun y => p * y * x + -(p * (|y| ^ r / r)) ≤ μ[H | F n] ω) b
        (isClosed_le (by fun_prop) continuous_const) hω
    let t := |x| ^ (p - 1)
    have ht : 0 ≤ t := Real.rpow_nonneg (abs_nonneg _) _
    have htr : t ^ r = |x| ^ p := by
      dsimp [t]
      rw [← Real.rpow_mul (abs_nonneg _), hrdef]
      congr 1
      field_simp [hp'.ne']
    have htx : t * |x| = |x| ^ p := by
      have hz : p - 1 + 1 = p := by ring
      have ha := Real.rpow_add' (x := |x|) (y := p - 1) (z := 1)
        (abs_nonneg _) (by linarith : p - 1 + 1 ≠ 0)
      rw [hz, Real.rpow_one] at ha
      exact ha.symm
    have hscale : p * (|x| ^ p / r) = (p - 1) * |x| ^ p := by
      rw [hrdef]
      field_simp
    have hstar : p * t * |x| + -(p * (t ^ r / r)) ≤ μ[H | F n] ω := by
      by_cases hx : 0 ≤ x
      · simpa only [abs_of_nonneg hx, abs_of_nonneg ht] using hall t
      · have hx' : x < 0 := lt_of_not_ge hx
        simpa only [abs_of_neg hx', abs_neg, abs_of_nonneg ht, mul_neg, neg_mul] using hall (-t)
    rw [mul_assoc p t, htx, htr, hscale] at hstar
    nlinarith only [hstar]
  have huiH : UnifIntegrable (fun n : ℕ => μ[H | F n]) 1 μ :=
    hH.uniformIntegrable_condExp_filtration.unifIntegrable
  have hdom (s : Set Ω) (hs : MeasurableSet s) (n : ℕ) :
      eLpNorm (s.indicator (X n)) q μ ≤ (eLpNorm (s.indicator (μ[H | F n])) 1 μ) ^ (1 / p) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs, eLpNorm_indicator_eq_eLpNorm_restrict hs,
      eLpNorm_eq_lintegral_rpow_enorm hq₀ hqT, hqp, eLpNorm_one_eq_lintegral_enorm]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (s := s) (hJ n)] with ω hω
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le]
    exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))
  have huiq : UnifIntegrable X q μ := by
    intro ε hε
    have hεp : 0 < ε ^ p := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := huiH hεp
    refine ⟨δ, hδ, fun n s hs hμs => (hdom s hs n).trans ?_⟩
    calc
      _ ≤ (ENNReal.ofReal (ε ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (hδ' n s hs hμs) (by positivity)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hε.le hp₀.le, ← ENNReal.rpow_mul,
          mul_comm p, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]
  have htight : UnifTight X q μ := by
    apply (unifTight_iff_real X q μ).mpr
    intro ε hε
    refine ⟨Set.univ, measure_ne_top μ _, fun n => ?_⟩
    simp
  refine ⟨Y, hY, hae, ?_⟩
  exact tendsto_Lp_of_tendstoInMeasure hq₁ hqT (fun n => (hsm n).aestronglyMeasurable)
    hY huiq htight (tendstoInMeasure_of_tendsto_ae (fun n => (hsm n).aestronglyMeasurable) hae)
  /- @proof-region region.external.232465bd43f8b65973944c0120c1541d end -/

end Statlib.Imported

