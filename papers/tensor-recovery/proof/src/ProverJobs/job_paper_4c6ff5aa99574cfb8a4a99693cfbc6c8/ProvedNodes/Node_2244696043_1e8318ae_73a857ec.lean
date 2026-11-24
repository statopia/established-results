import Statlib.StatFoundation.Vocabulary.OrliczNorm
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_1318276716_b3b7808b_9dc87e15

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_2244696043_1e8318ae : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X : Ω → ℝ) (K σ C1 : ℝ)
    (hK : 0 < K) (hsigma : 0 < σ) (hC1 : 4 ≤ C1)
    (hX : Measurable X) (hXnn : ∀ ω, 0 ≤ X ω)
    (hpsi : wobPsi1Norm X mu ≤ ENNReal.ofReal K)
    (hX2 : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂mu ≤ ENNReal.ofReal (σ ^ 2)),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂mu ≤ (2 : ℝ≥0∞)) ∧
    (∀ t : ℝ, 0 < t →
        mu {ω | t < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(t / (2 * K))))) ∧
    (∀ q : ℕ, 2 ≤ q →
        ∫⁻ ω, ENNReal.ofReal (X ω ^ q) ∂mu ≤
          ENNReal.ofReal ((q.factorial : ℝ) / 2 * σ ^ 2 *
            (32 * K * wobEll C1 K σ) ^ (q - 2))) := by
  /- @proof-region region.target-node.session.f7b57697d96558ec begin -/
  intro Ω instΩ mu instMu X K σ C1 hK hsigma hC1 hXmeas hXnonneg hpsi hsecond
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂mu ≤ 2 := by
    have h2Kpos : (0 : ℝ) < 2 * K := by linarith
    have hconstr : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) ∂mu ≤ 1 := by
      have hU := hpsi
      unfold wobPsi1Norm Statlib.StatFoundation.Vocabulary.orliczNorm Statlib.StatFoundation.Vocabulary.psiOrlicz at hU
      have hpt_eq : ∀ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1)
          = ENNReal.ofReal (Real.exp ((|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ)) - 1) := by
        intro ω
        simp only [ENNReal.toReal_ofReal (le_of_lt h2Kpos), abs_of_nonneg (hXnonneg ω), Real.rpow_one]
      have heq_int : (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) ∂mu)
          = ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ)) - 1) ∂mu := by
        apply lintegral_congr_ae
        filter_upwards with ω
        exact hpt_eq ω
      let S : Set ℝ≥0∞ := {u : ℝ≥0∞ | 0 < u ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp ((|X ω| / u.toReal) ^ (1 : ℝ)) - 1) ∂mu ≤ 1}
      have hU' : sInf S ≤ ENNReal.ofReal K := by
        rw [show S = {u : ℝ≥0∞ | 0 < u ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp ((|X ω| / u.toReal) ^ (1 : ℝ)) - 1) ∂mu ≤ 1} from rfl]
        exact hU
      have hofreal_lt : ENNReal.ofReal K < ENNReal.ofReal (2 * K) := by
        rw [ENNReal.ofReal_lt_ofReal_iff h2Kpos]; linarith
      rw [heq_int]
      by_contra hgoal
      push_neg at hgoal
      have hlb : ∀ t ∈ S, ENNReal.ofReal (2 * K) ≤ t := by
        intro t ht
        obtain ⟨htpos, htconstr⟩ := ht
        by_contra hcon
        push_neg at hcon
        have htne : t ≠ ⊤ := ne_top_of_lt hcon
        have htpos' : 0 < t.toReal := ENNReal.toReal_pos (ne_of_gt htpos) htne
        have hto : t.toReal ≤ 2 * K := by
          have h1 : t.toReal ≤ (ENNReal.ofReal (2 * K)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt hcon)
          rwa [ENNReal.toReal_ofReal (le_of_lt h2Kpos)] at h1
        have hmono : (∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ)) - 1) ∂mu)
            ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / t.toReal) ^ (1 : ℝ)) - 1) ∂mu := by
          apply MeasureTheory.lintegral_mono
          intro ω
          apply ENNReal.ofReal_le_ofReal
          have hbase : Real.exp ((|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ)) ≤ Real.exp ((|X ω| / t.toReal) ^ (1 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have e2K : (|X ω| / (ENNReal.ofReal (2 * K)).toReal) ^ (1 : ℝ) = |X ω| / (2 * K) := by
              simp only [ENNReal.toReal_ofReal (le_of_lt h2Kpos), Real.rpow_one]
            have et : (|X ω| / t.toReal) ^ (1 : ℝ) = |X ω| / t.toReal := by
              simp only [Real.rpow_one]
            rw [e2K, et, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (X ω))
            gcongr
          linarith
        exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hgoal hmono) htconstr) (lt_irrefl (1 : ℝ≥0∞))
      have hle : ENNReal.ofReal (2 * K) ≤ sInf S := le_sInf hlb
      exact absurd (le_trans hle hU') (not_le.mpr hofreal_lt)
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K)))
        = ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) + 1 := by
      intro ω
      have h1le : 1 ≤ Real.exp (X ω / (2 * K)) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (div_nonneg (hXnonneg ω) h2Kpos.le)
      have hnonneg : 0 ≤ Real.exp (X ω / (2 * K)) - 1 := by linarith
      conv_lhs => rw [show Real.exp (X ω / (2 * K)) = (Real.exp (X ω / (2 * K)) - 1) + 1 by ring]
      rw [ENNReal.ofReal_add hnonneg (by norm_num : (0:ℝ) ≤ 1), ENNReal.ofReal_one]
    have hfmeas : Measurable (fun ω => ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1)) :=
      ENNReal.measurable_ofReal.comp
        ((Real.continuous_exp.measurable.comp (hXmeas.div_const (2 * K))).sub measurable_const)
    have hint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂mu
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) ∂mu + 1 := by
      simp only [hpt]
      rw [lintegral_add_left' hfmeas.aemeasurable]
      have hone : ∫⁻ (ω : Ω), (1 : ℝ≥0∞) ∂mu = 1 := by simp
      rw [hone]
    rw [hint_eq]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K)) - 1) ∂mu + 1
        ≤ 1 + 1 := add_le_add hconstr le_rfl
      _ = 2 := by norm_num
  have htail : ∀ t : ℝ, 0 < t → mu {ω | t < X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(t / (2 * K)))) := by
    intro t ht
    have h2Kpos : (0 : ℝ) < 2 * K := by linarith
    have hFmeas : Measurable (fun ω => ENNReal.ofReal (Real.exp (X ω / (2 * K)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hXmeas.div_const (2 * K)))
    have hane0 : ENNReal.ofReal (Real.exp (t / (2 * K))) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.exp_pos _
    have hanetop : ENNReal.ofReal (Real.exp (t / (2 * K))) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsub : mu {ω | t < X ω} ≤
        mu {ω | ENNReal.ofReal (Real.exp (t / (2 * K))) ≤ ENNReal.ofReal (Real.exp (X ω / (2 * K)))} := by
      apply measure_mono
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_of_lt hω) (le_of_lt (inv_pos.mpr h2Kpos))
    have hmarkov : mu {ω | ENNReal.ofReal (Real.exp (t / (2 * K))) ≤ ENNReal.ofReal (Real.exp (X ω / (2 * K)))} ≤
        (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂mu) / ENNReal.ofReal (Real.exp (t / (2 * K))) :=
      MeasureTheory.meas_ge_le_lintegral_div hFmeas.aemeasurable hane0 hanetop
    have hdivle : (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂mu) / ENNReal.ofReal (Real.exp (t / (2 * K))) ≤
        2 / ENNReal.ofReal (Real.exp (t / (2 * K))) := by
      gcongr
    have hreal : 2 * Real.exp (-(t / (2 * K))) = 2 / Real.exp (t / (2 * K)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
    have heq : ENNReal.ofReal (2 * Real.exp (-(t / (2 * K)))) = 2 / ENNReal.ofReal (Real.exp (t / (2 * K))) := by
      rw [hreal, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      norm_num
    calc mu {ω | t < X ω}
        ≤ mu {ω | ENNReal.ofReal (Real.exp (t / (2 * K))) ≤ ENNReal.ofReal (Real.exp (X ω / (2 * K)))} := hsub
      _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / (2 * K))) ∂mu) / ENNReal.ofReal (Real.exp (t / (2 * K))) := hmarkov
      _ ≤ 2 / ENNReal.ofReal (Real.exp (t / (2 * K))) := hdivle
      _ = ENNReal.ofReal (2 * Real.exp (-(t / (2 * K)))) := heq.symm
  refine ⟨h1, htail, ?_⟩
  · intro q hq
    have hmeas2 : Measurable (fun ω => X ω ^ 2) := (continuous_pow 2).measurable.comp hXmeas
    have hnn2 : 0 ≤ᶠ[ae mu] (fun ω => X ω ^ 2) := Eventually.of_forall (fun ω => pow_nonneg (hXnonneg ω) 2)
    have hlt2 : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂mu < ⊤ :=
      lt_of_le_of_lt hsecond (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
    have hInt2 : Integrable (fun ω => X ω ^ 2) mu :=
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas2.aestronglyMeasurable hnn2).mp (ne_of_lt hlt2)
    have hX2 : ∫ ω, X ω ^ 2 ∂mu ≤ σ ^ 2 := by
      have hb : ENNReal.ofReal (∫ ω, X ω ^ 2 ∂mu) = ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂mu :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt2 hnn2
      have hstep : ENNReal.ofReal (∫ ω, X ω ^ 2 ∂mu) ≤ ENNReal.ofReal (σ ^ 2) := by
        rw [hb]; exact hsecond
      exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hsigma.le 2)).mp hstep
    have hchild := statopia_math_node_1318276716_b3b7808b mu X hXmeas hXnonneg K σ C1 hK hsigma hC1 hpsi hInt2 hX2 q hq
    exact hchild.2
  /- @proof-region region.target-node.session.f7b57697d96558ec end -/

end Statlib.Imported
end

