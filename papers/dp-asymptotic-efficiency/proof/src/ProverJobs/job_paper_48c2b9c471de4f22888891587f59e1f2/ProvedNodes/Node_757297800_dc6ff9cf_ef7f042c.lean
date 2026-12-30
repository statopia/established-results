import Lean
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Vocabulary
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Base

namespace PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction
open PrivacyTangentExtraction

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction

set_option autoImplicit false in
theorem profile_coefficient_limits_dc6ff9cf : ∀ (k : ℕ → ℝ) (kappa : ℝ)
    (hlim : Tendsto k atTop (𝓝 kappa))
    (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hk : ∀ᶠ n : ℕ in atTop, k n ∈ Set.Icc (0 : ℝ) 1)
    (d : ℝ) (hd : 0 ≤ d),
    ∀ atZero : ℝ × ℝ,
      Tendsto (fun n : ℕ =>
        if n = 0 then atZero else
          ((1 + k n * d / (n : ℝ)) ^ n,
            (1 - k n) * (∫ s in (0 : ℝ)..d, (1 + k n * s / (n : ℝ)) ^ (n - 1))))
        atTop (𝓝 (Real.exp (kappa * d), profileDelta kappa d)) := by
  /- @proof-region region.target-node.session.398099931d88216f begin -/
  intro k kappa hlim hkappa hk d hd atZero
  let a : ℕ → ℝ → ℝ := fun n s => 1 + k n * s / (n : ℝ)
  have hgood : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ k n ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hk] with n hn hkn
    exact ⟨hn, hkn⟩
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbase (s : ℝ) : Tendsto (fun n => a n s) atTop (𝓝 1) := by
    simpa [a, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((hlim.mul_const s).mul hinv)
  have hlog (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n : ℕ => (n : ℝ) * Real.log (a n s)) atTop (𝓝 (kappa * s)) := by
    have hlo : Tendsto (fun n => k n * s / a n s) atTop (𝓝 (kappa * s)) := by
      simpa using (hlim.mul_const s).div (hbase s) (by norm_num : (1 : ℝ) ≠ 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (hlim.mul_const s) ?_ ?_
    · filter_upwards [hgood] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have ha : 0 < a n s := by
        change 0 < 1 + k n * s / (n : ℝ)
        have := hn.2.1
        positivity
      have he : (n : ℝ) * (1 - (a n s)⁻¹) = k n * s / a n s := by
        calc
          (n : ℝ) * (1 - (a n s)⁻¹) = (n : ℝ) * (a n s - 1) / a n s := by
            field_simp [ha.ne']
          _ = k n * s / a n s := by
            congr 1
            simp only [a, add_sub_cancel_left]
            field_simp [hnR.ne']
      calc
        k n * s / a n s = (n : ℝ) * (1 - (a n s)⁻¹) := he.symm
        _ ≤ (n : ℝ) * Real.log (a n s) :=
          mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos ha) hnR.le
    · filter_upwards [hgood] with n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have ha : 0 < a n s := by
        change 0 < 1 + k n * s / (n : ℝ)
        have := hn.2.1
        positivity
      calc
        (n : ℝ) * Real.log (a n s) ≤ (n : ℝ) * (a n s - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) hnR.le
        _ = k n * s := by
          simp only [a, add_sub_cancel_left]
          field_simp [hnR.ne']
  have ha_one (n : ℕ) (s : ℝ) (hkn : 0 ≤ k n) (hs : 0 ≤ s) : 1 ≤ a n s := by
    change 1 ≤ 1 + k n * s / (n : ℝ)
    have h : 0 ≤ k n * s / (n : ℝ) := by positivity
    linarith
  have hfull (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => a n s ^ n) atTop (𝓝 (Real.exp (kappa * s))) := by
    refine ((Real.continuous_exp.tendsto (kappa * s)).comp (hlog s hs)).congr' ?_
    filter_upwards [hgood] with n hn
    have ha : 0 < a n s := lt_of_lt_of_le (by norm_num) (ha_one n s hn.2.1 hs)
    change Real.exp ((n : ℝ) * Real.log (a n s)) = a n s ^ n
    rw [Real.exp_nat_mul, Real.exp_log ha]
  have hprev (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => a n s ^ (n - 1)) atTop (𝓝 (Real.exp (kappa * s))) := by
    have hquot : Tendsto (fun n => a n s ^ n / a n s) atTop (𝓝 (Real.exp (kappa * s))) := by
      simpa using (hfull s hs).div (hbase s) (by norm_num : (1 : ℝ) ≠ 0)
    refine hquot.congr' ?_
    filter_upwards [hgood] with n hn
    have ha : 0 < a n s := lt_of_lt_of_le (by norm_num) (ha_one n s hn.2.1 hs)
    change a n s ^ n / a n s = a n s ^ (n - 1)
    apply ((eq_div_iff ha.ne').2 ?_).symm
    rw [← pow_succ, Nat.sub_add_cancel hn.1]
  have hint : Tendsto (fun n => ∫ s in (0 : ℝ)..d, a n s ^ (n - 1))
      atTop (𝓝 (∫ s in (0 : ℝ)..d, Real.exp (kappa * s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (fun _ => Real.exp d) ?_ ?_ ?_ ?_
    · apply Eventually.of_forall
      intro n
      have hc : Continuous (fun s => a n s ^ (n - 1)) := by
        unfold a
        fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [hgood] with n hn
      apply Eventually.of_forall
      intro s hs
      rw [Set.uIoc_of_le hd] at hs
      have ha : 1 ≤ a n s := ha_one n s hn.2.1 hs.1.le
      have hap : 0 < a n s := lt_of_lt_of_le (by norm_num) ha
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have he : (n : ℝ) * Real.log (a n s) ≤ d := by
        calc
          (n : ℝ) * Real.log (a n s) ≤ (n : ℝ) * (a n s - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hap) hnR.le
          _ = k n * s := by
            simp only [a, add_sub_cancel_left]
            field_simp [hnR.ne']
          _ ≤ 1 * s := mul_le_mul_of_nonneg_right hn.2.2 hs.1.le
          _ ≤ d := by simpa using hs.2
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hap.le _)]
      calc
        a n s ^ (n - 1) ≤ a n s ^ (n - 1) * a n s := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (pow_nonneg hap.le (n - 1))
        _ = a n s ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn.1]
        _ = Real.exp ((n : ℝ) * Real.log (a n s)) := by rw [Real.exp_nat_mul, Real.exp_log hap]
        _ ≤ Real.exp d := Real.exp_le_exp.mpr he
    · exact (show Continuous (fun _ : ℝ => Real.exp d) by fun_prop).intervalIntegrable 0 d
    · apply Eventually.of_forall
      intro s hs
      rw [Set.uIoc_of_le hd] at hs
      exact hprev s hs.1.le
  have hsecond : Tendsto (fun n => (1 - k n) * ∫ s in (0 : ℝ)..d, a n s ^ (n - 1))
      atTop (𝓝 (profileDelta kappa d)) := by
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).mul hint
  refine ((hfull d hd).prodMk_nhds hsecond).congr' ?_
  filter_upwards [hgood] with n hn
  have hn0 : n ≠ 0 := by omega
  simp [hn0, a]
  /- @proof-region region.target-node.session.398099931d88216f end -/

end Statlib.Imported

