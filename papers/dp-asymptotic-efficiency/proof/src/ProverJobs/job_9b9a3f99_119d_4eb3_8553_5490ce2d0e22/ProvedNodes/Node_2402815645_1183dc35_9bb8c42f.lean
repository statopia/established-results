import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem categorical_centered_char_power_tendsto_1183dc35 : ∀ (k : ℕ) (p : ℕ → Fin k → ℝ) (pi : Fin k → ℝ)
    (hp_nonneg : ∀ (n : ℕ) (j : Fin k), 0 ≤ p n j)
    (hp_sum : ∀ n : ℕ, (∑ j : Fin k, p n j) = 1)
    (hrow : ∀ j : Fin k, Tendsto (fun n : ℕ => p n j) atTop (𝓝 (pi j)))
    (eta : ℕ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hscale : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * eta n) atTop
      (𝓝 (Real.sqrt lam))) (v : Fin k → ℝ),
    let rowMean (n : ℕ) : ℝ := ∑ j : Fin k, p n j * v j
    let mean : ℝ := ∑ j : Fin k, pi j * v j
    Tendsto
      (fun n : ℕ => (∑ j : Fin k, Complex.ofReal (p n j) *
        Complex.exp (Complex.I * Complex.ofReal (eta n * (v j - rowMean n)))) ^ n)
      atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(lam / 2) *
        (∑ j : Fin k, pi j * (v j - mean) ^ 2))))) := by
  /- @proof-region region.target-node.session.f428c8960b7fac74 begin -/
  intro k p pi hp_nonneg hp_sum hrow eta lam hlam hscale v rowMean mean
  have heta : Tendsto eta atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine (hscale.div_atTop hs).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs' : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp
  have heta2 : Tendsto (fun n : ℕ => (n : ℝ) * eta n ^ 2) atTop (𝓝 lam) := by
    have hs := hscale.pow 2
    rw [Real.sq_sqrt hlam.le] at hs
    refine hs.congr fun n => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  let d (n : ℕ) (j : Fin k) : ℝ := v j - rowMean n
  let D (j : Fin k) : ℝ := v j - mean
  let V (n : ℕ) : ℝ := ∑ j : Fin k, p n j * d n j ^ 2
  let V₀ : ℝ := ∑ j : Fin k, pi j * D j ^ 2
  let w (n : ℕ) (j : Fin k) : ℂ := Complex.I * Complex.ofReal (eta n * d n j)
  let a (n : ℕ) : ℂ := ∑ j : Fin k, Complex.ofReal (p n j) * Complex.exp (w n j)
  let z (n : ℕ) : ℂ := a n - 1
  change Tendsto (fun n => a n ^ n) atTop (𝓝 (Complex.exp (Complex.ofReal (-(lam / 2) * V₀))))
  have hm : Tendsto rowMean atTop (𝓝 mean) := by
    exact tendsto_finset_sum Finset.univ fun j _ => (hrow j).mul tendsto_const_nhds
  have hd (j : Fin k) : Tendsto (fun n => d n j) atTop (𝓝 (D j)) :=
    tendsto_const_nhds.sub hm
  have hV : Tendsto V atTop (𝓝 V₀) := by
    exact tendsto_finset_sum Finset.univ fun j _ => (hrow j).mul ((hd j).pow 2)
  have hw (j : Fin k) : Tendsto (fun n => w n j) atTop (𝓝 0) := by
    have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp (heta.mul (hd j)))
    simpa [w] using (tendsto_const_nhds (x := Complex.I)).mul hh
  let R (n : ℕ) (j : Fin k) : ℂ :=
    Complex.exp (w n j) - (1 + w n j + w n j ^ 2 / 2)
  have hTaylor (x : ℂ) : ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤
      ‖x‖ ^ 3 * Real.exp ‖x‖ := by
    simpa [Finset.sum_range_succ] using Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
  have hnormw (n : ℕ) (j : Fin k) : ‖w n j‖ = ‖eta n‖ * ‖d n j‖ := by
    simp [w, Complex.norm_real, Complex.norm_I]
  have hR (j : Fin k) : Tendsto (fun n : ℕ => (n : ℂ) * R n j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he : Tendsto (fun n => Real.exp ‖w n j‖) atTop (𝓝 1) := by
      simpa using Real.continuous_exp.continuousAt.tendsto.comp (hw j).norm
    have hb : Tendsto (fun n : ℕ => ((n : ℝ) * eta n ^ 2) * ‖eta n‖ *
        ‖d n j‖ ^ 3 * Real.exp ‖w n j‖) atTop (𝓝 0) := by
      simpa using ((heta2.mul heta.norm).mul ((hd j).norm.pow 3)).mul he
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
    rw [norm_mul, Complex.norm_natCast]
    calc
      (n : ℝ) * ‖R n j‖ ≤ (n : ℝ) * (‖w n j‖ ^ 3 * Real.exp ‖w n j‖) :=
        mul_le_mul_of_nonneg_left (hTaylor (w n j)) (by positivity)
      _ = _ := by rw [hnormw, ← sq_abs (eta n), Real.norm_eq_abs (eta n)]; ring
  have hsumR : Tendsto (fun n : ℕ => ∑ j : Fin k,
      Complex.ofReal (p n j) * ((n : ℂ) * R n j)) atTop (𝓝 0) := by
    have hh (j : Fin k) := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hrow j)).mul (hR j)
    simpa using tendsto_finset_sum Finset.univ (fun j _ => hh j)
  have hcenter (n : ℕ) : (∑ j : Fin k, p n j * d n j) = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    exact sub_self (rowMean n)
  have hc (n : ℕ) : (∑ j : Fin k, Complex.ofReal (p n j)) = 1 := by
    rw [← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
  have hlin (n : ℕ) : (∑ j : Fin k, Complex.ofReal (p n j) * w n j) = 0 := by
    calc
      _ = (Complex.I * Complex.ofReal (eta n)) *
          (∑ j : Fin k, Complex.ofReal (p n j * d n j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [w, Complex.ofReal_mul]
        ring
      _ = 0 := by rw [← Complex.ofReal_sum, hcenter]; simp
  let q (n : ℕ) : ℂ := Complex.ofReal (-(eta n ^ 2 / 2) * V n)
  have hquad (n : ℕ) : (∑ j : Fin k, Complex.ofReal (p n j) * (w n j ^ 2 / 2)) = q n := by
    unfold q V
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [w, mul_pow, Complex.I_sq, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have hexpand (n : ℕ) : z n = q n + ∑ j : Fin k, Complex.ofReal (p n j) * R n j := by
    have hpoint (j : Fin k) : Complex.exp (w n j) = 1 + w n j + w n j ^ 2 / 2 + R n j := by
      dsimp [R]
      ring
    simp only [z, a, hpoint, mul_add, mul_one, Finset.sum_add_distrib, hc, hlin, hquad]
    ring
  let L : ℂ := Complex.ofReal (-(lam / 2) * V₀)
  have hnq : Tendsto (fun n : ℕ => (n : ℂ) * q n) atTop (𝓝 L) := by
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((heta2.div_const 2).neg).mul hV))
    refine h.congr fun n => ?_
    change Complex.ofReal (-((n : ℝ) * eta n ^ 2 / 2) * V n) = (n : ℂ) * q n
    simp only [q, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hnz : Tendsto (fun n : ℕ => (n : ℂ) * z n) atTop (𝓝 L) := by
    rw [← add_zero L]
    refine (hnq.add hsumR).congr fun n => ?_
    simp only [hexpand, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hnormz : Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine (hnz.norm.div_atTop ht).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [norm_mul, Complex.norm_natCast]
    field_simp
  have hnz2 : Tendsto (fun n : ℕ => (n : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => ‖(n : ℂ) * z n‖ * ‖z n‖) atTop (𝓝 0) := by
      simpa using hnz.norm.mul hnormz
    refine ht.congr fun n => ?_
    rw [norm_mul, Complex.norm_natCast]
    ring
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
    calc
      ‖a n‖ ≤ ∑ j : Fin k, ‖Complex.ofReal (p n j) * Complex.exp (w n j)‖ :=
        norm_sum_le _ _
      _ = ∑ j : Fin k, p n j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nonneg n j)]
        have hunit : ‖Complex.exp (w n j)‖ = 1 := by
          unfold w
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hunit, mul_one]
      _ = 1 := hp_sum n
  have he (n : ℕ) : ‖Complex.exp (z n)‖ ≤ 1 := by
    change ‖Complex.exp (a n - 1)‖ ≤ 1
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, Complex.one_re]
    exact sub_nonpos.mpr ((Complex.re_le_norm _).trans (ha n))
  have hpowers (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
      ‖x ^ m - y ^ m‖ ≤ (m : ℝ) * ‖x - y‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      have heq : x ^ (m + 1) - y ^ (m + 1) = (x ^ m - y ^ m) * x + y ^ m * (x - y) := by
        rw [pow_succ, pow_succ]
        ring
      rw [heq]
      calc
        _ ≤ ‖(x ^ m - y ^ m) * x‖ + ‖y ^ m * (x - y)‖ := norm_add_le _ _
        _ ≤ ((m : ℝ) * ‖x - y‖) * 1 + 1 * ‖x - y‖ := by
          rw [norm_mul, norm_mul, norm_pow]
          exact add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hy) (norm_nonneg _))
        _ = _ := by push_cast; ring
  have hdiff : Tendsto (fun n : ℕ => a n ^ n - Complex.exp ((n : ℂ) * z n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hnz2
    filter_upwards [hnormz.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    rw [Complex.exp_nat_mul]
    refine (hpowers (a n) (Complex.exp (z n)) (ha n) (he n) n).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [norm_sub_rev]
    have hrewrite : Complex.exp (z n) - a n = Complex.exp (z n) - 1 - z n := by
      dsimp [z]
      ring
    rw [hrewrite]
    exact Complex.norm_exp_sub_one_sub_id_le hn
  have hexp : Tendsto (fun n : ℕ => Complex.exp ((n : ℂ) * z n)) atTop (𝓝 (Complex.exp L)) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hnz
  have htot := (hdiff.add hexp).congr (fun n => sub_add_cancel (a n ^ n) (Complex.exp ((n : ℂ) * z n)))
  simpa only [zero_add] using htot
  /- @proof-region region.target-node.session.f428c8960b7fac74 end -/

end Statlib.Imported

