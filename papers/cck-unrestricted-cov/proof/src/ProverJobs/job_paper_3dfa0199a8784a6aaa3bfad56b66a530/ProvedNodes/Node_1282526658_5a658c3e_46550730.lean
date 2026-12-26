import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem gaussian_scalar_logistic_density_bound_5a658c3e : ∀ (ell x t : ℝ) (hell : 0 < ell) (ht : 0 < t),
    let gamma : Measure ℝ := gaussianReal 0 (Real.toNNReal t)
    let b : ℝ → ℝ := fun u =>
      Real.exp ((x + u) / ell) / (ell * (1 + Real.exp ((x + u) / ell)) ^ (2 : ℕ))
    Integrable b gamma ∧ (∫ u, b u ∂gamma) ≤ 1 / Real.sqrt t := by
  /- @proof-region region.target-node.session.0fd2c230f4c5451c begin -/
  intro ell x t hell ht gamma b
  have hb0 (u : ℝ) : 0 ≤ b u := by
    dsimp [b]
    positivity
  have hbc : Continuous b := by
    dsimp [b]
    have he : Continuous (fun u : ℝ => Real.exp ((x + u) / ell)) := by fun_prop
    have hd : Continuous (fun u : ℝ => ell * (1 + Real.exp ((x + u) / ell)) ^ 2) := by fun_prop
    exact he.div hd (fun u => by positivity)
  have hb_le (u : ℝ) : b u ≤ 1 / ell := by
    let a := Real.exp ((x + u) / ell)
    have ha : 0 < a := Real.exp_pos _
    change a / (ell * (1 + a) ^ 2) ≤ 1 / ell
    have hden : 0 < ell * (1 + a) ^ 2 := by positivity
    apply (div_le_div_iff₀ hden hell).2
    have hh : a ≤ (1 + a) ^ 2 := by nlinarith [sq_nonneg a]
    simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hh hell.le
  haveI : IsFiniteMeasure gamma := by
    dsimp [gamma]
    infer_instance
  have hbi : Integrable b gamma :=
    (integrable_const (1 / ell)).mono' hbc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb0 u)] using hb_le u)
  refine ⟨hbi, ?_⟩
  let B : ℝ → ℝ := fun u => 1 - (1 + Real.exp ((x + u) / ell))⁻¹
  have hB0 (u : ℝ) : 0 ≤ B u := by
    have ha : 0 < Real.exp ((x + u) / ell) := Real.exp_pos _
    dsimp [B]
    rw [sub_nonneg, inv_le_one₀ (by positivity)]
    linarith
  have hB1 (u : ℝ) : B u ≤ 1 := by
    dsimp [B]
    exact sub_le_self _ (by positivity)
  have hBd (u : ℝ) : HasDerivAt B (b u) u := by
    have h₁ : HasDerivAt (fun v : ℝ => (x + v) / ell) (1 / ell) u := by
      simpa using (((hasDerivAt_id u).const_add x).div_const ell)
    have h₂ := (h₁.exp.const_add 1).inv (by positivity)
    convert h₂.const_sub 1 using 1
    dsimp [b]
    have he : 0 < 1 + Real.exp ((x + u) / ell) := by positivity
    field_simp [hell.ne', he.ne']
    <;> ring
  have hmass : (∫⁻ u, ENNReal.ofReal (b u) ∂volume) ≤ 1 := by
    let s : ℕ → Set ℝ := fun n => Set.Ioc (-(n : ℝ)) n
    have hs : (⋃ n, s n) = Set.univ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (max u (-u))
      refine ⟨n, ?_, ?_⟩
      · linarith [le_max_right u (-u)]
      · linarith [le_max_left u (-u)]
    have hsmono : Monotone s := by
      intro m n hmn u hu
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      change -(m : ℝ) < u ∧ u ≤ m at hu
      change -(n : ℝ) < u ∧ u ≤ n
      exact ⟨by linarith [hu.1], hu.2.trans hmn'⟩
    have hsup := setLIntegral_iUnion_of_directed (μ := (volume : Measure ℝ))
      (fun u => ENNReal.ofReal (b u)) hsmono.directed_le
    rw [hs] at hsup
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), hsup]
    refine iSup_le fun n => ?_
    have hn : -(n : ℝ) ≤ n := by
      have hn0 : 0 ≤ (n : ℝ) := by positivity
      linarith
    have hint : IntervalIntegrable b volume (-(n : ℝ)) n := hbc.intervalIntegrable _ _
    have heq : (∫ u in s n, b u ∂volume) = B n - B (-(n : ℝ)) := by
      rw [show (∫ u in s n, b u ∂volume) = ∫ u in (-(n : ℝ))..(n : ℝ), b u by
        exact (intervalIntegral.integral_of_le hn).symm]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hBd u) hint
    have hset : Integrable b (volume.restrict (s n)) := hint.1
    rw [← ofReal_integral_eq_lintegral_ofReal hset (Filter.Eventually.of_forall hb0), heq]
    simpa using (ENNReal.ofReal_le_ofReal (show B n - B (-(n : ℝ)) ≤ 1 by
      linarith [hB1 (n : ℝ), hB0 (-(n : ℝ))]))
  have htne : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  have hpdf (u : ℝ) : gaussianPDFReal 0 t.toNNReal u ≤ 1 / Real.sqrt t := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [Real.coe_toNNReal t ht.le]
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hscale : t ≤ 2 * Real.pi * t := by
      simpa using mul_le_mul_of_nonneg_right hπ ht.le
    have hexp : Real.exp (-(u - 0) ^ 2 / (2 * t)) ≤ 1 := by
      rw [← Real.exp_zero]
      gcongr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc
      _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1 / Real.sqrt (2 * Real.pi * t) := by simp [one_div]
      _ ≤ 1 / Real.sqrt t := by
        apply (div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 ht)).2
        simp only [one_mul]
        exact Real.sqrt_le_sqrt hscale
  have hbm : Measurable (fun u => ENNReal.ofReal (b u)) := by
    fun_prop
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  rw [ofReal_integral_eq_lintegral_ofReal hbi (Filter.Eventually.of_forall hb0)]
  dsimp [gamma]
  rw [gaussianReal_of_var_ne_zero 0 htne,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hbm]
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (1 / Real.sqrt t) * ENNReal.ofReal (b u) ∂volume := by
      apply lintegral_mono
      intro u
      change gaussianPDF 0 t.toNNReal u * ENNReal.ofReal (b u) ≤ _
      rw [gaussianPDF_def]
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hpdf u)) _
    _ = ENNReal.ofReal (1 / Real.sqrt t) * ∫⁻ u, ENNReal.ofReal (b u) ∂volume :=
      lintegral_const_mul _ hbm
    _ ≤ ENNReal.ofReal (1 / Real.sqrt t) := by
      simpa using mul_le_mul_left' hmass (ENNReal.ofReal (1 / Real.sqrt t))
  /- @proof-region region.target-node.session.0fd2c230f4c5451c end -/

end Statlib.Imported

