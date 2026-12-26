import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.ProvedNodes.Node_1629198091_bbe9b583_a210a35b

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7
open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem multivariate_gaussian_kernel_convolution_98fa8f9d : ∀ (d : ℕ) (hd : 1 ≤ d)
    (σ : ℝ) (hσ : 0 < σ)
    (h : (Fin d → ℝ) → ℝ) (hmeas : Measurable h)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Fin d → ℝ, |h u| ≤ M),
    ContDiff ℝ ⊤ (fun y : Fin d → ℝ =>
        ∫ u : Fin d → ℝ,
          h u * ∏ j : Fin d,
            ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-((y j - u j) ^ 2 / (2 * σ ^ 2))))
          ∂(volume : Measure (Fin d → ℝ))) ∧
    (∀ y : Fin d → ℝ,
      Integrable (fun u : Fin d → ℝ =>
          h u * ∏ j : Fin d,
            ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-((y j - u j) ^ 2 / (2 * σ ^ 2)))))
        (volume : Measure (Fin d → ℝ))) ∧
    (∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      Integrable (fun u : Fin d → ℝ =>
          h u * (multiHermite α (fun j : Fin d => (x j - u j) / σ) *
            ∏ j : Fin d,
              ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
                Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2))))))
        (volume : Measure (Fin d → ℝ))) ∧
    (∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      multiPartialDeriv α
          (fun y : Fin d → ℝ =>
            ∫ u : Fin d → ℝ,
              h u * ∏ j : Fin d,
                ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
                  Real.exp (-((y j - u j) ^ 2 / (2 * σ ^ 2))))
              ∂(volume : Measure (Fin d → ℝ))) x =
        (-1 : ℝ) ^ multiOrder α * (σ ^ multiOrder α)⁻¹ *
          ∫ u : Fin d → ℝ,
            h u * (multiHermite α (fun j : Fin d => (x j - u j) / σ) *
              ∏ j : Fin d,
                ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
                  Real.exp (-((x j - u j) ^ 2 / (2 * σ ^ 2)))))
            ∂(volume : Measure (Fin d → ℝ))) := by
  /- @proof-region region.target-node.session.4af5e5a509a07cec begin -/
  intro d hd σ hσ h hmeas hbdd
  obtain ⟨M, hM0, hM⟩ := hbdd
  let k : ℝ → ℝ := fun t =>
    (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))
  let K : (Fin d → ℝ) → ℝ := fun v => ∏ j : Fin d, k (v j)
  have hk_even : ∀ t : ℝ, k (-t) = k t := by
    intro t; simp [k]
  have hK_even : ∀ v : Fin d → ℝ, K (-v) = K v := by
    intro v; simp [K, hk_even]
  have hk_int : Integrable k (volume : Measure ℝ) := by
    have hb : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
    have hg : Integrable (fun x : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2))
        (volume : Measure ℝ) := integrable_exp_neg_mul_sq hb
    have hc : Integrable (fun x : ℝ => (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) (volume : Measure ℝ) :=
      hg.const_mul _
    convert hc using 1 with x
    simp only [k]
    congr 1
    ring_nf
  have hK_int : Integrable K (volume : Measure (Fin d → ℝ)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (fun _ : Fin d => hk_int)
  have hH0 : ∀ x : ℝ,
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval 0 x = 1 := by
    intro x
    simp [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
      Polynomial.hermite_zero]
  have hH1 : ∀ x : ℝ,
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval 1 x = x := by
    intro x
    simp [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval,
      Polynomial.hermite_one]
  have hHsucc : ∀ (r : ℕ) (x : ℝ),
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 2) x =
        x * Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) x -
          (r + 1 : ℝ) *
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x := by
    intro r x
    have hd : (Polynomial.aeval x)
        (Polynomial.derivative (Polynomial.hermite (r + 1))) =
        (r + 1 : ℝ) * (Polynomial.aeval x) (Polynomial.hermite r) := by
      rw [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_derivative r]
      simp [map_mul]
    simp only [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval]
    rw [Polynomial.hermite_succ (r + 1)]
    simp only [map_sub, map_mul, Polynomial.aeval_X]
    rw [hd]
  have hHermite_bound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x| ≤
        C * (1 + |x|) ^ (r + 1) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      rcases r with _ | _ | r
      · refine ⟨1, by norm_num, ?_⟩
        intro x
        rw [hH0]
        simp only [abs_one, one_mul, zero_add, pow_one]
        have hx : 0 ≤ |x| := abs_nonneg x
        exact le_add_of_nonneg_right hx
      · refine ⟨1, by norm_num, ?_⟩
        intro x
        rw [hH1]
        simp only [one_mul]
        have hx : 0 ≤ |x| := abs_nonneg x
        have hbase : 1 ≤ 1 + |x| := by linarith
        have hle : |x| ≤ (1 + |x|) ^ 2 := by
          calc
            |x| ≤ 1 + |x| := by linarith
            _ ≤ (1 + |x|) * (1 + |x|) := by nlinarith
            _ = (1 + |x|) ^ 2 := by rw [pow_two]
        exact hle
      · obtain ⟨C1, hC1, hb1⟩ := ih (r + 1) (by omega)
        obtain ⟨C2, hC2, hb2⟩ := ih r (by omega)
        refine ⟨C1 + (r + 1 : ℝ) * C2,
          add_nonneg hC1 (mul_nonneg (by positivity) hC2), ?_⟩
        intro x
        rw [hHsucc r x]
        let a : ℝ := 1 + |x|
        have hxabs : 0 ≤ |x| := abs_nonneg x
        have ha0 : 0 ≤ a := by dsimp [a]; linarith
        have ha1 : 1 ≤ a := by dsimp [a]; linarith
        have hpow_nonneg : 0 ≤ a ^ (r + 2) := pow_nonneg ha0 _
        have hpow_nonneg2 : 0 ≤ a ^ (r + 1) := pow_nonneg ha0 _
        have h1 : |x| *
            |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) x| ≤
            C1 * a ^ (r + 3) := by
          have hb := hb1 x
          have hstep1 : |x| *
              |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) x| ≤
              |x| * (C1 * (1 + |x|) ^ ((r + 1) + 1)) :=
            mul_le_mul_of_nonneg_left hb hxabs
          have hstep2 : |x| * (C1 * (1 + |x|) ^ ((r + 1) + 1)) ≤
              (1 + |x|) * (C1 * (1 + |x|) ^ ((r + 1) + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith [hxabs])
              (mul_nonneg hC1 (pow_nonneg ha0 _))
          have hstep3 : (1 + |x|) * (C1 * (1 + |x|) ^ ((r + 1) + 1)) =
              C1 * a ^ (r + 3) := by
            dsimp [a]
            rw [show r + 3 = (r + 1) + 1 + 1 by omega, pow_succ]
            ring
          linarith
        have h2 : |((r + 1 : ℝ) *
            Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x)| ≤
            ((r + 1 : ℝ) * C2) * a ^ (r + 3) := by
          have hb := hb2 x
          have habs_r : |(r + 1 : ℝ)| = (r + 1 : ℝ) :=
            abs_of_nonneg (by positivity)
          have hstep1 : |((r + 1 : ℝ) *
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x)| =
              (r + 1 : ℝ) *
                |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x| := by
            rw [abs_mul, habs_r]
          have hstep2 : (r + 1 : ℝ) *
              |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x| ≤
              (r + 1 : ℝ) * (C2 * (1 + |x|) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          have hpowle : (1 + |x|) ^ (r + 1) ≤ a ^ (r + 3) := by
            dsimp [a]
            have ha2 : 1 ≤ (1 + |x|) ^ 2 := by nlinarith
            calc
              (1 + |x|) ^ (r + 1) = (1 + |x|) ^ (r + 1) * 1 := by ring
              _ ≤ (1 + |x|) ^ (r + 1) * (1 + |x|) ^ 2 := by
                exact mul_le_mul_of_nonneg_left ha2 hpow_nonneg2
              _ = (1 + |x|) ^ (r + 3) := by
                rw [← pow_add]
          have hstep3 : (r + 1 : ℝ) * (C2 * (1 + |x|) ^ (r + 1)) ≤
              ((r + 1 : ℝ) * C2) * a ^ (r + 3) := by
            have hnonneg : 0 ≤ (r + 1 : ℝ) * C2 := by positivity
            calc
              (r + 1 : ℝ) * (C2 * (1 + |x|) ^ (r + 1)) =
                  ((r + 1 : ℝ) * C2) * (1 + |x|) ^ (r + 1) := by ring
              _ ≤ ((r + 1 : ℝ) * C2) * a ^ (r + 3) :=
                mul_le_mul_of_nonneg_left hpowle hnonneg
          linarith
        calc
          |x * Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) x -
              (r + 1 : ℝ) *
                Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x|
              ≤ |x * Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) x| +
                  |(r + 1 : ℝ) *
                    Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x| :=
                abs_sub _ _
          _ = |x| *
                |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) x| +
                |((r + 1 : ℝ) *
                  Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x)| := by
                rw [abs_mul]
          _ ≤ C1 * a ^ (r + 3) + ((r + 1 : ℝ) * C2) * a ^ (r + 3) := by
                linarith
          _ = (C1 + (r + 1 : ℝ) * C2) * a ^ (r + 3) := by ring
  have hPolyGaussian_int : ∀ N : ℕ, Integrable (fun t : ℝ =>
      (1 + |t / σ|) ^ N * k t) (volume : Measure ℝ) := by
    intro N
    let c1 : ℝ := (1 + σ) / σ
    let C : ℝ := c1 ^ N * (2 : ℝ) ^ N *
      (1 + (4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ))
    have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hpoint : ∀ t : ℝ, (1 + |t / σ|) ^ N ≤
        C * Real.exp (t ^ 2 / (4 * σ ^ 2)) := by
      intro t
      have hA : 1 + |t / σ| ≤ c1 * (1 + |t|) := by
        dsimp [c1]
        rw [abs_div, abs_of_pos hσ]
        have hint : 0 ≤ |t| := abs_nonneg t
        have hmul : 0 ≤ σ * |t| := mul_nonneg (le_of_lt hσ) hint
        field_simp [ne_of_gt hσ]
        nlinarith
      have hpowA : (1 + |t / σ|) ^ N ≤ c1 ^ N * (1 + |t|) ^ N := by
        have hbase_nonneg : 0 ≤ 1 + |t / σ| := by positivity
        have h := pow_le_pow_left₀ hbase_nonneg hA N
        simpa [mul_pow] using h
      have hB : (1 + |t|) ^ N ≤
          (2 : ℝ) ^ N * (1 + |t| ^ (2 * N)) := by
        by_cases hle : |t| ≤ 1
        · have hbasele : 1 + |t| ≤ 2 := by linarith
          have hpow : (1 + |t|) ^ N ≤ (2 : ℝ) ^ N :=
            pow_le_pow_left₀ (by positivity) hbasele N
          have htwoN : 0 ≤ (2 : ℝ) ^ N := by positivity
          calc
            (1 + |t|) ^ N ≤ (2 : ℝ) ^ N := hpow
            _ = (2 : ℝ) ^ N * 1 := by ring
            _ ≤ (2 : ℝ) ^ N * (1 + |t| ^ (2 * N)) := by
              exact mul_le_mul_of_nonneg_left
                (by have h := pow_nonneg (abs_nonneg t) (2 * N); linarith) htwoN
        · have hgt : 1 ≤ |t| := le_of_lt (lt_of_not_ge hle)
          have hbase : 1 + |t| ≤ 2 * |t| := by linarith
          have hpow : (1 + |t|) ^ N ≤ (2 * |t|) ^ N :=
            pow_le_pow_left₀ (by positivity) hbase N
          have hmul : (2 * |t|) ^ N = (2 : ℝ) ^ N * |t| ^ N := by
            rw [mul_pow]
          have htN : 1 ≤ |t| ^ N := one_le_pow₀ hgt
          have hpowNN : |t| ^ N ≤ |t| ^ (2 * N) := by
            have hnonneg : 0 ≤ |t| ^ N := by positivity
            have hexp : |t| ^ (2 * N) = |t| ^ N * |t| ^ N := by
              rw [show 2 * N = N + N by omega, pow_add]
            rw [hexp]
            nlinarith
          have htwoN : 0 ≤ (2 : ℝ) ^ N := by positivity
          calc
            (1 + |t|) ^ N ≤ (2 : ℝ) ^ N * |t| ^ N := by
              simpa [hmul] using hpow
            _ ≤ (2 : ℝ) ^ N * |t| ^ (2 * N) :=
              mul_le_mul_of_nonneg_left hpowNN htwoN
            _ ≤ (2 : ℝ) ^ N * (1 + |t| ^ (2 * N)) := by
              exact mul_le_mul_of_nonneg_left
                (by have h := pow_nonneg (abs_nonneg t) (2 * N); linarith) htwoN
      let x : ℝ := t ^ 2 / (4 * σ ^ 2)
      have hx0 : 0 ≤ x := by dsimp [x]; positivity
      have hexp_one : 1 ≤ Real.exp x := by
        have h := Real.exp_le_exp.mpr hx0
        simpa using h
      have hExpN : x ^ N ≤ (Nat.factorial N : ℝ) * Real.exp x := by
        have hfacpos : (0 : ℝ) < (Nat.factorial N : ℝ) := by
          exact_mod_cast Nat.factorial_pos N
        have h := Real.pow_div_factorial_le_exp x hx0 N
        rw [div_le_iff₀ hfacpos] at h
        simpa [mul_comm] using h
      have h_tpow_eq : |t| ^ (2 * N) = (4 * σ ^ 2) ^ N * x ^ N := by
        calc
          |t| ^ (2 * N) = (|t| ^ 2) ^ N := by rw [pow_mul]
          _ = (t ^ 2) ^ N := by rw [sq_abs]
          _ = (4 * σ ^ 2 * x) ^ N := by
            congr 1
            dsimp [x]
            field_simp [ne_of_gt hσ]
          _ = (4 * σ ^ 2) ^ N * x ^ N := by rw [mul_pow]
      have hcoef_nonneg : 0 ≤ (4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ) := by
        positivity
      have hterm : |t| ^ (2 * N) ≤
          ((4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ)) * Real.exp x := by
        rw [h_tpow_eq]
        calc
          (4 * σ ^ 2) ^ N * x ^ N ≤
              (4 * σ ^ 2) ^ N * ((Nat.factorial N : ℝ) * Real.exp x) :=
            mul_le_mul_of_nonneg_left hExpN
              (pow_nonneg (by positivity : 0 ≤ 4 * σ ^ 2) N)
          _ = ((4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ)) * Real.exp x := by
            ring
      have hsum : 1 + |t| ^ (2 * N) ≤
          (1 + (4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ)) * Real.exp x := by
        have hstep : 1 + |t| ^ (2 * N) ≤
            1 + ((4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ)) * Real.exp x := by
          linarith
        calc
          1 + |t| ^ (2 * N) ≤
              1 + ((4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ)) * Real.exp x := hstep
          _ ≤ (1 + (4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ)) * Real.exp x := by
            nlinarith [hexp_one, hcoef_nonneg, Real.exp_pos x]
      calc
        (1 + |t / σ|) ^ N ≤ c1 ^ N * (1 + |t|) ^ N := hpowA
        _ ≤ c1 ^ N * ((2 : ℝ) ^ N * (1 + |t| ^ (2 * N))) :=
          mul_le_mul_of_nonneg_left hB (pow_nonneg hc1 N)
        _ = c1 ^ N * (2 : ℝ) ^ N * (1 + |t| ^ (2 * N)) := by ring
        _ ≤ c1 ^ N * (2 : ℝ) ^ N *
            ((1 + (4 * σ ^ 2) ^ N * (Nat.factorial N : ℝ)) * Real.exp x) := by
          exact mul_le_mul_of_nonneg_left hsum
            (mul_nonneg (pow_nonneg hc1 N) (pow_nonneg (by positivity) N))
        _ = C * Real.exp (t ^ 2 / (4 * σ ^ 2)) := by
          dsimp [C, x]
          ring
    have hb : (0 : ℝ) < 1 / (4 * σ ^ 2) := by positivity
    have hdom_int : Integrable (fun t : ℝ =>
        ((σ * Real.sqrt (2 * Real.pi))⁻¹ * C) *
          Real.exp (-(t ^ 2 / (4 * σ ^ 2)))) (volume : Measure ℝ) := by
      have hg := (integrable_exp_neg_mul_sq hb).const_mul
        ((σ * Real.sqrt (2 * Real.pi))⁻¹ * C)
      convert hg using 1 with t
      congr 1
      ring_nf
    have hfm : AEStronglyMeasurable (fun t : ℝ =>
        (1 + |t / σ|) ^ N * k t) (volume : Measure ℝ) := by
      dsimp [k]
      measurability
    refine hdom_int.mono' hfm (Filter.Eventually.of_forall ?_)
    intro t
    have hfirst_nonneg : 0 ≤ (1 + |t / σ|) ^ N := by positivity
    have hkpos : 0 < k t := by dsimp [k]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfirst_nonneg, abs_of_pos hkpos]
    calc
      (1 + |t / σ|) ^ N * k t ≤
          (C * Real.exp (t ^ 2 / (4 * σ ^ 2))) * k t :=
        mul_le_mul_of_nonneg_right (hpoint t) (le_of_lt hkpos)
      _ = ((σ * Real.sqrt (2 * Real.pi))⁻¹ * C) *
            Real.exp (-(t ^ 2 / (4 * σ ^ 2))) := by
        dsimp [k]
        have hexp : Real.exp (t ^ 2 / (4 * σ ^ 2)) *
              Real.exp (-(t ^ 2 / (2 * σ ^ 2))) =
            Real.exp (-(t ^ 2 / (4 * σ ^ 2))) := by
          rw [← Real.exp_add]
          congr 1
          ring_nf
        calc
          C * Real.exp (t ^ 2 / (4 * σ ^ 2)) *
              ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
                Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) =
              (σ * Real.sqrt (2 * Real.pi))⁻¹ * C *
                (Real.exp (t ^ 2 / (4 * σ ^ 2)) *
                  Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) := by ring
          _ = ((σ * Real.sqrt (2 * Real.pi))⁻¹ * C) *
                Real.exp (-(t ^ 2 / (4 * σ ^ 2))) := by rw [hexp]
  have hQuarter_int : ∀ N : ℕ, Integrable (fun t : ℝ =>
      (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        ((1 + |t / σ|) ^ N * Real.exp (-(t ^ 2 / (4 * σ ^ 2)))))
      (volume : Measure ℝ) := by
    intro N
    let c : ℝ := (σ * Real.sqrt (2 * Real.pi))⁻¹
    let s : ℝ := Real.sqrt 2
    have hspos : 0 < s := by dsimp [s]; exact Real.sqrt_pos.mpr (by norm_num)
    have hcpos : 0 < c := by dsimp [c]; positivity
    have hs_sq : s ^ 2 = 2 := by
      dsimp [s]
      rw [Real.sq_sqrt]
      norm_num
    have hs_ge_one : 1 ≤ s := by nlinarith [hspos, hs_sq]
    have hscaled0 := (hPolyGaussian_int N).comp_mul_left' (R := 1 / s) (by positivity)
    have hscaled : Integrable (fun t : ℝ =>
        c * ((1 + |t / (s * σ)|) ^ N *
          Real.exp (-(t ^ 2 / (4 * σ ^ 2))))) (volume : Measure ℝ) := by
      have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by
        rw [Real.sq_sqrt]
        norm_num
      have hs_inv_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, hs2]
      have hfun : (fun t : ℝ =>
          c * ((1 + |t / (s * σ)|) ^ N *
            Real.exp (-(t ^ 2 / (4 * σ ^ 2))))) =
          (fun t : ℝ => (1 + |1 / s * t / σ|) ^ N * k (1 / s * t)) := by
        funext t
        simp only [k, c, s]
        have harg : ((1 / Real.sqrt 2) * t) / σ =
            t / (Real.sqrt 2 * σ) := by
          field_simp [ne_of_gt hσ, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        have hexp_arg : ((1 / Real.sqrt 2) * t) ^ 2 / (2 * σ ^ 2) =
            t ^ 2 / (4 * σ ^ 2) := by
          rw [mul_pow, hs_inv_sq]
          ring_nf
        rw [harg, hexp_arg]
        ring
      rw [hfun]
      exact hscaled0
    have hb : Integrable (fun t : ℝ =>
        s ^ N * (c * ((1 + |t / (s * σ)|) ^ N *
          Real.exp (-(t ^ 2 / (4 * σ ^ 2)))))) (volume : Measure ℝ) :=
      hscaled.const_mul (s ^ N)
    have hmeas : AEStronglyMeasurable (fun t : ℝ =>
        c * ((1 + |t / σ|) ^ N * Real.exp (-(t ^ 2 / (4 * σ ^ 2)))))
        (volume : Measure ℝ) := by
      show AEStronglyMeasurable (fun t : ℝ =>
        (σ * Real.sqrt (2 * Real.pi))⁻¹ *
          ((1 + |t / σ|) ^ N * Real.exp (-(t ^ 2 / (4 * σ ^ 2)))))
        (volume : Measure ℝ)
      have hcont : Continuous (fun t : ℝ =>
          (σ * Real.sqrt (2 * Real.pi))⁻¹ *
            ((1 + |t / σ|) ^ N * Real.exp (-(t ^ 2 / (4 * σ ^ 2))))) := by
        continuity
      exact hcont.aestronglyMeasurable
    refine hb.mono' hmeas (Filter.Eventually.of_forall ?_)
    intro t
    have htnorm : |t / (s * σ)| = |t / σ| / s := by
      rw [abs_div, abs_of_pos (mul_pos hspos hσ), abs_div, abs_of_pos hσ]
      field_simp [ne_of_gt hσ, ne_of_gt hspos]
    have hb1 : 1 + |t / σ| ≤ s * (1 + |t / (s * σ)|) := by
      rw [htnorm]
      have hdist : s * (1 + |t / σ| / s) = s + |t / σ| := by
        field_simp [ne_of_gt hspos]
      rw [hdist]
      linarith
    have hpowle : (1 + |t / σ|) ^ N ≤
        s ^ N * (1 + |t / (s * σ)|) ^ N := by
      have h := pow_le_pow_left₀ (by positivity) hb1 N
      simpa [mul_pow] using h
    have hnonneg : 0 ≤ c * ((1 + |t / σ|) ^ N *
        Real.exp (-(t ^ 2 / (4 * σ ^ 2)))) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      c * ((1 + |t / σ|) ^ N *
          Real.exp (-(t ^ 2 / (4 * σ ^ 2)))) ≤
          c * ((s ^ N * (1 + |t / (s * σ)|) ^ N) *
            Real.exp (-(t ^ 2 / (4 * σ ^ 2)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpowle (le_of_lt (Real.exp_pos _)))
          (le_of_lt hcpos)
      _ = s ^ N * (c * ((1 + |t / (s * σ)|) ^ N *
            Real.exp (-(t ^ 2 / (4 * σ ^ 2))))) := by ring
  have hHermite_int : ∀ r : ℕ, Integrable (fun t : ℝ =>
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r (t / σ) * k t)
      (volume : Measure ℝ) := by
    intro r
    obtain ⟨C, hC, hb⟩ := hHermite_bound r
    have hHcont : Continuous (fun x : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_hermite_eval r x).continuousAt
    have hkcont : Continuous k := by
      dsimp [k]
      continuity
    have hfm : AEStronglyMeasurable (fun t : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r (t / σ) * k t)
        (volume : Measure ℝ) :=
      ((hHcont.comp (continuous_id.div_const σ)).mul hkcont).aestronglyMeasurable
    have hbound : Integrable (fun t : ℝ =>
        C * ((1 + |t / σ|) ^ (r + 1) * k t)) (volume : Measure ℝ) :=
      (hPolyGaussian_int (r + 1)).const_mul C
    refine hbound.mono' hfm (Filter.Eventually.of_forall ?_)
    intro t
    have hkpos : 0 < k t := by dsimp [k]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hkpos]
    calc
      |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r (t / σ)| * k t ≤
          (C * (1 + |t / σ|) ^ (r + 1)) * k t :=
        mul_le_mul_of_nonneg_right (hb (t / σ)) (le_of_lt hkpos)
      _ = C * ((1 + |t / σ|) ^ (r + 1) * k t) := by ring
  have hHrec : ∀ (r : ℕ) (z : ℝ),
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) z =
        z * Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r z -
          (Polynomial.aeval z) (Polynomial.derivative (Polynomial.hermite r)) := by
    intro r z
    simp only [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval]
    rw [Polynomial.hermite_succ r]
    simp only [map_sub, map_mul, Polynomial.aeval_X]
  have hk_deriv : ∀ t : ℝ, HasDerivAt k (-(t / σ ^ 2) * k t) t := by
    intro t
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hq : HasDerivAt (fun x : ℝ => -(x ^ 2 / (2 * σ ^ 2)))
        (-(t / σ ^ 2)) t := by
      have hdiv := hsq.div_const (2 * σ ^ 2)
      have hneg := hdiv.neg
      convert hneg using 1
      field_simp [ne_of_gt hσ]
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / (2 * σ ^ 2))))
        (Real.exp (-(t ^ 2 / (2 * σ ^ 2))) * (-(t / σ ^ 2))) t :=
      (Real.hasDerivAt_exp _).comp t hq
    have hscale := hexp.const_mul (σ * Real.sqrt (2 * Real.pi))⁻¹
    dsimp [k]
    convert hscale using 1
    ring
  have hf_deriv : ∀ (r : ℕ) (t : ℝ),
      HasDerivAt (fun x : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r (x / σ) * k x)
        (-(1 / σ) *
          (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (r + 1) (t / σ) *
            k t)) t := by
    intro r t
    have hz : HasDerivAt (fun x : ℝ => x / σ) (1 / σ) t := by
      simpa using (hasDerivAt_id t).div_const σ
    have hHcomp := (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_hermite_eval r
        (t / σ)).comp t hz
    have hH : HasDerivAt (fun x : ℝ =>
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r (x / σ))
        ((Polynomial.aeval (t / σ)) (Polynomial.derivative (Polynomial.hermite r)) *
          (1 / σ)) t := by
      simpa [Function.comp_def] using hHcomp
    have hprod := hH.mul (hk_deriv t)
    convert hprod using 1
    rw [hHrec r (t / σ)]
    field_simp [ne_of_gt hσ]
    ring
  have hIntegrable_mul_bdd : ∀ (g : (Fin d → ℝ) → ℝ),
      Integrable g (volume : Measure (Fin d → ℝ)) →
      Integrable (fun u : Fin d → ℝ => h u * g u)
        (volume : Measure (Fin d → ℝ)) := by
    intro g hg
    have hbound : Integrable (fun u : Fin d → ℝ => M * |g u|)
        (volume : Measure (Fin d → ℝ)) := by
      simpa only [Real.norm_eq_abs] using hg.norm.const_mul M
    have hfm : AEStronglyMeasurable (fun u : Fin d → ℝ => h u * g u)
        (volume : Measure (Fin d → ℝ)) :=
      hmeas.aestronglyMeasurable.mul hg.aestronglyMeasurable
    refine hbound.mono' hfm (Filter.Eventually.of_forall ?_)
    intro u
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM u) (abs_nonneg _)
  have hQ_int : ∀ α : Fin d → ℕ,
      Integrable (fun v : Fin d → ℝ =>
        multiHermite α (fun j : Fin d => v j / σ) * K v)
        (volume : Measure (Fin d → ℝ)) := by
    intro α
    rw [MeasureTheory.volume_pi]
    have hfun : (fun v : Fin d → ℝ =>
        multiHermite α (fun j : Fin d => v j / σ) * K v) =
        fun v : Fin d → ℝ => ∏ j : Fin d,
          (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval (α j) (v j / σ) *
            k (v j)) := by
      funext v
      simp [multiHermite, K, Finset.prod_mul_distrib]
    rw [hfun]
    exact MeasureTheory.Integrable.fintype_prod
      (fun j : Fin d => hHermite_int (α j))
  let cnt : List (Fin d) → Fin d → ℕ := fun l j => l.count j
  let fac : ℕ → Fin d → (Fin d → ℝ) → ℝ := fun r j v =>
    Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r (v j / σ) * k (v j)
  let Qf : List (Fin d) → (Fin d → ℝ) → ℝ := fun l v =>
    multiHermite (cnt l) (fun j : Fin d => v j / σ) * K v
  let scf : List (Fin d) → ℝ := fun l => (-1 : ℝ) ^ l.length * (σ ^ l.length)⁻¹
  let Gf : List (Fin d) → (Fin d → ℝ) → ℝ := fun l v => scf l * Qf l v
  let Fl : List (Fin d) → (Fin d → ℝ) → ℝ := fun l x =>
    ∫ u : Fin d → ℝ, h u * Gf l (x - u) ∂(volume : Measure (Fin d → ℝ))
  have hcnt_append : ∀ (l : List (Fin d)) (p j : Fin d),
      cnt (l ++ [p]) j = cnt l j + (if j = p then 1 else 0) := by
    intro l p j
    dsimp [cnt]
    rw [List.count_append]
    by_cases h : j = p
    · subst h
      simp [List.count]
    · have hpj : p ≠ j := fun hp => h hp.symm
      simp [List.count, h, hpj]
  have hQf_eq : ∀ (l : List (Fin d)) (v : Fin d → ℝ),
      Qf l v = ∏ j : Fin d, fac (cnt l j) j v := by
    intro l v
    simp [Qf, fac, multiHermite, K, Finset.prod_mul_distrib]
  have hQf_int : ∀ l : List (Fin d),
      Integrable (Qf l) (volume : Measure (Fin d → ℝ)) := by
    intro l
    exact hQ_int (cnt l)
  have hsc_append : ∀ (l : List (Fin d)) (p : Fin d),
      scf (l ++ [p]) = scf l * (-(1 / σ)) := by
    intro l p
    dsimp [scf]
    rw [List.length_append, List.length_singleton]
    simp only [pow_succ]
    field_simp [ne_of_gt hσ]
  let prj : Fin d → ((Fin d → ℝ) →L[ℝ] ℝ) :=
    fun p => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) p
  have hfac_deriv : ∀ (l : List (Fin d)) (p : Fin d) (v : Fin d → ℝ),
      HasFDerivAt (fun w : Fin d → ℝ => fac (cnt l p) p w)
        ((-(1 / σ) * fac (cnt l p + 1) p v) • prj p) v := by
    intro l p v
    have hf := (hf_deriv (cnt l p) (v p)).hasFDerivAt
    have hproj := ContinuousLinearMap.hasFDerivAt (prj p) (x := v)
    have hcomp := hf.comp v hproj
    convert hcomp using 1
    ext w
    simp [prj, fac, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring
  have hQf_deriv : ∀ (l : List (Fin d)) (v : Fin d → ℝ),
      HasFDerivAt (Qf l)
        (∑ p : Fin d,
          (-(1 / σ) * Qf (l ++ [p]) v) • prj p) v := by
    intro l v
    have hQsucc : ∀ p : Fin d,
        Qf (l ++ [p]) v = fac (cnt l p + 1) p v *
          (∏ j ∈ Finset.univ.erase p, fac (cnt l j) j v) := by
      intro p
      rw [hQf_eq (l ++ [p]) v]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin d => fac (cnt (l ++ [p]) j) j v) (a := p) (Finset.mem_univ p)]
      congr 1
      · rw [hcnt_append l p p]
        simp
      · apply Finset.prod_congr rfl
        intro j hj
        have hjne : j ≠ p := (Finset.mem_erase.mp hj).1
        rw [hcnt_append l p j]
        simp [hjne]
    have hprod0 := HasFDerivAt.finset_prod (u := Finset.univ)
      (g := fun j : Fin d => fun w : Fin d → ℝ => fac (cnt l j) j w)
      (g' := fun j : Fin d =>
        (-(1 / σ) * fac (cnt l j + 1) j v) • prj j)
      (fun j _ => hfac_deriv l j v)
    have hfn : Qf l =
        (fun w : Fin d → ℝ => ∏ j ∈ Finset.univ, fac (cnt l j) j w) := by
      funext w
      rw [hQf_eq l w]
    have hder : (∑ p ∈ Finset.univ,
        (∏ j ∈ Finset.univ.erase p, fac (cnt l j) j v) •
          ((-(1 / σ) * fac (cnt l p + 1) p v) • prj p)) =
        ∑ p : Fin d,
          (-(1 / σ) * Qf (l ++ [p]) v) • prj p := by
      apply Finset.sum_congr rfl
      intro p hp
      ext w
      simp only [ContinuousLinearMap.smul_apply]
      change (∏ j ∈ Finset.univ.erase p, fac (cnt l j) j v) *
          ((-(1 / σ) * fac (cnt l p + 1) p v) * w p) =
        (-(1 / σ) * Qf (l ++ [p]) v) * w p
      rw [hQsucc p]
      ring
    rw [hfn, ← hder]
    simpa using hprod0
  have hGf_deriv : ∀ (l : List (Fin d)) (v : Fin d → ℝ),
      HasFDerivAt (Gf l)
        (∑ p : Fin d, Gf (l ++ [p]) v • prj p) v := by
    intro l v
    have h := (hQf_deriv l v).const_mul (scf l)
    convert h using 1
    ext w
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [Gf]
    rw [hsc_append l p]
    ring
  let fN : ℕ → ℝ → ℝ := fun N t =>
    (σ * Real.sqrt (2 * Real.pi))⁻¹ *
      ((1 + |t / σ|) ^ N * Real.exp (-(t ^ 2 / (4 * σ ^ 2))))
  have hfN_int : ∀ N : ℕ, Integrable (fN N) (volume : Measure ℝ) := by
    intro N
    exact hQuarter_int N
  have hProd_int : ∀ (Nf : Fin d → ℕ) (x₀ : Fin d → ℝ),
      Integrable (fun u : Fin d → ℝ =>
        ∏ j : Fin d, fN (Nf j) (x₀ j - u j))
        (volume : Measure (Fin d → ℝ)) := by
    intro Nf x₀
    have hbase : Integrable (fun w : Fin d → ℝ =>
        ∏ j : Fin d, fN (Nf j) (w j))
        (volume : Measure (Fin d → ℝ)) := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod
        (fun j : Fin d => hfN_int (Nf j))
    have hneg : Integrable (fun v : Fin d → ℝ =>
        ∏ j : Fin d, fN (Nf j) ((-v) j))
        (volume : Measure (Fin d → ℝ)) := hbase.comp_neg
    have htrans := hneg.comp_sub_right x₀
    refine htrans.congr (Filter.Eventually.of_forall ?_)
    intro u
    dsimp only
    change (∏ j : Fin d, fN (Nf j) ((-(u - x₀)) j)) =
      ∏ j : Fin d, fN (Nf j) (x₀ j - u j)
    have hu : -(u - x₀) = x₀ - u := by ext j; simp
    rw [hu]
    simp only [Pi.sub_apply]
  let D : ℝ := 1 + ∑ p : Fin d, ‖prj p‖
  have hD1 : 1 ≤ D := by
    dsimp [D]
    have hsum : 0 ≤ ∑ p : Fin d, ‖prj p‖ :=
      Finset.sum_nonneg (fun p hp => norm_nonneg _)
    linarith
  have hDpos : 0 < D := lt_of_lt_of_le one_pos hD1
  let cσ : ℝ := 1 + D / σ
  have hcσ1 : 1 ≤ cσ := by
    dsimp [cσ]
    have h : 0 ≤ D / σ := by positivity
    linarith
  have hcσ0 : 0 ≤ cσ := le_trans zero_le_one hcσ1
  let E0 : ℝ := Real.exp (D ^ 2 / (2 * σ ^ 2))
  have hE0pos : 0 < E0 := Real.exp_pos _
  have hGf_local_bound : ∀ (L : List (Fin d)) (x₀ : Fin d → ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ,
        (∀ j : Fin d, |x j - x₀ j| ≤ D) → ∀ u : Fin d → ℝ,
          |Gf L (x - u)| ≤ C *
            (∏ j : Fin d, fN (cnt L j + 1) (x₀ j - u j)) := by
    intro L x₀
    let CL : Fin d → ℝ := fun j =>
      Classical.choose (hHermite_bound (cnt L j))
    have hCL0 : ∀ j : Fin d, 0 ≤ CL j := fun j =>
      (Classical.choose_spec (hHermite_bound (cnt L j))).1
    have hCLb : ∀ (j : Fin d) (z : ℝ),
        |Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval
            (cnt L j) z| ≤ CL j * (1 + |z|) ^ (cnt L j + 1) := fun j z =>
      (Classical.choose_spec (hHermite_bound (cnt L j))).2 z
    let Kconst : ℝ := ∏ j : Fin d,
      (CL j * cσ ^ (cnt L j + 1) * E0)
    let C : ℝ := |scf L| * Kconst
    have hC0 : 0 ≤ C := by
      dsimp [C, Kconst]
      have hK : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ CL j * cσ ^ (cnt L j + 1) * E0 := by
        intro j hj
        exact mul_nonneg (mul_nonneg (hCL0 j)
          (pow_nonneg hcσ0 _)) (le_of_lt hE0pos)
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg hK)
    refine ⟨C, hC0, ?_⟩
    intro x hx u
    have hfacloc : ∀ j : Fin d,
        (1 + |(x - u) j / σ|) ^ (cnt L j + 1) * k ((x - u) j) ≤
          cσ ^ (cnt L j + 1) * E0 * fN (cnt L j + 1) (x₀ j - u j) := by
      intro j
      set v : ℝ := (x - u) j
      set z : ℝ := x₀ j - u j
      set δ : ℝ := x j - x₀ j
      have hvz : v = z + δ := by
        dsimp [v, z, δ]
        ring
      have hδ : |δ| ≤ D := hx j
      have hpoly : 1 + |v / σ| ≤ cσ * (1 + |z / σ|) := by
        have hav : |v| ≤ |z| + D := by
          rw [hvz]
          calc
            |z + δ| ≤ |z| + |δ| := abs_add_le z δ
            _ ≤ |z| + D := by simpa [add_comm] using add_le_add_left hδ |z|
        simp only [abs_div, abs_of_pos hσ]
        have hdiv : |v| / σ ≤ (|z| + D) / σ :=
          div_le_div_of_nonneg_right hav (le_of_lt hσ)
        calc
          1 + |v| / σ ≤ 1 + (|z| + D) / σ := by linarith
          _ = cσ + |z| / σ := by dsimp [cσ]; ring
          _ ≤ cσ * (1 + |z| / σ) := by
            have hu0 : 0 ≤ |z| / σ := by positivity
            have hc1 : 0 ≤ cσ - 1 := by linarith
            nlinarith [mul_nonneg hc1 hu0]
      have hexp : Real.exp (-(v ^ 2 / (2 * σ ^ 2))) ≤
          E0 * Real.exp (-(z ^ 2 / (4 * σ ^ 2))) := by
        have hδsq : δ ^ 2 ≤ D ^ 2 := by
          have h1 : 0 ≤ D - |δ| := by linarith
          have h2 : 0 ≤ D + |δ| := by linarith [hDpos, abs_nonneg δ]
          have hmul : 0 ≤ (D - |δ|) * (D + |δ|) := mul_nonneg h1 h2
          nlinarith [sq_abs δ]
        have hv_sq : v ^ 2 ≥ z ^ 2 / 2 - D ^ 2 := by
          rw [hvz]
          nlinarith [sq_nonneg (z + 2 * δ), hδsq]
        have hexp_arg : -(v ^ 2 / (2 * σ ^ 2)) ≤
            D ^ 2 / (2 * σ ^ 2) + (-(z ^ 2 / (4 * σ ^ 2))) := by
          have hnum : 0 ≤ 2 * v ^ 2 + 2 * D ^ 2 - z ^ 2 := by nlinarith
          have hdiv : 0 ≤ (2 * v ^ 2 + 2 * D ^ 2 - z ^ 2) / (4 * σ ^ 2) :=
            div_nonneg hnum (by positivity)
          have heq : D ^ 2 / (2 * σ ^ 2) + (-(z ^ 2 / (4 * σ ^ 2))) -
                (-(v ^ 2 / (2 * σ ^ 2))) =
              (2 * v ^ 2 + 2 * D ^ 2 - z ^ 2) / (4 * σ ^ 2) := by
            field_simp [ne_of_gt hσ]
            ring
          linarith
        simpa [E0, Real.exp_add] using (Real.exp_le_exp.mpr hexp_arg)
      have hpow := pow_le_pow_left₀ (by positivity) hpoly (cnt L j + 1)
      rw [mul_pow] at hpow
      have hkpos : 0 < k v := by dsimp [k]; positivity
      have hk_bound : k v ≤ (σ * Real.sqrt (2 * Real.pi))⁻¹ *
          (E0 * Real.exp (-(z ^ 2 / (4 * σ ^ 2)))) := by
        dsimp [k]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      calc
        (1 + |v / σ|) ^ (cnt L j + 1) * k ((x - u) j)
            = (1 + |v / σ|) ^ (cnt L j + 1) * k v := rfl
        _ ≤ (cσ ^ (cnt L j + 1) *
              (1 + |z / σ|) ^ (cnt L j + 1)) * k v :=
            mul_le_mul_of_nonneg_right hpow (le_of_lt hkpos)
        _ ≤ (cσ ^ (cnt L j + 1) *
              (1 + |z / σ|) ^ (cnt L j + 1)) *
              ((σ * Real.sqrt (2 * Real.pi))⁻¹ *
                (E0 * Real.exp (-(z ^ 2 / (4 * σ ^ 2))))) := by
            exact mul_le_mul_of_nonneg_left hk_bound
              (mul_nonneg (pow_nonneg hcσ0 _) (by positivity))
        _ = cσ ^ (cnt L j + 1) * E0 *
              fN (cnt L j + 1) (x₀ j - u j) := by
            dsimp [fN, z]
            ring
    have hfacabs : ∀ j : Fin d,
        |fac (cnt L j) j (x - u)| ≤
          CL j * ((1 + |(x - u) j / σ|) ^ (cnt L j + 1) * k ((x - u) j)) := by
      intro j
      have hkpos : 0 < k (x j - u j) := by dsimp [k]; positivity
      dsimp [fac]
      rw [abs_mul, abs_of_pos hkpos]
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right (hCLb j ((x j - u j) / σ)) (le_of_lt hkpos)
    have hQabs : |Qf L (x - u)| =
        ∏ j : Fin d, |fac (cnt L j) j (x - u)| := by
      rw [hQf_eq]
      rw [Finset.abs_prod]
    calc
      |Gf L (x - u)| = |scf L| * |Qf L (x - u)| := by
        dsimp [Gf]
        rw [abs_mul]
      _ = |scf L| * ∏ j : Fin d, |fac (cnt L j) j (x - u)| := by
        rw [hQabs]
      _ ≤ |scf L| * ∏ j : Fin d,
            (CL j * ((1 + |(x - u) j / σ|) ^ (cnt L j + 1) * k ((x - u) j))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Finset.prod_le_prod (fun j hj => abs_nonneg _)
          (fun j hj => hfacabs j)
      _ ≤ |scf L| * ∏ j : Fin d,
            (CL j * (cσ ^ (cnt L j + 1) * E0 *
              fN (cnt L j + 1) (x₀ j - u j))) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply Finset.prod_le_prod
        · intro j hj
          exact mul_nonneg (hCL0 j) (by positivity)
        · intro j hj
          exact mul_le_mul_of_nonneg_left (hfacloc j) (hCL0 j)
      _ = |scf L| * ((∏ j : Fin d,
            (CL j * cσ ^ (cnt L j + 1) * E0)) *
            ∏ j : Fin d, fN (cnt L j + 1) (x₀ j - u j)) := by
        congr 1
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j hj
        ring
      _ = C * ∏ j : Fin d, fN (cnt L j + 1) (x₀ j - u j) := by
        dsimp [C, Kconst]
        ring
  have hFl_deriv : ∀ (l : List (Fin d)) (x₀ : Fin d → ℝ),
      HasFDerivAt (Fl l)
        (∑ p : Fin d, Fl (l ++ [p]) x₀ • prj p) x₀ := by
    intro l x₀
    have hGf_cont : ∀ m : List (Fin d), Continuous (Gf m) := by
      intro m
      exact (show Differentiable ℝ (Gf m) from
        fun v => (hGf_deriv m v).differentiableAt).continuous
    have hGf_shift_int : ∀ m : List (Fin d),
        Integrable (fun u : Fin d → ℝ => Gf m (x₀ - u)) volume := by
      intro m
      obtain ⟨C, hC0, hb⟩ := hGf_local_bound m x₀
      have hbound := (hProd_int (fun j : Fin d => cnt m j + 1) x₀).const_mul C
      have hmeas_shift : AEStronglyMeasurable
          (fun u : Fin d → ℝ => Gf m (x₀ - u))
          (volume : Measure (Fin d → ℝ)) :=
        ((hGf_cont m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      refine hbound.mono' hmeas_shift (Filter.Eventually.of_forall ?_)
      intro u
      have hz : ∀ j : Fin d, |x₀ j - x₀ j| ≤ D := fun j => by simp [hDpos.le]
      simpa only [Real.norm_eq_abs] using hb x₀ hz u
    have hFint : ∀ m : List (Fin d),
        Integrable (fun u : Fin d → ℝ => h u * Gf m (x₀ - u)) volume :=
      fun m => hIntegrable_mul_bdd (fun u => Gf m (x₀ - u)) (hGf_shift_int m)
    let Cp : Fin d → ℝ := fun p =>
      Classical.choose (hGf_local_bound (l ++ [p]) x₀)
    have hCp0 : ∀ p : Fin d, 0 ≤ Cp p := fun p =>
      (Classical.choose_spec (hGf_local_bound (l ++ [p]) x₀)).1
    have hCp_bound : ∀ (p : Fin d) (x : Fin d → ℝ),
        (∀ j : Fin d, |x j - x₀ j| ≤ D) → ∀ u : Fin d → ℝ,
          |Gf (l ++ [p]) (x - u)| ≤
            Cp p * (∏ j : Fin d, fN (cnt (l ++ [p]) j + 1) (x₀ j - u j)) := by
      intro p x hx u
      exact (Classical.choose_spec (hGf_local_bound (l ++ [p]) x₀)).2 x hx u
    let Gp : Fin d → (Fin d → ℝ) → ℝ := fun p u =>
      ∏ j : Fin d, fN (cnt (l ++ [p]) j + 1) (x₀ j - u j)
    let Bfun : (Fin d → ℝ) → ℝ := fun a =>
      ∑ p : Fin d, M * Cp p * ‖prj p‖ * Gp p a
    have hBfun_int : Integrable Bfun volume := by
      have hterm : ∀ p ∈ (Finset.univ : Finset (Fin d)),
          Integrable (fun a : Fin d → ℝ => M * Cp p * ‖prj p‖ * Gp p a)
            volume := by
        intro p hp
        exact (hProd_int (fun j : Fin d => cnt (l ++ [p]) j + 1) x₀).const_mul
          (M * Cp p * ‖prj p‖)
      exact MeasureTheory.integrable_finset_sum Finset.univ hterm
    let D0 : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun v =>
      ∑ p : Fin d, Gf (l ++ [p]) v • prj p
    let F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun x u => h u * Gf l (x - u)
    let F' : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ :=
      fun x u => h u • D0 (x - u)
    have hball_nhds : Metric.ball x₀ (1 : ℝ) ∈ nhds x₀ :=
      Metric.ball_mem_nhds x₀ zero_lt_one
    have hF_aesm : ∀ᶠ x in nhds x₀, AEStronglyMeasurable (F x) volume := by
      refine Filter.Eventually.of_forall ?_
      intro x
      dsimp [F]
      exact hmeas.aestronglyMeasurable.mul
        ((hGf_cont l).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hF0_int : Integrable (F x₀) volume := by
      dsimp [F]
      exact hFint l
    have hD0_cont : Continuous D0 := by
      dsimp [D0]
      apply continuous_finset_sum
      intro p hp
      exact (hGf_cont (l ++ [p])).smul continuous_const
    have hF'_aesm : AEStronglyMeasurable (F' x₀) volume := by
      have hcont : Continuous (fun u : Fin d → ℝ => D0 (x₀ - u)) :=
        hD0_cont.comp (continuous_const.sub continuous_id)
      exact hmeas.aestronglyMeasurable.smul hcont.aestronglyMeasurable
    have hderiv_ae : ∀ᵐ a ∂(volume : Measure (Fin d → ℝ)),
        ∀ x ∈ Metric.ball x₀ (1 : ℝ), HasFDerivAt (fun x => F x a) (F' x a) x := by
      refine Filter.Eventually.of_forall ?_
      intro a x hx
      have hsub : HasFDerivAt (fun y : Fin d → ℝ => y - a)
          (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x := by
        have hid : HasFDerivAt (fun y : Fin d → ℝ => y)
            (ContinuousLinearMap.id ℝ (Fin d → ℝ)) x := hasFDerivAt_id x
        simpa using hid.sub_const a
      have hcomp := (hGf_deriv l (x - a)).comp x hsub
      have hmul := hcomp.const_mul (h a)
      dsimp [F, F', D0]
      simpa using hmul
    have hbound_ae : ∀ᵐ a ∂(volume : Measure (Fin d → ℝ)),
        ∀ x ∈ Metric.ball x₀ (1 : ℝ), ‖F' x a‖ ≤ Bfun a := by
      refine Filter.Eventually.of_forall ?_
      intro a x hx
      have hxnorm : ‖x - x₀‖ ≤ 1 := by
        have hlt : dist x x₀ < 1 := by simpa [Metric.mem_ball] using hx
        simpa [dist_eq_norm] using hlt.le
      have hxD : ∀ j : Fin d, |x j - x₀ j| ≤ D := by
        intro j
        have hnormj : ‖prj j‖ ≤ ∑ p : Fin d, ‖prj p‖ :=
          Finset.single_le_sum (fun p hp => norm_nonneg (prj p))
            (Finset.mem_univ j)
        have hsum0 : 0 ≤ ∑ p : Fin d, ‖prj p‖ :=
          Finset.sum_nonneg (fun p hp => norm_nonneg (prj p))
        have h1 : |x j - x₀ j| = ‖prj j (x - x₀)‖ := by
          simp [prj, Real.norm_eq_abs]
        rw [h1]
        calc
          ‖prj j (x - x₀)‖ ≤ ‖prj j‖ * ‖x - x₀‖ := (prj j).le_opNorm (x - x₀)
          _ ≤ (∑ p : Fin d, ‖prj p‖) * 1 := by
            exact mul_le_mul hnormj hxnorm (norm_nonneg _) hsum0
          _ ≤ D := by dsimp [D]; linarith
      calc
        ‖F' x a‖ = |h a| * ‖D0 (x - a)‖ := by
          dsimp [F']
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ M * ‖D0 (x - a)‖ :=
          mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)
        _ ≤ M * (∑ p : Fin d, ‖Gf (l ++ [p]) (x - a) • prj p‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hM0
        _ ≤ M * (∑ p : Fin d, |Gf (l ++ [p]) (x - a)| * ‖prj p‖) := by
          apply mul_le_mul_of_nonneg_left _ hM0
          apply Finset.sum_le_sum
          intro p hp
          rw [norm_smul, Real.norm_eq_abs]
        _ = ∑ p : Fin d, M * (|Gf (l ++ [p]) (x - a)| * ‖prj p‖) := by
          rw [Finset.mul_sum]
        _ ≤ ∑ p : Fin d, M * Cp p * ‖prj p‖ * Gp p a := by
          apply Finset.sum_le_sum
          intro p hp
          have hg := hCp_bound p x hxD a
          calc
            M * (|Gf (l ++ [p]) (x - a)| * ‖prj p‖)
                ≤ M * ((Cp p * Gp p a) * ‖prj p‖) := by
              apply mul_le_mul_of_nonneg_left _ hM0
              exact mul_le_mul_of_nonneg_right hg (norm_nonneg (prj p))
            _ = M * Cp p * ‖prj p‖ * Gp p a := by ring
        _ = Bfun a := by rfl
    have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure (Fin d → ℝ)))
      (F := F) (x₀ := x₀) (bound := Bfun) (s := Metric.ball x₀ (1 : ℝ))
      (F' := F') hball_nhds hF_aesm hF0_int hF'_aesm hbound_ae hBfun_int hderiv_ae
    have hF'_point : ∀ u : Fin d → ℝ, F' x₀ u =
        ∑ p : Fin d, (h u * Gf (l ++ [p]) (x₀ - u)) • prj p := by
      intro u
      dsimp [F', D0]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [smul_smul]
    have hTerm_int : ∀ p : Fin d,
        Integrable (fun u : Fin d → ℝ =>
          (h u * Gf (l ++ [p]) (x₀ - u)) • prj p) volume := fun p =>
      (hFint (l ++ [p])).smul_const (prj p)
    have hint_eq : (∫ u : Fin d → ℝ, F' x₀ u ∂(volume : Measure (Fin d → ℝ))) =
        ∑ p : Fin d, Fl (l ++ [p]) x₀ • prj p := by
      calc
        (∫ u : Fin d → ℝ, F' x₀ u ∂(volume : Measure (Fin d → ℝ)))
            = ∫ u : Fin d → ℝ,
                ∑ p : Fin d, (h u * Gf (l ++ [p]) (x₀ - u)) • prj p
                ∂(volume : Measure (Fin d → ℝ)) := by
              exact MeasureTheory.integral_congr_ae
                (Filter.Eventually.of_forall hF'_point)
        _ = ∑ p : Fin d, ∫ u : Fin d → ℝ,
              (h u * Gf (l ++ [p]) (x₀ - u)) • prj p
              ∂(volume : Measure (Fin d → ℝ)) := by
              rw [MeasureTheory.integral_finset_sum]
              exact fun p hp => hTerm_int p
        _ = ∑ p : Fin d, Fl (l ++ [p]) x₀ • prj p := by
              apply Finset.sum_congr rfl
              intro p hp
              ext w
              rw [ContinuousLinearMap.integral_apply (hTerm_int p) w]
              simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
              rw [MeasureTheory.integral_mul_const]
    simpa [Fl, F, hint_eq] using hmain
  have hFl_coord : ∀ (l : List (Fin d)) (p : Fin d) (x : Fin d → ℝ),
      coordDeriv p (Fl l) x = Fl (l ++ [p]) x := by
    intro l p x
    dsimp [coordDeriv]
    rw [(hFl_deriv l x).fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · simp [prj, Pi.single_apply]
    · intro q hq hne
      simp [prj, Pi.single_apply, hne]
    · intro hp
      simp at hp
  have hIterAppend : ∀ (l : List (Fin d)) (p : Fin d)
      (f : (Fin d → ℝ) → ℝ),
      iterCoordDeriv (l ++ [p]) f = coordDeriv p (iterCoordDeriv l f) := by
    intro l
    induction l with
    | nil =>
      intro p f
      simp [iterCoordDeriv]
    | cons q rest ih =>
      intro p f
      exact ih p (coordDeriv q f)
  have hQnil : Qf [] = K := by
    funext v
    simp [Qf, cnt, multiHermite, hH0]
  let F0 : (Fin d → ℝ) → ℝ := fun y =>
    ∫ u : Fin d → ℝ, h u * K (y - u) ∂(volume : Measure (Fin d → ℝ))
  have hFl_nil : Fl [] = F0 := by
    funext x
    dsimp [Fl, F0, Gf, scf]
    simp only [List.length_nil, pow_zero, inv_one, one_mul]
    rw [hQnil]
  have hIter : ∀ l : List (Fin d), iterCoordDeriv l F0 = Fl l := by
    have hrev : ∀ m : List (Fin d),
        iterCoordDeriv m.reverse F0 = Fl m.reverse := by
      intro m
      induction m with
      | nil => simpa [iterCoordDeriv] using hFl_nil.symm
      | cons p m' ih =>
        have hrev_eq : (p :: m').reverse = m'.reverse ++ [p] := by simp
        rw [hrev_eq, hIterAppend, ih]
        funext x
        exact hFl_coord m'.reverse p x
    intro l
    simpa using hrev l.reverse
  have hcnt_mw : ∀ α : Fin d → ℕ, cnt (multiWord α) = α := by
    intro α
    funext j
    dsimp [cnt, multiWord]
    rw [List.count_flatMap]
    have hmap : (List.map
        (List.count j ∘ fun i : Fin d => List.replicate (α i) i)
        (List.finRange d)) =
        List.map (fun i : Fin d => if i = j then α i else 0) (List.finRange d) := by
      apply List.map_congr_left
      intro i hi
      dsimp [Function.comp_apply]
      rw [List.count_replicate]
      by_cases h : i = j
      · subst h
        simp
      · have hji : j ≠ i := fun hji => h hji.symm
        simp [h, hji]
    rw [hmap]
    rw [← List.sum_toFinset (fun i : Fin d => if i = j then α i else 0)
      (List.nodup_finRange d), List.toFinset_finRange]
    simp
  have hlen_mw : ∀ α : Fin d → ℕ,
      (multiWord α).length = multiOrder α := by
    intro α
    dsimp [multiOrder, multiWord]
    rw [List.length_flatMap]
    have hmap : (List.map
        (fun a : Fin d => (List.replicate (α a) a).length) (List.finRange d)) =
        List.map α (List.finRange d) := by
      apply List.map_congr_left
      intro i hi
      simp
    rw [hmap]
    rw [← List.sum_toFinset α (List.nodup_finRange d), List.toFinset_finRange]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact gaussian_convolution_bounded_measurable_analytic_bbe9b583
      d hd σ hσ h hmeas M hM0 hM
  · change ∀ y : Fin d → ℝ, Integrable (fun u : Fin d → ℝ => h u * K (y - u))
      (volume : Measure (Fin d → ℝ))
    intro y
    have h1 : Integrable (fun u : Fin d → ℝ => K (u - y))
        (volume : Measure (Fin d → ℝ)) := hK_int.comp_sub_right y
    have hKy : Integrable (fun u : Fin d → ℝ => K (y - u))
        (volume : Measure (Fin d → ℝ)) := by
      refine h1.congr (Filter.Eventually.of_forall ?_)
      intro u
      change K (u - y) = K (y - u)
      have hu : -(u - y) = y - u := by ext j; simp
      calc
        K (u - y) = K (-(u - y)) := (hK_even (u - y)).symm
        _ = K (y - u) := by rw [hu]
    have hbound : Integrable (fun u : Fin d → ℝ => M * |K (y - u)|)
        (volume : Measure (Fin d → ℝ)) := by
      simpa only [Real.norm_eq_abs] using hKy.norm.const_mul M
    have hfm : AEStronglyMeasurable (fun u : Fin d → ℝ => h u * K (y - u))
        (volume : Measure (Fin d → ℝ)) :=
      hmeas.aestronglyMeasurable.mul hKy.aestronglyMeasurable
    refine hbound.mono' hfm (Filter.Eventually.of_forall ?_)
    intro u
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM u) (abs_nonneg _)
  · change ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
        Integrable (fun u : Fin d → ℝ => h u *
          (multiHermite α (fun j : Fin d => (x j - u j) / σ) * K (x - u)))
          (volume : Measure (Fin d → ℝ))
    intro α x
    apply hIntegrable_mul_bdd
    have h1 : Integrable (fun v : Fin d → ℝ =>
        multiHermite α (fun j : Fin d => (-v) j / σ) * K (-v))
        (volume : Measure (Fin d → ℝ)) := (hQ_int α).comp_neg
    have h2 : Integrable (fun u : Fin d → ℝ =>
        multiHermite α (fun j : Fin d => (-(u - x)) j / σ) * K (-(u - x)))
        (volume : Measure (Fin d → ℝ)) := h1.comp_sub_right x
    refine h2.congr (Filter.Eventually.of_forall ?_)
    intro u
    dsimp only
    have hu : -(u - x) = x - u := by ext j; simp
    rw [hu]
    simp only [Pi.sub_apply]
  · change ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
        multiPartialDeriv α F0 x =
          (-1 : ℝ) ^ multiOrder α * (σ ^ multiOrder α)⁻¹ *
            ∫ u : Fin d → ℝ,
              h u * (multiHermite α (fun j : Fin d => (x j - u j) / σ) * K (x - u))
              ∂(volume : Measure (Fin d → ℝ))
    intro α x
    change iterCoordDeriv (multiWord α) F0 x = _
    rw [hIter (multiWord α)]
    dsimp [Fl, Gf]
    have hQα : ∀ v : Fin d → ℝ,
        Qf (multiWord α) v =
          multiHermite α (fun j : Fin d => v j / σ) * K v := by
      intro v
      dsimp [Qf]
      rw [hcnt_mw α]
    have hint : (fun u : Fin d → ℝ =>
          h u * (scf (multiWord α) * Qf (multiWord α) (x - u))) =
        fun u : Fin d → ℝ => scf (multiWord α) *
          (h u * (multiHermite α (fun j : Fin d => (x j - u j) / σ) * K (x - u))) := by
      funext u
      rw [hQα (x - u)]
      simp only [Pi.sub_apply]
      ring
    rw [hint, MeasureTheory.integral_const_mul]
    have hsc : scf (multiWord α) =
        (-1 : ℝ) ^ multiOrder α * (σ ^ multiOrder α)⁻¹ := by
      dsimp [scf]
      rw [hlen_mw α]
    rw [hsc]
  /- @proof-region region.target-node.session.4af5e5a509a07cec end -/

end Statlib.Imported

