import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes.Node_2605843836_b029aa1d_13d3d140

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem clique_second_moment_risk_05e59d49 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (C : ℝ) (hC : 1 < C)
    (hMoment : (∫⁻ x, ENNReal.ofReal (((P.rnDeriv Q x).toReal) ^ (2 : ℕ)) ∂Q) ≤
      ENNReal.ofReal C)
    (test : Ω → Bool) (hTest : Measurable test),
    1 - Real.sqrt (1 - 1 / C) ≤ Q.real {x | test x = true} + P.real {x | test x = false} := by
  /- @proof-region region.target-node.session.2d5b26a55ea2c099 begin -/
  intro Ω m P Q iP iQ hPQ C hC hMoment test hTest
  let A : Set Ω := {x | test x = true}
  have hA : MeasurableSet A := hTest (by simp : MeasurableSet ({true} : Set Bool))
  have hAc : {x | test x = false} = Aᶜ := by
    ext x
    cases hx : test x <;> simp [A, hx]
  let L := P.rnDeriv Q
  have hL : Measurable L := P.measurable_rnDeriv Q
  have hLfin : ∀ᵐ x ∂Q, L x < ⊤ := P.rnDeriv_lt_top Q
  have hDensity : Q.withDensity L = P :=
    Measure.absolutelyContinuous_iff_withDensity_rnDeriv_eq.mp hPQ
  have hL2 : (∫⁻ x, L x ^ (2 : ℕ) ∂Q) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal ((L x).toReal ^ (2 : ℕ)) ∂Q := by
        apply lintegral_congr_ae
        filter_upwards [hLfin] with x hx
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_toReal hx.ne]
      _ ≤ _ := hMoment
  have hC0 : 0 < C := by linarith
  let M (s : Set Ω) := (∫⁻ x in s, L x ^ (2 : ℕ) ∂Q).toReal
  have hMfin (s : Set Ω) : (∫⁻ x in s, L x ^ (2 : ℕ) ∂Q) ≠ ⊤ := by
    have hle : (∫⁻ x in s, L x ^ (2 : ℕ) ∂Q) ≤ (∫⁻ x, L x ^ (2 : ℕ) ∂Q) :=
      lintegral_mono' Measure.restrict_le_self (le_refl _)
    exact ne_of_lt (lt_of_le_of_lt (hle.trans hL2) (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top))
  have hCS (s : Set Ω) (hs : MeasurableSet s) : (P.real s)^2 ≤ M s * Q.real s := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (Q.restrict s) Real.HolderConjugate.two_two
      hL.aemeasurable (measurable_const (a := (1 : ENNReal))).aemeasurable
    have h : (∫⁻ x in s, L x ^ (2 : ℝ) ∂Q) = ∫⁻ x in s, L x ^ (2 : ℕ) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards with x
      simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast (L x) 2
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      one_mul, Measure.restrict_apply_univ, h, ← withDensity_apply L hs, hDensity] at hh
    have hfin : (∫⁻ x in s, L x ^ (2 : ℕ) ∂Q) ^ (1 / 2 : ℝ) *
        Q s ^ (1 / 2 : ℝ) ≠ ⊤ := by
      exact ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hMfin s))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top Q s))
    have hr := ENNReal.toReal_mono hfin hh
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hr
    change P.real s ≤ Real.sqrt (M s) * Real.sqrt (Q.real s) at hr
    have hp0 : 0 ≤ P.real s := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ Q.real s := ENNReal.toReal_nonneg
    have hM0 : 0 ≤ M s := ENNReal.toReal_nonneg
    calc
      (P.real s)^2 ≤ (Real.sqrt (M s) * Real.sqrt (Q.real s))^2 := by
        simpa only [pow_two] using mul_le_mul hr hr hp0 (by positivity)
      _ = M s * Q.real s := by rw [mul_pow, Real.sq_sqrt hM0, Real.sq_sqrt hq0]
  have hsum : M A + M Aᶜ ≤ C := by
    change (∫⁻ x in A, L x ^ (2 : ℕ) ∂Q).toReal +
      (∫⁻ x in Aᶜ, L x ^ (2 : ℕ) ∂Q).toReal ≤ C
    rw [← ENNReal.toReal_add (hMfin A) (hMfin Aᶜ), lintegral_add_compl _ hA,
      ← ENNReal.toReal_ofReal hC0.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hL2
  let p := P.real A
  let q := Q.real A
  have hpcompl : P.real Aᶜ = 1 - p := by rw [measureReal_compl hA]; simp [p]
  have hqcompl : Q.real Aᶜ = 1 - q := by rw [measureReal_compl hA]; simp [q]
  have hq0 : 0 ≤ q := by change 0 ≤ (Q A).toReal; positivity
  have hq1 : 0 ≤ 1 - q := by rw [← hqcompl]; change 0 ≤ (Q Aᶜ).toReal; positivity
  have hp1 : 0 ≤ 1 - p := by rw [← hpcompl]; change 0 ≤ (P Aᶜ).toReal; positivity
  have hfirst : p^2 ≤ M A * q := hCS A hA
  have hsecond : (1-p)^2 ≤ M Aᶜ * (1-q) := by
    simpa only [hpcompl, hqcompl] using hCS Aᶜ hA.compl
  have hvar : (p-q)^2 ≤ (C-1) * (q*(1-q)) := by
    have h₁ := mul_le_mul_of_nonneg_right hfirst hq1
    have h₂ := mul_le_mul_of_nonneg_right hsecond hq0
    have h₃ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hq0 hq1)
    nlinarith only [h₁, h₂, h₃]
  rw [hAc, hpcompl]
  change 1 - Real.sqrt (1 - 1 / C) ≤ q + (1 - p)
  by_cases hd : p ≤ q
  · have : 0 ≤ Real.sqrt (1 - 1/C) := by positivity
    linarith
  · have hd0 : 0 ≤ p-q := by linarith
    have hd2 : (p-q)^2 ≤ (1-q)^2 := by
      have h := mul_nonneg hp1 (show 0 ≤ (1-q)+(p-q) by linarith)
      nlinarith only [h]
    have hbound : q*(1-q) ≤ 1-(p-q)^2 := by nlinarith only [hd2, hq0]
    have h := mul_le_mul_of_nonneg_left hbound (show 0 ≤ C-1 by linarith)
    have hsq : (p-q)^2 ≤ 1 - 1/C := by
      have hmul : (p-q)^2 * C ≤ C - 1 := by nlinarith only [hvar, h]
      calc
        _ ≤ (C-1)/C := (le_div_iff₀ hC0).2 hmul
        _ = _ := by field_simp
    have hdsqrt : p-q ≤ Real.sqrt (1 - 1/C) := by
      simpa only [Real.sqrt_sq hd0] using Real.sqrt_le_sqrt hsq
    linarith
  /- @proof-region region.target-node.session.2d5b26a55ea2c099 end -/

end

end Statlib.Imported

