import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3039109636_0658e54a : (1 / 2 : ℝ) ≤ (131072 : ℝ) ∧ (0 : ℝ) < (1000000 : ℝ) ∧
      ∀ (b1 : ℝ), 0 < b1 → ∀ (rstar : ℝ), 0 < rstar →
        ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (t : ℝ), 0 ≤ t →
          ∀ (φ : ℝ → ℝ), IsSubRootFrom φ rstar → φ rstar ≤ rstar →
            let r1 : ℝ := 2 * (131072 : ℝ) * b1 ^ 2 * rstar
              + 2 * (1000000 : ℝ) * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))
            b1 ^ 2 * rstar ≤ r1 ∧ 0 < r1 ∧
              160 * b1 ^ 2 * φ (r1 / b1 ^ 2) / r1
                  + Real.sqrt (8 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r1))
                  + 140 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r1) ≤ 1 / 2 := by
  /- @proof-region region.target-node.session.c675adb5c8d9d7c1 begin -/
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro b1 hb1 rstar hrstar n m hn hm t ht φ hsub hφle
  dsimp only
  set r1 : ℝ := 2 * (131072 : ℝ) * b1 ^ 2 * rstar
    + 2 * (1000000 : ℝ) * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ)) with hr1
  have hb1sq : (0 : ℝ) < b1 ^ 2 := pow_pos hb1 2
  have hb1sqne : b1 ^ 2 ≠ 0 := ne_of_gt hb1sq
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnmpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) :=
    mul_pos (by linarith : (0 : ℝ) < (n : ℝ)) (by linarith : (0 : ℝ) < (m : ℝ))
  have hnmne : (n : ℝ) * (m : ℝ) ≠ 0 := ne_of_gt hnmpos
  have hB : (0 : ℝ) < b1 ^ 2 * rstar := mul_pos hb1sq hrstar
  have hX : (0 : ℝ) ≤ b1 ^ 2 * t / ((n : ℝ) * (m : ℝ)) :=
    div_nonneg (mul_nonneg (le_of_lt hb1sq) ht) (le_of_lt hnmpos)
  have hr1form : r1 = 262144 * (b1 ^ 2 * rstar)
      + 2000000 * (b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))) := by
    rw [hr1]
    field_simp
    ring
  have hr1B : 262144 * (b1 ^ 2 * rstar) ≤ r1 := by nlinarith [hr1form, hX]
  have hr1X : 2000000 * (b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))) ≤ r1 := by
    nlinarith [hr1form, hB]
  have hpart1 : b1 ^ 2 * rstar ≤ r1 := by nlinarith [hr1B, hB]
  have hr1pos : (0 : ℝ) < r1 := by nlinarith [hr1B, hB]
  have hnmr1 : 2000000 * b1 ^ 2 * t ≤ (n : ℝ) * (m : ℝ) * r1 := by
    have h := mul_le_mul_of_nonneg_left hr1X (le_of_lt hnmpos)
    have heq : (n : ℝ) * (m : ℝ) * (2000000 * (b1 ^ 2 * t / ((n : ℝ) * (m : ℝ))))
        = 2000000 * b1 ^ 2 * t := by
      field_simp
    linarith [h, heq]
  have hDpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) * r1 := mul_pos hnmpos hr1pos
  have h140 : 140 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r1) ≤ 7 / 100000 := by
    rw [div_le_iff₀ hDpos]
    linarith [hnmr1]
  have harg : 8 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r1) ≤ (1 / 500 : ℝ) ^ 2 := by
    rw [div_le_iff₀ hDpos]
    nlinarith [hnmr1]
  have hsqrt_bound :
      Real.sqrt (8 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r1)) ≤ 1 / 500 := by
    calc Real.sqrt (8 * b1 ^ 2 * t / ((n : ℝ) * (m : ℝ) * r1))
        ≤ Real.sqrt ((1 / 500 : ℝ) ^ 2) := Real.sqrt_le_sqrt harg
      _ = 1 / 500 := Real.sqrt_sq (x := (1 / 500 : ℝ)) (by norm_num)
  have hρpos : (0 : ℝ) < r1 / b1 ^ 2 := div_pos hr1pos hb1sq
  have hρge : 262144 * rstar ≤ r1 / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq]
    nlinarith [hr1B]
  have hrho : rstar ≤ r1 / b1 ^ 2 := by
    rw [le_div_iff₀ hb1sq]
    nlinarith [hpart1]
  have hsρpos : (0 : ℝ) < Real.sqrt (r1 / b1 ^ 2) := Real.sqrt_pos.2 hρpos
  have hsρne : Real.sqrt (r1 / b1 ^ 2) ≠ 0 := ne_of_gt hsρpos
  have hsrpos : (0 : ℝ) < Real.sqrt rstar := Real.sqrt_pos.2 hrstar
  have hmono : φ (r1 / b1 ^ 2) / Real.sqrt (r1 / b1 ^ 2) ≤ φ rstar / Real.sqrt rstar :=
    hsub.2 rstar (r1 / b1 ^ 2) (le_refl rstar) hrho
  have hBle : φ rstar / Real.sqrt rstar ≤ Real.sqrt rstar := by
    rw [div_le_iff₀ hsrpos]
    nlinarith [Real.sq_sqrt (le_of_lt hrstar), hφle]
  have hquot : φ (r1 / b1 ^ 2) / Real.sqrt (r1 / b1 ^ 2) ≤ Real.sqrt rstar :=
    le_trans hmono hBle
  have hphi_bound : φ (r1 / b1 ^ 2) ≤ Real.sqrt (r1 / b1 ^ 2) * Real.sqrt rstar := by
    have h := mul_le_mul_of_nonneg_left hquot (le_of_lt hsρpos)
    have heq : Real.sqrt (r1 / b1 ^ 2) * (φ (r1 / b1 ^ 2) / Real.sqrt (r1 / b1 ^ 2))
        = φ (r1 / b1 ^ 2) := by
      field_simp
    linarith [h, heq]
  have hstep1 : 160 * b1 ^ 2 * φ (r1 / b1 ^ 2) / r1
      ≤ 160 * b1 ^ 2 * (Real.sqrt (r1 / b1 ^ 2) * Real.sqrt rstar) / r1 := by
    have hcoef : (0 : ℝ) ≤ 160 * b1 ^ 2 / r1 :=
      div_nonneg (by positivity) (le_of_lt hr1pos)
    calc 160 * b1 ^ 2 * φ (r1 / b1 ^ 2) / r1
        = (160 * b1 ^ 2 / r1) * φ (r1 / b1 ^ 2) := by ring
      _ ≤ (160 * b1 ^ 2 / r1) * (Real.sqrt (r1 / b1 ^ 2) * Real.sqrt rstar) :=
          mul_le_mul_of_nonneg_left hphi_bound hcoef
      _ = 160 * b1 ^ 2 * (Real.sqrt (r1 / b1 ^ 2) * Real.sqrt rstar) / r1 := by ring
  have hsqρ : Real.sqrt (r1 / b1 ^ 2) * Real.sqrt (r1 / b1 ^ 2) = r1 / b1 ^ 2 :=
    Real.mul_self_sqrt (le_of_lt hρpos)
  have hr1sq : r1 = Real.sqrt (r1 / b1 ^ 2) * Real.sqrt (r1 / b1 ^ 2) * b1 ^ 2 := by
    rw [hsqρ]
    field_simp
  have hr1eq : 160 * b1 ^ 2 * (Real.sqrt (r1 / b1 ^ 2) * Real.sqrt rstar) / r1 ≤ 5 / 16 := by
    have hs_lower : 512 * Real.sqrt rstar ≤ Real.sqrt (r1 / b1 ^ 2) := by
      have h1 : Real.sqrt (262144 * rstar) ≤ Real.sqrt (r1 / b1 ^ 2) :=
        Real.sqrt_le_sqrt hρge
      have h2 : Real.sqrt (262144 * rstar) = 512 * Real.sqrt rstar := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 262144)]
        have h512 : Real.sqrt (262144 : ℝ) = 512 := by
          rw [show (262144 : ℝ) = 512 ^ 2 by norm_num,
            Real.sqrt_sq (x := (512 : ℝ)) (by norm_num)]
        rw [h512]
      linarith [h1, h2]
    have hkey : Real.sqrt (r1 / b1 ^ 2) * (512 * Real.sqrt rstar)
        ≤ Real.sqrt (r1 / b1 ^ 2) * Real.sqrt (r1 / b1 ^ 2) :=
      mul_le_mul_of_nonneg_left hs_lower (le_of_lt hsρpos)
    have hkey' := mul_le_mul_of_nonneg_left hkey
      (show (0 : ℝ) ≤ (5 / 16) * b1 ^ 2 by positivity)
    rw [div_le_iff₀ hr1pos]
    nlinarith [hkey', hr1sq]
  have hfirst : 160 * b1 ^ 2 * φ (r1 / b1 ^ 2) / r1 ≤ 5 / 16 := le_trans hstep1 hr1eq
  exact ⟨hpart1, hr1pos, by linarith [hfirst, hsqrt_bound, h140]⟩
  /- @proof-region region.target-node.session.c675adb5c8d9d7c1 end -/

end
end Statlib.Imported

