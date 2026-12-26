import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem rho_pow_range_between_one_and_two_ff63e607 : ∀ (μ L p γ : ℝ)
    (hμ : 0 < μ) (hL : 0 < L) (hp1 : 1 < p) (hp2 : p < 2)
    (hμL : μ ≤ L) (hγ : 0 < γ)
    (hγb : γ < gammaBound p μ L),
    0 ≤ rhoPow p μ L γ ∧ rhoPow p μ L γ < 1 := by
  /- @proof-region region.target-node.session.6f2eac80727384d7 begin -/
  intro μ L p γ hμ hL hp1 hp2 hμL hγ hγb
  have hg : gammaBound p μ L =
      (p * μ / ((2 : ℝ) ^ (2 - p) * L ^ p)) ^ (1 / (p - 1)) := by
    simp [gammaBound, hp1, hp2]
  have hr : rhoPow p μ L γ =
      1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p := by
    simp [rhoPow, hp2]
  let c : ℝ := (2 : ℝ) ^ (2 - p) * L ^ p
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hp_sub_pos : 0 < p - 1 := by linarith
  have hp_sub_ne : p - 1 ≠ 0 := ne_of_gt hp_sub_pos
  have hγb' : γ < (p * μ / c) ^ (1 / (p - 1)) := by
    rw [hg] at hγb
    simpa [c] using hγb
  have hbase_pos : 0 < p * μ / c := by
    apply div_pos
    · positivity
    · exact hcpos
  have hbase_nonneg : 0 ≤ p * μ / c := le_of_lt hbase_pos
  have hβpow : ((p * μ / c) ^ (1 / (p - 1))) ^ (p - 1) = p * μ / c := by
    have h := Real.rpow_inv_rpow (x := p * μ / c) (y := p - 1)
      hbase_nonneg hp_sub_ne
    simpa [one_div] using h
  have hγpow_lt : γ ^ (p - 1) < p * μ / c := by
    have h1 : γ ^ (p - 1) < ((p * μ / c) ^ (1 / (p - 1))) ^ (p - 1) :=
      Real.rpow_lt_rpow (le_of_lt hγ) hγb' hp_sub_pos
    rw [hβpow] at h1
    exact h1
  have hcγpow_lt : c * γ ^ (p - 1) < p * μ := by
    have h2 := mul_lt_mul_of_pos_left hγpow_lt hcpos
    have hcdiv : c * (p * μ / c) = p * μ := by
      field_simp [ne_of_gt hcpos]
    simpa [hcdiv] using h2
  have hγpow_mul : γ ^ (p - 1) * γ = γ ^ p := by
    have h := Real.rpow_add hγ (p - 1) 1
    rw [show (p - 1) + 1 = p by ring] at h
    simpa using h.symm
  have hcγpow_lt_mul : c * γ ^ p < p * μ * γ := by
    have h3 := mul_lt_mul_of_pos_right hcγpow_lt hγ
    have hleft : c * γ ^ (p - 1) * γ = c * γ ^ p := by
      rw [mul_assoc, hγpow_mul]
    rw [hleft] at h3
    exact h3
  have hterm : γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p = c * γ ^ p := by
    dsimp [c]
    ring
  rw [hr]
  constructor
  · let q : ℝ := p / (p - 1)
    have hqpos : 0 < q := by
      dsimp [q]
      exact div_pos (by linarith) hp_sub_pos
    have hp_ne : p ≠ 0 := by linarith
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      constructor
      · exact hp1
      · dsimp [q]
        field_simp [hp_ne, hp_sub_ne] <;> ring
    let d : ℝ := (2 : ℝ) ^ ((2 - p) / p) * L
    have htwo_pos : (0 : ℝ) < 2 := by norm_num
    have hpdivpos : 0 < (2 : ℝ) ^ ((2 - p) / p) :=
      Real.rpow_pos_of_pos htwo_pos _
    have hdpos : 0 < d := mul_pos hpdivpos hL
    have hdp : d ^ p = c := by
      dsimp [d, c]
      rw [Real.mul_rpow (le_of_lt hpdivpos) (le_of_lt hL)]
      rw [← Real.rpow_mul (le_of_lt htwo_pos)]
      have hexp : ((2 - p) / p) * p = 2 - p := by
        field_simp [hp_ne] <;> ring
      rw [hexp]
    let a : ℝ := γ * d
    let b : ℝ := μ / d
    have ha_nonneg : 0 ≤ a := le_of_lt (mul_pos hγ hdpos)
    have hb_nonneg : 0 ≤ b := le_of_lt (div_pos hμ hdpos)
    have ha_pow : a ^ p = γ ^ p * c := by
      dsimp [a]
      rw [Real.mul_rpow (le_of_lt hγ) (le_of_lt hdpos), hdp]
    have hab : a * b = μ * γ := by
      dsimp [a, b]
      field_simp [ne_of_gt hdpos] <;> ring
    have hp_div_q : p / q = p - 1 := by
      dsimp [q]
      field_simp [hp_ne, hp_sub_ne] <;> ring
    have hy : a * b ≤ a ^ p / p + b ^ q / q :=
      Real.young_inequality_of_nonneg ha_nonneg hb_nonneg hpq
    have hpμγ_le : p * μ * γ ≤ c * γ ^ p + (p - 1) * b ^ q := by
      have hmul := mul_le_mul_of_nonneg_left hy (le_of_lt (show 0 < p by linarith))
      calc
        p * μ * γ = p * (a * b) := by rw [hab]; ring
        _ ≤ p * (a ^ p / p + b ^ q / q) := hmul
        _ = a ^ p + (p / q) * b ^ q := by
              field_simp [hp_ne, ne_of_gt hqpos] <;> ring
        _ = c * γ ^ p + (p - 1) * b ^ q := by
              rw [ha_pow, hp_div_q]
              ring
    have hψ_lower : 1 - (p - 1) * b ^ q ≤
        1 - p * μ * γ + γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p := by
      have hterm' : c * γ ^ p = γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p := by
        dsimp [c]
        ring
      linarith [hpμγ_le, hterm']
    have hb_le_aux : b ≤ ((2 : ℝ) ^ ((2 - p) / p))⁻¹ := by
      dsimp [b, d]
      rw [div_le_iff₀ (mul_pos hpdivpos hL)]
      calc
        μ ≤ L := hμL
        _ = ((2 : ℝ) ^ ((2 - p) / p))⁻¹ *
              ((2 : ℝ) ^ ((2 - p) / p) * L) := by
            field_simp [ne_of_gt hpdivpos] <;> ring
    have hb_le : b ≤ (2 : ℝ) ^ (-((2 - p) / p)) := by
      have hneg : (2 : ℝ) ^ (-((2 - p) / p)) =
          ((2 : ℝ) ^ ((2 - p) / p))⁻¹ :=
        Real.rpow_neg (le_of_lt htwo_pos) ((2 - p) / p)
      rwa [hneg]
    have hbpow_le_raw : b ^ q ≤ ((2 : ℝ) ^ (-((2 - p) / p))) ^ q :=
      Real.rpow_le_rpow hb_nonneg hb_le (le_of_lt hqpos)
    have hpow_combine : ((2 : ℝ) ^ (-((2 - p) / p))) ^ q =
        (2 : ℝ) ^ (-((2 - p) / (p - 1))) := by
      rw [← Real.rpow_mul (le_of_lt htwo_pos)]
      congr 1
      dsimp [q]
      field_simp [hp_ne, hp_sub_ne] <;> ring
    have hbpow_le : b ^ q ≤ (2 : ℝ) ^ (-((2 - p) / (p - 1))) := by
      simpa [hpow_combine] using hbpow_le_raw
    have hneg_exp : -((2 - p) / (p - 1)) < 0 := by
      have h2mp : 0 < 2 - p := by linarith
      have hdivpos : 0 < (2 - p) / (p - 1) := div_pos h2mp hp_sub_pos
      linarith
    have hpow_lt_one : (2 : ℝ) ^ (-((2 - p) / (p - 1))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg_exp
    have hbpow_lt_one : b ^ q < 1 := lt_of_le_of_lt hbpow_le hpow_lt_one
    have hprod_lt_one : (p - 1) * b ^ q < 1 := by
      calc
        (p - 1) * b ^ q ≤ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt hbpow_lt_one) (le_of_lt hp_sub_pos)
        _ = p - 1 := by ring
        _ < 1 := by linarith
    have hψpos : 0 < 1 - p * μ * γ +
        γ ^ p * (2 : ℝ) ^ (2 - p) * L ^ p := by
      have hK : 0 < 1 - (p - 1) * b ^ q := by linarith
      exact lt_of_lt_of_le hK hψ_lower
    exact le_of_lt hψpos
  · rw [hterm]
    linarith [hcγpow_lt_mul]
  /- @proof-region region.target-node.session.6f2eac80727384d7 end -/

end Statlib.Imported

