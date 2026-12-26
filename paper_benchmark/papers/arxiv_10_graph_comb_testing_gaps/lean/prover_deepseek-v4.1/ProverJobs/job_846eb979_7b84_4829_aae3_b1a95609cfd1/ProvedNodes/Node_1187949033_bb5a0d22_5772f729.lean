import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem convex_extension_choose_two_power_bb5a0d22 : ∀ (d : ℕ) (hd : 1 ≤ d),
    let psi : ℝ → ℝ := fun z => if z ≤ 1 then (0 : ℝ) else (z * (z - 1) / 2) ^ d
    (∀ x y t : ℝ, 0 ≤ t → t ≤ 1 →
      psi ((1 - t) * x + t * y) ≤ (1 - t) * psi x + t * psi y) ∧
    (∀ j : ℕ, psi (j : ℝ) = (Nat.choose j 2 : ℝ) ^ d) := by
  /- @proof-region region.target-node.session.f9b21452a65d0410 begin -/
  intro d hd
  let psi : ℝ → ℝ := fun z => if z ≤ 1 then (0 : ℝ) else (z * (z - 1) / 2) ^ d
  have hpsi_nonneg : ∀ z : ℝ, 0 ≤ psi z := by
    intro z
    dsimp [psi]
    split_ifs with hz
    · exact le_rfl
    · have hz1 : 1 < z := by linarith
      have hz0 : 0 ≤ z * (z - 1) / 2 := by
        apply div_nonneg
        · exact le_of_lt (mul_pos (by linarith) (by linarith))
        · norm_num
      exact pow_nonneg hz0 d
  have hg_mono : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b →
      a * (a - 1) / 2 ≤ b * (b - 1) / 2 := by
    intro a b ha hab
    rw [← sub_nonneg]
    have hdiff : b * (b - 1) / 2 - a * (a - 1) / 2 =
        (b - a) * (b + a - 1) / 2 := by ring
    rw [hdiff]
    apply div_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hab) (by linarith)
    · norm_num
  constructor
  · intro x y t ht0 ht1
    have h1t : 0 ≤ 1 - t := by linarith
    set z : ℝ := (1 - t) * x + t * y with hzdef
    change psi z ≤ (1 - t) * psi x + t * psi y
    by_cases hzle : z ≤ 1
    · have hzpsi : psi z = 0 := by
        dsimp [psi]
        rw [if_pos hzle]
      rw [hzpsi]
      have hnonneg : 0 ≤ (1 - t) * psi x + t * psi y :=
        add_nonneg (mul_nonneg h1t (hpsi_nonneg x))
          (mul_nonneg ht0 (hpsi_nonneg y))
      linarith
    · have hzgt : 1 < z := by linarith
      have hz_not : ¬ z ≤ 1 := by linarith
      have hgz_nonneg : 0 ≤ z * (z - 1) / 2 := by
        apply div_nonneg
        · exact le_of_lt (mul_pos (by linarith) (by linarith))
        · norm_num
      rcases lt_or_ge 1 x with hxgt | hxle <;>
        rcases lt_or_ge 1 y with hygt | hyle
      · have hx_not : ¬ x ≤ 1 := by linarith
        have hy_not : ¬ y ≤ 1 := by linarith
        have hgx_nonneg : 0 ≤ x * (x - 1) / 2 := by
          apply div_nonneg
          · exact le_of_lt (mul_pos (by linarith) (by linarith))
          · norm_num
        have hgy_nonneg : 0 ≤ y * (y - 1) / 2 := by
          apply div_nonneg
          · exact le_of_lt (mul_pos (by linarith) (by linarith))
          · norm_num
        have hvar : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
          mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg (x - y))
        have hgconv : z * (z - 1) / 2 ≤
            (1 - t) * (x * (x - 1) / 2) + t * (y * (y - 1) / 2) := by
          nlinarith [hzdef, hvar]
        have hpowconv :
            ((1 - t) * (x * (x - 1) / 2) + t * (y * (y - 1) / 2)) ^ d ≤
            (1 - t) * (x * (x - 1) / 2) ^ d +
              t * (y * (y - 1) / 2) ^ d := by
          have hconv := convexOn_pow (𝕜 := ℝ) d
          apply hconv.2
          · exact Set.mem_Ici.mpr hgx_nonneg
          · exact Set.mem_Ici.mpr hgy_nonneg
          · exact h1t
          · exact ht0
          · ring
        have hstep := pow_le_pow_left₀ hgz_nonneg hgconv d
        have hstep2 := le_trans hstep hpowconv
        simpa [psi, hz_not, hx_not, hy_not] using hstep2
      · have hx_not : ¬ x ≤ 1 := by linarith
        have hle_w : z ≤ (1 - t) * x + t * 1 := by
          have hprod : 0 ≤ t * (1 - y) :=
            mul_nonneg ht0 (sub_nonneg.mpr hyle)
          have heq : (1 - t) * x + t * 1 - z = t * (1 - y) := by
            rw [hzdef]
            ring
          linarith
        have hgzw := hg_mono (le_of_lt hzgt) hle_w
        have hgw : (((1 - t) * x + t * 1) * (((1 - t) * x + t * 1) - 1) / 2) ≤
            (1 - t) * (x * (x - 1) / 2) := by
          rw [← sub_nonneg]
          have hdiff : (1 - t) * (x * (x - 1) / 2) -
              (((1 - t) * x + t * 1) * (((1 - t) * x + t * 1) - 1) / 2) =
              t * (1 - t) * (x - 1) ^ 2 / 2 := by ring
          rw [hdiff]
          apply div_nonneg
          · exact mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg (x - 1))
          · norm_num
        have hg_le : z * (z - 1) / 2 ≤
            (1 - t) * (x * (x - 1) / 2) := le_trans hgzw hgw
        have hgx_nonneg : 0 ≤ x * (x - 1) / 2 := by
          apply div_nonneg
          · exact le_of_lt (mul_pos (by linarith) (by linarith))
          · norm_num
        have hpow1 : (z * (z - 1) / 2) ^ d ≤
            ((1 - t) * (x * (x - 1) / 2)) ^ d :=
          pow_le_pow_left₀ hgz_nonneg hg_le d
        rw [mul_pow] at hpow1
        have hbase_le : (1 - t) ^ d ≤ 1 - t := by
          simpa using pow_le_pow_of_le_one h1t (by linarith : 1 - t ≤ 1) hd
        have hpow_nonneg : 0 ≤ (x * (x - 1) / 2) ^ d :=
          pow_nonneg hgx_nonneg d
        have hpow2 := mul_le_mul_of_nonneg_right hbase_le hpow_nonneg
        have hfinal := le_trans hpow1 hpow2
        simpa [psi, hz_not, hx_not, hyle] using hfinal
      · have hle_w : z ≤ (1 - t) * 1 + t * y := by
          have hprod : 0 ≤ (1 - t) * (1 - x) :=
            mul_nonneg h1t (sub_nonneg.mpr hxle)
          have heq : (1 - t) * 1 + t * y - z = (1 - t) * (1 - x) := by
            rw [hzdef]
            ring
          linarith
        have hgzw := hg_mono (le_of_lt hzgt) hle_w
        have hgw : (((1 - t) * 1 + t * y) * (((1 - t) * 1 + t * y) - 1) / 2) ≤
            t * (y * (y - 1) / 2) := by
          rw [← sub_nonneg]
          have hdiff : t * (y * (y - 1) / 2) -
              (((1 - t) * 1 + t * y) * (((1 - t) * 1 + t * y) - 1) / 2) =
              t * (1 - t) * (y - 1) ^ 2 / 2 := by ring
          rw [hdiff]
          apply div_nonneg
          · exact mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg (y - 1))
          · norm_num
        have hg_le : z * (z - 1) / 2 ≤ t * (y * (y - 1) / 2) :=
          le_trans hgzw hgw
        have hgy_nonneg : 0 ≤ y * (y - 1) / 2 := by
          apply div_nonneg
          · exact le_of_lt (mul_pos (by linarith) (by linarith))
          · norm_num
        have hpow1 : (z * (z - 1) / 2) ^ d ≤
            (t * (y * (y - 1) / 2)) ^ d :=
          pow_le_pow_left₀ hgz_nonneg hg_le d
        rw [mul_pow] at hpow1
        have hbase_le : t ^ d ≤ t := by
          simpa using pow_le_pow_of_le_one ht0 ht1 hd
        have hpow_nonneg : 0 ≤ (y * (y - 1) / 2) ^ d :=
          pow_nonneg hgy_nonneg d
        have hpow2 := mul_le_mul_of_nonneg_right hbase_le hpow_nonneg
        have hfinal := le_trans hpow1 hpow2
        have hy_not : ¬ y ≤ 1 := by linarith
        simpa [psi, hz_not, hxle, hy_not] using hfinal
      · have hsum : 0 ≤ (1 - t) * (1 - x) + t * (1 - y) :=
          add_nonneg (mul_nonneg h1t (sub_nonneg.mpr hxle))
            (mul_nonneg ht0 (sub_nonneg.mpr hyle))
        have heq : 1 - z = (1 - t) * (1 - x) + t * (1 - y) := by
          rw [hzdef]
          ring
        linarith
  · intro j
    dsimp [psi]
    by_cases hj : j ≤ 1
    · have hjR : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      have hchoose : Nat.choose j 2 = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      simp [hjR, hchoose, zero_pow (by omega : d ≠ 0)]
    · have hj1 : 1 < j := by omega
      have hgtR : (1 : ℝ) < j := by exact_mod_cast hj1
      have hjR : ¬ (j : ℝ) ≤ 1 := by linarith
      rw [if_neg hjR]
      have hbase : (j : ℝ) * ((j : ℝ) - 1) / 2 = (Nat.choose j 2 : ℝ) :=
        (Nat.cast_choose_two ℝ j).symm
      rw [hbase]
  /- @proof-region region.target-node.session.f9b21452a65d0410 end -/

end Statlib.Imported

