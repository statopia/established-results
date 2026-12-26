import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem binomial_tail_weight_bound_34a8722b : ∀ (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (δ : ℝ) (hδ : 0 < δ),
    (∑ k : Fin m,
        if |(((k : ℕ) : ℝ) / (m : ℝ) - t)| > δ / 2 then
          ((Nat.choose (m - 1) (k : ℕ) : ℕ) : ℝ) * t ^ (k : ℕ) *
            (1 - t) ^ (m - 1 - (k : ℕ))
        else 0) ≤
      (5 : ℝ) / ((m : ℝ) * δ ^ 2) := by
  /- @proof-region region.target-node.session.7e0cc6a6521ac171 begin -/
  intro m hm t ht0 ht1 δ hδ
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  let w : ℕ → ℝ := fun k =>
    (Nat.choose (m - 1) k : ℝ) * t ^ k * (1 - t) ^ (m - 1 - k)
  let g : ℕ → ℝ := fun k =>
    if |(k : ℝ) / (m : ℝ) - t| > δ / 2 then w k else 0
  change (∑ k : Fin m, g (k : ℕ)) ≤ 5 / ((m : ℝ) * δ ^ 2)
  rw [Fin.sum_univ_eq_sum_range g m]
  have hS0 : ∑ k ∈ Finset.range m, w k = 1 := by
    have hm_eq : (m - 1) + 1 = m := by omega
    have hadd := add_pow t (1 - t) (m - 1)
    rw [show t + (1 - t) = 1 by ring, one_pow, hm_eq] at hadd
    trans ∑ k ∈ Finset.range m,
      t ^ k * (1 - t) ^ (m - 1 - k) * (Nat.choose (m - 1) k : ℝ)
    · apply Finset.sum_congr rfl
      intro k hk
      simp only [w]
      ring
    · rw [← hadd]
  have hS1 : ∑ k ∈ Finset.range m, (k : ℝ) * w k =
      ((m - 1 : ℕ) : ℝ) * t := by
    by_cases hm1 : m = 1
    · subst m
      simp [w]
    · have hm2 : 2 ≤ m := by omega
      have hshift := Finset.sum_range_succ'
        (fun k : ℕ => (k : ℝ) * w k) (m - 1)
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq] at hshift
      rw [hshift]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hchoose_sum :
          ∑ k ∈ Finset.range (m - 1),
            (Nat.choose (m - 2) k : ℝ) * t ^ k *
              (1 - t) ^ (m - 2 - k) = 1 := by
        have hmeq : (m - 2) + 1 = m - 1 := by omega
        have hadd2 := add_pow t (1 - t) (m - 2)
        rw [show t + (1 - t) = 1 by ring, one_pow, hmeq] at hadd2
        trans ∑ k ∈ Finset.range (m - 1),
          t ^ k * (1 - t) ^ (m - 2 - k) *
            (Nat.choose (m - 2) k : ℝ)
        · apply Finset.sum_congr rfl
          intro k hk
          ring
        · rw [← hadd2]
      calc
        ∑ k ∈ Finset.range (m - 1),
            ((k + 1 : ℕ) : ℝ) * w (k + 1)
          = ∑ k ∈ Finset.range (m - 1),
              ((m - 1 : ℕ) : ℝ) * t *
                ((Nat.choose (m - 2) k : ℝ) * t ^ k *
                  (1 - t) ^ (m - 2 - k)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt : k < m - 1 := Finset.mem_range.mp hk
            have hsub : m - 1 - (k + 1) = m - 2 - k := by omega
            have hchoose_nat :
                Nat.choose (m - 1) (k + 1) * (k + 1) =
                  (m - 1) * Nat.choose (m - 2) k := by
              have hrec := Nat.add_one_mul_choose_eq (m - 2) k
              have hsucc : m - 2 + 1 = m - 1 := by omega
              rw [hsucc] at hrec
              exact hrec.symm
            have hmul :
                ((k + 1 : ℕ) : ℝ) *
                    (Nat.choose (m - 1) (k + 1) : ℝ) =
                  ((m - 1 : ℕ) : ℝ) *
                    (Nat.choose (m - 2) k : ℝ) := by
              rw [mul_comm]
              exact_mod_cast hchoose_nat
            calc
              ((k + 1 : ℕ) : ℝ) * w (k + 1)
                = (((k + 1 : ℕ) : ℝ) *
                      (Nat.choose (m - 1) (k + 1) : ℝ)) *
                    t ^ (k + 1) * (1 - t) ^ (m - 1 - (k + 1)) := by
                  simp only [w]
                  ring
              _ = (((m - 1 : ℕ) : ℝ) *
                      (Nat.choose (m - 2) k : ℝ)) *
                    t ^ (k + 1) * (1 - t) ^ (m - 1 - (k + 1)) := by
                  rw [hmul]
              _ = ((m - 1 : ℕ) : ℝ) * t *
                    ((Nat.choose (m - 2) k : ℝ) * t ^ k *
                      (1 - t) ^ (m - 2 - k)) := by
                  rw [hsub, pow_succ]
                  ring
        _ = ((m - 1 : ℕ) : ℝ) * t *
              ∑ k ∈ Finset.range (m - 1),
                (Nat.choose (m - 2) k : ℝ) * t ^ k *
                  (1 - t) ^ (m - 2 - k) := by
            rw [Finset.mul_sum]
        _ = ((m - 1 : ℕ) : ℝ) * t := by
            rw [hchoose_sum, mul_one]
  have hS2 : ∑ k ∈ Finset.range m,
      ((k : ℝ) * ((k : ℝ) - 1)) * w k =
      ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * t ^ 2 := by
    by_cases hm_le : m ≤ 2
    · have hm12 : m = 1 ∨ m = 2 := by omega
      rcases hm12 with rfl | rfl <;> simp [w, Finset.sum_range_succ]
    · have hm3 : 3 ≤ m := by omega
      have hshift1 := Finset.sum_range_succ'
        (fun k : ℕ => ((k : ℝ) * ((k : ℝ) - 1)) * w k) (m - 1)
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq] at hshift1
      rw [hshift1]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      let g : ℕ → ℝ := fun k =>
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) * w (k + 1)
      have hshift2 := Finset.sum_range_succ' g (m - 2)
      have hm_eq2 : (m - 2) + 1 = m - 1 := by omega
      have hrange : Finset.range (m - 1) = Finset.range ((m - 2) + 1) := by
        rw [hm_eq2]
      rw [show ∑ k ∈ Finset.range (m - 1), g k = ∑ k ∈ Finset.range ((m - 2) + 1), g k by
        rw [hrange]]
      rw [hshift2]
      have hg0 : g 0 = 0 := by
        simp only [g, Nat.cast_zero, zero_add, Nat.cast_one, sub_self,
          mul_zero, zero_mul]
      rw [hg0, add_zero]
      have hchoose_sum :
          ∑ k ∈ Finset.range (m - 2),
            (Nat.choose (m - 3) k : ℝ) * t ^ k *
              (1 - t) ^ (m - 3 - k) = 1 := by
        have hmeq3 : (m - 3) + 1 = m - 2 := by omega
        have hadd3 := add_pow t (1 - t) (m - 3)
        rw [show t + (1 - t) = 1 by ring, one_pow, hmeq3] at hadd3
        trans ∑ k ∈ Finset.range (m - 2),
          t ^ k * (1 - t) ^ (m - 3 - k) *
            (Nat.choose (m - 3) k : ℝ)
        · apply Finset.sum_congr rfl
          intro k hk
          ring
        · rw [← hadd3]
      have hcoeff_cast :
          ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) =
            ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) := by
        have hsub_cast : ((m - 1 : ℕ) : ℝ) - 1 = ((m - 2 : ℕ) : ℝ) := by
          have hm_sub : m - 1 = (m - 2) + 1 := by omega
          rw [hm_sub]
          push_cast
          ring
        rw [hsub_cast]
      calc
        ∑ k ∈ Finset.range (m - 2), g (k + 1)
          = ∑ k ∈ Finset.range (m - 2),
              (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * t ^ 2) *
                ((Nat.choose (m - 3) k : ℝ) * t ^ k *
                  (1 - t) ^ (m - 3 - k)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hklt : k < m - 2 := Finset.mem_range.mp hk
            have hsub : m - 1 - (k + 2) = m - 3 - k := by omega
            have hsub1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by
              push_cast
              ring
            have hchoose_nat :
                Nat.choose (m - 1) (k + 2) * (k + 2) * (k + 1) =
                  (m - 1) * (m - 2) * Nat.choose (m - 3) k := by
              have hrec1 := Nat.add_one_mul_choose_eq (m - 2) (k + 1)
              have hrec2 := Nat.add_one_mul_choose_eq (m - 3) k
              have hm1 : m - 2 + 1 = m - 1 := by omega
              have hm2 : m - 3 + 1 = m - 2 := by omega
              rw [hm1] at hrec1
              rw [hm2] at hrec2
              have h1 : Nat.choose (m - 1) (k + 2) * (k + 2) =
                  (m - 1) * Nat.choose (m - 2) (k + 1) := by
                simpa [Nat.add_assoc] using hrec1.symm
              have h2 : Nat.choose (m - 2) (k + 1) * (k + 1) =
                  (m - 2) * Nat.choose (m - 3) k := by
                simpa using hrec2.symm
              calc
                Nat.choose (m - 1) (k + 2) * (k + 2) * (k + 1)
                  = (Nat.choose (m - 1) (k + 2) * (k + 2)) * (k + 1) := by
                    rw [Nat.mul_assoc]
                _ = ((m - 1) * Nat.choose (m - 2) (k + 1)) * (k + 1) := by
                    rw [h1]
                _ = (m - 1) *
                      (Nat.choose (m - 2) (k + 1) * (k + 1)) := by
                    rw [Nat.mul_assoc]
                _ = (m - 1) *
                      ((m - 2) * Nat.choose (m - 3) k) := by
                    rw [h2]
                _ = (m - 1) * (m - 2) * Nat.choose (m - 3) k := by
                    rw [Nat.mul_assoc]
            have hmul :
                (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) *
                    (Nat.choose (m - 1) (k + 2) : ℝ) =
                  (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) *
                    (Nat.choose (m - 3) k : ℝ) := by
              rw [hsub1]
              have hcast :
                  ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
                      (Nat.choose (m - 1) (k + 2) : ℝ) =
                    (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) *
                      (Nat.choose (m - 3) k : ℝ) := by
                have hcomm :
                    ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
                        (Nat.choose (m - 1) (k + 2) : ℝ) =
                      ((Nat.choose (m - 1) (k + 2) : ℝ) *
                        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
                  ring
                rw [hcomm]
                exact_mod_cast hchoose_nat
              exact hcast
            calc
              g (k + 1)
                = ((((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) *
                    (Nat.choose (m - 1) (k + 2) : ℝ)) *
                    t ^ (k + 2) * (1 - t) ^ (m - 1 - (k + 2)) := by
                  simp only [g, w]
                  ring
              _ = ((((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ)) *
                    (Nat.choose (m - 3) k : ℝ)) *
                    t ^ (k + 2) * (1 - t) ^ (m - 1 - (k + 2)) := by
                  rw [hmul]
              _ = (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * t ^ 2) *
                    ((Nat.choose (m - 3) k : ℝ) * t ^ k *
                      (1 - t) ^ (m - 3 - k)) := by
                  rw [hsub, show k + 2 = k + 2 by rfl, pow_add]
                  ring
        _ = (((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * t ^ 2) *
              ∑ k ∈ Finset.range (m - 2),
                (Nat.choose (m - 3) k : ℝ) * t ^ k *
                  (1 - t) ^ (m - 3 - k) := by
            rw [Finset.mul_sum]
        _ = ((m - 1 : ℕ) : ℝ) * ((m - 2 : ℕ) : ℝ) * t ^ 2 := by
            rw [hchoose_sum, mul_one]
        _ = ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * t ^ 2 := by
            rw [← hcoeff_cast]
  have hmoment :
      ∑ k ∈ Finset.range m,
        w k * (((k : ℝ) / (m : ℝ) - t) ^ 2) ≤
        5 / (4 * (m : ℝ)) := by
    have hmoment_eq :
        ∑ k ∈ Finset.range m,
          w k * (((k : ℝ) / (m : ℝ) - t) ^ 2) =
        (((m - 1 : ℕ) : ℝ) * t * (1 - t) + t ^ 2) / (m : ℝ) ^ 2 := by
      have hpoint : ∀ k : ℕ,
          w k * (((k : ℝ) / (m : ℝ) - t) ^ 2) =
            (1 / (m : ℝ) ^ 2) *
              (((k : ℝ) * ((k : ℝ) - 1)) * w k +
                (1 - 2 * (m : ℝ) * t) * ((k : ℝ) * w k) +
                ((m : ℝ) ^ 2 * t ^ 2) * w k) := by
        intro k
        field_simp [hmpos.ne']
        ring
      have hT2 :
          ∑ k ∈ Finset.range m,
              (1 - 2 * (m : ℝ) * t) * ((k : ℝ) * w k) =
            (1 - 2 * (m : ℝ) * t) *
              ∑ k ∈ Finset.range m, (k : ℝ) * w k := by
        rw [Finset.mul_sum]
      have hT3 :
          ∑ k ∈ Finset.range m, ((m : ℝ) ^ 2 * t ^ 2) * w k =
            ((m : ℝ) ^ 2 * t ^ 2) *
              ∑ k ∈ Finset.range m, w k := by
        rw [Finset.mul_sum]
      calc
        ∑ k ∈ Finset.range m,
            w k * (((k : ℝ) / (m : ℝ) - t) ^ 2)
          = ∑ k ∈ Finset.range m,
              (1 / (m : ℝ) ^ 2) *
                (((k : ℝ) * ((k : ℝ) - 1)) * w k +
                  (1 - 2 * (m : ℝ) * t) * ((k : ℝ) * w k) +
                  ((m : ℝ) ^ 2 * t ^ 2) * w k) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact hpoint k
        _ = (1 / (m : ℝ) ^ 2) *
              ∑ k ∈ Finset.range m,
                (((k : ℝ) * ((k : ℝ) - 1)) * w k +
                  (1 - 2 * (m : ℝ) * t) * ((k : ℝ) * w k) +
                  ((m : ℝ) ^ 2 * t ^ 2) * w k) := by
            rw [← Finset.mul_sum]
        _ = (1 / (m : ℝ) ^ 2) *
              (∑ k ∈ Finset.range m, ((k : ℝ) * ((k : ℝ) - 1)) * w k +
                ∑ k ∈ Finset.range m,
                  (1 - 2 * (m : ℝ) * t) * ((k : ℝ) * w k) +
                ∑ k ∈ Finset.range m, ((m : ℝ) ^ 2 * t ^ 2) * w k) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (1 / (m : ℝ) ^ 2) *
              (((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) * t ^ 2 +
                (1 - 2 * (m : ℝ) * t) *
                  (((m - 1 : ℕ) : ℝ) * t) +
                ((m : ℝ) ^ 2 * t ^ 2)) := by
            rw [hT2, hT3, hS2, hS1, hS0]
            ring
        _ = (((m - 1 : ℕ) : ℝ) * t * (1 - t) + t ^ 2) /
              (m : ℝ) ^ 2 := by
            have hNm : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              have hnat : m - 1 + 1 = m := by omega
              exact_mod_cast hnat
            have hM_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := hNm.symm
            field_simp [hmpos.ne']
            rw [hM_eq]
            ring
    rw [hmoment_eq]
    have hNnonneg : 0 ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    have hNm : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have hnat : m - 1 + 1 = m := by omega
      exact_mod_cast hnat
    have hNleM : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by linarith
    have htprod_le : t * (1 - t) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hNprod_le :
        ((m - 1 : ℕ) : ℝ) * (t * (1 - t)) ≤ (m : ℝ) / 4 := by
      have h1 := mul_le_mul_of_nonneg_left htprod_le hNnonneg
      have h2 : ((m - 1 : ℕ) : ℝ) * (1 / 4) ≤
          (m : ℝ) * (1 / 4) := by
        exact mul_le_mul_of_nonneg_right hNleM (by norm_num)
      nlinarith
    have ht2le : t ^ 2 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left ht1 ht0
      nlinarith
    have hMge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hnum_le :
        ((m - 1 : ℕ) : ℝ) * t * (1 - t) + t ^ 2 ≤
          5 * (m : ℝ) / 4 := by
      nlinarith [hNprod_le, ht2le, hMge1]
    have hMsqpos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hmpos
    rw [div_le_iff₀ hMsqpos]
    calc
      ((m - 1 : ℕ) : ℝ) * t * (1 - t) + t ^ 2
        ≤ 5 * (m : ℝ) / 4 := hnum_le
      _ = 5 / (4 * (m : ℝ)) * (m : ℝ) ^ 2 := by
          field_simp [hmpos.ne']
  have hbad :
      (∑ k ∈ Finset.range m,
        if |(k : ℝ) / (m : ℝ) - t| > δ / 2 then w k else 0) ≤
        5 / ((m : ℝ) * δ ^ 2) := by
    have hDpos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hcoef_pos : 0 < (4 : ℝ) / δ ^ 2 :=
      div_pos (by norm_num) hDpos
    have hcoef_nonneg : 0 ≤ (4 : ℝ) / δ ^ 2 := le_of_lt hcoef_pos
    have hsum_le :
        (∑ k ∈ Finset.range m,
          if |(k : ℝ) / (m : ℝ) - t| > δ / 2 then w k else 0) ≤
        ∑ k ∈ Finset.range m,
          (4 / δ ^ 2) * (w k * (((k : ℝ) / (m : ℝ) - t) ^ 2)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hw_nonneg : 0 ≤ w k := by
        simp only [w]
        have h1t : 0 ≤ 1 - t := by linarith
        have hc : 0 ≤ (Nat.choose (m - 1) k : ℝ) := by
          exact_mod_cast Nat.zero_le (Nat.choose (m - 1) k)
        exact mul_nonneg (mul_nonneg hc (pow_nonneg ht0 k)) (pow_nonneg h1t _)
      by_cases hfar : |(k : ℝ) / (m : ℝ) - t| > δ / 2
      · rw [if_pos hfar]
        set d : ℝ := (k : ℝ) / (m : ℝ) - t
        have hhalf_pos : 0 < δ / 2 := by linarith
        have hsq_abs : (δ / 2) ^ 2 < |d| ^ 2 := by
          rw [sq_lt_sq]
          have hd_abs : |d| = |(k : ℝ) / (m : ℝ) - t| := rfl
          simpa [hd_abs, abs_of_pos hhalf_pos] using hfar
        have hsq : (δ / 2) ^ 2 < d ^ 2 := by
          simpa [sq_abs] using hsq_abs
        have hquarter : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
        have hmain : δ ^ 2 ≤ 4 * d ^ 2 := by nlinarith
        have hfrac : 1 ≤ (4 / δ ^ 2) * d ^ 2 := by
          calc
            1 = δ ^ 2 / δ ^ 2 := by field_simp [hDpos.ne']
            _ ≤ (4 * d ^ 2) / δ ^ 2 :=
              div_le_div_of_nonneg_right hmain (le_of_lt hDpos)
            _ = (4 / δ ^ 2) * d ^ 2 := by ring
        calc
          w k = 1 * w k := (one_mul (w k)).symm
          _ ≤ ((4 / δ ^ 2) * d ^ 2) * w k :=
            mul_le_mul_of_nonneg_right hfrac hw_nonneg
          _ = (4 / δ ^ 2) * (w k * d ^ 2) := by ring
      · rw [if_neg hfar]
        exact mul_nonneg hcoef_nonneg
          (mul_nonneg hw_nonneg (sq_nonneg ((k : ℝ) / (m : ℝ) - t)))
    calc
      (∑ k ∈ Finset.range m,
          if |(k : ℝ) / (m : ℝ) - t| > δ / 2 then w k else 0)
        ≤ ∑ k ∈ Finset.range m,
            (4 / δ ^ 2) *
              (w k * (((k : ℝ) / (m : ℝ) - t) ^ 2)) := hsum_le
      _ = (4 / δ ^ 2) *
            ∑ k ∈ Finset.range m,
              w k * (((k : ℝ) / (m : ℝ) - t) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ (4 / δ ^ 2) * (5 / (4 * (m : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hmoment hcoef_nonneg
      _ = 5 / ((m : ℝ) * δ ^ 2) := by
          field_simp [hmpos.ne', hδ.ne']
  simpa [w] using hbad
  /- @proof-region region.target-node.session.7e0cc6a6521ac171 end -/

end Statlib.Imported

