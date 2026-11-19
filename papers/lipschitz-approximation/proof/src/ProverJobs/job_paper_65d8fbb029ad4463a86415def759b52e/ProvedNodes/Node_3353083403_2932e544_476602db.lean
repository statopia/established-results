import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3353083403_2932e544 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (B : ℝ) (hB : 0 ≤ B) (f : (Fin d → ℝ) → ℝ)
    (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k ∧ h k ≤ 1)
    (x0 : Fin d → ℝ)
    (hx0 : ∀ k : Fin d, h k / 2 ≤ x0 k ∧ x0 k ≤ 1 - h k / 2)
    (β : Fin d → ℝ),
    (0 < s - (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) ∧ s - (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) ≤ 1 ∧
        s ≤ (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) + 1) ∧
      (∀ (w : Fin d → ℕ) (p : ℝ), 0 < p → p ≤ 1 →
        (∑ k : Fin d, (w k : ℝ)) + p < s →
        (∑ k : Fin d, w k ≤ Statlib.Imported.IntermediateMixed.smoothOrder s) ∧
          (((∑ k : Fin d, w k) = Statlib.Imported.IntermediateMixed.smoothOrder s ∧ p < s - (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ)) ∨
            (∑ k : Fin d, w k ≤ Statlib.Imported.IntermediateMixed.smoothOrder s - 1))) ∧
      (∀ x : Fin d → ℝ, (∀ k : Fin d, |x k - x0 k| ≤ h k / 2) → x ∈ Statlib.Imported.IntermediateMixed.unitCube d) ∧
      (∀ j : Fin d,
        (∀ k : Fin d,
          |(x0 - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k| ≤ h k / 2) ∧
        (∀ k : Fin d,
          |(x0 + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k| ≤ h k / 2) ∧
        x0 ∈ Statlib.Imported.IntermediateMixed.unitCube d ∧
        (x0 - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d ∧
        (x0 + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d) ∧
      (∀ (S : Finset (Fin d)) (v : Fin d → ℝ), (∀ k : Fin d, |v k| ≤ h k / 2) →
        (x0 + ∑ k ∈ S, (v k) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d) ∧
      ((2 : ℝ) ^ d > 0) ∧
      (0 ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (β k)) ∧
      (Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0 = 0 →
        |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (β k)) := by
  /- @proof-region region.target-node.session.638c14c5946b55ef begin -/
  intro d hd s hs B hB f h hh x0 hx0 β
  have hceil_ge : s ≤ (Int.ceil s : ℝ) := Int.le_ceil s
  have hceil_lt : (Int.ceil s : ℝ) < s + 1 := Int.ceil_lt_add_one s
  have hcZ : (0 : ℤ) < Int.ceil s := by
    have hpos : (0 : ℝ) < (Int.ceil s : ℝ) := lt_of_lt_of_le hs hceil_ge
    exact_mod_cast hpos
  have htoNat_eq : ((Int.ceil s).toNat : ℤ) = Int.ceil s := Int.toNat_of_nonneg (le_of_lt hcZ)
  have htoNatR : ((Int.ceil s).toNat : ℝ) = (Int.ceil s : ℝ) := by exact_mod_cast htoNat_eq
  have htoNat_ge : 1 ≤ (Int.ceil s).toNat := by
    have h1 : (1 : ℤ) ≤ ((Int.ceil s).toNat : ℤ) := by rw [htoNat_eq]; omega
    exact_mod_cast h1
  have hcast : (((Int.ceil s).toNat - 1 : ℕ) : ℝ) = (Int.ceil s : ℝ) - 1 := by
    rw [Nat.cast_sub htoNat_ge, htoNatR, Nat.cast_one]
  have hU : (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) = (Int.ceil s : ℝ) - 1 := by
    unfold Statlib.Imported.IntermediateMixed.smoothOrder
    exact hcast
  have hpart1 : 0 < s - (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) ∧ s - (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) ≤ 1 ∧ s ≤ (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) + 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hU]; linarith
    · rw [hU]; linarith
    · rw [hU]; linarith
  have hconj2 : ∀ (w : Fin d → ℕ) (p : ℝ), 0 < p → p ≤ 1 →
      (∑ k : Fin d, (w k : ℝ)) + p < s →
      (∑ k : Fin d, w k ≤ Statlib.Imported.IntermediateMixed.smoothOrder s) ∧
        (((∑ k : Fin d, w k) = Statlib.Imported.IntermediateMixed.smoothOrder s ∧ p < s - (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ)) ∨
          (∑ k : Fin d, w k ≤ Statlib.Imported.IntermediateMixed.smoothOrder s - 1)) := by
    intro w p hp hp1 hWp
    have hWr_eq : ((∑ k : Fin d, w k : ℕ) : ℝ) = ∑ k : Fin d, (w k : ℝ) := by
      rw [Nat.cast_sum]
    have hWle : (∑ k : Fin d, w k) ≤ Statlib.Imported.IntermediateMixed.smoothOrder s := by
      by_contra hcon
      have hge : Statlib.Imported.IntermediateMixed.smoothOrder s + 1 ≤ ∑ k : Fin d, w k := by omega
      have hgeR : (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) + 1 ≤ ((∑ k : Fin d, w k : ℕ) : ℝ) := by exact_mod_cast hge
      rw [hWr_eq] at hgeR
      linarith [hWp, hpart1.2.2, hp]
    refine ⟨hWle, ?_⟩
    by_cases hWeq : (∑ k : Fin d, w k) = Statlib.Imported.IntermediateMixed.smoothOrder s
    · left
      refine ⟨hWeq, ?_⟩
      have hWrU : (∑ k : Fin d, (w k : ℝ)) = (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) := by
        rw [← hWr_eq, hWeq]
      linarith [hWp, hWrU]
    · right
      omega
  have hconj3 : ∀ x : Fin d → ℝ, (∀ k : Fin d, |x k - x0 k| ≤ h k / 2) → x ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro x hx
    have hmem : ∀ k, 0 ≤ x k ∧ x k ≤ 1 := by
      intro k
      have hb := hx k
      rw [abs_le] at hb
      have h2 := hx0 k
      constructor <;> linarith [hb.1, hb.2, h2.1, h2.2]
    rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc]
    exact ⟨fun k => (hmem k).1, fun k => (hmem k).2⟩
  have hconj6 : ((2 : ℝ) ^ d > 0) := by positivity
  have hconj7 : 0 ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (β k) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hprod : 0 ≤ ∏ k : Fin d, (h k) ^ (β k) := by
      apply Finset.prod_nonneg
      intro k hk
      exact (Real.rpow_pos_of_pos (hh k).1 (β k)).le
    exact mul_nonneg (mul_nonneg h2.le hB) hprod
  have hconj8 : (Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0 = 0 →
      |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (β k)) := by
    intro h0
    rw [h0, abs_zero]
    exact hconj7
  have hconj4 : ∀ j : Fin d,
      (∀ k : Fin d,
        |(x0 - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k| ≤ h k / 2) ∧
      (∀ k : Fin d,
        |(x0 + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k| ≤ h k / 2) ∧
      x0 ∈ Statlib.Imported.IntermediateMixed.unitCube d ∧
      (x0 - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d ∧
      (x0 + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro j
    have hbase : ∀ k : Fin d, |(h j / 2) * (Pi.single j (1 : ℝ) : Fin d → ℝ) k| ≤ h k / 2 := by
      intro k
      by_cases hk : k = j
      · rw [hk, Pi.single_eq_same, mul_one, abs_of_nonneg (by linarith [(hh j).1])]
      · have hsk : (Pi.single j (1 : ℝ) : Fin d → ℝ) k = 0 := by
          first
            | simp [Pi.single_apply, hk, Ne.symm hk]
            | simp [Pi.single_eq_of_ne, hk, Ne.symm hk]
            | rw [Pi.single_eq_of_ne (Ne.symm hk)]
            | rw [Pi.single_eq_of_ne hk]
        rw [hsk, mul_zero, abs_zero]
        linarith [(hh k).1]
    have hdown_ball : ∀ k : Fin d,
        |(x0 - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k| ≤ h k / 2 := by
      intro k
      have e1 : (x0 - (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k
          = -((h j / 2) * (Pi.single j (1 : ℝ) : Fin d → ℝ) k) := by
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1, abs_neg]
      exact hbase k
    have hup_ball : ∀ k : Fin d,
        |(x0 + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k| ≤ h k / 2 := by
      intro k
      have e1 : (x0 + (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ)) k - x0 k
          = ((h j / 2) * (Pi.single j (1 : ℝ) : Fin d → ℝ) k) := by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1]
      exact hbase k
    exact ⟨hdown_ball, hup_ball,
      hconj3 x0 (fun k => by rw [sub_self, abs_zero]; linarith [(hh k).1]),
      hconj3 _ hdown_ball, hconj3 _ hup_ball⟩
  have hconj5 : ∀ (S : Finset (Fin d)) (v : Fin d → ℝ), (∀ k : Fin d, |v k| ≤ h k / 2) →
      (x0 + ∑ k ∈ S, (v k) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro S v hv
    apply hconj3
    intro m
    have hterm : ∀ k : Fin d, (v k • (Pi.single k (1 : ℝ) : Fin d → ℝ)) m = if k = m then v k else 0 := by
      intro k
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hkm : k = m
      · rw [if_pos hkm, ← hkm, Pi.single_eq_same, mul_one]
      · rw [if_neg hkm]
        have hz : (Pi.single k (1 : ℝ) : Fin d → ℝ) m = 0 := by
          simp [Pi.single_apply, hkm, Ne.symm hkm]
        rw [hz, mul_zero]
    have hcollapse : (∑ k ∈ S, (if k = m then v k else 0)) = if m ∈ S then v m else 0 := by
      rw [Finset.sum_ite_eq' S m v]
    have hcoord : (x0 + ∑ k ∈ S, (v k) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) m - x0 m
        = if m ∈ S then v m else 0 := by
      have hsum : (∑ k ∈ S, (v k) • (Pi.single k (1 : ℝ) : Fin d → ℝ)) m
          = ∑ k ∈ S, (if k = m then v k else 0) := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl (fun k _ => hterm k)
      rw [Pi.add_apply, hsum, show (x0 m + ∑ k ∈ S, (if k = m then v k else 0)) - x0 m
          = (∑ k ∈ S, (if k = m then v k else 0)) from by ring]
      exact hcollapse
    rw [hcoord]
    by_cases hmem : m ∈ S
    · rw [if_pos hmem]; exact hv m
    · rw [if_neg hmem, abs_zero]; linarith [(hh m).1]
  exact ⟨hpart1, hconj2, hconj3, hconj4, hconj5, hconj6, hconj7, hconj8⟩
  /- @proof-region region.target-node.session.638c14c5946b55ef end -/

end Statlib.Imported
end

