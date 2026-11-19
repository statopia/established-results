import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_2531094377_04ef8941 : ∀ (k m B : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hkm : k ≤ 2 ^ m) (hB : 1 ≤ B)
    (psi : ℝ → ℝ → ℝ)
    (h_range : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ psi u v ∧ psi u v ≤ 1)
    (h_err : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      |psi u v - u * v| ≤ 6 * twoPowNeg (2 * B))
    (h_zero_left : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → psi 0 t = 0)
    (h_zero_right : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → psi t 0 = 0)
    (x : Fin k → ℝ) (hx : ∀ j : Fin k, 0 ≤ x j ∧ x j ≤ 1),
    (let xpad : ℕ → ℝ := fun j => if h : j < k then x ⟨j, h⟩ else 1
     let step : (ℕ → ℝ) → ℕ → ℝ := fun g j => psi (g (2 * j)) (g (2 * j + 1))
     let Z : ℕ → ℕ → ℝ := fun r =>
       Nat.rec (motive := fun _ => ℕ → ℝ) xpad (fun _ g => step g) r
     let phi : ℝ := Z m 0
     0 ≤ phi ∧ phi ≤ 1 ∧
       ((∏ j : Fin k, x j) = 0 → phi = 0) ∧
       |phi - ∏ j : Fin k, x j| ≤ 6 * ((2 : ℝ) ^ m - 1) * twoPowNeg (2 * B)) := by
  /- @proof-region region.target-node.session.466269117e2fea9d begin -/
  intro k m B hk hm hkm hB psi h_range h_err h_zero_left h_zero_right x hx
  let xpad : ℕ → ℝ := fun j => if h : j < k then x ⟨j, h⟩ else 1
  let step : (ℕ → ℝ) → ℕ → ℝ := fun g j => psi (g (2 * j)) (g (2 * j + 1))
  let Z : ℕ → ℕ → ℝ := fun r =>
    Nat.rec (motive := fun _ => ℕ → ℝ) xpad (fun _ g => step g) r
  let phi : ℝ := Z m 0
  change 0 ≤ phi ∧ phi ≤ 1 ∧
      ((∏ j : Fin k, x j) = 0 → phi = 0) ∧
      |phi - ∏ j : Fin k, x j| ≤ 6 * ((2 : ℝ) ^ m - 1) * twoPowNeg (2 * B)
  have hxpad : ∀ j : ℕ, 0 ≤ xpad j ∧ xpad j ≤ 1 := by
    intro j
    dsimp only [xpad]
    by_cases h : j < k
    · rw [dif_pos h]; exact hx ⟨j, h⟩
    · rw [dif_neg h]; exact ⟨zero_le_one, le_rfl⟩
  have hZ_bound : ∀ r j, 0 ≤ Z r j ∧ Z r j ≤ 1 := by
    intro r
    induction r with
    | zero =>
      intro j
      exact hxpad j
    | succ r ih =>
      intro j
      exact h_range _ _ (ih (2 * j)).1 (ih (2 * j)).2 (ih (2 * j + 1)).1 (ih (2 * j + 1)).2
  let P : ℕ → ℕ → ℝ := fun r j => ∏ t ∈ Finset.range (2 ^ r), xpad (j * 2 ^ r + t)
  have hP_bound : ∀ r j, 0 ≤ P r j ∧ P r j ≤ 1 := by
    intro r j
    refine ⟨?_, ?_⟩
    · dsimp only [P]
      exact Finset.prod_nonneg (fun t _ => (hxpad _).1)
    · dsimp only [P]
      exact Finset.prod_le_one (fun t _ => (hxpad _).1) (fun t _ => (hxpad _).2)
  have hP_zero : ∀ j : ℕ, P 0 j = xpad j := by
    intro j
    dsimp only [P]
    rw [pow_zero, Finset.prod_range_one]
    simp
  have hP_succ : ∀ r j : ℕ, P (r + 1) j = P r (2 * j) * P r (2 * j + 1) := by
    intro r j
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
      rw [pow_succ]; ring
    have e1 : ∏ t ∈ Finset.range (2 ^ r), xpad (j * (2 ^ r + 2 ^ r) + t)
        = ∏ t ∈ Finset.range (2 ^ r), xpad (2 * j * 2 ^ r + t) := by
      exact Finset.prod_congr rfl (fun t _ => by
        have hh : j * (2 ^ r + 2 ^ r) = 2 * j * 2 ^ r := by ring
        rw [hh])
    have e2 : ∏ t ∈ Finset.range (2 ^ r), xpad (j * (2 ^ r + 2 ^ r) + (2 ^ r + t))
        = ∏ t ∈ Finset.range (2 ^ r), xpad ((2 * j + 1) * 2 ^ r + t) := by
      exact Finset.prod_congr rfl (fun t _ => by
        rw [← Nat.add_assoc]
        have hh : j * (2 ^ r + 2 ^ r) + 2 ^ r = (2 * j + 1) * 2 ^ r := by ring
        rw [hh])
    dsimp only [P]
    rw [h2, Finset.prod_range_add, e1, e2]
  have hPm : P m 0 = ∏ t ∈ Finset.range (2 ^ m), xpad t := by
    dsimp only [P]
    simp
  have hsub : Finset.range k ⊆ Finset.range (2 ^ m) := by
    intro t ht
    simp only [Finset.mem_range] at ht ⊢
    omega
  have htail : ∀ t ∈ Finset.range (2 ^ m), t ∉ Finset.range k → xpad t = 1 := by
    intro t _ ht
    simp only [Finset.mem_range, not_lt] at ht
    have hnk : ¬ t < k := by omega
    dsimp only [xpad]
    rw [dif_neg hnk]
  have h1 : ∏ t ∈ Finset.range k, xpad t = ∏ t ∈ Finset.range (2 ^ m), xpad t :=
    Finset.prod_subset hsub htail
  have h3 : ∏ i : Fin k, xpad (i : ℕ) = ∏ i ∈ Finset.range k, xpad i :=
    Fin.prod_univ_eq_prod_range xpad k
  have h4 : ∏ i : Fin k, x i = ∏ i : Fin k, xpad (i : ℕ) := by
    exact Finset.prod_congr rfl (fun i _ => by
      have hi : (i : ℕ) < k := i.isLt
      dsimp only [xpad]
      rw [dif_pos hi])
  have hPF : P m 0 = ∏ j : Fin k, x j := by
    rw [hPm, ← h1, ← h3, ← h4]
  have htri : ∀ x y z : ℝ, |x - z| ≤ |x - y| + |y - z| := by
    intro x y z
    have h : x - z = (x - y) + (y - z) := by ring
    rw [h]
    exact abs_add_le _ _
  have herr : ∀ r j : ℕ, |Z r j - P r j| ≤ 6 * ((2 : ℝ) ^ r - 1) * twoPowNeg (2 * B) := by
    intro r
    induction r with
    | zero =>
      intro j
      have hz : Z 0 j = P 0 j := by
        show xpad j = P 0 j
        rw [hP_zero j]
      have h0 : 6 * ((2 : ℝ) ^ 0 - 1) * twoPowNeg (2 * B) = 0 := by norm_num
      rw [hz, sub_self, abs_zero, h0]
    | succ r ih =>
      intro j
      have hZs : Z (r + 1) j = psi (Z r (2 * j)) (Z r (2 * j + 1)) := rfl
      have hPs : P (r + 1) j = P r (2 * j) * P r (2 * j + 1) := hP_succ r j
      rw [hZs, hPs]
      set a : ℝ := Z r (2 * j)
      set b : ℝ := Z r (2 * j + 1)
      set c : ℝ := P r (2 * j)
      set d : ℝ := P r (2 * j + 1)
      have ha : 0 ≤ a ∧ a ≤ 1 := hZ_bound r (2 * j)
      have hb : 0 ≤ b ∧ b ≤ 1 := hZ_bound r (2 * j + 1)
      have hc : 0 ≤ c ∧ c ≤ 1 := hP_bound r (2 * j)
      have hd : 0 ≤ d ∧ d ≤ 1 := hP_bound r (2 * j + 1)
      have e1 : |psi a b - a * b| ≤ 6 * twoPowNeg (2 * B) := h_err a b ha.1 ha.2 hb.1 hb.2
      have e2 : |a * b - c * d| ≤ |a - c| + |b - d| := by
        have hsplit : a * b - c * d = (a - c) * b + c * (b - d) := by ring
        rw [hsplit]
        have hb1 : |b| ≤ 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
        have hc1 : |c| ≤ 1 := by rw [abs_of_nonneg hc.1]; exact hc.2
        have habs : 0 ≤ |a - c| := abs_nonneg _
        have hbds : 0 ≤ |b - d| := abs_nonneg _
        calc |(a - c) * b + c * (b - d)| ≤ |(a - c) * b| + |c * (b - d)| :=
              abs_add_le ((a - c) * b) (c * (b - d))
          _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
          _ ≤ |a - c| * 1 + 1 * |b - d| := by
              have h1' : |a - c| * |b| ≤ |a - c| * 1 := mul_le_mul_of_nonneg_left hb1 habs
              have h2' : |c| * |b - d| ≤ 1 * |b - d| := mul_le_mul_of_nonneg_right hc1 hbds
              linarith
          _ = |a - c| + |b - d| := by ring
      have h1E : |a - c| ≤ 6 * ((2 : ℝ) ^ r - 1) * twoPowNeg (2 * B) := ih (2 * j)
      have h2E : |b - d| ≤ 6 * ((2 : ℝ) ^ r - 1) * twoPowNeg (2 * B) := ih (2 * j + 1)
      calc |psi a b - c * d| ≤ |psi a b - a * b| + |a * b - c * d| := htri _ _ _
        _ ≤ 6 * twoPowNeg (2 * B) + (6 * ((2 : ℝ) ^ r - 1) * twoPowNeg (2 * B) +
              6 * ((2 : ℝ) ^ r - 1) * twoPowNeg (2 * B)) := by linarith [e1, e2, h1E, h2E]
        _ = 6 * ((2 : ℝ) ^ (r + 1) - 1) * twoPowNeg (2 * B) := by
              rw [pow_succ]; ring
  have hzero : (∏ j : Fin k, x j) = 0 → phi = 0 := by
    intro hprod
    obtain ⟨j0, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod
    let i0 : ℕ := (j0 : ℕ)
    have hi0k : i0 < k := j0.isLt
    have hi0 : xpad i0 = 0 := by
      dsimp only [xpad]
      rw [dif_pos hi0k]
      exact hj0
    have hZ0 : ∀ r, Z r (i0 / 2 ^ r) = 0 := by
      intro r
      induction r with
      | zero =>
        rw [pow_zero, Nat.div_one]
        exact hi0
      | succ r ih =>
        have hq2 : i0 / 2 ^ (r + 1) = i0 / 2 ^ r / 2 := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        rw [hq2]
        have hZs : Z (r + 1) (i0 / 2 ^ r / 2)
            = psi (Z r (2 * (i0 / 2 ^ r / 2))) (Z r (2 * (i0 / 2 ^ r / 2) + 1)) := rfl
        rw [hZs]
        have hid := Nat.mod_add_div (i0 / 2 ^ r) 2
        rcases Nat.mod_two_eq_zero_or_one (i0 / 2 ^ r) with h2 | h2
        · have hq : i0 / 2 ^ r = 2 * ((i0 / 2 ^ r) / 2) := by omega
          have hz : Z r (2 * ((i0 / 2 ^ r) / 2)) = 0 := by rw [← hq]; exact ih
          rw [hz]
          exact h_zero_left _ (hZ_bound r (2 * ((i0 / 2 ^ r) / 2) + 1)).1
            (hZ_bound r (2 * ((i0 / 2 ^ r) / 2) + 1)).2
        · have hq : i0 / 2 ^ r = 2 * ((i0 / 2 ^ r) / 2) + 1 := by omega
          have hz : Z r (2 * ((i0 / 2 ^ r) / 2) + 1) = 0 := by rw [← hq]; exact ih
          rw [hz]
          exact h_zero_right _ (hZ_bound r (2 * ((i0 / 2 ^ r) / 2))).1
            (hZ_bound r (2 * ((i0 / 2 ^ r) / 2))).2
    have him : i0 < 2 ^ m := lt_of_lt_of_le hi0k hkm
    have h0 : i0 / 2 ^ m = 0 := Nat.div_eq_of_lt him
    have hfin0 : Z m (i0 / 2 ^ m) = 0 := hZ0 m
    rw [h0] at hfin0
    exact hfin0
  refine ⟨(hZ_bound m 0).1, (hZ_bound m 0).2, hzero, ?_⟩
  have hfin : |Z m 0 - P m 0| ≤ 6 * ((2 : ℝ) ^ m - 1) * twoPowNeg (2 * B) := herr m 0
  rw [hPF] at hfin
  exact hfin

  /- @proof-region region.target-node.session.466269117e2fea9d end -/

end Imported
end Statlib

