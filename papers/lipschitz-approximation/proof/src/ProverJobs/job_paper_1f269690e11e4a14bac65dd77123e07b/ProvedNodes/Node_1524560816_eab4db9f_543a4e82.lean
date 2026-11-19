import Lean
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Vocabulary
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Base
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.ProvedNodes.Node_1964443313_c92ee21b_d37b58af
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.ProvedNodes.Node_3521513866_8f122286_d623f5e7

namespace PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b


open scoped BigOperators
open Classical Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b.Statlib.Imported

open scoped BigOperators
open Classical Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1524560816_eab4db9f : ∀ (m : ℕ) (c ε : ℝ)
    (W1 : Matrix (Fin (m + 4)) (Fin (m + 2)) ℝ)
    (W2 : Matrix (Fin (m + 1)) (Fin (m + 4)) ℝ)
    (hc_pos : 0 < c) (hc_sq : c * c = 1 / 2) (hε : ε = 1 ∨ ε = -1)
    (hW1 : ∀ (j : Fin (m + 4)) (k : Fin (m + 2)),
      W1 j k = (if j.val < m then (if k.val = 2 + j.val then (1 : ℝ) else 0)
        else if j.val = m then (if k.val = 0 ∨ k.val = 1 then c else 0)
        else if j.val = m + 1 then (if k.val = 0 ∨ k.val = 1 then -c else 0)
        else if j.val = m + 2 then (if k.val = 0 then c else if k.val = 1 then -c else 0)
        else if j.val = m + 3 then (if k.val = 0 then -c else if k.val = 1 then c else 0)
        else 0))
    (hW2 : ∀ (i : Fin (m + 1)) (j : Fin (m + 4)),
      W2 i j = (if i.val = 0 then
          (if j.val = m then c else if j.val = m + 1 then -c
            else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0)
        else if j.val = i.val - 1 then (1 : ℝ) else 0)),
    (∀ I ∈ admissibleIdx W1 (0 : Fin (m + 4) → ℝ), subOpNorm W1 I Finset.univ ≤ 1) ∧
    (∀ J ∈ admissibleIdx W1 (0 : Fin (m + 4) → ℝ), subOpNorm W2 Finset.univ J ≤ 1) := by
  /- @proof-region region.target-node.session.014f86fae08cc65c begin -/
  intro m c ε W1 W2 hc_pos hc_sq hε hW1 hW2
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have h2c_le : 2 * c * c ≤ 1 := by nlinarith [hc_sq]
  have habs_c : |c| = c := abs_of_pos hc_pos
  have habs_ε : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  let rm : Fin (m + 4) := ⟨m, by omega⟩
  let rm1 : Fin (m + 4) := ⟨m + 1, by omega⟩
  let rm2 : Fin (m + 4) := ⟨m + 2, by omega⟩
  let rm3 : Fin (m + 4) := ⟨m + 3, by omega⟩
  let k0 : Fin (m + 2) := ⟨0, by omega⟩
  let k1 : Fin (m + 2) := ⟨1, by omega⟩
  have hk0v : k0.val = 0 := rfl
  have hk1v : k1.val = 1 := rfl
  have hrmv : rm.val = m := rfl
  have hrm1v : rm1.val = m + 1 := rfl
  have hrm2v : rm2.val = m + 2 := rfl
  have hrm3v : rm3.val = m + 3 := rfl
  have hk01 : k0 ≠ k1 := by
    intro heq
    have hv : k0.val = k1.val := congrArg Fin.val heq
    rw [hk0v, hk1v] at hv
    omega
  have hrm_ne_rm1 : rm ≠ rm1 := by
    intro heq
    have hv : rm.val = rm1.val := congrArg Fin.val heq
    rw [hrmv, hrm1v] at hv
    omega
  have hrm2_ne_rm3 : rm2 ≠ rm3 := by
    intro heq
    have hv : rm2.val = rm3.val := congrArg Fin.val heq
    rw [hrm2v, hrm3v] at hv
    omega
  have hk10 : k1 ≠ k0 := fun h => hk01 h.symm
  have hiff0 : ∀ k : Fin (m + 2), ((k = k0) ↔ (k.val = 0)) := by
    intro k
    exact ⟨fun h => by rw [h], fun h => Fin.ext (by rw [h])⟩
  have hiff1 : ∀ k : Fin (m + 2), ((k = k1) ↔ (k.val = 1)) := by
    intro k
    exact ⟨fun h => by rw [h], fun h => Fin.ext (by rw [h])⟩
  have single_sum : ∀ (p : Fin (m + 2)) (a : ℝ), (∑ k : Fin (m + 2), (if k = p then a else 0)) = a := by
    intro p a
    have hs : (∑ k : Fin (m + 2), (if k = p then a else 0)) = (if p = p then a else 0) :=
      Finset.sum_eq_single p (fun b _ hb => by rw [if_neg hb]) (fun hp => absurd (Finset.mem_univ p) hp)
    simpa using hs
  have single_sq : ∀ (p : Fin (m + 2)) (a : ℝ),
      (∑ k : Fin (m + 2), ((if k = p then a else 0) * (if k = p then a else 0))) = a * a := by
    intro p a
    have h : ∀ k : Fin (m + 2), ((if k = p then a else 0) * (if k = p then a else 0)) = (if k = p then a * a else 0) := by
      intro k
      by_cases hk : k = p <;> simp [hk]
    rw [Finset.sum_congr rfl (fun k _ => h k), single_sum p (a * a)]
  have double_sum : ∀ (a b : ℝ), (∑ k : Fin (m + 2), (if k = k0 then a else if k = k1 then b else 0)) = a + b := by
    intro a b
    have hsplit : ∀ k : Fin (m + 2), (if k = k0 then a else if k = k1 then b else 0) = (if k = k0 then a else 0) + (if k = k1 then b else 0) := by
      intro k
      by_cases h0 : k = k0
      · have hk : ¬ (k = k1) := fun hh => hk01 (h0.symm.trans hh)
        simp [if_pos h0, if_neg hk]
      · by_cases h1 : k = k1
        · simp [if_neg h0, if_pos h1]
        · simp [if_neg h0, if_neg h1]
    calc (∑ k : Fin (m + 2), (if k = k0 then a else if k = k1 then b else 0))
        = (∑ k : Fin (m + 2), ((if k = k0 then a else 0) + (if k = k1 then b else 0))) := Finset.sum_congr rfl (fun k _ => hsplit k)
      _ = (∑ k : Fin (m + 2), (if k = k0 then a else 0)) + (∑ k : Fin (m + 2), (if k = k1 then b else 0)) := Finset.sum_add_distrib
      _ = a + b := by rw [single_sum k0 a, single_sum k1 b]
  have pair_prod : ∀ (a b a' b' : ℝ),
      (∑ k : Fin (m + 2), ((if k = k0 then a else if k = k1 then b else 0) * (if k = k0 then a' else if k = k1 then b' else 0))) = a * a' + b * b' := by
    intro a b a' b'
    have hsplit : ∀ k : Fin (m + 2), ((if k = k0 then a else if k = k1 then b else 0) * (if k = k0 then a' else if k = k1 then b' else 0)) = (if k = k0 then a * a' else if k = k1 then b * b' else 0) := by
      intro k
      by_cases h0 : k = k0
      · have hk : ¬ (k = k1) := fun hh => hk01 (h0.symm.trans hh)
        simp [if_pos h0, if_neg hk]
      · by_cases h1 : k = k1
        · simp [if_neg h0, if_pos h1]
        · simp [if_neg h0, if_neg h1]
    calc (∑ k : Fin (m + 2), ((if k = k0 then a else if k = k1 then b else 0) * (if k = k0 then a' else if k = k1 then b' else 0)))
        = (∑ k : Fin (m + 2), (if k = k0 then a * a' else if k = k1 then b * b' else 0)) := Finset.sum_congr rfl (fun k _ => hsplit k)
      _ = a * a' + b * b' := double_sum _ _
  have ss_prod : ∀ (p q : Fin (m + 2)) (a b : ℝ), p ≠ q →
      (∑ k : Fin (m + 2), ((if k = p then a else 0) * (if k = q then b else 0))) = 0 := by
    intro p q a b hpq
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k = p
    · simp [h, hpq]
    · simp [h]
  have mixed_prod : ∀ (p : Fin (m + 2)) (a a' b' : ℝ), p ≠ k0 → p ≠ k1 →
      (∑ k : Fin (m + 2), ((if k = p then a else 0) * (if k = k0 then a' else if k = k1 then b' else 0))) = 0 := by
    intro p a a' b' hp0 hp1
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k = p
    · simp [h, hp0, hp1]
    · simp [h]
  have mixed_prod' : ∀ (p : Fin (m + 2)) (a a' b' : ℝ), p ≠ k0 → p ≠ k1 →
      (∑ k : Fin (m + 2), ((if k = k0 then a' else if k = k1 then b' else 0) * (if k = p then a else 0))) = 0 := by
    intro p a a' b' hp0 hp1
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k = p
    · simp [h, hp0, hp1]
    · simp [h]
  have hrow_pas : ∀ (i : Fin (m + 4)) (hi : i.val < m) (k : Fin (m + 2)),
      W1 i k = (if k.val = 2 + i.val then (1 : ℝ) else 0) := by
    intro i hi k
    rw [hW1 i k, if_pos hi]
  have hrow_pas_pt : ∀ (i : Fin (m + 4)) (hi : i.val < m) (k : Fin (m + 2)),
      W1 i k = (if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) := by
    intro i hi k
    rw [hrow_pas i hi k]
    by_cases h : k.val = 2 + i.val
    · have hk : k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) := Fin.ext h
      simp [h, hk]
    · have hk : ¬ (k = (⟨2 + i.val, by omega⟩ : Fin (m + 2))) := fun hh => h (by rw [hh])
      simp [h, hk]
  have hrow_m : ∀ k : Fin (m + 2), W1 rm k = (if k = k0 then c else if k = k1 then c else 0) := by
    intro k
    rw [hW1, hrmv, if_neg (lt_irrefl m), if_pos rfl]
    simp only [hiff0 k, hiff1 k]
    by_cases hc0 : k.val = 0 <;> by_cases hc1 : k.val = 1 <;> simp [hc0, hc1]
  have hrow_m1 : ∀ k : Fin (m + 2), W1 rm1 k = (if k = k0 then -c else if k = k1 then -c else 0) := by
    intro k
    rw [hW1, hrm1v, if_neg (by omega : ¬ (m + 1 < m)), if_neg (by omega : ¬ (m + 1 = m)), if_pos rfl]
    simp only [hiff0 k, hiff1 k]
    by_cases hc0 : k.val = 0 <;> by_cases hc1 : k.val = 1 <;> simp [hc0, hc1]
  have hrow_m2 : ∀ k : Fin (m + 2), W1 rm2 k = (if k = k0 then c else if k = k1 then -c else 0) := by
    intro k
    rw [hW1, hrm2v, if_neg (by omega : ¬ (m + 2 < m)), if_neg (by omega : ¬ (m + 2 = m)),
      if_neg (by omega : ¬ (m + 2 = m + 1)), if_pos rfl]
    simp only [hiff0 k, hiff1 k]
  have hrow_m3 : ∀ k : Fin (m + 2), W1 rm3 k = (if k = k0 then -c else if k = k1 then c else 0) := by
    intro k
    rw [hW1, hrm3v, if_neg (by omega : ¬ (m + 3 < m)), if_neg (by omega : ¬ (m + 3 = m)),
      if_neg (by omega : ¬ (m + 3 = m + 1)), if_neg (by omega : ¬ (m + 3 = m + 2)), if_pos rfl]
    simp only [hiff0 k, hiff1 k]
  have hneg_m_m1 : rowsAreNeg W1 (0 : Fin (m + 4) → ℝ) rm rm1 := by
    refine ⟨?_, by simp⟩
    intro k
    rw [hrow_m k, hrow_m1 k]
    by_cases h0 : k = k0 <;> by_cases h1 : k = k1 <;> simp [h0, h1, hk01, hk10]
  have hneg_m1_m : rowsAreNeg W1 (0 : Fin (m + 4) → ℝ) rm1 rm := by
    refine ⟨?_, by simp⟩
    intro k
    rw [hrow_m1 k, hrow_m k]
    by_cases h0 : k = k0 <;> by_cases h1 : k = k1 <;> simp [h0, h1, hk01, hk10]
  have hneg_m2_m3 : rowsAreNeg W1 (0 : Fin (m + 4) → ℝ) rm2 rm3 := by
    refine ⟨?_, by simp⟩
    intro k
    rw [hrow_m2 k, hrow_m3 k]
    by_cases h0 : k = k0 <;> by_cases h1 : k = k1 <;> simp [h0, h1, hk01, hk10]
  have hneg_m3_m2 : rowsAreNeg W1 (0 : Fin (m + 4) → ℝ) rm3 rm2 := by
    refine ⟨?_, by simp⟩
    intro k
    rw [hrow_m3 k, hrow_m2 k]
    by_cases h0 : k = k0 <;> by_cases h1 : k = k1 <;> simp [h0, h1, hk01, hk10]
  have hspec : ∀ i : Fin (m + 4), ¬ i.val < m → i = rm ∨ i = rm1 ∨ i = rm2 ∨ i = rm3 := by
    intro i hi
    have h4 : i.val = m ∨ i.val = m + 1 ∨ i.val = m + 2 ∨ i.val = m + 3 := by omega
    rcases h4 with h | h | h | h
    · exact Or.inl (Fin.ext (by rw [h]))
    · exact Or.inr (Or.inl (Fin.ext (by rw [h])))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext (by rw [h]))))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext (by rw [h]))))
  have dot_test : (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then c else 0) * (if k = k0 then c else if k = k1 then -c else 0))) = 0 := by
    rw [pair_prod]
    ring
  constructor
  · intro I hI
    have hadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ rowsAreNeg W1 (0 : Fin (m + 4) → ℝ) i j := by
      have h := hI
      simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at h
      exact h.2
    refine statopia_math_node_3521513866_8f122286 (m + 4) (m + 2) W1 I ?_ ?_
    · intro i _
      by_cases hi : i.val < m
      · calc (∑ k : Fin (m + 2), (W1 i k) ^ 2)
            = (∑ k : Fin (m + 2), ((if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * (if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_pas_pt i hi k]; ring)
          _ = 1 * 1 := single_sq _ 1
          _ = 1 := by norm_num
      · rcases hspec i hi with h1 | h1 | h1 | h1 <;> rw [h1]
        · calc (∑ k : Fin (m + 2), (W1 rm k) ^ 2)
              = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then c else 0) * (if k = k0 then c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m k]; ring)
            _ = c * c + c * c := pair_prod c c c c
            _ = 1 := by nlinarith [hc_sq]
        · calc (∑ k : Fin (m + 2), (W1 rm1 k) ^ 2)
              = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then -c else 0) * (if k = k0 then -c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m1 k]; ring)
            _ = -c * -c + -c * -c := pair_prod (-c) (-c) (-c) (-c)
            _ = 1 := by nlinarith [hc_sq]
        · calc (∑ k : Fin (m + 2), (W1 rm2 k) ^ 2)
              = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then -c else 0) * (if k = k0 then c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m2 k]; ring)
            _ = c * c + -c * -c := pair_prod c (-c) c (-c)
            _ = 1 := by nlinarith [hc_sq]
        · calc (∑ k : Fin (m + 2), (W1 rm3 k) ^ 2)
              = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then c else 0) * (if k = k0 then -c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m3 k]; ring)
            _ = -c * -c + c * c := pair_prod (-c) c (-c) c
            _ = 1 := by nlinarith [hc_sq]
    · intro i hiI j hjI hij
      have hp0 : ∀ (i : Fin (m + 4)) (hi : i.val < m), (⟨2 + i.val, by omega⟩ : Fin (m + 2)) ≠ k0 := by
        intro i hi heq
        have hv : (⟨2 + i.val, by omega⟩ : Fin (m + 2)).val = k0.val := congrArg Fin.val heq
        rw [hk0v] at hv
        have hv2 : 2 + i.val = 0 := hv
        omega
      have hp1 : ∀ (i : Fin (m + 4)) (hi : i.val < m), (⟨2 + i.val, by omega⟩ : Fin (m + 2)) ≠ k1 := by
        intro i hi heq
        have hv : (⟨2 + i.val, by omega⟩ : Fin (m + 2)).val = k1.val := congrArg Fin.val heq
        rw [hk1v] at hv
        have hv2 : 2 + i.val = 1 := hv
        omega
      by_cases hi : i.val < m
      · by_cases hj : j.val < m
        · have hpij : (⟨2 + i.val, by omega⟩ : Fin (m + 2)) ≠ (⟨2 + j.val, by omega⟩ : Fin (m + 2)) := by
            intro heq
            have hv : (⟨2 + i.val, by omega⟩ : Fin (m + 2)).val = (⟨2 + j.val, by omega⟩ : Fin (m + 2)).val := congrArg Fin.val heq
            have hv2 : 2 + i.val = 2 + j.val := hv
            exact hij (Fin.ext (by omega))
          calc (∑ k : Fin (m + 2), W1 i k * W1 j k)
              = (∑ k : Fin (m + 2), ((if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * (if k = (⟨2 + j.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_pas_pt i hi k, hrow_pas_pt j hj k])
            _ = 0 := ss_prod _ _ 1 1 hpij
        · rcases hspec j hj with h2 | h2 | h2 | h2 <;> rw [h2]
          · calc (∑ k : Fin (m + 2), W1 i k * W1 rm k)
                = (∑ k : Fin (m + 2), ((if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * (if k = k0 then c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_pas_pt i hi k, hrow_m k])
              _ = 0 := mixed_prod _ 1 c c (hp0 i hi) (hp1 i hi)
          · calc (∑ k : Fin (m + 2), W1 i k * W1 rm1 k)
                = (∑ k : Fin (m + 2), ((if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * (if k = k0 then -c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_pas_pt i hi k, hrow_m1 k])
              _ = 0 := mixed_prod _ 1 (-c) (-c) (hp0 i hi) (hp1 i hi)
          · calc (∑ k : Fin (m + 2), W1 i k * W1 rm2 k)
                = (∑ k : Fin (m + 2), ((if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * (if k = k0 then c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_pas_pt i hi k, hrow_m2 k])
              _ = 0 := mixed_prod _ 1 c (-c) (hp0 i hi) (hp1 i hi)
          · calc (∑ k : Fin (m + 2), W1 i k * W1 rm3 k)
                = (∑ k : Fin (m + 2), ((if k = (⟨2 + i.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0) * (if k = k0 then -c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_pas_pt i hi k, hrow_m3 k])
              _ = 0 := mixed_prod _ 1 (-c) c (hp0 i hi) (hp1 i hi)
      · by_cases hj : j.val < m
        · rcases hspec i hi with h1 | h1 | h1 | h1 <;> rw [h1]
          · calc (∑ k : Fin (m + 2), W1 rm k * W1 j k)
                = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then c else 0) * (if k = (⟨2 + j.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m k, hrow_pas_pt j hj k])
              _ = 0 := mixed_prod' _ 1 c c (hp0 j hj) (hp1 j hj)
          · calc (∑ k : Fin (m + 2), W1 rm1 k * W1 j k)
                = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then -c else 0) * (if k = (⟨2 + j.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m1 k, hrow_pas_pt j hj k])
              _ = 0 := mixed_prod' _ 1 (-c) (-c) (hp0 j hj) (hp1 j hj)
          · calc (∑ k : Fin (m + 2), W1 rm2 k * W1 j k)
                = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then -c else 0) * (if k = (⟨2 + j.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m2 k, hrow_pas_pt j hj k])
              _ = 0 := mixed_prod' _ 1 c (-c) (hp0 j hj) (hp1 j hj)
          · calc (∑ k : Fin (m + 2), W1 rm3 k * W1 j k)
                = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then c else 0) * (if k = (⟨2 + j.val, by omega⟩ : Fin (m + 2)) then (1 : ℝ) else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m3 k, hrow_pas_pt j hj k])
              _ = 0 := mixed_prod' _ 1 (-c) c (hp0 j hj) (hp1 j hj)
        · have d_mm2 : (∑ k : Fin (m + 2), W1 rm k * W1 rm2 k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm k * W1 rm2 k) = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then c else 0) * (if k = k0 then c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m k, hrow_m2 k])
            rw [h]
            rw [pair_prod]
            ring
          have d_mm3 : (∑ k : Fin (m + 2), W1 rm k * W1 rm3 k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm k * W1 rm3 k) = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then c else 0) * (if k = k0 then -c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m k, hrow_m3 k])
            rw [h]
            rw [pair_prod]
            ring
          have d_m1m2 : (∑ k : Fin (m + 2), W1 rm1 k * W1 rm2 k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm1 k * W1 rm2 k) = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then -c else 0) * (if k = k0 then c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m1 k, hrow_m2 k])
            rw [h]
            rw [pair_prod]
            ring
          have d_m1m3 : (∑ k : Fin (m + 2), W1 rm1 k * W1 rm3 k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm1 k * W1 rm3 k) = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then -c else 0) * (if k = k0 then -c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m1 k, hrow_m3 k])
            rw [h]
            rw [pair_prod]
            ring
          have d_m2m : (∑ k : Fin (m + 2), W1 rm2 k * W1 rm k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm2 k * W1 rm k) = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then -c else 0) * (if k = k0 then c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m2 k, hrow_m k])
            rw [h]
            rw [pair_prod]
            ring
          have d_m2m1 : (∑ k : Fin (m + 2), W1 rm2 k * W1 rm1 k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm2 k * W1 rm1 k) = (∑ k : Fin (m + 2), ((if k = k0 then c else if k = k1 then -c else 0) * (if k = k0 then -c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m2 k, hrow_m1 k])
            rw [h]
            rw [pair_prod]
            ring
          have d_m3m : (∑ k : Fin (m + 2), W1 rm3 k * W1 rm k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm3 k * W1 rm k) = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then c else 0) * (if k = k0 then c else if k = k1 then c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m3 k, hrow_m k])
            rw [h]
            rw [pair_prod]
            ring
          have d_m3m1 : (∑ k : Fin (m + 2), W1 rm3 k * W1 rm1 k) = 0 := by
            have h : (∑ k : Fin (m + 2), W1 rm3 k * W1 rm1 k) = (∑ k : Fin (m + 2), ((if k = k0 then -c else if k = k1 then c else 0) * (if k = k0 then -c else if k = k1 then -c else 0))) := Finset.sum_congr rfl (fun k _ => by rw [hrow_m3 k, hrow_m1 k])
            rw [h]
            rw [pair_prod]
            ring
          rcases hspec i hi with h1 | h1 | h1 | h1 <;> rcases hspec j hj with h2 | h2 | h2 | h2 <;>
            (rw [h1] at hiI hij; rw [h2] at hjI hij; rw [h1, h2])
          all_goals
            first
              | (exfalso; exact absurd rfl hij)
              | (exfalso; exact (hadm rm hiI rm1 hjI hij) hneg_m_m1)
              | (exfalso; exact (hadm rm1 hiI rm hjI hij) hneg_m1_m)
              | (exfalso; exact (hadm rm2 hiI rm3 hjI hij) hneg_m2_m3)
              | (exfalso; exact (hadm rm3 hiI rm2 hjI hij) hneg_m3_m2)
              | exact d_mm2
              | exact d_mm3
              | exact d_m1m2
              | exact d_m1m3
              | exact d_m2m
              | exact d_m2m1
              | exact d_m3m
              | exact d_m3m1
  · intro J hJ
    have hadmJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ rowsAreNeg W1 (0 : Fin (m + 4) → ℝ) i j := by
      have h := hJ
      simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at h
      exact h.2
    have hnot1 : ¬ (rm ∈ J ∧ rm1 ∈ J) := by
      rintro ⟨h1, h2⟩
      exact (hadmJ rm h1 rm1 h2 hrm_ne_rm1) hneg_m_m1
    have hnot2 : ¬ (rm2 ∈ J ∧ rm3 ∈ J) := by
      rintro ⟨h1, h2⟩
      exact (hadmJ rm2 h1 rm3 h2 hrm2_ne_rm3) hneg_m2_m3
    let S : Finset (Fin (m + 4)) := J.filter (fun j => m ≤ j.val)
    have hS_mem : ∀ j : Fin (m + 4), (j ∈ S) ↔ (j ∈ J ∧ m ≤ j.val) := by
      intro j
      show j ∈ J.filter (fun j => m ≤ j.val) ↔ (j ∈ J ∧ m ≤ j.val)
      exact Finset.mem_filter
    have hS_sub : S ⊆ J := by
      intro j hj
      exact ((hS_mem j).mp hj).1
    have hS_card : S.card ≤ 2 := by
      have hsub : S ⊆ ({(if rm ∈ S then rm else rm1), (if rm2 ∈ S then rm2 else rm3)} : Finset (Fin (m + 4))) := by
        intro j hj
        have hjJ : j ∈ J := ((hS_mem j).mp hj).1
        have hjm : m ≤ j.val := ((hS_mem j).mp hj).2
        have hj4 : j.val = m ∨ j.val = m + 1 ∨ j.val = m + 2 ∨ j.val = m + 3 := by
          have := j.isLt
          omega
        rcases hj4 with h | h | h | h
        · have hj_eq : j = rm := Fin.ext (by rw [h])
          have hmem : rm ∈ S := by
            rw [hS_mem]
            exact ⟨by rwa [hj_eq] at hjJ, by rw [hrmv]⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          rw [if_pos hmem]
          exact hj_eq
        · have hj_eq : j = rm1 := Fin.ext (by rw [h])
          have hmem : rm ∉ S := by
            intro hmem
            exact hnot1 ⟨((hS_mem rm).mp hmem).1, by rwa [hj_eq] at hjJ⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          rw [if_neg hmem]
          exact hj_eq
        · have hj_eq : j = rm2 := Fin.ext (by rw [h])
          have hmem : rm2 ∈ S := by
            rw [hS_mem]
            exact ⟨by rwa [hj_eq] at hjJ, by rw [hrm2v]; omega⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          rw [if_pos hmem]
          exact hj_eq
        · have hj_eq : j = rm3 := Fin.ext (by rw [h])
          have hmem : rm2 ∉ S := by
            intro hmem
            exact hnot2 ⟨((hS_mem rm2).mp hmem).1, by rwa [hj_eq] at hjJ⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          rw [if_neg hmem]
          exact hj_eq
      have hcard2 : ({(if rm ∈ S then rm else rm1), (if rm2 ∈ S then rm2 else rm3)} : Finset (Fin (m + 4))).card ≤ 2 := by
        have h := Finset.card_insert_le (if rm ∈ S then rm else rm1) ({(if rm2 ∈ S then rm2 else rm3)} : Finset (Fin (m + 4)))
        simpa using h
      exact le_trans (Finset.card_le_card hsub) hcard2
    have hnotS : ∀ j : Fin (m + 4), j ∈ J → j ∉ S → j.val < m := by
      intro j hjJ hjS
      by_contra hcon
      exact hjS ((hS_mem j).mpr ⟨hjJ, by omega⟩)
    let o : Fin (m + 1) := ⟨0, by omega⟩
    have hov : o.val = 0 := rfl
    let a : Fin (m + 4) → ℝ := fun j => (if j.val = m then c else if j.val = m + 1 then -c else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0)
    let oj : Fin (m + 4) → Fin (m + 1) := fun j => if h : j.val < m then ⟨1 + j.val, by omega⟩ else ⟨0, by omega⟩
    have hoj_val : ∀ j : Fin (m + 4), j.val < m → (oj j).val = 1 + j.val := by
      intro j hj
      show (if h : j.val < m then (⟨1 + j.val, by omega⟩ : Fin (m + 1)) else ⟨0, by omega⟩).val = 1 + j.val
      rw [dif_pos hj]
    have ha_bound : ∀ j ∈ S, |a j| ≤ c := by
      intro j hj
      have hjm : m ≤ j.val := ((hS_mem j).mp hj).2
      have hj4 : j.val = m ∨ j.val = m + 1 ∨ j.val = m + 2 ∨ j.val = m + 3 := by
        have := j.isLt
        omega
      rcases hj4 with h | h | h | h
      · have hav : a j = c := by
          show (if j.val = m then c else if j.val = m + 1 then -c else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0) = c
          rw [h, if_pos rfl]
        rw [hav, habs_c]
      · have hav : a j = -c := by
          show (if j.val = m then c else if j.val = m + 1 then -c else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0) = -c
          rw [h, if_neg (by omega : ¬ (m + 1 = m)), if_pos rfl]
        rw [hav, abs_neg, habs_c]
      · have hav : a j = ε * c := by
          show (if j.val = m then c else if j.val = m + 1 then -c else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0) = ε * c
          rw [h, if_neg (by omega : ¬ (m + 2 = m)), if_neg (by omega : ¬ (m + 2 = m + 1)), if_pos rfl]
        rw [hav, abs_mul, habs_ε, habs_c]
        norm_num
      · have hav : a j = ε * c := by
          show (if j.val = m then c else if j.val = m + 1 then -c else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0) = ε * c
          rw [h, if_neg (by omega : ¬ (m + 3 = m)), if_neg (by omega : ¬ (m + 3 = m + 1)), if_neg (by omega : ¬ (m + 3 = m + 2)), if_pos rfl]
        rw [hav, abs_mul, habs_ε, habs_c]
        norm_num
    have hoj_ne : ∀ j ∈ J \ S, oj j ≠ o := by
      intro j hj heq
      have hjJ : j ∈ J := (Finset.mem_sdiff.mp hj).1
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hjv : j.val < m := hnotS j hjJ hjS
      have hv : (oj j).val = o.val := congrArg Fin.val heq
      rw [hoj_val j hjv, hov] at hv
      omega
    have hoj_inj : ∀ j1 ∈ J \ S, ∀ j2 ∈ J \ S, oj j1 = oj j2 → j1 = j2 := by
      intro j1 hj1 j2 hj2 heq
      have h1J : j1 ∈ J := (Finset.mem_sdiff.mp hj1).1
      have h1S : j1 ∉ S := (Finset.mem_sdiff.mp hj1).2
      have h2J : j2 ∈ J := (Finset.mem_sdiff.mp hj2).1
      have h2S : j2 ∉ S := (Finset.mem_sdiff.mp hj2).2
      have h1v : j1.val < m := hnotS j1 h1J h1S
      have h2v : j2.val < m := hnotS j2 h2J h2S
      have hv : (oj j1).val = (oj j2).val := congrArg Fin.val heq
      rw [hoj_val j1 h1v, hoj_val j2 h2v] at hv
      exact Fin.ext (by omega)
    have hcolS : ∀ j ∈ S, W2 o j = a j ∧ ∀ i : Fin (m + 1), i ≠ o → W2 i j = 0 := by
      intro j hj
      have hjm : m ≤ j.val := ((hS_mem j).mp hj).2
      constructor
      · have h1 : W2 o j = (if j.val = m then c else if j.val = m + 1 then -c else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0) := by
          rw [hW2 o j, hov, if_pos rfl]
        have h2 : a j = (if j.val = m then c else if j.val = m + 1 then -c else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0) := rfl
        rw [h1, h2]
      · intro i hi
        have hive : i.val ≠ 0 := by
          intro h0
          exact hi (Fin.ext (by rw [hov]; exact h0))
        rw [hW2 i j, if_neg hive]
        rw [if_neg (by omega : ¬ (j.val = i.val - 1))]
    have hcolJ : ∀ j ∈ J \ S, W2 (oj j) j = 1 ∧ ∀ i : Fin (m + 1), i ≠ oj j → W2 i j = 0 := by
      intro j hj
      have hjJ : j ∈ J := (Finset.mem_sdiff.mp hj).1
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hjv : j.val < m := hnotS j hjJ hjS
      have hojv : (oj j).val = 1 + j.val := hoj_val j hjv
      constructor
      · rw [hW2 (oj j) j]
        rw [if_neg (by rw [hojv]; omega : ¬ ((oj j).val = 0))]
        rw [if_pos (by rw [hojv]; omega : j.val = (oj j).val - 1)]
      · intro i hi
        rw [hW2 i j]
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0]
          rw [if_neg (by omega : ¬ (j.val = m)), if_neg (by omega : ¬ (j.val = m + 1)),
            if_neg (by omega : ¬ (j.val = m + 2)), if_neg (by omega : ¬ (j.val = m + 3))]
        · rw [if_neg hi0]
          have hc : ¬ (j.val = i.val - 1) := by
            intro hc
            apply hi
            apply Fin.ext
            rw [hojv]
            omega
          rw [if_neg hc]
    exact (statopia_math_node_1964443313_c92ee21b (m + 1) (m + 4) W2 J c hc_nonneg h2c_le o S hS_sub hS_card a ha_bound oj hoj_ne hoj_inj hcolS hcolJ).2.2
  /- @proof-region region.target-node.session.014f86fae08cc65c end -/

end Statlib.Imported

