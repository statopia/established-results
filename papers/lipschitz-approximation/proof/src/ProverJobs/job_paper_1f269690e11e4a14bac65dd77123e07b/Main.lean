import Lean
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Vocabulary
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.ProvedNodes
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Base

namespace PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b

open scoped BigOperators
open Classical Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_1f269690e11e4a14bac65dd77123e07b (m : ℕ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (∃ N : FNN1 (m + 2) (m + 4) (m + 1),
      SSNN_mem N (m + 4) 1 ∧
        ∀ (u v : ℝ) (w : Fin m → ℝ), (∀ i : Fin m, 0 ≤ w i) →
          FNN1.eval N (inputVec u v w) = outputVec ε u v w) ∧
      (ε = 1 → ∀ u v : ℝ, (u + v + ε * |u - v|) / 2 = max u v) ∧
      (ε = -1 → ∀ u v : ℝ, (u + v + ε * |u - v|) / 2 = min u v)
:= by
  /- @proof-region region.root.cf5f84dbecbb begin -/
  set c : ℝ := Real.sqrt (1 / 2) with hc_def
  have hc_pos : 0 < c := by
    rw [hc_def]
    exact Real.sqrt_pos.2 (by norm_num)
  have hc_sq : c * c = 1 / 2 := by
    rw [hc_def, ← sq]
    exact Real.sq_sqrt (by norm_num)
  let W1 : Matrix (Fin (m + 4)) (Fin (m + 2)) ℝ := fun j k =>
    if j.val < m then (if k.val = 2 + j.val then (1 : ℝ) else 0)
    else if j.val = m then (if k.val = 0 ∨ k.val = 1 then c else 0)
    else if j.val = m + 1 then (if k.val = 0 ∨ k.val = 1 then -c else 0)
    else if j.val = m + 2 then (if k.val = 0 then c else if k.val = 1 then -c else 0)
    else if j.val = m + 3 then (if k.val = 0 then -c else if k.val = 1 then c else 0)
    else 0
  let W2 : Matrix (Fin (m + 1)) (Fin (m + 4)) ℝ := fun i j =>
    if i.val = 0 then
      (if j.val = m then c else if j.val = m + 1 then -c
        else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0)
    else if j.val = i.val - 1 then (1 : ℝ) else 0
  let N : FNN1 (m + 2) (m + 4) (m + 1) := ⟨W1, 0, W2, 0⟩
  refine ⟨⟨N, ?_, ?_⟩, ?_, ?_⟩
  · constructor
    · simp only [netWidth]
      exact max_le (by omega) (max_le (by omega) (by omega))
    · have hbound := statopia_math_node_1524560816_eab4db9f m c ε W1 W2 hc_pos hc_sq hε
          (fun j k => rfl) (fun i j => rfl)
      have hf1 : ssnpFactor1 N ≤ 1 := by
        show (admissibleIdx W1 (0 : Fin (m + 4) → ℝ)).sup
            (fun I => subOpNorm W1 I Finset.univ) ≤ 1
        exact Finset.sup_le_iff.mpr (fun I hI => hbound.1 I hI)
      have hf2 : ssnpFactor2 N ≤ 1 := by
        show (admissibleIdx W1 (0 : Fin (m + 4) → ℝ)).sup
            (fun J => subOpNorm W2 Finset.univ J) ≤ 1
        exact Finset.sup_le_iff.mpr (fun J hJ => hbound.2 J hJ)
      have hrho : ssnpRho N ≤ 1 := by
        show ssnpFactor1 N * ssnpFactor2 N ≤ 1
        calc ssnpFactor1 N * ssnpFactor2 N ≤ 1 * 1 :=
              mul_le_mul hf1 hf2 (zero_le _) (zero_le _)
          _ = 1 := mul_one 1
      calc (ssnpRho N : ℝ) ≤ ((1 : NNReal) : ℝ) := NNReal.coe_le_coe.mpr hrho
        _ = 1 := by simp
  · have hW1_pass : ∀ (i : Fin m) (k : Fin (m + 2)),
        W1 ⟨i.val, by omega⟩ k = if k.val = 2 + i.val then (1 : ℝ) else 0 := by
      intro i k
      simp only [W1, Fin.val_mk]
      rw [if_pos i.isLt]
    have hW1_s0 : ∀ k : Fin (m + 2),
        W1 ⟨m, by omega⟩ k = if (k.val = 0 ∨ k.val = 1) then c else 0 := by
      intro k
      simp [W1]
    have hW1_s1 : ∀ k : Fin (m + 2),
        W1 ⟨m + 1, by omega⟩ k = if (k.val = 0 ∨ k.val = 1) then -c else 0 := by
      intro k
      simp [W1]
    have hW1_s2 : ∀ k : Fin (m + 2),
        W1 ⟨m + 2, by omega⟩ k =
          if k.val = 0 then c else if k.val = 1 then -c else 0 := by
      intro k
      simp [W1]
    have hW1_s3 : ∀ k : Fin (m + 2),
        W1 ⟨m + 3, by omega⟩ k =
          if k.val = 0 then -c else if k.val = 1 then c else 0 := by
      intro k
      simp [W1]
    have hW2_out : ∀ j : Fin (m + 4),
        W2 ⟨0, by omega⟩ j =
          if j.val = m then c else if j.val = m + 1 then -c
            else if j.val = m + 2 then ε * c else if j.val = m + 3 then ε * c else 0 := by
      intro j
      simp [W2]
    have hW2_pass : ∀ (i : Fin m) (j : Fin (m + 4)),
        W2 ⟨1 + i.val, by omega⟩ j = if j.val = i.val then (1 : ℝ) else 0 := by
      intro i j
      simp only [W2, Fin.val_mk]
      rw [if_neg (by omega), show (1 + i.val) - 1 = i.val from by omega]
    intro u v w hw
    exact statopia_math_node_890515486_800d3e8b m c ε hc_pos hc_sq N
      (fun _ => rfl) (fun _ => rfl)
      hW1_pass hW1_s0 hW1_s1 hW1_s2 hW1_s3 hW2_out hW2_pass u v w hw
  · intro h u v
    have hd := (statopia_math_node_2881537169_41e2b1b1 u v).1
    rw [h, one_mul]
    exact hd
  · intro h u v
    have hd := (statopia_math_node_2881537169_41e2b1b1 u v).2
    rw [h]
    simpa using hd
  /- @proof-region region.root.cf5f84dbecbb end -/

end Statlib.Imported

