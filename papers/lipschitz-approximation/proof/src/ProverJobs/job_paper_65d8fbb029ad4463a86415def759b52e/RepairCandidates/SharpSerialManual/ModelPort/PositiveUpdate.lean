import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_1884363051_2a04faed_8ef888e2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_4244355757_f09de38c_88dd1600
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_666942845_620cc9ca_2dcfa13a

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem sharp_zero_update_positive_full : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet d D w)
    (hD : 1 ≤ D) (hwout : w (D + 1) = 1)
    (Γ a : ℝ) (hΓ : 0 < Γ) (ha : 0 < a) (hBal : Θ.Balanced Γ),
    ∃ (wa : ℕ → ℕ) (hwa0 : wa 0 = w 0 + 1) (hwaout : wa (D + 2) = w 0 + 1)
      (Θa : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet (w 0 + 1) (D + 1) wa),
      (∀ k : ℕ, 1 ≤ k → k ≤ D + 1 → wa k ≤ w k + (w 0 + 1)) ∧
      PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.ComputesUpdateOnNonneg Θ hwout a wa hwa0 hwaout Θa ∧
      Θa.Balanced (1 + a * Γ) ∧
      Θa.rho ≤ 1 + a * Γ ∧
      (Finset.univ : Finset (Fin (wa (D+2)))) ∈
        PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Θa.W ⟨D+1, Nat.lt_succ_self (D+1)⟩) (Θa.b ⟨D+1, Nat.lt_succ_self (D+1)⟩) := by
  /- @proof-region region.native.PositiveUpdate begin -/
  intro d D w Theta hD hwout Gamma a hGamma ha hBalanced
  let wa : ℕ → ℕ := fun k => if k = 0 then w 0 + 1 else if k ≤ D then w k + (w 0 + 1) else w 0 + 1
  have hwa0 : wa 0 = w 0 + 1 := by
    change (if (0 : ℕ) = 0 then w 0 + 1 else if (0 : ℕ) ≤ D then w 0 + (w 0 + 1) else w 0 + 1) = w 0 + 1
    simp
  have hwaout : wa (D + 2) = w 0 + 1 := by
    have h1 : D + 2 ≠ 0 := by omega
    have h2 : ¬ (D + 2 ≤ D) := by omega
    change (if D + 2 = 0 then w 0 + 1 else if D + 2 ≤ D then w (D + 2) + (w 0 + 1) else w 0 + 1)
      = w 0 + 1
    simp [h1, h2]
  have hwidth : ∀ k : ℕ, 1 ≤ k → k ≤ D + 1 → wa k ≤ w k + (w 0 + 1) := by
    intro k hk1 hkD
    have hk0 : k ≠ 0 := by omega
    change (if k = 0 then w 0 + 1 else if k ≤ D then w k + (w 0 + 1) else w 0 + 1)
      ≤ w k + (w 0 + 1)
    simp only [if_neg hk0]
    by_cases hkD' : k ≤ D
    · simp only [if_pos hkD']
      exact le_rfl
    · simp only [if_neg hkD']
      have hk : k = D + 1 := by omega
      rw [hk, hwout]
      omega
  have hwa_one : wa 1 = w 1 + (w 0 + 1) := by
    have hk0 : (1 : ℕ) ≠ 0 := by omega
    change (if (1 : ℕ) = 0 then w 0 + 1 else if (1 : ℕ) ≤ D then w 1 + (w 0 + 1) else w 0 + 1)
      = w 1 + (w 0 + 1)
    simp only [if_neg hk0, if_pos hD]
  have hwa_mid : ∀ k : ℕ, 1 ≤ k → k ≤ D → wa k = w k + (w 0 + 1) := by
    intro k hk1 hkD
    have hk0 : k ≠ 0 := by omega
    change (if k = 0 then w 0 + 1 else if k ≤ D then w k + (w 0 + 1) else w 0 + 1)
      = w k + (w 0 + 1)
    simp only [if_neg hk0, if_pos hkD]
  have hwa_D : wa D = w D + (w 0 + 1) := by
    have hk0 : D ≠ 0 := by omega
    change (if D = 0 then w 0 + 1 else if D ≤ D then w D + (w 0 + 1) else w 0 + 1)
      = w D + (w 0 + 1)
    simp only [if_neg hk0, if_pos le_rfl]
  have hwa_succ : wa (D + 1) = w 0 + 1 := by
    have h1 : D + 1 ≠ 0 := by omega
    have h2 : ¬ (D + 1 ≤ D) := by omega
    change (if D + 1 = 0 then w 0 + 1 else if D + 1 ≤ D then w (D + 1) + (w 0 + 1) else w 0 + 1)
      = w 0 + 1
    simp [h1, h2]
  have hwahi : ∀ k : ℕ, D + 1 ≤ k → wa k = w 0 + 1 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hkD : ¬ (k ≤ D) := by omega
    change (if k = 0 then w 0 + 1 else if k ≤ D then w k + (w 0 + 1) else w 0 + 1)
      = w 0 + 1
    simp only [if_neg hk0, if_neg hkD]

  have ha0 : (0 : ℝ) ≤ a := le_of_lt ha
  have hsq : 0 < 1 + a * Gamma := by nlinarith [mul_pos ha hGamma]
  let μ : ℝ := Real.sqrt a
  have hμpos : 0 < μ := by
    change 0 < Real.sqrt a
    exact Real.sqrt_pos.2 ha
  have hμμ : μ * μ = a := by
    change Real.sqrt a * Real.sqrt a = a
    exact Real.mul_self_sqrt ha0
  have hμ0 : μ ≠ 0 := ne_of_gt hμpos
  let ν : ℝ := a / μ
  have hνμ : ν * μ = a := by
    change a / Real.sqrt a * Real.sqrt a = a
    exact div_mul_cancel₀ a (ne_of_gt (Real.sqrt_pos.2 ha))
  let c : ℝ := 1 / Real.sqrt (1 + a * Gamma)
  have hcpos : 0 < c := by
    change 0 < 1 / Real.sqrt (1 + a * Gamma)
    exact one_div_pos.2 (Real.sqrt_pos.2 hsq)
  have hcinv : c⁻¹ * c = 1 := inv_mul_cancel₀ (ne_of_gt hcpos)
  have hone : ∀ w : ℝ, 1 / c * (c * w) = w := by
    intro w
    rw [one_div, ← mul_assoc, hcinv, one_mul]
  have hcrecip : 1 / c = Real.sqrt (1 + a * Gamma) := by
    change 1 / (1 / Real.sqrt (1 + a * Gamma)) = Real.sqrt (1 + a * Gamma)
    rw [one_div, inv_div, div_one]






  let Wfun : (k : Fin (D + 1 + 1)) → Matrix (Fin (wa ((k : ℕ) + 1))) (Fin (wa (k : ℕ))) ℝ := by
      intro k
      by_cases h0 : (k : ℕ) = 0
      · have hwa0' : wa (k : ℕ) = w 0 + 1 := by simp only [h0]; exact hwa0
        have hwa1 : wa ((k : ℕ) + 1) = w ((k : ℕ) + 1) + (w 0 + 1) :=
          hwa_mid ((k : ℕ) + 1) (by omega) (by omega)
        have hw1 : w ((k : ℕ) + 1) = w (0 + 1) := by simp only [h0]
        exact fun i j =>
          if hi1 : (i : ℕ) < w 0 + 1 then (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
          else if hj0 : (j : ℕ) = 0 then (0 : ℝ)
          else μ * Theta.W ⟨0, Nat.succ_pos D⟩
            ⟨(i : ℕ) - (w 0 + 1), by
              change (i : ℕ) - (w 0 + 1) < w (0 + 1)
              have hi := i.isLt
              omega⟩
            ⟨(j : ℕ) - 1, by
              change (j : ℕ) - 1 < w 0
              have hj := j.isLt
              omega⟩
      · by_cases hlt : (k : ℕ) < D
        · have hkk : (k : ℕ) < D + 1 := by omega
          have hdm : wa (k : ℕ) = w (k : ℕ) + (w 0 + 1) :=
            hwa_mid (k : ℕ) (by omega) (by omega)
          have hcm : wa ((k : ℕ) + 1) = w ((k : ℕ) + 1) + (w 0 + 1) :=
            hwa_mid ((k : ℕ) + 1) (by omega) (by omega)
          exact fun i j =>
            if hi1 : (i : ℕ) < w 0 + 1 then (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
            else if hj1 : (j : ℕ) < w 0 + 1 then (0 : ℝ)
            else Theta.W ⟨(k : ℕ), hkk⟩
              ⟨(i : ℕ) - (w 0 + 1), by
                change (i : ℕ) - (w 0 + 1) < w ((k : ℕ) + 1)
                have hi := i.isLt
                omega⟩
              ⟨(j : ℕ) - (w 0 + 1), by
                change (j : ℕ) - (w 0 + 1) < w (k : ℕ)
                have hj := j.isLt
                omega⟩
        · by_cases heq : (k : ℕ) = D
          · have hdm : wa (k : ℕ) = w (k : ℕ) + (w 0 + 1) :=
              hwa_mid (k : ℕ) (by omega) (by omega)
            have hwD : w (k : ℕ) = w D := by simp only [heq]
            exact fun i j =>
              if hi0 : (i : ℕ) = 0 then
                (if hj0 : (j : ℕ) = 0 then c
                 else if hj1 : (j : ℕ) < w 0 + 1 then (0 : ℝ)
                 else c * ν * Theta.W ⟨D, Nat.lt_succ_self D⟩
                   ⟨0, by
                     change 0 < w (D + 1)
                     omega⟩
                   ⟨(j : ℕ) - (w 0 + 1), by
                     change (j : ℕ) - (w 0 + 1) < w D
                     have hj := j.isLt
                     omega⟩)
              else (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
          · exact fun i j =>
              if hi0 : (i : ℕ) = 0 then (if hj0 : (j : ℕ) = 0 then 1 / c else (0 : ℝ))
              else (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
  let bfun : (k : Fin (D + 1 + 1)) → (Fin (wa ((k : ℕ) + 1)) → ℝ) := by
      intro k
      by_cases h0 : (k : ℕ) = 0
      · have hwa1 : wa ((k : ℕ) + 1) = w ((k : ℕ) + 1) + (w 0 + 1) :=
          hwa_mid ((k : ℕ) + 1) (by omega) (by omega)
        have hw1 : w ((k : ℕ) + 1) = w (0 + 1) := by simp only [h0]
        exact fun i =>
          if hi1 : (i : ℕ) < w 0 + 1 then (0 : ℝ)
          else μ * Theta.b ⟨0, Nat.succ_pos D⟩
            ⟨(i : ℕ) - (w 0 + 1), by
              change (i : ℕ) - (w 0 + 1) < w (0 + 1)
              have hi := i.isLt
              omega⟩
      · by_cases hlt : (k : ℕ) < D
        · have hkk : (k : ℕ) < D + 1 := by omega
          have hcm : wa ((k : ℕ) + 1) = w ((k : ℕ) + 1) + (w 0 + 1) :=
            hwa_mid ((k : ℕ) + 1) (by omega) (by omega)
          exact fun i =>
            if hi1 : (i : ℕ) < w 0 + 1 then (0 : ℝ)
            else μ * Theta.b ⟨(k : ℕ), hkk⟩
              ⟨(i : ℕ) - (w 0 + 1), by
                change (i : ℕ) - (w 0 + 1) < w ((k : ℕ) + 1)
                have hi := i.isLt
                omega⟩
        · by_cases heq : (k : ℕ) = D
          · exact fun i =>
              if hi0 : (i : ℕ) = 0 then
                c * a * Theta.b ⟨D, Nat.lt_succ_self D⟩ ⟨0, by change 0 < w (D + 1); omega⟩
              else (0 : ℝ)
          · exact fun _ => (0 : ℝ)
  let Thetaa : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet (w 0 + 1) (D + 1) wa := ⟨Wfun, bfun⟩
  have hWout : ∀ (i : Fin (wa (D + 2))) (j : Fin (wa (D + 1))),
      Thetaa.W ⟨D + 1, Nat.lt_succ_self (D + 1)⟩ i j
        = if hi0 : (i : ℕ) = 0 then (if hj0 : (j : ℕ) = 0 then 1 / c else (0 : ℝ))
          else (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) := by
    intro i j
    have h1 : ¬ ((D + 1 : ℕ) = 0) := by omega
    have h2 : ¬ ((D + 1 : ℕ) < D) := by omega
    have h3 : ¬ ((D + 1 : ℕ) = D) := by omega
    simp only [Thetaa, Wfun, Fin.val_mk, dif_neg h1, dif_neg h2, dif_neg h3]
  have hWone : ∀ (i : Fin (wa 1)) (j : Fin (wa 0)),
      Thetaa.W ⟨0, Nat.succ_pos (D + 1)⟩ i j
        = if hi1 : (i : ℕ) < w 0 + 1 then (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
          else if hj0 : (j : ℕ) = 0 then (0 : ℝ)
          else μ * Theta.W ⟨0, Nat.succ_pos D⟩
            ⟨(i : ℕ) - (w 0 + 1), by
              change (i : ℕ) - (w 0 + 1) < w 1
              have hi : (i : ℕ) < w 1 + (w 0 + 1) := by
                rw [← hwa_one]
                exact i.isLt
              omega⟩
            ⟨(j : ℕ) - 1, by
              change (j : ℕ) - 1 < w 0
              have hj : (j : ℕ) < w 0 + 1 := by
                rw [← hwa0]
                exact j.isLt
              omega⟩ := by
    intro i j
    simp only [Thetaa, Wfun, Fin.val_mk, dif_pos rfl]
  have hBone : ∀ (i : Fin (wa 1)),
      Thetaa.b ⟨0, Nat.succ_pos (D + 1)⟩ i
        = if hi1 : (i : ℕ) < w 0 + 1 then (0 : ℝ)
          else μ * Theta.b ⟨0, Nat.succ_pos D⟩
            ⟨(i : ℕ) - (w 0 + 1), by
              change (i : ℕ) - (w 0 + 1) < w 1
              have hi : (i : ℕ) < w 1 + (w 0 + 1) := by
                rw [← hwa_one]
                exact i.isLt
              omega⟩ := by
    intro i
    simp only [Thetaa, bfun, Fin.val_mk, dif_pos rfl]
  have hWmid : ∀ (kk : Fin (D + 1 + 1)) (hk1 : 1 ≤ (kk : ℕ)) (hkD : (kk : ℕ) < D)
      (i : Fin (wa ((kk : ℕ) + 1))) (j : Fin (wa (kk : ℕ))),
        Thetaa.W kk i j
          = if hi1 : (i : ℕ) < w 0 + 1 then (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
            else if hj1 : (j : ℕ) < w 0 + 1 then (0 : ℝ)
            else Theta.W ⟨(kk : ℕ), by omega⟩
              ⟨(i : ℕ) - (w 0 + 1), by
                change (i : ℕ) - (w 0 + 1) < w ((kk : ℕ) + 1)
                have hcm := hwa_mid ((kk : ℕ) + 1) (by omega) (by omega)
                have hi : (i : ℕ) < w ((kk : ℕ) + 1) + (w 0 + 1) := by
                  rw [← hcm]
                  exact i.isLt
                omega⟩
              ⟨(j : ℕ) - (w 0 + 1), by
                change (j : ℕ) - (w 0 + 1) < w (kk : ℕ)
                have hdm := hwa_mid (kk : ℕ) (by omega) (by omega)
                have hj : (j : ℕ) < w (kk : ℕ) + (w 0 + 1) := by
                  rw [← hdm]
                  exact j.isLt
                omega⟩ := by
    intro kk hk1 hkD i j
    have h1 : ¬ ((kk : ℕ) = 0) := by omega
    have h2 : (kk : ℕ) < D := hkD
    simp only [Thetaa, Wfun, Fin.val_mk, dif_neg h1, dif_pos h2]
  have hBmid : ∀ (kk : Fin (D + 1 + 1)) (hk1 : 1 ≤ (kk : ℕ)) (hkD : (kk : ℕ) < D)
      (i : Fin (wa ((kk : ℕ) + 1))),
        Thetaa.b kk i
          = if hi1 : (i : ℕ) < w 0 + 1 then (0 : ℝ)
            else μ * Theta.b ⟨(kk : ℕ), by omega⟩
              ⟨(i : ℕ) - (w 0 + 1), by
                change (i : ℕ) - (w 0 + 1) < w ((kk : ℕ) + 1)
                have hcm := hwa_mid ((kk : ℕ) + 1) (by omega) (by omega)
                have hi : (i : ℕ) < w ((kk : ℕ) + 1) + (w 0 + 1) := by
                  rw [← hcm]
                  exact i.isLt
                omega⟩ := by
    intro kk hk1 hkD i
    have h1 : ¬ ((kk : ℕ) = 0) := by omega
    have h2 : (kk : ℕ) < D := hkD
    simp only [Thetaa, bfun, Fin.val_mk, dif_neg h1, dif_pos h2]
  have hWD : ∀ (i : Fin (wa (D + 1))) (j : Fin (wa D)),
      Thetaa.W ⟨D, by omega⟩ i j
        = if hi0 : (i : ℕ) = 0 then
            (if hj0 : (j : ℕ) = 0 then c
             else if hj1 : (j : ℕ) < w 0 + 1 then (0 : ℝ)
             else c * ν * Theta.W ⟨D, Nat.lt_succ_self D⟩
               ⟨0, by
                 change 0 < w (D + 1)
                 omega⟩
               ⟨(j : ℕ) - (w 0 + 1), by
                 change (j : ℕ) - (w 0 + 1) < w D
                 have hj : (j : ℕ) < w D + (w 0 + 1) := by
                   rw [← hwa_D]
                   exact j.isLt
                 omega⟩)
          else (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) := by
    intro i j
    have h1 : ¬ ((D : ℕ) = 0) := by omega
    have h2 : ¬ ((D : ℕ) < D) := by omega
    simp only [Thetaa, Wfun, Fin.val_mk, dif_neg h1, dif_neg h2, dif_pos trivial]
  have hBD : ∀ (i : Fin (wa (D + 1))),
      Thetaa.b ⟨D, by omega⟩ i
        = if hi0 : (i : ℕ) = 0 then
            c * a * Theta.b ⟨D, Nat.lt_succ_self D⟩ ⟨0, by
              change 0 < w (D + 1)
              omega⟩
          else (0 : ℝ) := by
    intro i
    have h1 : ¬ ((D : ℕ) = 0) := by omega
    have h2 : ¬ ((D : ℕ) < D) := by omega
    simp only [Thetaa, bfun, Fin.val_mk, dif_neg h1, dif_neg h2, dif_pos trivial]
  have hBout : ∀ (i : Fin (wa (D + 2))),
      Thetaa.b ⟨D + 1, Nat.lt_succ_self (D + 1)⟩ i = 0 := by
    intro i
    have h1 : ¬ ((D + 1 : ℕ) = 0) := by omega
    have h2 : ¬ ((D + 1 : ℕ) < D) := by omega
    have h3 : ¬ ((D + 1 : ℕ) = D) := by omega
    simp only [Thetaa, bfun, Fin.val_mk, dif_neg h1, dif_neg h2, dif_neg h3]
  let mkB1 : ∀ (N n : ℕ), N = n + 1 → Fin N ≃ (Fin 1 ⊕ Fin n) := by
    intro N n h
    exact
      { toFun := fun j => Fin.cases (Sum.inl ⟨0, Nat.one_pos⟩) (fun k => Sum.inr k) (h ▸ j)
        invFun := fun s => h.symm ▸ (Sum.elim (fun _ => (⟨0, by omega⟩ : Fin (n + 1)))
          (fun k => Fin.succ k) s)
        left_inv := by
          intro j
          cases h
          dsimp only
          induction j using Fin.cases with
          | zero => rfl
          | succ k => rfl
        right_inv := by
          intro s
          cases h
          dsimp only
          cases s with
          | inl a =>
            refine congrArg Sum.inl (Fin.ext ?_)
            show (0 : ℕ) = (a : ℕ)
            have h1 := a.isLt
            omega
          | inr k => rfl }
  let mkB2 : ∀ (N n m : ℕ), N = m + (n + 1) →
      Fin N ≃ ((Fin 1 ⊕ Fin n) ⊕ Fin m) := by
    intro N n m hn
    exact
      { toFun := fun j =>
          if hj0 : ((hn ▸ j : Fin (m + (n + 1))) : ℕ) = 0 then
            Sum.inl (Sum.inl ⟨0, Nat.one_pos⟩)
          else if hj1 : ((hn ▸ j : Fin (m + (n + 1))) : ℕ) < n + 1 then
            Sum.inl (Sum.inr ⟨((hn ▸ j : Fin (m + (n + 1))) : ℕ) - 1, by
              have hj := (hn ▸ j : Fin (m + (n + 1))).isLt
              omega⟩)
          else Sum.inr ⟨((hn ▸ j : Fin (m + (n + 1))) : ℕ) - (n + 1), by
            have hj := (hn ▸ j : Fin (m + (n + 1))).isLt
            omega⟩
        invFun := fun s => hn.symm ▸ (match s with
          | Sum.inl (Sum.inl _) => (⟨0, by omega⟩ : Fin (m + (n + 1)))
          | Sum.inl (Sum.inr k) => ⟨(k : ℕ) + 1, by have hk := k.isLt; omega⟩
          | Sum.inr t => ⟨(t : ℕ) + (n + 1), by have ht := t.isLt; omega⟩)
        left_inv := by
          intro j
          cases hn
          dsimp only
          by_cases h0 : (j : ℕ) = 0
          · rw [dif_pos h0]
            change (⟨0, by omega⟩ : Fin (m + (n + 1))) = j
            exact Fin.ext (by show (0 : ℕ) = (j : ℕ); omega)
          · rw [dif_neg h0]
            by_cases h1 : (j : ℕ) < n + 1
            · rw [dif_pos h1]
              change (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (m + (n + 1))) = j
              exact Fin.ext (by show (j : ℕ) - 1 + 1 = (j : ℕ); omega)
            · rw [dif_neg h1]
              change (⟨(j : ℕ) - (n + 1) + (n + 1), by omega⟩ : Fin (m + (n + 1))) = j
              exact Fin.ext (by show (j : ℕ) - (n + 1) + (n + 1) = (j : ℕ); omega)
        right_inv := by
          intro s
          cases hn
          dsimp only
          cases s with
          | inl st =>
            cases st with
            | inl u =>
              rw [dif_pos (show ((⟨0, by omega⟩ : Fin (m + (n + 1))) : ℕ) = 0 from rfl)]
              refine congrArg Sum.inl (congrArg Sum.inl (Fin.ext ?_))
              show (0 : ℕ) = (u : ℕ)
              have h1 := u.isLt
              omega
            | inr k =>
              rw [dif_neg (show ¬ (((⟨(k : ℕ) + 1, by have hk := k.isLt; omega⟩ :
                    Fin (m + (n + 1))) : ℕ) = 0) from by
                show ¬ ((k : ℕ) + 1 = 0)
                omega)]
              rw [dif_pos (show ((⟨(k : ℕ) + 1, by have hk := k.isLt; omega⟩ :
                    Fin (m + (n + 1))) : ℕ) < n + 1 from by
                show (k : ℕ) + 1 < n + 1
                have hk := k.isLt
                omega)]
              refine congrArg Sum.inl (congrArg Sum.inr (Fin.ext ?_))
              show (k : ℕ) + 1 - 1 = (k : ℕ)
              omega
          | inr t =>
            rw [dif_neg (show ¬ (((⟨(t : ℕ) + (n + 1), by have ht := t.isLt; omega⟩ :
                  Fin (m + (n + 1))) : ℕ) = 0) from by
              show ¬ ((t : ℕ) + (n + 1) = 0)
              omega)]
            rw [dif_neg (show ¬ (((⟨(t : ℕ) + (n + 1), by have ht := t.isLt; omega⟩ :
                  Fin (m + (n + 1))) : ℕ) < n + 1) from by
              show ¬ ((t : ℕ) + (n + 1) < n + 1)
              omega)]
            refine congrArg Sum.inr (Fin.ext ?_)
            show (t : ℕ) + (n + 1) - (n + 1) = (t : ℕ)
            omega }
  have finCastVal : ∀ {n m : ℕ} (h : n = m) {j : Fin n}, ((h ▸ j : Fin m) : ℕ) = (j : ℕ) := by
    intro n m h j
    cases h
    rfl
  let e0 : Fin (wa 0) ≃ (Fin 1 ⊕ Fin (w 0)) := mkB1 (wa 0) (w 0) hwa0
  let elvl : (k : ℕ) → 1 ≤ k → k ≤ D → Fin (wa k) ≃ ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k)) :=
    fun k hk1 hkD => mkB2 (wa k) (w 0) (w k) (hwa_mid k hk1 hkD)
  let eTop : Fin (wa (D + 1)) ≃ (Fin 1 ⊕ Fin (w 0)) := mkB1 (wa (D + 1)) (w 0) hwa_succ
  let eTop2 : Fin (wa (D + 2)) ≃ (Fin 1 ⊕ Fin (w 0)) := mkB1 (wa (D + 2)) (w 0) hwaout
  let lam : ℕ → ℝ := fun _ => μ
  have hlam : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ D → 0 < lam k := by
    intro k _ _
    exact hμpos
  have mkB1_zero : ∀ (N n : ℕ) (h : N = n + 1) (j : Fin N) (hj : (j : ℕ) = 0),
      mkB1 N n h j = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) := by
    intro N n h j hj
    have hsym : (mkB1 N n h).invFun (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) = j := by
      refine Fin.ext ?_
      show (((h.symm ▸ (⟨0, by omega⟩ : Fin (n + 1))) : Fin N) : ℕ) = (j : ℕ)
      rw [finCastVal h.symm]
      exact hj.symm
    have hR : (mkB1 N n h).toFun ((mkB1 N n h).invFun (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)))
        = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) := (mkB1 N n h).right_inv _
    rwa [hsym] at hR
  have mkB1_succ : ∀ (N n : ℕ) (h : N = n + 1) (j : Fin N) (hj : (j : ℕ) ≠ 0),
      mkB1 N n h j = Sum.inr ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ := by
    intro N n h j hj
    have hk1 : (j : ℕ) - 1 < n := by have := j.isLt; omega
    have hsym : (mkB1 N n h).invFun (Sum.inr ⟨(j : ℕ) - 1, hk1⟩) = j := by
      refine Fin.ext ?_
      show (((h.symm ▸ (Fin.succ (⟨(j : ℕ) - 1, hk1⟩ : Fin n))) : Fin N) : ℕ) = (j : ℕ)
      rw [finCastVal h.symm]
      show (j : ℕ) - 1 + 1 = (j : ℕ)
      omega
    have hR : (mkB1 N n h).toFun ((mkB1 N n h).invFun (Sum.inr ⟨(j : ℕ) - 1, hk1⟩))
        = Sum.inr ⟨(j : ℕ) - 1, hk1⟩ := (mkB1 N n h).right_inv _
    rwa [hsym] at hR
  have mkB2_zero : ∀ (N n m : ℕ) (hn : N = m + (n + 1)) (j : Fin N) (hj : (j : ℕ) = 0),
      mkB2 N n m hn j = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) := by
    intro N n m hn j hj
    have hsym : (mkB2 N n m hn).invFun (Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1))) = j := by
      refine Fin.ext ?_
      show (((hn.symm ▸ (⟨0, by omega⟩ : Fin (m + (n + 1)))) : Fin N) : ℕ) = (j : ℕ)
      rw [finCastVal hn.symm]
      exact hj.symm
    have hR : (mkB2 N n m hn).toFun
          ((mkB2 N n m hn).invFun (Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1))))
        = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) := (mkB2 N n m hn).right_inv _
    rwa [hsym] at hR
  have mkB2_inl : ∀ (N n m : ℕ) (hn : N = m + (n + 1)) (j : Fin N) (h0 : (j : ℕ) ≠ 0)
      (h1 : (j : ℕ) < n + 1),
      mkB2 N n m hn j = Sum.inl (Sum.inr ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩) := by
    intro N n m hn j h0 h1
    have hk1 : (j : ℕ) - 1 < n := by omega
    have hsym : (mkB2 N n m hn).invFun (Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hk1⟩)) = j := by
      refine Fin.ext ?_
      show (((hn.symm ▸ (⟨(j : ℕ) - 1 + 1, by have := j.isLt; omega⟩ :
        Fin (m + (n + 1)))) : Fin N) : ℕ) = (j : ℕ)
      rw [finCastVal hn.symm]
      show (j : ℕ) - 1 + 1 = (j : ℕ)
      omega
    have hR : (mkB2 N n m hn).toFun
          ((mkB2 N n m hn).invFun (Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hk1⟩)))
        = Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hk1⟩) := (mkB2 N n m hn).right_inv _
    rwa [hsym] at hR
  have mkB2_inr : ∀ (N n m : ℕ) (hn : N = m + (n + 1)) (j : Fin N)
      (h1 : ¬ ((j : ℕ) < n + 1)),
      mkB2 N n m hn j = Sum.inr ⟨(j : ℕ) - (n + 1), by have := j.isLt; omega⟩ := by
    intro N n m hn j h1
    have ht : (j : ℕ) - (n + 1) < m := by have := j.isLt; omega
    have hsym : (mkB2 N n m hn).invFun (Sum.inr ⟨(j : ℕ) - (n + 1), ht⟩) = j := by
      refine Fin.ext ?_
      show (((hn.symm ▸ (⟨(j : ℕ) - (n + 1) + (n + 1), by have := j.isLt; omega⟩ :
        Fin (m + (n + 1)))) : Fin N) : ℕ) = (j : ℕ)
      rw [finCastVal hn.symm]
      show (j : ℕ) - (n + 1) + (n + 1) = (j : ℕ)
      omega
    have hR : (mkB2 N n m hn).toFun
          ((mkB2 N n m hn).invFun (Sum.inr ⟨(j : ℕ) - (n + 1), ht⟩))
        = Sum.inr ⟨(j : ℕ) - (n + 1), ht⟩ := (mkB2 N n m hn).right_inv _
    rwa [hsym] at hR
  have hWmidB : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ D)
      (i : Fin (wa (k + 1))) (j : Fin (wa k)),
      Thetaa.W ⟨k, by omega⟩ i j =
        (match elvl (k + 1) (by omega) hk2 i, elvl k hk1 (by omega) j with
         | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _) => 1
         | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => 0
         | Sum.inl (Sum.inl _), Sum.inr _ => 0
         | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => 0
         | Sum.inl (Sum.inr r), Sum.inl (Sum.inr s) => if r = s then 1 else 0
         | Sum.inl (Sum.inr _), Sum.inr _ => 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr t, Sum.inr s => Theta.W ⟨k, by omega⟩ t s) := by
    intro k hk1 hk2 i j
    have hkD : k < D := by omega
    rw [hWmid ⟨k, by omega⟩ hk1 hkD i j]
    have hcm : wa (k + 1) = w (k + 1) + (w 0 + 1) := hwa_mid (k + 1) (by omega) hk2
    have hdm : wa k = w k + (w 0 + 1) := hwa_mid k hk1 (by omega)
    have hi2 : (i : ℕ) < w (k + 1) + (w 0 + 1) := by
      have h' : ((hcm ▸ i : Fin (w (k + 1) + (w 0 + 1))) : ℕ) < w (k + 1) + (w 0 + 1) :=
        (hcm ▸ i : Fin (w (k + 1) + (w 0 + 1))).isLt
      rw [finCastVal hcm] at h'
      exact h'
    have hj2 : (j : ℕ) < w k + (w 0 + 1) := by
      have h' : ((hdm ▸ j : Fin (w k + (w 0 + 1))) : ℕ) < w k + (w 0 + 1) :=
        (hdm ▸ j : Fin (w k + (w 0 + 1))).isLt
      rw [finCastVal hdm] at h'
      exact h'
    by_cases hi1 : (i : ℕ) < w 0 + 1
    · by_cases hi0 : (i : ℕ) = 0
      · have hel : elvl (k + 1) (by omega) hk2 i =
            Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
          mkB2_zero (wa (k + 1)) (w 0) (w (k + 1)) (hwa_mid (k + 1) (by omega) hk2) i hi0
        by_cases hj0 : (j : ℕ) = 0
        · have hej : elvl k hk1 (by omega) j = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
            mkB2_zero (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj0
          rw [hel, hej]
          dsimp only
          rw [dif_pos hi1, if_pos (by omega : (i : ℕ) = (j : ℕ))]
        · by_cases hj1 : (j : ℕ) < w 0 + 1
          · have hjn : (j : ℕ) - 1 < w 0 := by omega
            have hej : elvl k hk1 (by omega) j =
                Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hjn⟩) :=
              mkB2_inl (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj0 hj1
            rw [hel, hej]
            dsimp only
            rw [dif_pos hi1, if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
          · have hjl : (j : ℕ) - (w 0 + 1) < w k := by omega
            have hej : elvl k hk1 (by omega) j =
                Sum.inr ⟨(j : ℕ) - (w 0 + 1), hjl⟩ :=
              mkB2_inr (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj1
            rw [hel, hej]
            dsimp only
            rw [dif_pos hi1, if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
      · have hin : (i : ℕ) - 1 < w 0 := by omega
        have hel : elvl (k + 1) (by omega) hk2 i =
            Sum.inl (Sum.inr ⟨(i : ℕ) - 1, hin⟩) :=
          mkB2_inl (wa (k + 1)) (w 0) (w (k + 1)) (hwa_mid (k + 1) (by omega) hk2) i hi0 hi1
        by_cases hj0 : (j : ℕ) = 0
        · have hej : elvl k hk1 (by omega) j = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
            mkB2_zero (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj0
          rw [hel, hej]
          dsimp only
          rw [dif_pos hi1, if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
        · by_cases hj1 : (j : ℕ) < w 0 + 1
          · have hjn : (j : ℕ) - 1 < w 0 := by omega
            have hej : elvl k hk1 (by omega) j =
                Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hjn⟩) :=
              mkB2_inl (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj0 hj1
            rw [hel, hej]
            dsimp only
            rw [dif_pos hi1]
            by_cases hij : (i : ℕ) = (j : ℕ)
            · rw [if_pos hij,
                if_pos (Fin.ext (by show (i : ℕ) - 1 = (j : ℕ) - 1; omega))]
            · rw [if_neg hij,
                if_neg (fun hh => hij (by
                  have hv := congrArg Fin.val hh
                  have hv' : (i : ℕ) - 1 = (j : ℕ) - 1 := hv
                  omega))]
          · have hjl : (j : ℕ) - (w 0 + 1) < w k := by omega
            have hej : elvl k hk1 (by omega) j =
                Sum.inr ⟨(j : ℕ) - (w 0 + 1), hjl⟩ :=
              mkB2_inr (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj1
            rw [hel, hej]
            dsimp only
            rw [dif_pos hi1, if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
    · have hil : (i : ℕ) - (w 0 + 1) < w (k + 1) := by omega
      have hel : elvl (k + 1) (by omega) hk2 i =
          Sum.inr ⟨(i : ℕ) - (w 0 + 1), hil⟩ :=
        mkB2_inr (wa (k + 1)) (w 0) (w (k + 1)) (hwa_mid (k + 1) (by omega) hk2) i hi1
      by_cases hj0 : (j : ℕ) = 0
      · have hej : elvl k hk1 (by omega) j = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
          mkB2_zero (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj0
        rw [hel, hej]
        dsimp only
        rw [dif_neg hi1, dif_pos (by omega : (j : ℕ) < w 0 + 1)]
      · by_cases hj1 : (j : ℕ) < w 0 + 1
        · have hjn : (j : ℕ) - 1 < w 0 := by omega
          have hej : elvl k hk1 (by omega) j =
              Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hjn⟩) :=
            mkB2_inl (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj0 hj1
          rw [hel, hej]
          dsimp only
          rw [dif_neg hi1, dif_pos hj1]
        · have hjl : (j : ℕ) - (w 0 + 1) < w k := by omega
          have hej : elvl k hk1 (by omega) j =
              Sum.inr ⟨(j : ℕ) - (w 0 + 1), hjl⟩ :=
            mkB2_inr (wa k) (w 0) (w k) (hwa_mid k hk1 (by omega)) j hj1
          rw [hel, hej]
          dsimp only
          rw [dif_neg hi1, dif_neg hj1]

  have hzero : 0 < wa (D + 1) := by
    rw [hwa_succ]
    exact Nat.succ_pos (w 0)
  have hout : ∀ (y : Fin (wa 0) → ℝ) (i : Fin (wa (D + 2))),
      output Thetaa y i
        = (if (i : ℕ) = 0 then
              1 / c * hidVec Thetaa (D + 1) y ⟨0, hzero⟩
            else hidVec Thetaa (D + 1) y ⟨(i : ℕ), by
              have := i.isLt
              omega⟩) := by
    intro y i
    have hiLt : (i : ℕ) < wa (D + 1) := by
      have := i.isLt
      omega
    simp only [output, hBout, add_zero]
    by_cases hi0 : (i : ℕ) = 0
    · have hsum : (∑ j : Fin (wa (D + 1)), Thetaa.W ⟨D + 1, Nat.lt_succ_self (D + 1)⟩ i j
            * hidVec Thetaa (D + 1) y j)
          = 1 / c * hidVec Thetaa (D + 1) y ⟨0, hzero⟩ := by
        refine (Finset.sum_eq_single (⟨0, hzero⟩ : Fin (wa (D + 1))) ?_ ?_).trans ?_
        · intro b _ hb
          rw [hWout i b, dif_pos hi0, dif_neg (fun h => hb (Fin.ext h)), zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
        · rw [hWout i ⟨0, hzero⟩, dif_pos hi0, dif_pos rfl]
      rw [hsum, if_pos hi0]
    · have hsum : (∑ j : Fin (wa (D + 1)), Thetaa.W ⟨D + 1, Nat.lt_succ_self (D + 1)⟩ i j
            * hidVec Thetaa (D + 1) y j)
          = hidVec Thetaa (D + 1) y ⟨(i : ℕ), hiLt⟩ := by
        refine (Finset.sum_eq_single (⟨(i : ℕ), hiLt⟩ : Fin (wa (D + 1))) ?_ ?_).trans ?_
        · intro b _ hb
          rw [hWout i b, dif_neg hi0, if_neg (fun h => hb (Fin.ext h.symm)), zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
        · rw [hWout i ⟨(i : ℕ), hiLt⟩, dif_neg hi0, if_pos rfl, one_mul]
      rw [hsum, if_neg hi0]


  have hcomp : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.ComputesUpdateOnNonneg Theta hwout a wa hwa0 hwaout Thetaa := by
      intro v hv hvacc i
      have hcases : ∀ t : Fin (w 0 + 1),
          v t = Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩) (fun k : Fin (w 0) => v (Fin.succ k)) t := by
        intro t
        induction t using Fin.cases with
        | zero => rfl
        | succ k => rfl
      have hinput : (fun j : Fin (wa 0) => v (hwa0 ▸ j))
          = fun j => Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩)
              (fun k : Fin (w 0) => v (Fin.succ k)) (hwa0 ▸ j) := by
        funext j
        exact hcases (hwa0 ▸ j)
      rw [hinput]
      have val_cast : ∀ {n m : ℕ} (h : n = m) (j : Fin n), ((h ▸ j : Fin m) : ℕ) = (j : ℕ) := by
        intro n m h j
        cases h
        rfl
      have cast_cast : ∀ {n m : ℕ} (h : n = m) (j : Fin n), (h.symm ▸ (h ▸ j)) = j := by
        intro n m h j
        cases h
        rfl
      have htarget : updateFun Theta hwout a v (hwaout ▸ i)
          = Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩ + a * Theta.eval hwout (fun k => v (Fin.succ k)))
              (fun k => v (Fin.succ k)) (hwaout ▸ i) := rfl
      rw [htarget]
      have hrelu_nonneg : ∀ t : ℝ, 0 ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.relu t := by
        intro t
        change 0 ≤ max t 0
        exact le_max_right t 0
      have hcomp_elim : ∀ t : Fin (w 0 + 1),
          Sum.elim (fun _ : Fin 1 => v ⟨0, Nat.succ_pos (w 0)⟩)
              (fun i' : Fin (w 0) => v (Fin.succ i'))
              (Fin.cases (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1))
                (fun k : Fin (w 0) => Sum.inr k) t)
            = Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩) (fun k : Fin (w 0) => v (Fin.succ k)) t := by
        intro t
        induction t using Fin.cases with
        | zero => rfl
        | succ k => rfl
      have mkB1_symm_val : ∀ (N n : ℕ) (h : N = n + 1) (s : Fin 1 ⊕ Fin n),
          (((mkB1 N n h).symm s : Fin N) : ℕ)
            = Sum.elim (fun _ : Fin 1 => 0) (fun k : Fin n => (k : ℕ) + 1) s := by
        intro N n h s
        cases h
        cases s with
        | inl u => rfl
        | inr k => rfl
      have mkB2_symm_val : ∀ (N n m : ℕ) (hn : N = m + (n + 1))
          (s : (Fin 1 ⊕ Fin n) ⊕ Fin m),
          (((mkB2 N n m hn).symm s : Fin N) : ℕ)
            = (match s with
                | Sum.inl (Sum.inl _) => 0
                | Sum.inl (Sum.inr k) => (k : ℕ) + 1
                | Sum.inr t => (t : ℕ) + (n + 1)) := by
        intro N n m hn s
        cases hn
        cases s with
        | inl st =>
          cases st with
          | inl u => rfl
          | inr k => rfl
        | inr t => rfl
      have hE1 : ∀ {α β : Type} [DecidableEq α] (C R : α) (B : β → ℝ),
          Sum.elim (fun r' : α => if r' = C then (1 : ℝ) else 0) B (Sum.inl R)
            = (if R = C then (1 : ℝ) else 0) := by intros; rfl
      have hE2 : ∀ {α β : Type} [DecidableEq α] (C : α) (y : β) (B : β → ℝ),
          Sum.elim (fun r' : α => if r' = C then (1 : ℝ) else 0) (fun t : β => B t)
            (Sum.inr y) = B y := by intros; rfl
      have hE3 : ∀ {α β : Type} (A : α → ℝ) (B : β → ℝ) (x : α),
          Sum.elim A B (Sum.inl x) = A x := by intros; rfl
      have hE4 : ∀ {α β : Type} (A : α → ℝ) (B : β → ℝ) (y : β),
          Sum.elim A B (Sum.inr y) = B y := by intros; rfl
      have hW0P : ∀ (r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w 1)) (cc : Fin 1 ⊕ Fin (w 0)),
          Thetaa.W ⟨0, Nat.succ_pos (D + 1)⟩ ((elvl 1 le_rfl hD).symm r) (e0.symm cc)
            = Sum.elim (fun r' : Fin 1 ⊕ Fin (w 0) => if r' = cc then (1 : ℝ) else 0)
                (fun t : Fin (w 1) =>
                  Sum.elim (fun _ : Fin 1 => (0 : ℝ))
                    (fun s : Fin (w 0) => μ * Theta.W ⟨0, Nat.succ_pos D⟩ t s) cc) r := by
        intro r cc
        cases cc with
        | inl u =>
          cases r with
          | inl r' =>
            cases r' with
            | inl u' =>
              rw [hWone ((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')))
                (e0.symm (Sum.inl u))]
              rw [hE1]
              have hvalI : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')) :
                  Fin (wa 1)) : ℕ) = 0 :=
                mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD)
                  (Sum.inl (Sum.inl u'))
              have hvalJ : ((e0.symm (Sum.inl u) : Fin (wa 0)) : ℕ) = 0 :=
                mkB1_symm_val (wa 0) (w 0) hwa0 (Sum.inl u)
              have hi1 : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')) :
                  Fin (wa 1)) : ℕ) < w 0 + 1 := by
                rw [hvalI]
                exact Nat.succ_pos (w 0)
              have hinner : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')) :
                    Fin (wa 1)) : ℕ) = ((e0.symm (Sum.inl u) : Fin (wa 0)) : ℕ) := by
                rw [hvalI, hvalJ]
              rw [dif_pos hi1, if_pos hinner]
              have hu : u' = u := Fin.ext (by
                have a := u'.isLt
                have b := u.isLt
                omega)
              have hcc : (Sum.inl u' : Fin 1 ⊕ Fin (w 0)) = Sum.inl u := by rw [hu]
              rw [if_pos hcc]
            | inr s' =>
              rw [hWone ((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')))
                (e0.symm (Sum.inl u))]
              rw [hE1]
              have hvalI : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa 1)) : ℕ) = (s' : ℕ) + 1 :=
                mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD)
                  (Sum.inl (Sum.inr s'))
              have hvalJ : ((e0.symm (Sum.inl u) : Fin (wa 0)) : ℕ) = 0 :=
                mkB1_symm_val (wa 0) (w 0) hwa0 (Sum.inl u)
              have hi1 : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa 1)) : ℕ) < w 0 + 1 := by
                rw [hvalI]
                have hlt := s'.isLt
                omega
              have hinner : ¬ (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')) :
                    Fin (wa 1)) : ℕ) = ((e0.symm (Sum.inl u) : Fin (wa 0)) : ℕ) := by
                rw [hvalI, hvalJ]
                omega
              rw [dif_pos hi1, if_neg hinner]
              rw [if_neg (show ¬ ((Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inl u) from by
                intro h
                cases h)]
          | inr t =>
            rw [hWone ((elvl 1 le_rfl hD).symm (Sum.inr t)) (e0.symm (Sum.inl u))]
            rw [hE2]
            have hvalI : (((elvl 1 le_rfl hD).symm (Sum.inr t) : Fin (wa 1)) : ℕ)
                = (t : ℕ) + (w 0 + 1) :=
              mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD) (Sum.inr t)
            have hvalJ : ((e0.symm (Sum.inl u) : Fin (wa 0)) : ℕ) = 0 :=
              mkB1_symm_val (wa 0) (w 0) hwa0 (Sum.inl u)
            have hni : ¬ (((elvl 1 le_rfl hD).symm (Sum.inr t) :
                Fin (wa 1)) : ℕ) < w 0 + 1 := by
              rw [hvalI]
              omega
            rw [dif_neg hni, dif_pos hvalJ]
            rw [hE3]
        | inr s =>
          cases r with
          | inl r' =>
            cases r' with
            | inl u' =>
              rw [hWone ((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')))
                (e0.symm (Sum.inr s))]
              rw [hE1]
              have hvalI : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')) :
                  Fin (wa 1)) : ℕ) = 0 :=
                mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD)
                  (Sum.inl (Sum.inl u'))
              have hvalJ : ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) = (s : ℕ) + 1 :=
                mkB1_symm_val (wa 0) (w 0) hwa0 (Sum.inr s)
              have hi1 : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')) :
                  Fin (wa 1)) : ℕ) < w 0 + 1 := by
                rw [hvalI]
                exact Nat.succ_pos (w 0)
              have hinner : ¬ (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u')) :
                    Fin (wa 1)) : ℕ) = ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) := by
                rw [hvalI, hvalJ]
                omega
              rw [dif_pos hi1, if_neg hinner]
              rw [if_neg (show ¬ ((Sum.inl u' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s) from by
                intro h
                cases h)]
            | inr s' =>
              rw [hWone ((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')))
                (e0.symm (Sum.inr s))]
              rw [hE1]
              have hvalI : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa 1)) : ℕ) = (s' : ℕ) + 1 :=
                mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD)
                  (Sum.inl (Sum.inr s'))
              have hvalJ : ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) = (s : ℕ) + 1 :=
                mkB1_symm_val (wa 0) (w 0) hwa0 (Sum.inr s)
              have hi1 : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa 1)) : ℕ) < w 0 + 1 := by
                rw [hvalI]
                have hlt := s'.isLt
                omega
              by_cases hs : s' = s
              · have hinner : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')) :
                    Fin (wa 1)) : ℕ) = ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) := by
                  rw [hvalI, hvalJ, hs]
                rw [dif_pos hi1, if_pos hinner]
                rw [if_pos (show (Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s from by
                  rw [hs])]
              · have hinner : ¬ (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr s')) :
                    Fin (wa 1)) : ℕ) = ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) := by
                  rw [hvalI, hvalJ]
                  omega
                rw [dif_pos hi1, if_neg hinner]
                rw [if_neg (show ¬ ((Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s) from by
                  intro h
                  exact hs (by cases h; rfl))]
          | inr t =>
            rw [hWone ((elvl 1 le_rfl hD).symm (Sum.inr t)) (e0.symm (Sum.inr s))]
            rw [hE2]
            have hvalI : (((elvl 1 le_rfl hD).symm (Sum.inr t) : Fin (wa 1)) : ℕ)
                = (t : ℕ) + (w 0 + 1) :=
              mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD) (Sum.inr t)
            have hvalJ : ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) = (s : ℕ) + 1 :=
              mkB1_symm_val (wa 0) (w 0) hwa0 (Sum.inr s)
            have hni : ¬ (((elvl 1 le_rfl hD).symm (Sum.inr t) :
                Fin (wa 1)) : ℕ) < w 0 + 1 := by
              rw [hvalI]
              omega
            have hJ0 : ¬ ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) = 0 := by
              rw [hvalJ]
              omega
            rw [dif_neg hni, dif_neg hJ0]
            rw [hE4]
            have hq : (⟨((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) - 1,
                by rw [hvalJ]; omega⟩ : Fin (w 0)) = s :=
              Fin.ext (by
                show ((e0.symm (Sum.inr s) : Fin (wa 0)) : ℕ) - 1 = (s : ℕ)
                rw [hvalJ]
                omega)
            rw [hq]
            refine congrArg (fun q => μ * Theta.W ⟨0, Nat.succ_pos D⟩ q s) ?_
            exact Fin.ext (by
              show (((elvl 1 le_rfl hD).symm (Sum.inr t) : Fin (wa 1)) : ℕ) - (w 0 + 1)
                = (t : ℕ)
              rw [hvalI]
              omega)
      have hb0P : ∀ (r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w 1)),
          Thetaa.b ⟨0, Nat.succ_pos (D + 1)⟩ ((elvl 1 le_rfl hD).symm r)
            = Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0 : ℝ))
                (fun t : Fin (w 1) => μ * Theta.b ⟨0, Nat.succ_pos D⟩ t) r := by
        intro r
        cases r with
        | inl st =>
          cases st with
          | inl u =>
            rw [hBone ((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u)))]
            have hval : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u)) :
                Fin (wa 1)) : ℕ) = 0 :=
              mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD)
                (Sum.inl (Sum.inl u))
            have hi1 : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inl u)) :
                Fin (wa 1)) : ℕ) < w 0 + 1 := by
              rw [hval]
              exact Nat.succ_pos (w 0)
            rw [dif_pos hi1]
            rfl
          | inr k =>
            rw [hBone ((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr k)))]
            have hval : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr k)) :
                Fin (wa 1)) : ℕ) = (k : ℕ) + 1 :=
              mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD)
                (Sum.inl (Sum.inr k))
            have hi1 : (((elvl 1 le_rfl hD).symm (Sum.inl (Sum.inr k)) :
                Fin (wa 1)) : ℕ) < w 0 + 1 := by
              rw [hval]
              have hk := k.isLt
              omega
            rw [dif_pos hi1]
            rfl
        | inr t =>
          rw [hBone ((elvl 1 le_rfl hD).symm (Sum.inr t))]
          have hval : (((elvl 1 le_rfl hD).symm (Sum.inr t) : Fin (wa 1)) : ℕ)
              = (t : ℕ) + (w 0 + 1) :=
            mkB2_symm_val (wa 1) (w 0) (w 1) (hwa_mid 1 le_rfl hD) (Sum.inr t)
          have hni : ¬ (((elvl 1 le_rfl hD).symm (Sum.inr t) : Fin (wa 1)) : ℕ)
              < w 0 + 1 := by
            rw [hval]
            omega
          rw [dif_neg hni]
          refine congrArg (fun p => μ * Theta.b ⟨0, Nat.succ_pos D⟩ p) ?_
          exact Fin.ext (by
            show (((elvl 1 le_rfl hD).symm (Sum.inr t) : Fin (wa 1)) : ℕ) - (w 0 + 1)
              = (t : ℕ)
            rw [hval]
            omega)
      have hWkP : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D)
          (r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w (k + 1)))
          (cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k)),
          Thetaa.W ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_succ_le hkD) (Nat.le_succ D))⟩
              ((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm r)
              ((elvl k hk1 (Nat.le_of_succ_le hkD)).symm cc)
            = Sum.elim
                (fun r' : Fin 1 ⊕ Fin (w 0) =>
                  Sum.elim (fun c' : Fin 1 ⊕ Fin (w 0) => if r' = c' then (1 : ℝ) else 0)
                    (fun _ : Fin (w k) => (0 : ℝ)) cc)
                (fun t : Fin (w (k + 1)) =>
                  Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0 : ℝ))
                    (fun s : Fin (w k) =>
                      Theta.W ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkD)⟩ t s) cc) r := by
        intro k hk1 hkD r cc
        have h1 : elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD
            ((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm r) = r :=
          (elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).right_inv r
        have h2 : elvl k hk1 (Nat.le_of_succ_le hkD)
            ((elvl k hk1 (Nat.le_of_succ_le hkD)).symm cc) = cc :=
          (elvl k hk1 (Nat.le_of_succ_le hkD)).right_inv cc
        rw [hWmidB k hk1 hkD
          ((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm r)
          ((elvl k hk1 (Nat.le_of_succ_le hkD)).symm cc), h1, h2]
        cases cc with
        | inl cc0 =>
          cases cc0 with
          | inl u =>
            cases r with
            | inl r0 =>
              cases r0 with
              | inl u' =>
                have hu : u' = u := Fin.ext (by
                  have a := u'.isLt
                  have b := u.isLt
                  omega)
                show (1 : ℝ) = (if (Sum.inl u' : Fin 1 ⊕ Fin (w 0)) = Sum.inl u then
                  (1 : ℝ) else 0)
                rw [if_pos (show (Sum.inl u' : Fin 1 ⊕ Fin (w 0)) = Sum.inl u from by
                  rw [hu])]
              | inr s' =>
                show (0 : ℝ) = (if (Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inl u then
                  (1 : ℝ) else 0)
                rw [if_neg (show ¬ ((Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inl u) from by
                  intro h
                  cases h)]
            | inr t => rfl
          | inr s =>
            cases r with
            | inl r0 =>
              cases r0 with
              | inl u' =>
                show (0 : ℝ) = (if (Sum.inl u' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s then
                  (1 : ℝ) else 0)
                rw [if_neg (show ¬ ((Sum.inl u' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s) from by
                  intro h
                  cases h)]

              | inr s' =>
                show (if s' = s then (1 : ℝ) else 0) =
                  (if (Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s then (1 : ℝ) else 0)
                by_cases hs : s' = s
                · rw [if_pos hs,
                    if_pos (show (Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s from by rw [hs])]
                · rw [if_neg hs,
                    if_neg (show ¬ ((Sum.inr s' : Fin 1 ⊕ Fin (w 0)) = Sum.inr s) from by
                      intro h
                      exact hs (by cases h; rfl))]
            | inr t => rfl
        | inr s =>
          cases r with
          | inl r0 =>
            cases r0 with
            | inl u' => rfl
            | inr s' => rfl
          | inr t => rfl








      have hbkP : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkD : k + 1 ≤ D)
          (r : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w (k + 1))),
          Thetaa.b ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_succ_le hkD) (Nat.le_succ D))⟩
              ((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm r)
            = Sum.elim (fun _ : Fin 1 ⊕ Fin (w 0) => (0 : ℝ))
                (fun t : Fin (w (k + 1)) =>
                  μ * Theta.b ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkD)⟩ t) r := by
        intro k hk1 hkD r
        rw [hBmid ⟨k, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_succ_le hkD) (Nat.le_succ D))⟩
          hk1 (by show k < D; omega)]
        cases r with
        | inl st =>
          cases st with
          | inl u =>
            have hval : (((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm
                (Sum.inl (Sum.inl u)) : Fin (wa (k + 1))) : ℕ) = 0 :=
              mkB2_symm_val (wa (k + 1)) (w 0) (w (k + 1))
                (hwa_mid (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD) (Sum.inl (Sum.inl u))
            have hi1 : (((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm
                (Sum.inl (Sum.inl u)) : Fin (wa (k + 1))) : ℕ) < w 0 + 1 := by
              rw [hval]
              exact Nat.succ_pos (w 0)
            rw [dif_pos hi1]
            rfl
          | inr k' =>
            have hval : (((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm
                (Sum.inl (Sum.inr k')) : Fin (wa (k + 1))) : ℕ) = (k' : ℕ) + 1 :=
              mkB2_symm_val (wa (k + 1)) (w 0) (w (k + 1))
                (hwa_mid (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD) (Sum.inl (Sum.inr k'))
            have hi1 : (((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm
                (Sum.inl (Sum.inr k')) : Fin (wa (k + 1))) : ℕ) < w 0 + 1 := by
              rw [hval]
              have hk' := k'.isLt
              omega
            rw [dif_pos hi1]
            rfl
        | inr t =>
          have hval : (((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm
              (Sum.inr t) : Fin (wa (k + 1))) : ℕ) = (t : ℕ) + (w 0 + 1) :=
            mkB2_symm_val (wa (k + 1)) (w 0) (w (k + 1))
              (hwa_mid (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD) (Sum.inr t)
          have hni : ¬ (((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm
              (Sum.inr t) : Fin (wa (k + 1))) : ℕ) < w 0 + 1 := by
            rw [hval]
            omega
          rw [dif_neg hni]
          refine congrArg (fun p => μ * Theta.b
            ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hkD)⟩ p) ?_
          exact Fin.ext (by
            show (((elvl (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkD).symm
              (Sum.inr t) : Fin (wa (k + 1))) : ℕ) - (w 0 + 1) = (t : ℕ)
            rw [hval]
            omega)
      have hbDP : ∀ (j : Fin 1 ⊕ Fin (w 0)),
          Thetaa.b ⟨D, Nat.lt_succ_of_le (Nat.le_succ D)⟩ (eTop.symm j)
            = Sum.elim
                (fun _ : Fin 1 =>
                  c * a * Theta.b ⟨D, Nat.lt_succ_self D⟩ ⟨0, hwout.symm ▸ Nat.one_pos⟩)
                (fun _ : Fin (w 0) => (0 : ℝ)) j := by
        intro j
        rw [hBD (eTop.symm j)]
        cases j with
        | inl u =>
          have hval : ((eTop.symm (Sum.inl u) : Fin (wa (D + 1))) : ℕ) = 0 :=
            mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inl u)
          rw [dif_pos hval]
          rfl
        | inr r =>
          have hval : ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = (r : ℕ) + 1 :=
            mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inr r)
          have hne : ¬ ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = 0 := by
            rw [hval]
            omega
          rw [dif_neg hne]
          rfl
      have hWDP : ∀ (j : Fin 1 ⊕ Fin (w 0)) (cc : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w D)),
          Thetaa.W ⟨D, Nat.lt_succ_of_le (Nat.le_succ D)⟩ (eTop.symm j)
              ((elvl D hD le_rfl).symm cc)
            = Sum.elim
                (fun _ : Fin 1 =>
                  Sum.elim
                    (fun c' : Fin 1 ⊕ Fin (w 0) =>
                      Sum.elim (fun _ : Fin 1 => c) (fun _ : Fin (w 0) => (0 : ℝ)) c')
                    (fun t : Fin (w D) =>
                      c * ν * Theta.W ⟨D, Nat.lt_succ_self D⟩
                        ⟨0, hwout.symm ▸ Nat.one_pos⟩ t) cc)
                (fun r : Fin (w 0) =>
                  Sum.elim
                    (fun c' : Fin 1 ⊕ Fin (w 0) =>
                      Sum.elim (fun _ : Fin 1 => (0 : ℝ))
                        (fun s : Fin (w 0) => if r = s then (1 : ℝ) else 0) c')
                    (fun _ : Fin (w D) => (0 : ℝ)) cc) j := by
        intro j cc
        cases j with
        | inl u =>
          cases cc with
          | inl cc' =>
            cases cc' with
            | inl u' =>
              rw [hWD (eTop.symm (Sum.inl u))
                ((elvl D hD le_rfl).symm (Sum.inl (Sum.inl u')))]
              simp only [hE3, hE4]
              have hi0 : ((eTop.symm (Sum.inl u) : Fin (wa (D + 1))) : ℕ) = 0 :=
                mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inl u)
              have hj0v : (((elvl D hD le_rfl).symm (Sum.inl (Sum.inl u')) :
                  Fin (wa D)) : ℕ) = 0 :=
                mkB2_symm_val (wa D) (w 0) (w D) (hwa_mid D hD le_rfl)
                  (Sum.inl (Sum.inl u'))
              rw [dif_pos hi0, dif_pos hj0v]
            | inr s' =>
              rw [hWD (eTop.symm (Sum.inl u))
                ((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')))]
              simp only [hE3, hE4]
              have hi0 : ((eTop.symm (Sum.inl u) : Fin (wa (D + 1))) : ℕ) = 0 :=
                mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inl u)
              have hj0v : (((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa D)) : ℕ) = (s' : ℕ) + 1 :=
                mkB2_symm_val (wa D) (w 0) (w D) (hwa_mid D hD le_rfl)
                  (Sum.inl (Sum.inr s'))
              have hne : ¬ (((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa D)) : ℕ) = 0 := by
                rw [hj0v]
                omega
              have hlt : (((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa D)) : ℕ) < w 0 + 1 := by
                rw [hj0v]
                have hs := s'.isLt
                omega
              rw [dif_pos hi0, dif_neg hne, dif_pos hlt]
          | inr t =>
            rw [hWD (eTop.symm (Sum.inl u)) ((elvl D hD le_rfl).symm (Sum.inr t))]
            simp only [hE3, hE4]
            have hi0 : ((eTop.symm (Sum.inl u) : Fin (wa (D + 1))) : ℕ) = 0 :=
              mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inl u)
            have hj0v : (((elvl D hD le_rfl).symm (Sum.inr t) : Fin (wa D)) : ℕ)
                = (t : ℕ) + (w 0 + 1) :=
              mkB2_symm_val (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) (Sum.inr t)
            have hne : ¬ (((elvl D hD le_rfl).symm (Sum.inr t) : Fin (wa D)) : ℕ) = 0 := by
              rw [hj0v]
              omega
            have hnil : ¬ (((elvl D hD le_rfl).symm (Sum.inr t) : Fin (wa D)) : ℕ)
                < w 0 + 1 := by
              rw [hj0v]
              omega
            rw [dif_pos hi0, dif_neg hne, dif_neg hnil]
            have hq : (⟨(((elvl D hD le_rfl).symm (Sum.inr t) : Fin (wa D)) : ℕ) - (w 0 + 1),
                by rw [hj0v]; omega⟩ : Fin (w D)) = t :=
              Fin.ext (by
                show (((elvl D hD le_rfl).symm (Sum.inr t) : Fin (wa D)) : ℕ) - (w 0 + 1)
                  = (t : ℕ)
                rw [hj0v]
                omega)
            rw [hq]
        | inr r =>
          cases cc with
          | inl cc' =>
            cases cc' with
            | inl u' =>
              rw [hWD (eTop.symm (Sum.inr r))
                ((elvl D hD le_rfl).symm (Sum.inl (Sum.inl u')))]
              simp only [hE3, hE4]
              have hi0 : ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = (r : ℕ) + 1 :=
                mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inr r)
              have hne : ¬ ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = 0 := by
                rw [hi0]
                omega
              have hj0v : (((elvl D hD le_rfl).symm (Sum.inl (Sum.inl u')) :
                  Fin (wa D)) : ℕ) = 0 :=
                mkB2_symm_val (wa D) (w 0) (w D) (hwa_mid D hD le_rfl)
                  (Sum.inl (Sum.inl u'))
              have hinner : ¬ ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ)
                  = (((elvl D hD le_rfl).symm (Sum.inl (Sum.inl u')) : Fin (wa D)) : ℕ) := by
                rw [hi0, hj0v]
                omega
              rw [dif_neg hne, if_neg hinner]
            | inr s' =>
              rw [hWD (eTop.symm (Sum.inr r))
                ((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')))]
              simp only [hE3, hE4]
              have hi0 : ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = (r : ℕ) + 1 :=
                mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inr r)
              have hne : ¬ ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = 0 := by
                rw [hi0]
                omega
              have hj0v : (((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')) :
                  Fin (wa D)) : ℕ) = (s' : ℕ) + 1 :=
                mkB2_symm_val (wa D) (w 0) (w D) (hwa_mid D hD le_rfl)
                  (Sum.inl (Sum.inr s'))
              by_cases hrs : r = s'
              · have hinner : ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ)
                    = (((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')) : Fin (wa D)) : ℕ) := by
                  rw [hi0, hj0v, hrs]
                rw [dif_neg hne, if_pos hinner, if_pos hrs]
              · have hinner : ¬ ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ)
                    = (((elvl D hD le_rfl).symm (Sum.inl (Sum.inr s')) : Fin (wa D)) : ℕ) := by
                  rw [hi0, hj0v]
                  omega
                rw [dif_neg hne, if_neg hinner, if_neg hrs]
          | inr t =>
            rw [hWD (eTop.symm (Sum.inr r)) ((elvl D hD le_rfl).symm (Sum.inr t))]
            simp only [hE3, hE4]
            have hi0 : ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = (r : ℕ) + 1 :=
              mkB1_symm_val (wa (D + 1)) (w 0) hwa_succ (Sum.inr r)
            have hne : ¬ ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ) = 0 := by
              rw [hi0]
              omega
            have hj0v : (((elvl D hD le_rfl).symm (Sum.inr t) : Fin (wa D)) : ℕ)
                = (t : ℕ) + (w 0 + 1) :=
              mkB2_symm_val (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) (Sum.inr t)
            have hinner : ¬ ((eTop.symm (Sum.inr r) : Fin (wa (D + 1))) : ℕ)
                = (((elvl D hD le_rfl).symm (Sum.inr t) : Fin (wa D)) : ℕ) := by
              rw [hi0, hj0v]
              omega
            rw [dif_neg hne, if_neg hinner]
      have hkeyD : ∀ (j : Fin (wa (D + 1))),
          hidVec Thetaa (D + 1) (fun j => Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩)
              (fun k' : Fin (w 0) => v (Fin.succ k')) (hwa0 ▸ j)) j
            = (if hj0 : (j : ℕ) = 0 then
                  c * (v ⟨0, Nat.succ_pos (w 0)⟩
                    + a * Theta.eval hwout (fun k' => v (Fin.succ k')))
                else v (Fin.succ ⟨(j : ℕ) - 1, by
                  have h1 := hwa_succ
                  have h2 := j.isLt
                  omega⟩)) := by
        intro j
        have hsym : eTop.symm (eTop j) = j := eTop.left_inv j
        have hvec : (fun i : Fin (wa 0) =>
              Sum.elim (fun _ : Fin 1 => v ⟨0, Nat.succ_pos (w 0)⟩)
                (fun i' : Fin (w 0) => v (Fin.succ i')) (e0 i))
            = (fun j0 : Fin (wa 0) => Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩)
                (fun k' : Fin (w 0) => v (Fin.succ k')) (hwa0 ▸ j0)) := by
          funext i
          exact hcomp_elim (hwa0 ▸ i)
        have hchild := sharp_statopia_math_node_4244355757_f09de38c d D w Theta hwout a μ ν c wa Thetaa
          hD hμpos hνμ hcpos hwa0 hwa_succ hwa_mid e0 elvl eTop
          hW0P hb0P hWkP hbkP hWDP hbDP v hv hvacc (eTop j)
        rw [hvec, hsym] at hchild
        rw [hchild]
        by_cases hj0 : (j : ℕ) = 0
        · have hej : eTop j = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
            mkB1_zero (wa (D + 1)) (w 0) hwa_succ j hj0
          rw [hej, dif_pos hj0]
          rfl
        · have h2j : (j : ℕ) < w 0 + 1 := by
            have h2 : ((hwa_succ ▸ j : Fin (w 0 + 1)) : ℕ) < w 0 + 1 :=
              (hwa_succ ▸ j : Fin (w 0 + 1)).isLt
            rw [finCastVal hwa_succ] at h2
            exact h2
          have hjl : (j : ℕ) - 1 < w 0 := by
            have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
            have hsub : (j : ℕ) - 1 < (j : ℕ) := Nat.sub_lt hpos Nat.one_pos
            exact Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ h2j)
          have hej : eTop j = Sum.inr ⟨(j : ℕ) - 1, hjl⟩ :=
            mkB1_succ (wa (D + 1)) (w 0) hwa_succ j hj0
          rw [hej, dif_neg hj0]
          rfl
      have hmain : ∀ t : Fin (w 0 + 1),
          output Thetaa (fun j => Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩)
              (fun k' : Fin (w 0) => v (Fin.succ k')) (hwa0 ▸ j)) (hwaout.symm ▸ t)
            = Fin.cases (v ⟨0, Nat.succ_pos (w 0)⟩
                + a * Theta.eval hwout (fun k' => v (Fin.succ k')))
              (fun k' => v (Fin.succ k')) t := by
        intro t
        induction t using Fin.cases with
        | zero =>
          rw [hout _ (hwaout.symm ▸ (0 : Fin (w 0 + 1)))]
          have hc0 : ((hwaout.symm ▸ (0 : Fin (w 0 + 1)) : Fin (wa (D + 2))) : ℕ) = 0 := by
            rw [val_cast hwaout.symm]
            rfl
          rw [if_pos hc0, hkeyD ⟨0, hzero⟩,
            dif_pos (show ((⟨0, hzero⟩ : Fin (wa (D + 1))) : ℕ) = 0 from rfl)]
          exact hone _
        | succ k =>
          rw [hout _ (hwaout.symm ▸ (Fin.succ k))]
          have hc : ((hwaout.symm ▸ (Fin.succ k) : Fin (wa (D + 2))) : ℕ) = (k : ℕ) + 1 := by
            rw [val_cast hwaout.symm]
            rfl
          rw [if_neg (by rw [hc]; omega)]
          have hLt : ((hwaout.symm ▸ (Fin.succ k) : Fin (wa (D + 2))) : ℕ) < wa (D + 1) := by
            have h := (hwaout.symm ▸ (Fin.succ k) : Fin (wa (D + 2))).isLt
            have h2 := hwa_succ
            omega
          let j0 : Fin (wa (D + 1)) := ⟨((hwaout.symm ▸ (Fin.succ k) : Fin (wa (D + 2))) : ℕ), hLt⟩
          rw [hkeyD j0]
          have hj0val : (j0 : ℕ) = (k : ℕ) + 1 := hc
          have hne : ¬ ((j0 : ℕ) = 0) := by
            rw [hj0val]
            omega
          rw [dif_neg hne]
          refine congrArg v ?_
          apply Fin.ext
          change (j0 : ℕ) - 1 + 1 = (k : ℕ) + 1
          rw [hj0val]
          omega
      have hinst := hmain (hwaout ▸ i)
      rw [cast_cast hwaout i] at hinst
      exact hinst
  have hW0B : ∀ (i : Fin (wa 1)) (j : Fin (wa 0)),
      Thetaa.W ⟨0, by omega⟩ i j =
        (match elvl 1 (le_refl 1) hD i, e0 j with
         | Sum.inl (Sum.inl u), Sum.inl u' => if u = u' then 1 else 0
         | Sum.inl (Sum.inl _), Sum.inr _ => 0
         | Sum.inl (Sum.inr _), Sum.inl _ => 0
         | Sum.inl (Sum.inr r), Sum.inr s => if r = s then 1 else 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr t, Sum.inr s => Real.sqrt a * Theta.W ⟨0, Nat.succ_pos D⟩ t s) := by
    intro i j
    rw [hWone i j]
    have h2j : (j : ℕ) < w 0 + 1 := by
      have h' : ((hwa0 ▸ j : Fin (w 0 + 1)) : ℕ) < w 0 + 1 :=
        (hwa0 ▸ j : Fin (w 0 + 1)).isLt
      rw [finCastVal hwa0] at h'
      exact h'
    by_cases hj0 : (j : ℕ) = 0
    · have hej : e0 j = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
        mkB1_zero (wa 0) (w 0) hwa0 j hj0
      by_cases hi0 : (i : ℕ) = 0
      · have hlt : (i : ℕ) < w 0 + 1 := by omega
        have hel : elvl 1 (le_refl 1) hD i = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
          mkB2_zero (wa 1) (w 0) (w 1) hwa_one i hi0
        rw [hel, hej]
        dsimp only
        rw [dif_pos hlt, if_pos (by omega : (i : ℕ) = (j : ℕ)), if_pos rfl]
      · by_cases hi1 : (i : ℕ) < w 0 + 1
        · have hil : (i : ℕ) - 1 < w 0 := by omega
          have hel : elvl 1 (le_refl 1) hD i =
              Sum.inl (Sum.inr ⟨(i : ℕ) - 1, hil⟩) :=
            mkB2_inl (wa 1) (w 0) (w 1) hwa_one i hi0 hi1
          rw [hel, hej]
          dsimp only
          rw [dif_pos hi1, if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
        · have hcm : wa 1 = w 1 + (w 0 + 1) := hwa_one
          have hil : (i : ℕ) - (w 0 + 1) < w 1 := by
            have hi : (i : ℕ) < w 1 + (w 0 + 1) := by
              rw [← hcm]
              exact i.isLt
            omega
          have hel : elvl 1 (le_refl 1) hD i =
              Sum.inr ⟨(i : ℕ) - (w 0 + 1), hil⟩ :=
            mkB2_inr (wa 1) (w 0) (w 1) hwa_one i hi1
          rw [hel, hej]
          dsimp only
          rw [dif_neg hi1, dif_pos hj0]
    · have hjl : (j : ℕ) - 1 < w 0 := by
        have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
        have hsub : (j : ℕ) - 1 < (j : ℕ) := Nat.sub_lt hpos Nat.one_pos
        exact Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ h2j)
      have hej : e0 j = Sum.inr ⟨(j : ℕ) - 1, hjl⟩ :=
        mkB1_succ (wa 0) (w 0) hwa0 j hj0
      by_cases hi0 : (i : ℕ) = 0
      · have hlt : (i : ℕ) < w 0 + 1 := by omega
        have hel : elvl 1 (le_refl 1) hD i = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
          mkB2_zero (wa 1) (w 0) (w 1) hwa_one i hi0
        rw [hel, hej]
        dsimp only
        rw [dif_pos hlt, if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
      · by_cases hi1 : (i : ℕ) < w 0 + 1
        · have hil : (i : ℕ) - 1 < w 0 := by omega
          have hel : elvl 1 (le_refl 1) hD i =
              Sum.inl (Sum.inr ⟨(i : ℕ) - 1, hil⟩) :=
            mkB2_inl (wa 1) (w 0) (w 1) hwa_one i hi0 hi1
          rw [hel, hej]
          dsimp only
          rw [dif_pos hi1]
          by_cases hij : (i : ℕ) = (j : ℕ)
          · rw [if_pos hij,
              if_pos (Fin.ext (by show (i : ℕ) - 1 = (j : ℕ) - 1; omega))]
          · rw [if_neg hij,
              if_neg (fun hh => hij (by
                have hv := congrArg Fin.val hh
                have hv' : (i : ℕ) - 1 = (j : ℕ) - 1 := hv
                omega))]
        · have hcm : wa 1 = w 1 + (w 0 + 1) := hwa_one
          have hil : (i : ℕ) - (w 0 + 1) < w 1 := by
            have hi : (i : ℕ) < w 1 + (w 0 + 1) := by
              rw [← hcm]
              exact i.isLt
            omega
          have hel : elvl 1 (le_refl 1) hD i =
              Sum.inr ⟨(i : ℕ) - (w 0 + 1), hil⟩ :=
            mkB2_inr (wa 1) (w 0) (w 1) hwa_one i hi1
          rw [hel, hej]
          dsimp only
          rw [dif_neg hi1, dif_neg hj0]
  have hb0B : ∀ (i : Fin (wa 1)),
      Thetaa.b ⟨0, by omega⟩ i =
        (match elvl 1 (le_refl 1) hD i with
         | Sum.inl _ => 0
         | Sum.inr t => Real.sqrt a * Theta.b ⟨0, Nat.succ_pos D⟩ t) := by
    intro i
    rw [hBone i]
    by_cases h0 : (i : ℕ) = 0
    · have hlt : (i : ℕ) < w 0 + 1 := by omega
      have hel : elvl 1 (le_refl 1) hD i = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
        mkB2_zero (wa 1) (w 0) (w 1) hwa_one i h0
      rw [hel, dif_pos hlt]
    · by_cases h1 : (i : ℕ) < w 0 + 1
      · have hel : elvl 1 (le_refl 1) hD i =
            Sum.inl (Sum.inr ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) :=
          mkB2_inl (wa 1) (w 0) (w 1) hwa_one i h0 h1
        rw [hel, dif_pos h1]
      · have hel : elvl 1 (le_refl 1) hD i =
            Sum.inr ⟨(i : ℕ) - (w 0 + 1), by have := i.isLt; omega⟩ :=
          mkB2_inr (wa 1) (w 0) (w 1) hwa_one i h1
        rw [hel, dif_neg h1]

  have hbmidB : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ D) (i : Fin (wa (k + 1))),
      Thetaa.b ⟨k, by omega⟩ i =
        (match elvl (k + 1) (by omega) hk2 i with
         | Sum.inl _ => 0
         | Sum.inr t => lam k * Theta.b ⟨k, by omega⟩ t) := by
    intro k hk1 hk2 i
    have hkD : k < D := by omega
    rw [hBmid ⟨k, by omega⟩ hk1 hkD i]
    by_cases h0 : (i : ℕ) = 0
    · have hlt : (i : ℕ) < w 0 + 1 := by omega
      have hel : elvl (k + 1) (by omega) hk2 i =
          Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
        mkB2_zero (wa (k + 1)) (w 0) (w (k + 1)) (hwa_mid (k + 1) (by omega) hk2) i h0
      rw [hel, dif_pos hlt]
    · by_cases h1 : (i : ℕ) < w 0 + 1
      · have hel : elvl (k + 1) (by omega) hk2 i =
            Sum.inl (Sum.inr ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩) :=
          mkB2_inl (wa (k + 1)) (w 0) (w (k + 1)) (hwa_mid (k + 1) (by omega) hk2) i h0 h1
        rw [hel, dif_pos h1]
      · have hcm : wa (k + 1) = w (k + 1) + (w 0 + 1) := hwa_mid (k + 1) (by omega) hk2
        have hlt2 : (i : ℕ) - (w 0 + 1) < w (k + 1) := by
          have hi : (i : ℕ) < w (k + 1) + (w 0 + 1) := by
            rw [← hcm]
            exact i.isLt
          omega
        have hel : elvl (k + 1) (by omega) hk2 i =
            Sum.inr ⟨(i : ℕ) - (w 0 + 1), hlt2⟩ :=
          mkB2_inr (wa (k + 1)) (w 0) (w (k + 1)) (hwa_mid (k + 1) (by omega) hk2) i h1
        rw [hel, dif_neg h1]
  have hνeq : ν = Real.sqrt a := by
    have h1 : ν * μ = μ * μ := by rw [hνμ, hμμ]
    exact mul_right_cancel₀ hμ0 h1
  have hWDB : ∀ (i : Fin (wa (D + 1))) (j : Fin (wa D)),
      Thetaa.W ⟨D, by omega⟩ i j =
        (match eTop i, elvl D hD le_rfl j with
         | Sum.inl _, Sum.inl (Sum.inl _) => 1 / Real.sqrt (1 + a * Gamma)
         | Sum.inl _, Sum.inl (Sum.inr _) => 0
         | Sum.inl _, Sum.inr s =>
             (1 / Real.sqrt (1 + a * Gamma)) * Real.sqrt a *
               Theta.W ⟨D, Nat.lt_succ_self D⟩
                 ⟨0, by rw [hwout]; exact Nat.one_pos⟩ s
         | Sum.inr _, Sum.inl (Sum.inl _) => 0
         | Sum.inr r, Sum.inl (Sum.inr s) => if r = s then 1 else 0
         | Sum.inr _, Sum.inr _ => 0) := by
    intro i j
    rw [hWD i j]
    have h2i : (i : ℕ) < w 0 + 1 := by
      have h2 : ((hwa_succ ▸ i : Fin (w 0 + 1)) : ℕ) < w 0 + 1 :=
        (hwa_succ ▸ i : Fin (w 0 + 1)).isLt
      rw [finCastVal hwa_succ] at h2
      exact h2
    have hdl : (j : ℕ) < w D + (w 0 + 1) := by
      have h2 : ((hwa_D ▸ j : Fin (w D + (w 0 + 1))) : ℕ) < w D + (w 0 + 1) :=
        (hwa_D ▸ j : Fin (w D + (w 0 + 1))).isLt
      rw [finCastVal hwa_D] at h2
      exact h2
    by_cases hi0 : (i : ℕ) = 0
    · have hei : eTop i = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
        mkB1_zero (wa (D + 1)) (w 0) hwa_succ i hi0
      by_cases hj0 : (j : ℕ) = 0
      · have hel : elvl D hD le_rfl j = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
          mkB2_zero (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) j hj0
        rw [hei, hel, dif_pos hi0, dif_pos hj0]
      · by_cases hj1 : (j : ℕ) < w 0 + 1
        · have hjl : (j : ℕ) - 1 < w 0 := by omega
          have hel : elvl D hD le_rfl j = Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hjl⟩) :=
            mkB2_inl (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) j hj0 hj1
          rw [hei, hel, dif_pos hi0, dif_neg hj0, dif_pos hj1]
        · have hjl : (j : ℕ) - (w 0 + 1) < w D := by omega
          have hel : elvl D hD le_rfl j = Sum.inr ⟨(j : ℕ) - (w 0 + 1), hjl⟩ :=
            mkB2_inr (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) j hj1
          rw [hei, hel, dif_pos hi0, dif_neg hj0, dif_neg hj1]
          rw [show c * ν = (1 / Real.sqrt (1 + a * Gamma)) * Real.sqrt a by
            rw [hνeq]]
    · have hil : (i : ℕ) - 1 < w 0 := by
        have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        have hsub : (i : ℕ) - 1 < (i : ℕ) := Nat.sub_lt hpos Nat.one_pos
        exact Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ h2i)
      have hei : eTop i = Sum.inr ⟨(i : ℕ) - 1, hil⟩ :=
        mkB1_succ (wa (D + 1)) (w 0) hwa_succ i hi0
      by_cases hj0 : (j : ℕ) = 0
      · have hel : elvl D hD le_rfl j = Sum.inl (Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1)) :=
          mkB2_zero (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) j hj0
        rw [hei, hel, dif_neg hi0]
        rw [if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
      · by_cases hj1 : (j : ℕ) < w 0 + 1
        · have hjl : (j : ℕ) - 1 < w 0 := by omega
          have hel : elvl D hD le_rfl j = Sum.inl (Sum.inr ⟨(j : ℕ) - 1, hjl⟩) :=
            mkB2_inl (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) j hj0 hj1
          rw [hei, hel, dif_neg hi0]
          dsimp only
          by_cases hij : (i : ℕ) = (j : ℕ)
          · rw [if_pos hij,
              if_pos (Fin.ext (by show (i : ℕ) - 1 = (j : ℕ) - 1; omega))]
          · rw [if_neg hij,
              if_neg (fun hh => hij (by
                have hv := congrArg Fin.val hh
                have hv' : (i : ℕ) - 1 = (j : ℕ) - 1 := hv
                omega))]
        · have hjl : (j : ℕ) - (w 0 + 1) < w D := by omega
          have hel : elvl D hD le_rfl j = Sum.inr ⟨(j : ℕ) - (w 0 + 1), hjl⟩ :=
            mkB2_inr (wa D) (w 0) (w D) (hwa_mid D hD le_rfl) j hj1
          rw [hei, hel, dif_neg hi0]
          rw [if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
  have hbDB : ∀ (i : Fin (wa (D + 1))) (r : Fin (w 0)),
      eTop i = Sum.inr r → Thetaa.b ⟨D, by omega⟩ i = 0 := by
    intro i r hr
    have hi0 : (i : ℕ) ≠ 0 := by
      intro h0
      have h1 : eTop i = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
        mkB1_zero (wa (D + 1)) (w 0) hwa_succ i h0
      rw [h1] at hr
      cases hr
    rw [hBD i, dif_neg hi0]
  have hWD1B : ∀ (i : Fin (wa (D + 2))) (j : Fin (wa (D + 1))),
      Thetaa.W ⟨D + 1, by omega⟩ i j =
        (match eTop2 i, eTop j with
         | Sum.inl _, Sum.inl _ => Real.sqrt (1 + a * Gamma)
         | Sum.inl _, Sum.inr _ => 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr r, Sum.inr s => if r = s then 1 else 0) := by
    intro i j
    rw [hWout i j]
    have h2i : (i : ℕ) < w 0 + 1 := by
      have h2 : ((hwaout ▸ i : Fin (w 0 + 1)) : ℕ) < w 0 + 1 :=
        (hwaout ▸ i : Fin (w 0 + 1)).isLt
      rw [finCastVal hwaout] at h2
      exact h2
    have h2j : (j : ℕ) < w 0 + 1 := by
      have h2 : ((hwa_succ ▸ j : Fin (w 0 + 1)) : ℕ) < w 0 + 1 :=
        (hwa_succ ▸ j : Fin (w 0 + 1)).isLt
      rw [finCastVal hwa_succ] at h2
      exact h2
    by_cases hi0 : (i : ℕ) = 0
    · have hei : eTop2 i = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
        mkB1_zero (wa (D + 2)) (w 0) hwaout i hi0
      by_cases hj0 : (j : ℕ) = 0
      · have hej : eTop j = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
          mkB1_zero (wa (D + 1)) (w 0) hwa_succ j hj0
        rw [hei, hej, dif_pos hi0, dif_pos hj0]
        exact hcrecip
      · have hjlt : (j : ℕ) - 1 < w 0 := by
          have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
          have hsub : (j : ℕ) - 1 < (j : ℕ) := Nat.sub_lt hpos Nat.one_pos
          exact Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ h2j)
        have hej : eTop j = Sum.inr ⟨(j : ℕ) - 1, hjlt⟩ :=
          mkB1_succ (wa (D + 1)) (w 0) hwa_succ j hj0
        rw [hei, hej, dif_pos hi0, dif_neg hj0]
    · have hilt : (i : ℕ) - 1 < w 0 := by
        have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        have hsub : (i : ℕ) - 1 < (i : ℕ) := Nat.sub_lt hpos Nat.one_pos
        exact Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ h2i)
      have hei : eTop2 i = Sum.inr ⟨(i : ℕ) - 1, hilt⟩ :=
        mkB1_succ (wa (D + 2)) (w 0) hwaout i hi0
      by_cases hj0 : (j : ℕ) = 0
      · have hej : eTop j = Sum.inl (⟨0, Nat.one_pos⟩ : Fin 1) :=
          mkB1_zero (wa (D + 1)) (w 0) hwa_succ j hj0
        rw [hei, hej, dif_neg hi0]
        rw [if_neg (by omega : ¬ ((i : ℕ) = (j : ℕ)))]
      · have hjlt : (j : ℕ) - 1 < w 0 := by
          have hpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
          have hsub : (j : ℕ) - 1 < (j : ℕ) := Nat.sub_lt hpos Nat.one_pos
          exact Nat.lt_of_lt_of_le hsub (Nat.le_of_lt_succ h2j)
        have hej : eTop j = Sum.inr ⟨(j : ℕ) - 1, hjlt⟩ :=
          mkB1_succ (wa (D + 1)) (w 0) hwa_succ j hj0
        rw [hei, hej, dif_neg hi0]
        dsimp only
        by_cases hij : (i : ℕ) = (j : ℕ)
        · rw [if_pos hij,
            if_pos (Fin.ext (by show (i : ℕ) - 1 = (j : ℕ) - 1; omega))]
        · rw [if_neg hij,
            if_neg (fun hh => hij (by
              have hv := congrArg Fin.val hh
              have hv' : (i : ℕ) - 1 = (j : ℕ) - 1 := hv
              omega))]
  have hbal : Thetaa.Balanced (1 + a * Gamma) :=
    sharp_statopia_math_node_1884363051_2a04faed d D w Theta hD hwout Gamma a hGamma ha hBalanced
      wa hwa0 hwa_mid hwahi Thetaa e0 elvl eTop eTop2 lam hlam
      hW0B hb0B hWmidB hbmidB hWDB hbDB hWD1B hBout
  have hfull : (Finset.univ : Finset (Fin (wa (D+2)))) ∈
      PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Thetaa.W ⟨D+1, Nat.lt_succ_self (D+1)⟩) (Thetaa.b ⟨D+1, Nat.lt_succ_self (D+1)⟩) := by
    intro i hi j hj hij hp
    have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    let q : Fin (wa (D+1)) := Fin.cast (hwaout.trans hwa_succ.symm) i
    have hh := congrFun (congrArg Prod.fst hp) q
    simp only [Pi.neg_apply] at hh
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0 <;>
      simp [hWout, q, hi0, hj0, hijv, Ne.symm hijv, ne_of_gt hcpos] at hh
    all_goals omega
  exact ⟨wa, hwa0, hwaout, Thetaa, hwidth, hcomp, hbal,
    sharp_statopia_math_node_666942845_620cc9ca (w 0 + 1) (D + 1) wa Thetaa (1 + a * Gamma)
      (by linarith [mul_pos ha hGamma]) hbal, hfull⟩
  /- @proof-region region.native.PositiveUpdate end -/

#print axioms sharp_zero_update_positive_full
end
end Statlib.Imported.SharpSerialManual

