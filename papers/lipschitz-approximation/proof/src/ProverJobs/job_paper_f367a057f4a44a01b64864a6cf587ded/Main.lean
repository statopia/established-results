import Lean
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.ExternalNodes.Node_d5ef3f91a62343dfb5af
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Vocabulary
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.ProvedNodes
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Base

namespace PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_f367a057f4a44a01b64864a6cf587ded
    (d D : ℕ) (w : ℕ → ℕ) (Θ : ReluNet d D w)
    (hD : 1 ≤ D) (hw0 : w 0 = d) (hwout : w (D + 1) = 1)
    (hnc : ∃ v v' : Fin (w 0) → ℝ, Θ.eval hwout v ≠ Θ.eval hwout v')
    (Γ a : ℝ) (hΓ : 0 < Γ) (ha : 0 ≤ a) (hrho : Θ.rho ≤ Γ)
    (S : ℝ) (x : Fin (w 0) → ℝ) (hS : 0 ≤ S) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (hSx : 0 ≤ S + a * Θ.eval hwout x) :
    ∃ (Θ' : ReluNet d D w) (wa : ℕ → ℕ) (hwa0 : wa 0 = w 0 + 1)
      (hwaout : wa (D + 2) = w 0 + 1) (Θa : ReluNet (w 0 + 1) (D + 1) wa),
      (∀ v : Fin (w 0) → ℝ, Θ'.eval hwout v = Θ.eval hwout v) ∧
      Θ'.Balanced Γ ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ D + 1 → wa k ≤ w k + (w 0 + 1)) ∧
      ReluNet.ComputesUpdateOnNonneg Θ' hwout a wa hwa0 hwaout Θa ∧
      Θa.Balanced (1 + a * Γ) ∧
      Θa.rho ≤ 1 + a * Γ ∧
      (∀ i : Fin (w 0 + 1),
        0 ≤ ReluNet.updateFun Θ' hwout a
          (fun k => Fin.cases (motive := fun _ => ℝ) S (fun j => x j) k) i) ∧

      (∀ I : Finset (Fin (w 1)), I ∈ Θ'.levelIdx ⟨1, by omega⟩ →
        opNorm (ReluNet.block1 (w 1) (w 0) (Θ'.W ⟨0, Nat.succ_pos D⟩) a I)
          ≤ Real.sqrt (1 + a * Γ)) ∧
      (∀ J : Finset (Fin (w D)), J ∈ Θ'.levelIdx ⟨D, Nat.lt_succ_self D⟩ →
        opNorm (ReluNet.block2 (w 0) (w D)
            (fun j => Θ'.W ⟨D, Nat.lt_succ_self D⟩
              (Fin.cast hwout.symm ⟨0, Nat.one_pos⟩) j) a J)
          ≤ Real.sqrt (1 + a * Γ))
:= by
  /- @proof-region region.root.c24000269414 begin -/
  have hρpos : 0 < Θ.rho :=
    statopia_math_node_218757527_805356f0 d D w Θ hD hwout hnc
  obtain ⟨Θ', heval, hBal⟩ :
      ∃ Θ' : ReluNet d D w,
        (∀ v : Fin (w 0) → ℝ, Θ'.eval hwout v = Θ.eval hwout v) ∧ Θ'.Balanced Γ := by
    have hΘ := statopia_math_node_1719284761_73c764fa D w d ⟨Θ.W, Θ.b⟩ hD hwout
    have hrhoSSNP :
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
            ⟨Θ.W, Θ.b⟩ = Θ.rho := by
      show (∏ k : Fin (D + 1),
            PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
              ⟨Θ.W, Θ.b⟩ k) = ∏ k : Fin (D + 1), Θ.ssnpFactor k
      exact Finset.prod_congr rfl (fun k _ => (hΘ.2 k).symm)
    have hρR :
        0 < PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho
            ⟨Θ.W, Θ.b⟩ := by
      rw [hrhoSSNP]
      exact hρpos
    obtain ⟨ΘR, hnet, hssnp⟩ :=
      (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce).1
        D w
        (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D w)
        ⟨Θ.W, Θ.b⟩ hD (le_refl _) hρR (Real.sqrt Γ) (Real.sqrt_pos_of_pos hΓ)
    have hR := statopia_math_node_1719284761_73c764fa D w d ΘR hD hwout
    refine ⟨⟨ΘR.W, ΘR.b⟩, ?_, ?_⟩
    · intro v
      exact (hR.1 v).trans ((congrFun (congrFun hnet v)
        ⟨0, by rw [hwout]; exact Nat.one_pos⟩).trans (hΘ.1 v).symm)
    · refine ⟨?_, ?_, ?_⟩
      · rw [hR.2 ⟨0, Nat.succ_pos D⟩, hssnp ⟨0, Nat.succ_pos D⟩,
          if_pos (show ((⟨0, Nat.succ_pos D⟩ : Fin (D + 1)) : ℕ) = 0 from rfl)]
      · rw [hR.2 ⟨D, Nat.lt_succ_self D⟩, hssnp ⟨D, Nat.lt_succ_self D⟩]
        have hDne : ¬ ((⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) : ℕ) = 0 := by
          have hval : ((⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) : ℕ) = D := rfl
          rw [hval]
          omega
        rw [if_neg hDne,
          if_pos (show ((⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) : ℕ) = D from rfl),
          hrhoSSNP]
        rw [div_le_iff₀ (Real.sqrt_pos_of_pos hΓ)]
        calc Θ.rho ≤ Γ := hrho
          _ = Real.sqrt Γ * Real.sqrt Γ := (Real.mul_self_sqrt (le_of_lt hΓ)).symm
      · intro k hk1 hk2
        have hk0 : ¬ ((k : ℕ) = 0) := by omega
        have hkD : ¬ ((k : ℕ) = D) := by omega
        rw [hR.2 k, hssnp k, if_neg hk0, if_neg hkD]
  have hblk1 : ∀ I : Finset (Fin (w 1)), I ∈ Θ'.levelIdx ⟨1, by omega⟩ →
      opNorm (ReluNet.block1 (w 1) (w 0) (Θ'.W ⟨0, Nat.succ_pos D⟩) a I)
        ≤ Real.sqrt (1 + a * Γ) :=
    fun I hI => statopia_math_node_1709382442_6a66eba4 d D w Θ' hD hwout Γ a hΓ ha hBal I hI
  have hblk2 : ∀ J : Finset (Fin (w D)), J ∈ Θ'.levelIdx ⟨D, Nat.lt_succ_self D⟩ →
      opNorm (ReluNet.block2 (w 0) (w D)
          (fun j => Θ'.W ⟨D, Nat.lt_succ_self D⟩
            (Fin.cast hwout.symm ⟨0, Nat.one_pos⟩) j) a J)
        ≤ Real.sqrt (1 + a * Γ) :=
    fun J hJ => statopia_math_node_4148046271_d35d6b33 d D w Θ' hD hwout Γ hΓ hBal a ha J hJ
  have hnn : ∀ i : Fin (w 0 + 1),
      0 ≤ ReluNet.updateFun Θ' hwout a
        (fun k => Fin.cases (motive := fun _ => ℝ) S (fun j => x j) k) i := by
    intro i
    refine Fin.cases (motive := fun i => 0 ≤ ReluNet.updateFun Θ' hwout a
      (fun k => Fin.cases (motive := fun _ => ℝ) S (fun j => x j) k) i) ?_ ?_ i
    · simp only [ReluNet.updateFun, Fin.cases_zero, Fin.cases_succ]
      rw [heval]
      exact hSx
    · intro j
      simp only [ReluNet.updateFun, Fin.cases_succ]
      exact hx0 j
  by_cases ha0 : a = 0
  · obtain ⟨wa, hwa0, hwaout, Θa, hwidth, hcomp, hBalA, hrhoA⟩ :=
      statopia_math_node_3190267237_12c0f97d d D w Θ' hD hwout
    exact ⟨Θ', wa, hwa0, hwaout, Θa, heval, hBal, hwidth, by simpa [ha0] using hcomp,
      by simpa [ha0] using hBalA, by simpa [ha0] using hrhoA, hnn, hblk1, hblk2⟩
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    obtain ⟨wa, hwa0, hwaout, Θa, hwidth, hcomp, hBalA, hrhoA⟩ :=
      statopia_math_node_4011070_5fcf9a2d d D w Θ' hD hwout Γ a hΓ hapos hBal
    exact ⟨Θ', wa, hwa0, hwaout, Θa, heval, hBal, hwidth, hcomp, hBalA, hrhoA, hnn, hblk1, hblk2⟩
  /- @proof-region region.root.c24000269414 end -/

-- Paper root revision 691d931f-dd0e-4905-a2c8-5c7cd47f3ba5

