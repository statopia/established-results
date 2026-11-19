import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_728112388_4997a1bc_92c55b76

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
theorem sharp_statopia_math_node_666942845_620cc9ca : ∀ (d D : ℕ) (w : ℕ → ℕ) (Theta : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet d D w)
    (G : ℝ) (hG : 1 ≤ G) (hbal : Theta.Balanced G), Theta.rho ≤ G := by
  /- @proof-region region.native.F367_Node_666942845_620cc9ca_2dcfa13a begin -/
  intro d D w Theta G hG hbal
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt G := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hG
  have hsqrt0 : (0 : ℝ) ≤ Real.sqrt G := Real.sqrt_nonneg G
  have hex : ∀ k : Fin (D + 1), ∃ J : Finset (Fin (w (k : ℕ))), J ∈ Theta.levelIdx k := by
    intro k
    refine Fin.cases ?_ ?_ k
    · exact ⟨Finset.univ, rfl⟩
    · intro j
      exact ⟨∅, fun i hi => absurd hi (by simp)⟩
  have hnn : ∀ k : Fin (D + 1), 0 ≤ Theta.ssnpFactor k := by
    intro k
    obtain ⟨J, hJ⟩ := hex k
    have hI : (∅ : Finset (Fin (w ((k : ℕ) + 1)))) ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W k) (Theta.b k) :=
      fun i hi => absurd hi (by simp)
    have hclause :=
      (sharp_statopia_math_node_728112388_4997a1bc (Theta.W k) (Theta.b k) (Theta.levelIdx k)).2.2.2.2
    exact le_trans (by simp only [PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm]; exact norm_nonneg _) (hclause ∅ hI J hJ)
  let e0 : Fin (D + 1) := ⟨0, Nat.succ_pos D⟩
  let eD : Fin (D + 1) := ⟨D, Nat.lt_succ_self D⟩
  have he0val : (e0 : ℕ) = 0 := rfl
  have heDval : (eD : ℕ) = D := rfl
  have hA : Theta.ssnpFactor e0 ≤ Real.sqrt G := hbal.1
  have hB : Theta.ssnpFactor eD ≤ Real.sqrt G := hbal.2.1
  have hrho : Theta.rho
      = Theta.ssnpFactor e0 * (∏ k ∈ (Finset.univ : Finset (Fin (D + 1))).erase e0, Theta.ssnpFactor k) := by
    have h0 : Theta.rho = ∏ k : Fin (D + 1), Theta.ssnpFactor k := rfl
    rw [h0]
    exact (Finset.mul_prod_erase (Finset.univ : Finset (Fin (D + 1))) Theta.ssnpFactor
      (Finset.mem_univ e0)).symm
  have hP : (∏ k ∈ (Finset.univ : Finset (Fin (D + 1))).erase e0, Theta.ssnpFactor k)
      ≤ Real.sqrt G := by
    rcases Nat.eq_zero_or_pos D with hD | hD
    · have hzero : ∀ k : Fin (D + 1), (k : ℕ) = 0 := by
        intro k
        have := k.isLt
        omega
      have hsub : ∀ k : Fin (D + 1), k = e0 := by
        intro k
        refine Fin.ext ?_
        rw [hzero k, he0val]
      have h1 : (∏ k ∈ (Finset.univ : Finset (Fin (D + 1))).erase e0, Theta.ssnpFactor k) ≤ 1 := by
        refine Finset.prod_le_one (fun k _ => hnn k) (fun k hk => ?_)
        exact absurd (hsub k) (Finset.mem_erase.mp hk).1
      exact le_trans h1 hsqrt1
    · have he0ne : e0 ≠ eD := by
        intro h
        have h2 : (e0 : ℕ) = (eD : ℕ) := congrArg Fin.val h
        rw [he0val, heDval] at h2
        omega
      have hmemD : eD ∈ (Finset.univ : Finset (Fin (D + 1))).erase e0 :=
        Finset.mem_erase.mpr ⟨he0ne.symm, Finset.mem_univ eD⟩
      have hsplit : (∏ k ∈ (Finset.univ : Finset (Fin (D + 1))).erase e0, Theta.ssnpFactor k)
          = Theta.ssnpFactor eD * (∏ k ∈ ((Finset.univ : Finset (Fin (D + 1))).erase e0).erase eD,
              Theta.ssnpFactor k) :=
        (Finset.mul_prod_erase ((Finset.univ : Finset (Fin (D + 1))).erase e0) Theta.ssnpFactor
          hmemD).symm
      have hQ : (∏ k ∈ ((Finset.univ : Finset (Fin (D + 1))).erase e0).erase eD,
          Theta.ssnpFactor k) ≤ 1 := by
        refine Finset.prod_le_one (fun k _ => hnn k) (fun k hk => ?_)
        have hkneD : k ≠ eD := (Finset.mem_erase.mp hk).1
        have hkne0 : k ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hk1 : 1 ≤ (k : ℕ) := by
          have hk0 : (k : ℕ) ≠ 0 := fun h => hkne0 (Fin.ext (by rw [he0val]; exact h))
          omega
        have hk2 : (k : ℕ) + 1 ≤ D := by
          have hkD : (k : ℕ) ≠ D := fun h => hkneD (Fin.ext (by rw [heDval]; exact h))
          have := k.isLt
          omega
        exact hbal.2.2 k hk1 hk2
      rw [hsplit]
      calc Theta.ssnpFactor eD * (∏ k ∈ ((Finset.univ : Finset (Fin (D + 1))).erase e0).erase eD,
            Theta.ssnpFactor k)
          ≤ Real.sqrt G * 1 :=
            mul_le_mul hB hQ (Finset.prod_nonneg (fun k _ => hnn k)) hsqrt0
        _ = Real.sqrt G := mul_one _
  have hP0 : (0 : ℝ) ≤ ∏ k ∈ (Finset.univ : Finset (Fin (D + 1))).erase e0, Theta.ssnpFactor k :=
    Finset.prod_nonneg (fun k _ => hnn k)
  rw [hrho]
  calc Theta.ssnpFactor e0 * (∏ k ∈ (Finset.univ : Finset (Fin (D + 1))).erase e0,
        Theta.ssnpFactor k)
      ≤ Real.sqrt G * Real.sqrt G := mul_le_mul hA hP hP0 hsqrt0
    _ = G := Real.mul_self_sqrt (by linarith)
  /- @proof-region region.native.F367_Node_666942845_620cc9ca_2dcfa13a end -/

#print axioms sharp_statopia_math_node_666942845_620cc9ca
end
end Statlib.Imported.SharpSerialManual

