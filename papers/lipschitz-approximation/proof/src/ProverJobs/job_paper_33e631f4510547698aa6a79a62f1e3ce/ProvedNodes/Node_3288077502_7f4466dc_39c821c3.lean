import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3282280060_634e144b_38b6fc60
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_97128302_b476d2fe_cb7ece69

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3288077502_7f4466dc : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ)
    (Theta1 : Representation D1 p1) (Theta2 : Representation D2 p2)
    (hcomp : p1 (D1 + 1) = p2 0)
    (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hpgt : ∀ k : ℕ, ¬ k ≤ D1 → p k = p2 (k - D1))
    (hWlow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.W l = (Theta1.W ⟨l.val, by omega⟩).submatrix
        (Fin.cast (hple (l.val + 1) (by omega)))
        (Fin.cast (hple l.val (by omega))))
    (hblow : ∀ (l : Fin (D1 + D2 + 1)) (hlow : l.val < D1),
      Theta.b l = fun i => Theta1.b ⟨l.val, by omega⟩
        (Fin.cast (hple (l.val + 1) (by omega)) i))
    (hWmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.W l =
        (((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) *
          (Theta1.W ⟨D1, by omega⟩)).submatrix
          (Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2]))
          (Fin.cast (by
            rw [hl]
            exact hple D1 (by omega))))
    (hBmid : ∀ (l : Fin (D1 + D2 + 1)) (hl : l.val = D1),
      Theta.b l = fun i =>
        ((((Theta2.W (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))).submatrix id (Fin.cast hcomp)).mulVec
            (Theta1.b ⟨D1, by omega⟩)) + (Theta2.b (⟨0, Nat.succ_pos D2⟩ : Fin (D2 + 1))))
          ((Fin.cast (by
            have h1 : p (l.val + 1) = p2 (l.val + 1 - D1) := hpgt (l.val + 1) (by omega)
            have h2 : l.val + 1 - D1 = 0 + 1 := by omega
            rw [h1, h2])) i))
    (b : D1 < D1 + 1),
    sSup {v : ℝ | ∃ J : Finset (Fin (p D1)),
      J ∈ Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).castSucc ∧
      v = Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta1.W (⟨D1, by omega⟩ : Fin (D1 + 1))).submatrix id
              (Fin.cast (hple D1 (by omega)) ∘ J.orderEmbOfFin rfl))} ≤
      ssnp Theta1 ⟨D1, b⟩ := by
  /- @proof-region region.target-node.session.a6ffe2312613f601 begin -/
  intro D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWlow hblow hWmid hBmid b
  classical
  let S : Set ℝ := {v : ℝ | ∃ I ∈ Ifam Theta1 (⟨D1, b⟩ : Fin (D1 + 1)).succ,
      ∃ J ∈ Ifam Theta1 (⟨D1, b⟩ : Fin (D1 + 1)).castSucc,
      v = Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta1.W (⟨D1, b⟩ : Fin (D1 + 1))).submatrix
              (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}
  have hS := statopia_math_node_97128302_b476d2fe D1 p1 Theta1 (⟨D1, b⟩ : Fin (D1 + 1))
  have hS' : S.Nonempty ∧ BddAbove S ∧ (∀ v ∈ S, 0 ≤ v) ∧
      ssnp Theta1 (⟨D1, b⟩ : Fin (D1 + 1)) = sSup S ∧
      0 ≤ ssnp Theta1 (⟨D1, b⟩ : Fin (D1 + 1)) := hS
  obtain ⟨hSne, hSbdd, hSnn, hSsup, hssnpnn⟩ := hS'
  have hBne :
      {v : ℝ | ∃ J : Finset (Fin (p D1)),
        J ∈ Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).castSucc ∧
        v = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta1.W (⟨D1, by omega⟩ : Fin (D1 + 1))).submatrix id
                (Fin.cast (hple D1 (by omega)) ∘ J.orderEmbOfFin rfl))}.Nonempty := by
    rcases D1 with _ | m
    · refine ⟨_, Finset.univ, ?_, rfl⟩
      simp [Ifam, IfamAux]
    · refine ⟨_, ∅, ?_, rfl⟩
      have hm : m ≠ (m + 1) + D2 := by omega
      simp [Ifam, IfamAux, Iadmiss, hm]

  have hBsub :
      {v : ℝ | ∃ J : Finset (Fin (p D1)),
        J ∈ Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).castSucc ∧
        v = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta1.W (⟨D1, by omega⟩ : Fin (D1 + 1))).submatrix id
                (Fin.cast (hple D1 (by omega)) ∘ J.orderEmbOfFin rfl))} ⊆ S := by
    intro v hv
    obtain ⟨J, hJ, rfl⟩ := hv
    obtain ⟨I, hI, J', hJ', heq⟩ :=
      statopia_math_node_3282280060_634e144b D1 D2 p1 p Theta1 Theta hple hWlow hblow J hJ
    exact ⟨I, hI, J', hJ', heq⟩
  exact le_trans (csSup_le_csSup hSbdd hBne hBsub) (le_of_eq hSsup.symm)

  /- @proof-region region.target-node.session.a6ffe2312613f601 end -/

end Statlib.Imported

