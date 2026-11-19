import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689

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
theorem statopia_math_node_97128302_b476d2fe : ∀ (D : ℕ) (p : ℕ → ℕ)
    (Theta : Representation D p) (j : Fin (D + 1)),
    let S : Set ℝ := {v : ℝ |
      ∃ I ∈ Ifam Theta j.succ, ∃ J ∈ Ifam Theta j.castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm
              ((Theta.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}
    S.Nonempty ∧ BddAbove S ∧ (∀ v ∈ S, 0 ≤ v) ∧ ssnp Theta j = sSup S ∧
      0 ≤ ssnp Theta j := by
  /- @proof-region region.target-node.session.f586afd04009c7f4 begin -/
  intro D p Theta j
  classical
  dsimp only
  have hIadmiss : ∀ (r n : ℕ) (W : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ),
      (∅ : Finset (Fin r)) ∈ Iadmiss W b := by
    intro r n W b
    simp [Iadmiss]
  have hneAux : ∀ (k : ℕ) (hk : k ≤ D + 1), (IfamAux D p Theta k hk).Nonempty := by
    intro k hk
    rcases k with _ | m
    · exact ⟨Finset.univ, by simp [IfamAux]⟩
    · by_cases hm : m = D
      · exact ⟨Finset.univ, by simp [IfamAux, hm]⟩
      · exact ⟨∅, by simp only [IfamAux, dif_neg hm]; exact hIadmiss _ _ _ _⟩
  have hne : ∀ i : Fin (D + 2), (Ifam Theta i).Nonempty := fun i =>
    hneAux i.val (by have := i.isLt; omega)
  obtain ⟨I₀, hI₀⟩ := hne j.succ
  obtain ⟨J₀, hJ₀⟩ := hne j.castSucc
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · exact ⟨_, I₀, hI₀, J₀, hJ₀, rfl⟩
  · let T : Finset ℝ :=
      ((Ifam Theta j.succ).product (Ifam Theta j.castSucc)).image
        (fun q : Finset (Fin (p j.succ.val)) × Finset (Fin (p j.castSucc.val)) =>
          Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta.W j).submatrix (q.1.orderEmbOfFin rfl) (q.2.orderEmbOfFin rfl)))
    refine BddAbove.mono ?_ (T.finite_toSet.bddAbove)
    rintro v ⟨I, hI, J, hJ, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(I, J), Finset.mem_product.mpr ⟨hI, hJ⟩, rfl⟩)
  · rintro v ⟨I, hI, J, hJ, rfl⟩
    exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg
      ((Theta.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
  · refine Real.sSup_nonneg (s := {v : ℝ | ∃ I ∈ Ifam Theta j.succ, ∃ J ∈ Ifam Theta j.castSucc,
      v = Statlib.HighDim.MatrixAnalysis.opNorm
            ((Theta.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}) ?_
    rintro v ⟨I, hI, J, hJ, rfl⟩
    exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
  /- @proof-region region.target-node.session.f586afd04009c7f4 end -/

end Statlib.Imported

