import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1163903559_9ad559f4_57ee4a86
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3364872639_5b58c2f3_b60ac0ea
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3430949334_bab1284f_2a0415bd
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3586117810_7b8dab64_ff0cd17e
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
theorem statopia_math_node_2948540727_8eae7054 : ∀ (D : ℕ) (m : ℕ) (hm : 1 ≤ m)
    (p : Fin m → ℕ → ℕ) (Theta : (j : Fin m) → Representation D (p j)),
    let p' : ℕ → ℕ := fun k => ∑ j : Fin m, p j k
    let Theta' : Representation D p' :=
      { W := fun (ell : Fin (D + 1)) =>
          (Matrix.of (fun (a : Σ j : Fin m, Fin (p j (ell.val + 1)))
                        (c : Σ j : Fin m, Fin (p j ell.val)) =>
            if h : a.1 = c.1 then
              (Theta a.1).W ell a.2
                (Fin.cast (congrArg (fun j => p j ell.val) h).symm c.2)
            else 0)).submatrix
            (fun k => finSigmaFinEquiv.symm k) (fun l => finSigmaFinEquiv.symm l)
        b := fun (ell : Fin (D + 1)) (k : Fin (p' (ell.val + 1))) =>
          (Theta (finSigmaFinEquiv.symm k).1).b ell (finSigmaFinEquiv.symm k).2 }
      ∀ jj : Fin (D + 1),
        ssnp Theta' jj ≤ sSup {v : ℝ | ∃ j : Fin m, v = ssnp (Theta j) jj} := by
  /- @proof-region region.target-node.session.f5eefcbe782867f3 begin -/
  intro D m hm p Theta
  let p' : ℕ → ℕ := fun k => ∑ j : Fin m, p j k
  let Theta' : Representation D p' :=
    { W := fun (ell : Fin (D + 1)) =>
        (Matrix.of (fun (a : Σ j : Fin m, Fin (p j (ell.val + 1)))
                      (c : Σ j : Fin m, Fin (p j ell.val)) =>
          if h : a.1 = c.1 then
            (Theta a.1).W ell a.2
              (Fin.cast (congrArg (fun j => p j ell.val) h).symm c.2)
          else 0)).submatrix
          (fun k => finSigmaFinEquiv.symm k) (fun l => finSigmaFinEquiv.symm l)
      b := fun (ell : Fin (D + 1)) (k : Fin (p' (ell.val + 1))) =>
        (Theta (finSigmaFinEquiv.symm k).1).b ell (finSigmaFinEquiv.symm k).2 }
  change ∀ jj : Fin (D + 1), ssnp Theta' jj ≤ sSup {v : ℝ | ∃ j : Fin m, v = ssnp (Theta j) jj}
  intro jj
  have hnonnegB : 0 ≤ sSup {v : ℝ | ∃ j : Fin m, v = ssnp (Theta j) jj} := by
    refine Real.sSup_nonneg (fun v hv => ?_)
    obtain ⟨j, rfl⟩ := hv
    exact (statopia_math_node_97128302_b476d2fe D (p j) (Theta j) jj).2.2.2.2
  obtain ⟨hSne, hSbdd, hSnn, hSssnp, hSssnpnn⟩ :=
    statopia_math_node_97128302_b476d2fe D p' Theta' jj
  rw [hSssnp]
  refine Real.sSup_le (fun x hx => ?_) hnonnegB
  obtain ⟨I, hI, J, hJ, rfl⟩ := hx
  let IJ : (j : Fin m) → Finset (Fin (p j (jj.val + 1))) := fun j =>
    Finset.univ.filter (fun i =>
      finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (jj.val + 1))) ∈ I)
  let JJ : (j : Fin m) → Finset (Fin (p j jj.val)) := fun j =>
    Finset.univ.filter (fun i =>
      finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' jj.val)) ∈ J)
  let Ssfun : (j : Fin m) → Set ℝ := fun j =>
    {v : ℝ | ∃ I' ∈ Ifam (Theta j) jj.succ, ∃ J' ∈ Ifam (Theta j) jj.castSucc,
      v = Statlib.HighDim.MatrixAnalysis.opNorm
            (((Theta j).W jj).submatrix (I'.orderEmbOfFin rfl) (J'.orderEmbOfFin rfl))}
  have hIJ : ∀ j : Fin m, IJ j ∈ Ifam (Theta j) jj.succ :=
    (statopia_math_node_3586117810_7b8dab64 D m p Theta jj I J hI hJ).1
  have hJJ : ∀ j : Fin m, JJ j ∈ Ifam (Theta j) jj.castSucc :=
    (statopia_math_node_3586117810_7b8dab64 D m p Theta jj I J hI hJ).2
  refine le_trans (statopia_math_node_3430949334_bab1284f D m hm p Theta jj I J) ?_
  refine Real.sSup_le (fun v hv => ?_) hnonnegB
  obtain ⟨j, rfl⟩ := hv
  have hbddj : BddAbove (Ssfun j) :=
    (statopia_math_node_97128302_b476d2fe D (p j) (Theta j) jj).2.1
  have hssnpj : ssnp (Theta j) jj = sSup (Ssfun j) :=
    (statopia_math_node_97128302_b476d2fe D (p j) (Theta j) jj).2.2.2.1
  have hmem : Statlib.HighDim.MatrixAnalysis.opNorm
      (((Theta j).W jj).submatrix ((IJ j).orderEmbOfFin rfl) ((JJ j).orderEmbOfFin rfl))
      ∈ Ssfun j :=
    ⟨IJ j, hIJ j, JJ j, hJJ j, rfl⟩
  have hbddB : BddAbove {v : ℝ | ∃ j : Fin m, v = ssnp (Theta j) jj} :=
    (statopia_math_node_3364872639_5b58c2f3 m hm (fun j : Fin m => ssnp (Theta j) jj)).1.2.2.1
  refine le_trans ?_ (le_csSup hbddB ⟨j, rfl⟩)
  rw [hssnpj]
  exact le_csSup hbddj hmem
  /- @proof-region region.target-node.session.f5eefcbe782867f3 end -/

end Statlib.Imported

