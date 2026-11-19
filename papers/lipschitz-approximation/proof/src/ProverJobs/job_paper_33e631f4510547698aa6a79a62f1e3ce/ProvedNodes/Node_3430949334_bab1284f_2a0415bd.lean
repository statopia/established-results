import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1163903559_9ad559f4_57ee4a86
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
theorem statopia_math_node_3430949334_bab1284f : ∀ (D : ℕ) (m : ℕ) (hm : 1 ≤ m) (p : Fin m → ℕ → ℕ)
    (Theta : (j : Fin m) → Representation D (p j))
    (jj : Fin (D + 1))
    (I : Finset (Fin (∑ j : Fin m, p j (jj.val + 1))))
    (J : Finset (Fin (∑ j : Fin m, p j jj.val))),
    let Theta' : Representation D (fun k => ∑ j : Fin m, p j k) :=
      { W := fun ell =>
          (Matrix.of (fun (a : Σ j : Fin m, Fin (p j (ell.val + 1)))
                         (c : Σ j : Fin m, Fin (p j ell.val)) =>
              if h : a.1 = c.1 then
                (Theta a.1).W ell a.2
                  (Fin.cast (congrArg (fun j => p j ell.val) h).symm c.2)
              else 0)).submatrix
            (fun k : Fin (∑ j : Fin m, p j (ell.val + 1)) => finSigmaFinEquiv.symm k)
            (fun l : Fin (∑ j : Fin m, p j ell.val) => finSigmaFinEquiv.symm l)
        b := fun ell (k : Fin (∑ j : Fin m, p j (ell.val + 1))) =>
          (Theta (finSigmaFinEquiv.symm k).1).b ell (finSigmaFinEquiv.symm k).2 }
    Statlib.HighDim.MatrixAnalysis.opNorm
        ((Theta'.W jj).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
      ≤ sSup {v : ℝ | ∃ j : Fin m,
          v = Statlib.HighDim.MatrixAnalysis.opNorm
                (((Theta j).W jj).submatrix
                  ((Finset.univ.filter
                      (fun i : Fin (p j (jj.val + 1)) =>
                        finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (jj.val + 1))) ∈ I)).orderEmbOfFin rfl)
                  ((Finset.univ.filter
                      (fun i : Fin (p j jj.val) =>
                        finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' jj.val)) ∈ J)).orderEmbOfFin rfl))} := by
  /- @proof-region region.target-node.session.6387cb0389bbe713 begin -/
  intro D m hm p Theta jj I J
  dsimp only
  set IJ : (j : Fin m) → Finset (Fin (p j (jj.val + 1))) :=
    fun j => Finset.univ.filter (fun i : Fin (p j (jj.val + 1)) =>
      finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (jj.val + 1))) ∈ I) with hIJ
  set JJ : (j : Fin m) → Finset (Fin (p j jj.val)) :=
    fun j => Finset.univ.filter (fun i : Fin (p j jj.val) =>
      finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' jj.val)) ∈ J) with hJJ
  set Braw : Matrix (Σ j : Fin m, Fin (p j (jj.val + 1))) (Σ j : Fin m, Fin (p j jj.val)) ℝ :=
    Matrix.of (fun (a : Σ j : Fin m, Fin (p j (jj.val + 1))) (c : Σ j : Fin m, Fin (p j jj.val)) =>
      if h : a.1 = c.1 then
        (Theta a.1).W jj a.2 (Fin.cast (congrArg (fun j => p j jj.val) h).symm c.2)
      else 0) with hBraw
  set erL : Fin (∑ j : Fin m, p j (jj.val + 1)) → (Σ j : Fin m, Fin (p j (jj.val + 1))) :=
    fun k => finSigmaFinEquiv.symm k with herL
  set erR : Fin (∑ j : Fin m, p j jj.val) → (Σ j : Fin m, Fin (p j jj.val)) :=
    fun l => finSigmaFinEquiv.symm l with herR
  set sI : Fin I.card → (Σ j : Fin m, Fin (p j (jj.val + 1))) :=
    fun i => finSigmaFinEquiv.symm (I.orderEmbOfFin rfl i) with hsI
  set sJ : Fin J.card → (Σ j : Fin m, Fin (p j jj.val)) :=
    fun i => finSigmaFinEquiv.symm (J.orderEmbOfFin rfl i) with hsJ
  set M : (j : Fin m) → Matrix (Fin ((IJ j).card)) (Fin ((JJ j).card)) ℝ :=
    fun j => ((Theta j).W jj).submatrix ((IJ j).orderEmbOfFin rfl) ((JJ j).orderEmbOfFin rfl) with hM
  set gI : (Σ j : Fin m, Fin ((IJ j).card)) → (Σ j : Fin m, Fin (p j (jj.val + 1))) :=
    fun a => ⟨a.1, (IJ a.1).orderEmbOfFin rfl a.2⟩ with hgI
  set gJ : (Σ j : Fin m, Fin ((JJ j).card)) → (Σ j : Fin m, Fin (p j jj.val)) :=
    fun a => ⟨a.1, (JJ a.1).orderEmbOfFin rfl a.2⟩ with hgJ
  have hmemI : ∀ i : Fin I.card, (sI i).2 ∈ IJ (sI i).1 := by
    intro i
    have h1 : finSigmaFinEquiv (sI i) ∈ I := by
      simp only [hsI, Equiv.apply_symm_apply]
      exact Finset.orderEmbOfFin_mem I rfl i
    simp only [hIJ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1
  have hmemJ : ∀ i : Fin J.card, (sJ i).2 ∈ JJ (sJ i).1 := by
    intro i
    have h1 : finSigmaFinEquiv (sJ i) ∈ J := by
      simp only [hsJ, Equiv.apply_symm_apply]
      exact Finset.orderEmbOfFin_mem J rfl i
    simp only [hJJ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1
  set eIsig : Fin I.card → (Σ j : Fin m, Fin ((IJ j).card)) :=
    fun i => ⟨(sI i).1, ((IJ (sI i).1).orderIsoOfFin rfl).symm ⟨(sI i).2, hmemI i⟩⟩ with heIsig
  set eJsig : Fin J.card → (Σ j : Fin m, Fin ((JJ j).card)) :=
    fun i => ⟨(sJ i).1, ((JJ (sJ i).1).orderIsoOfFin rfl).symm ⟨(sJ i).2, hmemJ i⟩⟩ with heJsig
  set eI : Fin I.card → Fin (∑ j : Fin m, (IJ j).card) :=
    fun i => finSigmaFinEquiv (eIsig i) with heI
  set eJ : Fin J.card → Fin (∑ j : Fin m, (JJ j).card) :=
    fun i => finSigmaFinEquiv (eJsig i) with heJ
  have hcompatI : ∀ i, gI (eIsig i) = sI i := by
    intro i
    have hkey : (IJ (sI i).1).orderEmbOfFin rfl
        (((IJ (sI i).1).orderIsoOfFin rfl).symm ⟨(sI i).2, hmemI i⟩) = (sI i).2 := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp
    simp only [hgI, heIsig]
    rw [hkey]
  have hcompatJ : ∀ i, gJ (eJsig i) = sJ i := by
    intro i
    have hkey : (JJ (sJ i).1).orderEmbOfFin rfl
        (((JJ (sJ i).1).orderIsoOfFin rfl).symm ⟨(sJ i).2, hmemJ i⟩) = (sJ i).2 := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp
    simp only [hgJ, heJsig]
    rw [hkey]
  have hglueI : (gI ∘ eIsig) = sI := funext hcompatI
  have hglueJ : (gJ ∘ eJsig) = sJ := funext hcompatJ
  have hinjSigI : Function.Injective eIsig := by
    intro i i' h
    have h3 : sI i = sI i' := by simp only [← hcompatI, h]
    have h2 : I.orderEmbOfFin rfl i = I.orderEmbOfFin rfl i' := by
      simpa only [hsI, Equiv.apply_symm_apply] using congrArg finSigmaFinEquiv h3
    exact (I.orderEmbOfFin rfl).injective h2
  have hinjSigJ : Function.Injective eJsig := by
    intro i i' h
    have h3 : sJ i = sJ i' := by simp only [← hcompatJ, h]
    have h2 : J.orderEmbOfFin rfl i = J.orderEmbOfFin rfl i' := by
      simpa only [hsJ, Equiv.apply_symm_apply] using congrArg finSigmaFinEquiv h3
    exact (J.orderEmbOfFin rfl).injective h2
  have hinjI : Function.Injective eI := by
    intro i i' h
    rw [heI] at h
    exact hinjSigI (finSigmaFinEquiv.injective h)
  have hinjJ : Function.Injective eJ := by
    intro i i' h
    rw [heJ] at h
    exact hinjSigJ (finSigmaFinEquiv.injective h)
  set erLsig : Fin (∑ j : Fin m, (IJ j).card) → (Σ j : Fin m, Fin ((IJ j).card)) :=
    fun k => finSigmaFinEquiv.symm k with herLsig
  set erRsig : Fin (∑ j : Fin m, (JJ j).card) → (Σ j : Fin m, Fin ((JJ j).card)) :=
    fun l => finSigmaFinEquiv.symm l with herRsig
  set Bmat : Matrix (Fin (∑ j : Fin m, (IJ j).card)) (Fin (∑ j : Fin m, (JJ j).card)) ℝ :=
    (Matrix.of (fun (a : Σ j : Fin m, Fin ((IJ j).card)) (c : Σ j : Fin m, Fin ((JJ j).card)) =>
      if h : a.1 = c.1 then M a.1 a.2 (Fin.cast (congrArg (fun j => (JJ j).card) h).symm c.2) else 0)).submatrix
      erLsig erRsig with hBmat
  have hcompI : ∀ i : Fin I.card, erL ((I.orderEmbOfFin rfl) i) = gI (eIsig i) := by
    intro i
    simp only [hcompatI i, hsI, herL]
  have hcompJ : ∀ i : Fin J.card, erR ((J.orderEmbOfFin rfl) i) = gJ (eJsig i) := by
    intro i
    simp only [hcompatJ i, hsJ, herR]
  have hBraw_eq : Braw.submatrix gI gJ
      = Matrix.of (fun (a : Σ j : Fin m, Fin ((IJ j).card)) (c : Σ j : Fin m, Fin ((JJ j).card)) =>
          if h : a.1 = c.1 then M a.1 a.2 (Fin.cast (congrArg (fun j => (JJ j).card) h).symm c.2) else 0) := by
    ext a c
    obtain ⟨a1, a2⟩ := a
    obtain ⟨c1, c2⟩ := c
    by_cases h : a1 = c1
    · cases h
      have hcgen : ∀ (N : ℕ) (hh : N = N) (x : Fin N), Fin.cast hh x = x := by
        intro N hh x
        cases hh
        rfl
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hBraw, hgI, hgJ, hM, dif_pos trivial, hcgen]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, hBraw, hgI, hgJ, dif_neg h]
  have herEi : erLsig ∘ eI = eIsig := by
    funext i
    simp only [Function.comp_apply, herLsig, heI, Equiv.symm_apply_apply]
  have herEj : erRsig ∘ eJ = eJsig := by
    funext i
    simp only [Function.comp_apply, herRsig, heJ, Equiv.symm_apply_apply]
  have hId : (Braw.submatrix erL erR).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)
      = Bmat.submatrix eI eJ := by
    rw [Matrix.submatrix_submatrix]
    rw [show erL ∘ (I.orderEmbOfFin rfl) = gI ∘ eIsig from funext hcompI]
    rw [show erR ∘ (J.orderEmbOfFin rfl) = gJ ∘ eJsig from funext hcompJ]
    rw [← Matrix.submatrix_submatrix]
    rw [hBraw_eq, hBmat, Matrix.submatrix_submatrix, herEi, herEj]
  have hstep2 : Statlib.HighDim.MatrixAnalysis.opNorm (Bmat.submatrix eI eJ)
      ≤ Statlib.HighDim.MatrixAnalysis.opNorm Bmat :=
    (statopia_math_node_2107152695_e125b1dd (∑ j : Fin m, (IJ j).card) (∑ j : Fin m, (JJ j).card) Bmat).2.2.2.1
      (∑ j : Fin m, (IJ j).card) (∑ j : Fin m, (JJ j).card) I.card J.card Bmat eI eJ hinjI hinjJ
  have hstep3 : Statlib.HighDim.MatrixAnalysis.opNorm Bmat
      ≤ sSup {v : ℝ | ∃ j : Fin m, v = Statlib.HighDim.MatrixAnalysis.opNorm (M j)} := by
    rw [hBmat, herLsig, herRsig]
    exact statopia_math_node_1163903559_9ad559f4 m hm (fun j : Fin m => (IJ j).card) (fun j : Fin m => (JJ j).card) M
  have hmain : Statlib.HighDim.MatrixAnalysis.opNorm
        ((Braw.submatrix erL erR).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))
      ≤ sSup {v : ℝ | ∃ j : Fin m, v = Statlib.HighDim.MatrixAnalysis.opNorm (M j)} := by
    rw [hId]
    exact le_trans hstep2 hstep3
  simpa only [hIJ, hJJ, hBraw, herL, herR, hM] using hmain
  /- @proof-region region.target-node.session.6387cb0389bbe713 end -/

end Statlib.Imported

