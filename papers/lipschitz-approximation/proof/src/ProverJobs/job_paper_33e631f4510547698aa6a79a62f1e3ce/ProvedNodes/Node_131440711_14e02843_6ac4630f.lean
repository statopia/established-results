import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base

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
theorem statopia_math_node_131440711_14e02843 : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ)
    (Theta1 : Representation D1 p1) (Theta2 : Representation D2 p2)
    (hcomp : p1 (D1 + 1) = p2 0)
    (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
    (hple : ∀ k : ℕ, k ≤ D1 → p k = p1 k)
    (hpgt : ∀ k : ℕ, ¬ k ≤ D1 → p k = p2 (k - D1))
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
    (c : 0 < D2 + 1)
    (I : Finset (Fin (p (D1 + 1))))
    (hI : I ∈ Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).succ),
    I.image (Fin.cast (by
      have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
      have h2 : D1 + 1 - D1 = 0 + 1 := by omega
      rw [h1, h2]
      simp [Fin.val_succ])) ∈ Ifam Theta2 (⟨0, c⟩ : Fin (D2 + 1)).succ := by
  /- @proof-region region.target-node.session.e2dcb9c4f39a0e20 begin -/
  intro D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta hple hpgt hWmid hBmid c I hI
  classical
  let cast1 : Fin (p (D1 + 1)) → Fin (p2 (↑(⟨0, c⟩ : Fin (D2 + 1)).succ)) :=
    Fin.cast (by
      have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
      have h2 : D1 + 1 - D1 = 0 + 1 := by omega
      rw [h1, h2]
      simp [Fin.val_succ])
  have hm : p2 (↑(⟨0, c⟩ : Fin (D2 + 1)).succ) = p (D1 + 1) := by
    have hs : (↑(⟨0, c⟩ : Fin (D2 + 1)).succ : ℕ) = 1 := by simp
    have hp1 : p (D1 + 1) = p2 1 := by
      have h1 : p (D1 + 1) = p2 (D1 + 1 - D1) := hpgt (D1 + 1) (by omega)
      have h2 : D1 + 1 - D1 = 1 := by omega
      rw [h1, h2]
    rw [hs]
    exact hp1.symm
  rcases eq_or_ne D2 0 with hD2 | hD2
  · have hfam1 : Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).succ
        = ({Finset.univ} : Finset (Finset (Fin (p (D1 + 1))))) := by
      show IfamAux (D1 + D2) p Theta (Nat.succ D1) (by omega)
        = ({Finset.univ} : Finset (Finset (Fin (p (D1 + 1)))))
      simp only [IfamAux]
      rw [dif_pos (by omega : D1 = D1 + D2)]
    have huniv : I = Finset.univ := by
      have h := hI
      rw [hfam1] at h
      simpa using h
    have himg : Finset.image cast1 Finset.univ = Finset.univ := by
      apply Finset.image_univ_of_surjective
      intro x
      exact ⟨⟨x.val, hm ▸ x.isLt⟩, Fin.ext rfl⟩
    have hfam2 : Ifam Theta2 (⟨0, c⟩ : Fin (D2 + 1)).succ
        = ({Finset.univ} :
            Finset (Finset (Fin (p2 (↑(⟨0, c⟩ : Fin (D2 + 1)).succ))))) := by
      show IfamAux D2 p2 Theta2 (Nat.succ 0) (by omega)
        = ({Finset.univ} :
            Finset (Finset (Fin (p2 (↑(⟨0, c⟩ : Fin (D2 + 1)).succ)))))
      simp only [IfamAux]
      rw [dif_pos (hD2.symm : 0 = D2)]
    rw [huniv, himg, hfam2]
    exact Finset.mem_singleton.mpr rfl
  · have hfam1 : Ifam Theta (⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).succ
        = Iadmiss (Theta.W ⟨D1, by omega⟩) (Theta.b ⟨D1, by omega⟩) := by
      show IfamAux (D1 + D2) p Theta (Nat.succ D1) (by omega)
        = Iadmiss (Theta.W ⟨D1, by omega⟩) (Theta.b ⟨D1, by omega⟩)
      simp only [IfamAux]
      exact (dif_neg (by omega : ¬ (D1 = D1 + D2))).trans rfl
    have hfam2 : Ifam Theta2 (⟨0, c⟩ : Fin (D2 + 1)).succ
        = Iadmiss (Theta2.W ⟨0, by omega⟩) (Theta2.b ⟨0, by omega⟩) := by
      show IfamAux D2 p2 Theta2 (Nat.succ 0) (by omega)
        = Iadmiss (Theta2.W ⟨0, by omega⟩) (Theta2.b ⟨0, by omega⟩)
      simp only [IfamAux]
      exact (dif_neg (by omega : ¬ (0 = D2))).trans rfl
    have hIadm : I ∈ Iadmiss (Theta.W ⟨D1, by omega⟩) (Theta.b ⟨D1, by omega⟩) := by
      rw [← hfam1]
      exact hI
    have hIcond : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        ((Theta.W ⟨D1, by omega⟩) i, (Theta.b ⟨D1, by omega⟩) i)
          ≠ -((Theta.W ⟨D1, by omega⟩) j, (Theta.b ⟨D1, by omega⟩) j) := by
      have h := hIadm
      simp only [Iadmiss, Finset.mem_filter] at h
      exact h.2
    rw [hfam2]
    simp only [Iadmiss, Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr (fun x _ => Finset.mem_univ x), ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hiI, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hjI, rfl⟩
    have hij : i ≠ j := fun h => hxy (by rw [h])
    intro hcon
    have hW2 : (Theta2.W ⟨0, by omega⟩) (cast1 i)
        = -((Theta2.W ⟨0, by omega⟩) (cast1 j)) := by
      have h := congrArg Prod.fst hcon
      simpa using h
    have hb2 : (Theta2.b ⟨0, by omega⟩) (cast1 i)
        = -((Theta2.b ⟨0, by omega⟩) (cast1 j)) := by
      have h := congrArg Prod.snd hcon
      simpa using h
    have hMneg : ((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) (cast1 i)
        = -(((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) (cast1 j)) := by
      funext z
      simpa [Matrix.submatrix_apply] using congrFun hW2 (Fin.cast hcomp z)
    have hMA : ∀ y' : Fin (p1 D1),
        (((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) *
            (Theta1.W ⟨D1, by omega⟩)) (cast1 i) y'
          = -((((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) *
            (Theta1.W ⟨D1, by omega⟩)) (cast1 j) y') := by
      intro y'
      simp only [Matrix.mul_apply, hMneg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hWm : (Theta.W ⟨D1, by omega⟩) i = -((Theta.W ⟨D1, by omega⟩) j) := by
      funext y
      rw [hWmid ⟨D1, by omega⟩ rfl, Matrix.submatrix_apply]
      exact hMA (Fin.cast (hple D1 (by omega)) y)
    have hbmv : (((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)).mulVec
        (Theta1.b ⟨D1, by omega⟩)) (cast1 i)
          = -((((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)).mulVec
        (Theta1.b ⟨D1, by omega⟩)) (cast1 j)) := by
      show (∑ z, ((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) (cast1 i) z *
          (Theta1.b ⟨D1, by omega⟩) z)
        = -(∑ z, ((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)) (cast1 j) z *
          (Theta1.b ⟨D1, by omega⟩) z)
      simp only [hMneg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hbp : ∀ x : Fin (p (D1 + 1)),
        (Theta.b ⟨D1, by omega⟩) x
          = (((Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)).mulVec
                (Theta1.b ⟨D1, by omega⟩)) (cast1 x)
              + (Theta2.b ⟨0, by omega⟩) (cast1 x) := by
      intro x
      have h := congrFun (hBmid ⟨D1, by omega⟩ rfl) x
      simpa [Pi.add_apply] using h
    have hbm : (Theta.b ⟨D1, by omega⟩) i = -((Theta.b ⟨D1, by omega⟩) j) := by
      rw [hbp i, hbp j, hbmv, hb2]
      ring
    exact hIcond i hiI j hjI hij (Prod.ext hWm hbm)
  /- @proof-region region.target-node.session.e2dcb9c4f39a0e20 end -/

end Statlib.Imported

