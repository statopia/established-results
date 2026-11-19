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
theorem statopia_math_node_1229202243_aa4b4c63 : ∀ (D : ℕ) (m : ℕ) (hm : 1 ≤ m) (p : Fin m → ℕ → ℕ)
    (Theta : (j : Fin m) → Representation D (p j)),
    let p' : ℕ → ℕ := fun k => ∑ j : Fin m, p j k
    let Theta' : Representation D p' :=
      { W := fun (ℓ : Fin (D + 1)) =>
          (Matrix.of (fun (a : (j : Fin m) × Fin (p j (ℓ.val + 1)))
                        (c : (j : Fin m) × Fin (p j ℓ.val)) =>
              if h : a.1 = c.1 then
                (Theta a.1).W ℓ a.2
                  (Fin.cast (congrArg (fun j => p j ℓ.val) h).symm c.2)
              else 0)).submatrix
            (fun (k : Fin (p' (ℓ.val + 1))) =>
              (finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k)
            (fun (l : Fin (p' ℓ.val)) =>
              (finSigmaFinEquiv (m := m) (n := fun j => p j ℓ.val)).symm l)
        b := fun (ℓ : Fin (D + 1)) (k : Fin (p' (ℓ.val + 1))) =>
          (Theta ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).1).b ℓ
            ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).2 }
    ∀ (hin : p' 0 = ∑ j : Fin m, p j 0)
      (hout : p' (D + 1) = ∑ j : Fin m, p j (D + 1))
      (x : (j : Fin m) → Fin (p j 0) → ℝ) (k : Fin (p' (D + 1))),
      netFun Theta' (fun i => flatten x (Fin.cast hin i)) k =
        flatten (fun j => netFun (Theta j) (x j)) (Fin.cast hout k) := by
  /- @proof-region region.target-node.session.e0d1d37aa154fdeb begin -/
  intro D m hm p Theta p' Theta' hin hout x k
  have relu_flatten : ∀ {n : Fin m → ℕ} (w : (j : Fin m) → Fin (n j) → ℝ),
      reluVec (flatten w) = flatten (fun j => reluVec (w j)) := by
    intro n w
    funext i
    rfl
  have affine_flatten : ∀ (ℓ : Fin (D + 1)) (s : (j : Fin m) → Fin (p j ℓ.val) → ℝ),
      affineMap (Theta'.W ℓ) (Theta'.b ℓ) (flatten s)
        = flatten (fun j => affineMap ((Theta j).W ℓ) ((Theta j).b ℓ) (s j)) := by
    intro ℓ s
    funext k
    have hbias : Theta'.b ℓ k = (Theta ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).1).b ℓ ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).2 := rfl
    have hmain : (Theta'.W ℓ).mulVec (flatten s) k = ((Theta ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).1).W ℓ).mulVec (s ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).1) ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).2 := by
      let M : Matrix ((j : Fin m) × Fin (p j (ℓ.val + 1))) ((j : Fin m) × Fin (p j ℓ.val)) ℝ :=
        Matrix.of (fun (a : (j : Fin m) × Fin (p j (ℓ.val + 1)))
                    (c : (j : Fin m) × Fin (p j ℓ.val)) =>
          if h : a.1 = c.1 then (Theta a.1).W ℓ a.2 (Fin.cast (congrArg (fun j => p j ℓ.val) h).symm c.2) else 0)
      let e₁ : Fin (p' (ℓ.val + 1)) → ((j : Fin m) × Fin (p j (ℓ.val + 1))) :=
        fun k => (finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k
      let e₂ : Fin (p' ℓ.val) ≃ ((j : Fin m) × Fin (p j ℓ.val)) :=
        (finSigmaFinEquiv (m := m) (n := fun j => p j ℓ.val)).symm
      have hW : Theta'.W ℓ = M.submatrix e₁ ⇑e₂ := rfl
      have hflat : (flatten s ∘ ⇑e₂.symm) = (fun c => s c.1 c.2) := by
        funext c
        simp only [Function.comp_apply, e₂, flatten, Equiv.symm_symm]
        rw [Equiv.symm_apply_apply (finSigmaFinEquiv (m := m) (n := fun j => p j ℓ.val))]
      rw [hW, Matrix.submatrix_mulVec_equiv, hflat]
      dsimp only [M, e₁]
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single ((finSigmaFinEquiv (m := m) (n := fun j => p j (ℓ.val + 1))).symm k).1]
      · apply Finset.sum_congr rfl
        intro i _
        rw [dif_pos rfl]
        congr 1 <;> rfl
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro i _
        rw [dif_neg (Ne.symm hb)]
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [affineMap]
    rw [hmain, hbias]
    simp only [flatten, affineMap]
  have key : ∀ (i : Fin (D + 2)) (z : (j : Fin m) → Fin (p j 0) → ℝ),
      netFunAux D p' Theta' i (flatten z)
        = flatten (fun j => netFunAux D (p j) (Theta j) i (z j)) := by
    refine Fin.induction ?_ ?_
    · intro z
      rfl
    · intro i ih z
      have eL : netFunAux D p' Theta' i.succ (flatten z)
          = (if i.val + 1 = D + 1 then affineMap (Theta'.W i) (Theta'.b i) (netFunAux D p' Theta' i.castSucc (flatten z)) else reluVec (affineMap (Theta'.W i) (Theta'.b i) (netFunAux D p' Theta' i.castSucc (flatten z)))) := rfl
      have eR : (fun j => netFunAux D (p j) (Theta j) i.succ (z j))
          = (fun j => if i.val + 1 = D + 1 then affineMap ((Theta j).W i) ((Theta j).b i) (netFunAux D (p j) (Theta j) i.castSucc (z j)) else reluVec (affineMap ((Theta j).W i) ((Theta j).b i) (netFunAux D (p j) (Theta j) i.castSucc (z j)))) := by
        funext j
        rfl
      rw [eL, eR, ih z]
      by_cases hc : i.val + 1 = D + 1
      · simp only [if_pos hc]
        exact affine_flatten i (fun j => netFunAux D (p j) (Theta j) i.castSucc (z j))
      · simp only [if_neg hc]
        rw [affine_flatten i (fun j => netFunAux D (p j) (Theta j) i.castSucc (z j))]
        exact relu_flatten (fun j => affineMap ((Theta j).W i) ((Theta j).b i) (netFunAux D (p j) (Theta j) i.castSucc (z j)))
  have keylast := key (Fin.last (D + 1)) x
  simp only [netFun]
  rw [show Fin.cast hout k = k from Fin.ext rfl]
  rw [show (fun i : Fin (p' 0) => flatten x (Fin.cast hin i)) = (flatten x) from by
        funext i
        congr 1]
  rw [keylast]
  /- @proof-region region.target-node.session.e0d1d37aa154fdeb end -/

end Statlib.Imported

