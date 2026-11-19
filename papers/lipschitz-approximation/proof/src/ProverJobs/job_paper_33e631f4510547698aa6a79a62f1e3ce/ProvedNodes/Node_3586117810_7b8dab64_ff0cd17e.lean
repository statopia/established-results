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
theorem statopia_math_node_3586117810_7b8dab64 : ∀ (D : ℕ) (m : ℕ) (p : Fin m → ℕ → ℕ)
    (Theta : (j : Fin m) → Representation D (p j)),
    let p' : ℕ → ℕ := fun k => ∑ j : Fin m, p j k
    let Theta' : Representation D p' :=
      { W := fun ell =>
          (Matrix.of (fun (a : Σ j : Fin m, Fin (p j (ell.val + 1)))
                        (c : Σ j : Fin m, Fin (p j ell.val)) =>
              if h : a.1 = c.1 then
                (Theta a.1).W ell a.2
                  (Fin.cast (congrArg (fun j => p j ell.val) h).symm c.2)
              else 0)).submatrix
            (fun (k : Fin (p' (ell.val + 1))) => finSigmaFinEquiv.symm k)
            (fun (l : Fin (p' ell.val)) => finSigmaFinEquiv.symm l)
        b := fun ell (k : Fin (p' (ell.val + 1))) =>
          (Theta (finSigmaFinEquiv.symm k).1).b ell (finSigmaFinEquiv.symm k).2 }
    ∀ (jj : Fin (D + 1)) (I : Finset (Fin (p' (jj.val + 1))))
      (J : Finset (Fin (p' jj.val))),
      I ∈ Ifam Theta' jj.succ → J ∈ Ifam Theta' jj.castSucc →
      (∀ j : Fin m,
        (Finset.univ.filter (fun i : Fin (p j (jj.val + 1)) =>
            finSigmaFinEquiv
              (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (jj.val + 1))) ∈ I))
          ∈ Ifam (Theta j) jj.succ) ∧
      (∀ j : Fin m,
        (Finset.univ.filter (fun i : Fin (p j jj.val) =>
            finSigmaFinEquiv
              (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' jj.val)) ∈ J))
          ∈ Ifam (Theta j) jj.castSucc) := by
  /- @proof-region region.target-node.session.16be31789d182adb begin -/
  classical
  intro D m p Theta
  intro p' Theta'
  intro jj I J hI hJ
  have mem_Iadmiss : ∀ {r q : ℕ} (W : Matrix (Fin r) (Fin q) ℝ) (b : Fin r → ℝ)
      (S : Finset (Fin r)),
      S ∈ Iadmiss W b ↔ ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → (W i, b i) ≠ -(W i', b i') := by
    intro r q W b S
    simp only [Iadmiss, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨Finset.subset_univ S, h⟩
  have unfold_succ_gen : ∀ (pp : ℕ → ℕ) (Th : Representation D pp) (u : Fin (D + 1)),
      Ifam Th u.succ =
        (if h : u.val = D then ({Finset.univ} : Finset (Finset (Fin (pp (u.val + 1)))))
         else Iadmiss (Th.W u) (Th.b u)) := by
    intro pp Th u
    show IfamAux D pp Th (u.val + 1) (by omega) =
        (if h : u.val = D then ({Finset.univ} : Finset (Finset (Fin (pp (u.val + 1)))))
         else Iadmiss (Th.W u) (Th.b u))
    simp only [IfamAux]
  have unfold_zero_gen : ∀ (pp : ℕ → ℕ) (Th : Representation D pp) (u : Fin (D + 1))
      (hu : u.val = 0),
      Ifam Th u.castSucc = ({Finset.univ} : Finset (Finset (Fin (pp u.val)))) := by
    intro pp Th u hu
    have huj : u = (⟨0, Nat.succ_pos D⟩ : Fin (D + 1)) := Fin.ext hu
    subst huj
    show IfamAux D pp Th 0 (by omega) = ({Finset.univ} : Finset (Finset (Fin (pp 0))))
    simp only [IfamAux]
  have castSucc_pos : ∀ (pp : ℕ → ℕ) (Th : Representation D pp) (k : ℕ) (hk : k < D),
      Ifam Th ((⟨k + 1, by omega⟩ : Fin (D + 1)).castSucc) =
        (if h : k = D then ({Finset.univ} : Finset (Finset (Fin (pp (k + 1)))))
         else Iadmiss (Th.W ⟨k, by omega⟩) (Th.b ⟨k, by omega⟩)) := by
    intro pp Th k hk
    show IfamAux D pp Th (k + 1) (by omega) =
        (if h : k = D then ({Finset.univ} : Finset (Finset (Fin (pp (k + 1)))))
         else Iadmiss (Th.W ⟨k, by omega⟩) (Th.b ⟨k, by omega⟩))
    simp only [IfamAux]
  have b_apply : ∀ (ell : Fin (D + 1)) (u : Fin (p' (ell.val + 1))),
      (Theta'.b ell) u = (Theta (finSigmaFinEquiv.symm u).1).b ell (finSigmaFinEquiv.symm u).2 := by
    intro ell u
    simp only [Theta']
  have W_apply : ∀ (ell : Fin (D + 1)) (u : Fin (p' (ell.val + 1))) (c : Fin (p' ell.val)),
      (Theta'.W ell) u c =
        (if h : (finSigmaFinEquiv.symm u).1 = (finSigmaFinEquiv.symm c).1 then
          (Theta (finSigmaFinEquiv.symm u).1).W ell (finSigmaFinEquiv.symm u).2
            (Fin.cast (congrArg (fun j => p j ell.val) h).symm (finSigmaFinEquiv.symm c).2)
        else 0) := by
    intro ell u c
    simp only [Theta', Matrix.submatrix_apply, Matrix.of_apply]
  have b_apply_row : ∀ (ell : Fin (D + 1)) (j : Fin m) (u : Fin (p j (ell.val + 1))),
      (Theta'.b ell) (finSigmaFinEquiv (⟨j, u⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1)))) =
        (Theta j).b ell u := by
    intro ell j u
    rw [b_apply ell]
    rw [show finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨j, u⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1)))) = ⟨j, u⟩ from Equiv.symm_apply_apply finSigmaFinEquiv _]
  have W_apply_row : ∀ (ell : Fin (D + 1)) (j : Fin m) (u : Fin (p j (ell.val + 1))) (c : Fin (p' ell.val)),
      (Theta'.W ell) (finSigmaFinEquiv (⟨j, u⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1)))) c =
        (if h : j = (finSigmaFinEquiv.symm c).1 then
          (Theta j).W ell u (Fin.cast (congrArg (fun j => p j ell.val) h).symm (finSigmaFinEquiv.symm c).2)
        else 0) := by
    intro ell j u c
    rw [W_apply ell (finSigmaFinEquiv (⟨j, u⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1)))) c]
    rw [show finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨j, u⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1)))) = ⟨j, u⟩ from Equiv.symm_apply_apply finSigmaFinEquiv _]
  have transfer : ∀ (ell : Fin (D + 1)) (S : Finset (Fin (p' (ell.val + 1)))) (j : Fin m),
      S ∈ Iadmiss (Theta'.W ell) (Theta'.b ell) →
      (Finset.univ.filter (fun i : Fin (p j (ell.val + 1)) =>
          finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))) ∈ S))
        ∈ Iadmiss ((Theta j).W ell) ((Theta j).b ell) := by
    intro ell S j hS
    rw [mem_Iadmiss] at hS ⊢
    intro i hi i' hi' hne heq
    have hiS : finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))) ∈ S := (Finset.mem_filter.mp hi).2
    have hiS' : finSigmaFinEquiv (⟨j, i'⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))) ∈ S := (Finset.mem_filter.mp hi').2
    have hinj : finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))) ≠
        finSigmaFinEquiv (⟨j, i'⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))) := by
      intro h
      apply hne
      have h2 := finSigmaFinEquiv.injective h
      have hval : i.val = i'.val := by
        have := congrArg (fun s : (Σ j' : Fin m, Fin (p j' (ell.val + 1))) => s.2.val) h2
        simpa using this
      exact Fin.ext hval
    have heqp : ((Theta j).W ell i, (Theta j).b ell i) = (-((Theta j).W ell i'), -((Theta j).b ell i')) := heq
    have heqW : (Theta j).W ell i = -((Theta j).W ell i') := congrArg Prod.fst heqp
    have heqb : (Theta j).b ell i = -((Theta j).b ell i') := congrArg Prod.snd heqp
    have hW : (Theta'.W ell) (finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1)))) =
        -((Theta'.W ell) (finSigmaFinEquiv (⟨j, i'⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))))) := by
      funext c
      change (Theta'.W ell (finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))))) c =
        -((Theta'.W ell (finSigmaFinEquiv (⟨j, i'⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))))) c)
      rw [W_apply_row ell j i c, W_apply_row ell j i' c]
      by_cases hc : j = (finSigmaFinEquiv.symm c).1
      · rw [dif_pos hc, dif_pos hc]
        exact congrFun heqW _
      · simp only [dif_neg hc, neg_zero]
    have hb : (Theta'.b ell) (finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1)))) =
        -((Theta'.b ell) (finSigmaFinEquiv (⟨j, i'⟩ : Σ j' : Fin m, Fin (p j' (ell.val + 1))))) := by
      rw [b_apply_row ell j i, b_apply_row ell j i']
      exact heqb
    exact hS _ hiS _ hiS' hinj (Prod.ext hW hb)
  constructor
  · intro j
    by_cases hD : jj.val = D
    · have hIeq : I = Finset.univ := by
        have h1 : Ifam Theta' jj.succ = ({Finset.univ} : Finset (Finset (Fin (p' (jj.val + 1))))) := by
          have hh := unfold_succ_gen p' Theta' jj
          rw [dif_pos hD] at hh
          exact hh
        rw [h1] at hI
        simpa using hI
      have h2 : Ifam (Theta j) jj.succ = ({Finset.univ} : Finset (Finset (Fin (p j (jj.val + 1))))) := by
        have hh := unfold_succ_gen (p j) (Theta j) jj
        rw [dif_pos hD] at hh
        exact hh
      rw [h2]
      have hfilter : Finset.univ.filter (fun i : Fin (p j (jj.val + 1)) => finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' (jj.val + 1))) ∈ I) = Finset.univ := by
        rw [hIeq]; simp
      rw [hfilter]
      simp
    · have hI' : I ∈ Iadmiss (Theta'.W jj) (Theta'.b jj) := by
        have h1 := unfold_succ_gen p' Theta' jj
        rw [dif_neg hD] at h1
        rwa [h1] at hI
      have hgoal : Ifam (Theta j) jj.succ = Iadmiss ((Theta j).W jj) ((Theta j).b jj) := by
        have h2 := unfold_succ_gen (p j) (Theta j) jj
        rw [dif_neg hD] at h2
        exact h2
      rw [hgoal]
      exact transfer jj I j hI'
  · intro j
    by_cases h0 : jj.val = 0
    · have hJeq : J = Finset.univ := by
        have h1 : Ifam Theta' jj.castSucc = ({Finset.univ} : Finset (Finset (Fin (p' jj.val)))) := unfold_zero_gen p' Theta' jj h0
        rw [h1] at hJ
        simpa using hJ
      have h2 : Ifam (Theta j) jj.castSucc = ({Finset.univ} : Finset (Finset (Fin (p j jj.val)))) := unfold_zero_gen (p j) (Theta j) jj h0
      rw [h2]
      have hfilter : Finset.univ.filter (fun i : Fin (p j jj.val) => finSigmaFinEquiv (⟨j, i⟩ : Σ j' : Fin m, Fin (p j' jj.val)) ∈ J) = Finset.univ := by
        rw [hJeq]; simp
      rw [hfilter]
      simp
    · obtain ⟨k, hk⟩ : ∃ k, jj.val = k + 1 := ⟨jj.val - 1, by omega⟩
      have hkDlt : k < D := by omega
      have hkD : k ≠ D := by omega
      have hjj : jj = (⟨k + 1, Nat.succ_lt_succ hkDlt⟩ : Fin (D + 1)) := by
        apply Fin.ext
        exact hk
      subst hjj
      rw [castSucc_pos p' Theta' k hkDlt] at hJ
      rw [dif_neg hkD] at hJ
      rw [castSucc_pos (p j) (Theta j) k hkDlt]
      rw [dif_neg hkD]
      exact transfer ⟨k, Nat.lt_succ_of_lt hkDlt⟩ J j hJ
  /- @proof-region region.target-node.session.16be31789d182adb end -/

end Statlib.Imported

