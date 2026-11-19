import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_631614335_88bc5c39 : ∀ (N d : ℕ) (Theta0 Theta : SSNN) (al mu : ℕ → ℝ)
    (hd0 : Theta0.depth = d) (hd : Theta.depth = d)
    (halpos : ∀ k : ℕ, k ≤ d → 0 < al k)
    (phi : ∀ k : ℕ, k ≤ d + 1 → (Fin (Theta.dim k) ≃ (Fin (Theta0.dim k) ⊕ Fin N)))
    (hwt : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1)
      (i : Fin (Theta.dim (k + 1))) (q : Fin (Theta.dim k)),
      Theta.weight k i q =
        (match phi (k + 1) hk1 i, phi k (Nat.le_trans hk (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al k * Theta0.weight k a c
          | Sum.inr b, Sum.inr g => if b = g then mu k else 0
          | _, _ => 0))
    (hbs : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1) (i : Fin (Theta.dim (k + 1))),
      Theta.bias k i =
        (match phi (k + 1) hk1 i with
          | Sum.inl a => (∏ t ∈ Finset.range (k + 1), al t) * Theta0.bias k a
          | Sum.inr _ => 0))
    (j : ℕ) (hj : j ≤ d),
    (∀ (I : Finset (Fin (Theta.dim (j + 1)))), I ∈ admSet Theta (j + 1) →
      (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
        (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I)) ∈ admSet Theta0 (j + 1)) ∧
    (∀ (J : Finset (Fin (Theta.dim j))), J ∈ admSet Theta j →
      (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
        (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J)) ∈ admSet Theta0 j) := by
  /- @proof-region region.target-node.session.c329c357a8b71048 begin -/
  intro N d Theta0 Theta al mu hd0 hd halpos phi hwt hbs j hj
  have admSucc : ∀ (Θ : SSNN) (n : ℕ), admSet Θ (n + 1) =
      (if n = Θ.depth then {I : Finset (Fin (Θ.dim (n + 1))) | I = Finset.univ}
        else {I : Finset (Fin (Θ.dim (n + 1))) |
          ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → rowPair Θ n i ≠ -(rowPair Θ n i')}) :=
    fun Θ n => rfl
  have hcore : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1) (a a' : Fin (Theta0.dim (k + 1))),
      rowPair Theta0 k a = -(rowPair Theta0 k a') →
      rowPair Theta k ((phi (k + 1) hk1).symm (Sum.inl a)) =
        -(rowPair Theta k ((phi (k + 1) hk1).symm (Sum.inl a'))) := by
    intro k hk hk1 a a' h
    have h1 : ∀ q : Fin (Theta0.dim k), Theta0.weight k a q = -(Theta0.weight k a' q) := by
      intro q
      have hp := congrFun (congrArg Prod.fst h) q
      simpa [rowPair] using hp
    have h2 : Theta0.bias k a = -(Theta0.bias k a') := by
      have hp := congrArg Prod.snd h
      simpa [rowPair] using hp
    apply Prod.ext
    · show (fun q : Fin (Theta.dim k) => Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a)) q)
          = fun q : Fin (Theta.dim k) => -(Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a')) q)
      funext q
      show Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a)) q
          = -(Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a')) q)
      rw [hwt k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a)) q,
        hwt k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a')) q]
      simp only [Equiv.apply_symm_apply]
      cases hq : phi k (Nat.le_trans hk (Nat.le_succ d)) q with
      | inl c =>
        show al k * Theta0.weight k a c = -(al k * Theta0.weight k a' c)
        rw [h1 c]
        ring
      | inr g =>
        show (0 : ℝ) = -(0 : ℝ)
        ring
    · show Theta.bias k ((phi (k + 1) hk1).symm (Sum.inl a))
          = -(Theta.bias k ((phi (k + 1) hk1).symm (Sum.inl a')))
      rw [hbs k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a)),
        hbs k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a'))]
      simp only [Equiv.apply_symm_apply]
      show (∏ t ∈ Finset.range (k + 1), al t) * Theta0.bias k a
          = -((∏ t ∈ Finset.range (k + 1), al t) * Theta0.bias k a')
      rw [h2]
      ring
  constructor
  · intro I hI
    rw [admSucc Theta j] at hI
    by_cases hjd : j = d
    · have hdep : j = Theta.depth := hjd.trans hd.symm
      have hdep0 : j = Theta0.depth := hjd.trans hd0.symm
      rw [if_pos hdep] at hI
      have hIuniv : I = Finset.univ := hI
      rw [admSucc Theta0 j, if_pos hdep0]
      rw [hIuniv]
      simp
    · have hdep : j ≠ Theta.depth := by rw [hd]; exact hjd
      have hdep0 : j ≠ Theta0.depth := by rw [hd0]; exact hjd
      rw [if_neg hdep] at hI
      have hIrow : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → rowPair Theta j i ≠ -(rowPair Theta j i') := hI
      rw [admSucc Theta0 j, if_neg hdep0]
      intro a ha a' ha' hane hpair
      have hi : (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I := (Finset.mem_filter.mp ha).2
      have hi' : (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a') ∈ I := (Finset.mem_filter.mp ha').2
      have hne : (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ≠
          (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a') := by
        intro heq
        have hinl : (Sum.inl a : (Fin (Theta0.dim (j + 1)) ⊕ Fin N)) = (Sum.inl a' : (Fin (Theta0.dim (j + 1)) ⊕ Fin N)) := by
          simpa using congrArg (phi (j + 1) (Nat.succ_le_succ hj)) heq
        exact hane (by cases hinl; rfl)
      exact hIrow _ hi _ hi' hne (hcore j hj (Nat.succ_le_succ hj) a a' hpair)
  · intro J hJ
    cases j with
    | zero =>
      have hAdmT : admSet Theta 0 = {I : Finset (Fin (Theta.dim 0)) | I = Finset.univ} := rfl
      have hJuniv : J = Finset.univ := by
        have h := hJ
        rw [hAdmT, Set.mem_setOf_eq] at h
        exact h
      have hAdm0 : admSet Theta0 0 = {I : Finset (Fin (Theta0.dim 0)) | I = Finset.univ} := rfl
      rw [hJuniv, hAdm0]
      simp
    | succ k =>
      have hklt : k < d := Nat.lt_of_succ_le hj
      have hkne : k ≠ Theta.depth := by rw [hd]; exact Nat.ne_of_lt hklt
      have hkne0 : k ≠ Theta0.depth := by rw [hd0]; exact Nat.ne_of_lt hklt
      have hkd : k ≤ d := Nat.le_of_lt hklt
      rw [admSucc Theta k, if_neg hkne] at hJ
      have hJrow : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → rowPair Theta k i ≠ -(rowPair Theta k i') := hJ
      rw [admSucc Theta0 k, if_neg hkne0]
      intro c hc c' hc' hcne hpair
      have hi : (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J := (Finset.mem_filter.mp hc).2
      have hi' : (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c') ∈ J := (Finset.mem_filter.mp hc').2
      have hne : (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ≠
          (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c') := by
        intro heq
        have hinl : (Sum.inl c : (Fin (Theta0.dim (k + 1)) ⊕ Fin N)) = (Sum.inl c' : (Fin (Theta0.dim (k + 1)) ⊕ Fin N)) := by
          simpa using congrArg (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))) heq
        exact hcne (by cases hinl; rfl)
      exact hJrow _ hi _ hi' hne (hcore k hkd (Nat.le_trans hj (Nat.le_succ d)) c c' hpair)
  /- @proof-region region.target-node.session.c329c357a8b71048 end -/

end
end Statlib.Imported

