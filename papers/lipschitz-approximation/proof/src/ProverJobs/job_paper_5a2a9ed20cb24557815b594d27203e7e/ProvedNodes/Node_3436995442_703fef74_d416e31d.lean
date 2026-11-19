import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3436995442_703fef74 : ∀ (D : ℕ) (hD : 1 ≤ D),
    ∃ Θ : FNN,
      Θ.H = D ∧
      Θ.p 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ D → Θ.p i = 3) ∧
      Θ.p (D + 1) = 1 ∧
      (∀ ℓ : ℕ, D + 1 ≤ ℓ → Θ.p ℓ = 1) ∧
      (∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
        Θ.W 0 i j =
          (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then (-1 : ℝ) else 1)) ∧
      (∀ (i : Fin (Θ.p 1)),
        Θ.b 0 i =
          (if (i : ℕ) = 0 then (-1 / 2 : ℝ) else if (i : ℕ) = 1 then (1 / 2 : ℝ) else 0)) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 →
        ∀ (i : Fin (Θ.p (ℓ + 1))) (j : Fin (Θ.p ℓ)),
        Θ.W ℓ i j =
          (if (i : ℕ) = 0 then
            (if (j : ℕ) = 0 then (-1 : ℝ) else if (j : ℕ) = 1 then (-1 : ℝ) else 0)
          else if (i : ℕ) = 1 then
            (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then (1 : ℝ) else 0)
          else
            (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ))
             else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(ℓ : ℤ)) else 1))) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 → ∀ (i : Fin (Θ.p (ℓ + 1))),
        Θ.b ℓ i =
          (if (i : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ)) / 2
           else if (i : ℕ) = 1 then -((2 : ℝ) ^ (-(ℓ : ℤ)) / 2)
           else -((2 : ℝ) ^ (-(ℓ : ℤ))) ^ 2)) ∧
      (∀ (i : Fin (Θ.p (D + 1))) (j : Fin (Θ.p D)),
        Θ.W D i j =
          (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(D : ℤ))
           else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(D : ℤ)) else 1)) ∧
      (∀ (i : Fin (Θ.p (D + 1))), Θ.b D i = -((2 : ℝ) ^ (-(D : ℤ))) ^ 2) ∧
      (∀ ℓ : ℕ, ℓ ≤ D + 1 → Θ.p ℓ ≤ 3) := by
  /- @proof-region region.target-node.session.a16ee2d81b877dc4 begin -/
  intro D hD
  let p : ℕ → ℕ := fun ℓ => if ℓ = 0 then 1 else if ℓ ≤ D then 3 else 1
  let W : (ℓ : ℕ) → Matrix (Fin (p (ℓ + 1))) (Fin (p ℓ)) ℝ := fun ℓ i j =>
    if ℓ = 0 then
      (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then (-1 : ℝ) else 1)
    else if ℓ ≤ D - 1 then
      (if (i : ℕ) = 0 then
        (if (j : ℕ) = 0 then (-1 : ℝ) else if (j : ℕ) = 1 then (-1 : ℝ) else 0)
      else if (i : ℕ) = 1 then
        (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then (1 : ℝ) else 0)
      else
        (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ))
         else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(ℓ : ℤ)) else 1))
    else if ℓ = D then
      (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(D : ℤ))
       else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(D : ℤ)) else 1)
    else 0
  let b : (ℓ : ℕ) → Fin (p (ℓ + 1)) → ℝ := fun ℓ i =>
    if ℓ = 0 then
      (if (i : ℕ) = 0 then (-1 / 2 : ℝ) else if (i : ℕ) = 1 then (1 / 2 : ℝ) else 0)
    else if ℓ ≤ D - 1 then
      (if (i : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ)) / 2
       else if (i : ℕ) = 1 then -((2 : ℝ) ^ (-(ℓ : ℤ)) / 2)
       else -((2 : ℝ) ^ (-(ℓ : ℤ))) ^ 2)
    else if ℓ = D then -((2 : ℝ) ^ (-(D : ℤ))) ^ 2
    else 0
  refine ⟨⟨D, p, W, b⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show p 0 = 1
    simp only [p]
    rw [if_pos trivial]
  · show ∀ i : ℕ, 1 ≤ i → i ≤ D → p i = 3
    intro i hi1 hiD
    have hi0 : i ≠ 0 := by omega
    simp only [p]
    rw [if_neg hi0, if_pos hiD]
  · show p (D + 1) = 1
    have h1 : D + 1 ≠ 0 := by omega
    have h2 : ¬ (D + 1 ≤ D) := by omega
    simp only [p]
    rw [if_neg h1, if_neg h2]
  · show ∀ ℓ : ℕ, D + 1 ≤ ℓ → p ℓ = 1
    intro ℓ hℓ
    have h1 : ℓ ≠ 0 := by omega
    have h2 : ¬ ℓ ≤ D := by omega
    simp only [p]
    rw [if_neg h1, if_neg h2]
  · show ∀ (i : Fin (p 1)) (j : Fin (p 0)), W 0 i j =
      (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then (-1 : ℝ) else 1)
    intro i j
    simp only [W]
    rw [if_pos trivial]
  · show ∀ (i : Fin (p 1)), b 0 i =
      (if (i : ℕ) = 0 then (-1 / 2 : ℝ) else if (i : ℕ) = 1 then (1 / 2 : ℝ) else 0)
    intro i
    simp only [b]
    rw [if_pos trivial]
  · show ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 →
      ∀ (i : Fin (p (ℓ + 1))) (j : Fin (p ℓ)), W ℓ i j =
        (if (i : ℕ) = 0 then
          (if (j : ℕ) = 0 then (-1 : ℝ) else if (j : ℕ) = 1 then (-1 : ℝ) else 0)
        else if (i : ℕ) = 1 then
          (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then (1 : ℝ) else 0)
        else
          (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ))
           else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(ℓ : ℤ)) else 1))
    intro ℓ h1 h2 i j
    have h0 : ℓ ≠ 0 := by omega
    simp only [W]
    rw [if_neg h0, if_pos h2]
  · show ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 → ∀ (i : Fin (p (ℓ + 1))), b ℓ i =
      (if (i : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ)) / 2
       else if (i : ℕ) = 1 then -((2 : ℝ) ^ (-(ℓ : ℤ)) / 2)
       else -((2 : ℝ) ^ (-(ℓ : ℤ))) ^ 2)
    intro ℓ h1 h2 i
    have h0 : ℓ ≠ 0 := by omega
    simp only [b]
    rw [if_neg h0, if_pos h2]
  · show ∀ (i : Fin (p (D + 1))) (j : Fin (p D)), W D i j =
      (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(D : ℤ))
       else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(D : ℤ)) else 1)
    intro i j
    have h0 : D ≠ 0 := by omega
    have h1 : ¬ (D ≤ D - 1) := by omega
    simp only [W]
    rw [if_neg h0, if_neg h1, if_pos trivial]
  · show ∀ (i : Fin (p (D + 1))), b D i = -((2 : ℝ) ^ (-(D : ℤ))) ^ 2
    intro i
    have h0 : D ≠ 0 := by omega
    have h1 : ¬ (D ≤ D - 1) := by omega
    simp only [b]
    rw [if_neg h0, if_neg h1, if_pos trivial]
  · show ∀ ℓ : ℕ, ℓ ≤ D + 1 → p ℓ ≤ 3
    intro ℓ hℓ
    simp only [p]
    split_ifs <;> omega
  /- @proof-region region.target-node.session.a16ee2d81b877dc4 end -/

end Statlib.Imported
end

