import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_154337137_0d6ae6e6_db7eaefe
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280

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
theorem statopia_math_node_2227831066_4665857d : ∀ (m W : ℕ) (hmW : m ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    (∃ (Θ : SSNN) (_hdepth : Θ.depth = 0) (h0 : Θ.dim 0 = m) (h1 : Θ.dim 1 = W)
        (hout : Θ.dim (Θ.depth + 1) = W),
        SSNN.splitNormProduct Θ ≤ 1 ∧
          ∀ x : Fin m → ℝ, x ∈ unitCube m →
            (fun j : Fin W =>
                Θ.eval (fun k : Fin (Θ.dim 0) => x (Fin.cast h0 k)) (Fin.cast hout.symm j)) =
              fun j : Fin W => match e j with
                | Sum.inl i => x i
                | Sum.inr _ => 0) ∧
      (∃ (Θ' : SSNN) (_hdepth : Θ'.depth = 0) (h0 : Θ'.dim 0 = W) (h1 : Θ'.dim 1 = m)
        (hout : Θ'.dim (Θ'.depth + 1) = m),
        SSNN.splitNormProduct Θ' ≤ 1 ∧
          ∀ y : Fin W → ℝ, (∀ i : Fin m, 0 ≤ y (e.symm (Sum.inl i))) →
            (fun i : Fin m =>
                Θ'.eval (fun k : Fin (Θ'.dim 0) => y (Fin.cast h0 k)) (Fin.cast hout.symm i)) =
              fun i : Fin m => y (e.symm (Sum.inl i))) := by
  /- @proof-region region.target-node.session.3c39767dabf5b635 begin -/
  intro m W hmW e
  constructor
  · -- clause (i): the scored coordinate embedding m → W
    let Wmat : Matrix (Fin W) (Fin m) ℝ := fun j i => if e j = Sum.inl i then (1 : ℝ) else 0
    let Θ : SSNN :=
      { depth := 0
        dim := fun n => match n with | 0 => m | _ => W
        weight := fun j => match j with | 0 => Wmat | _ => 0
        bias := fun _ => 0 }
    refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · have h01 : ∀ i j, Wmat i j = 0 ∨ Wmat i j = 1 := by
        intro i j
        by_cases h : e i = Sum.inl j
        · exact Or.inr (by simp [Wmat, h])
        · exact Or.inl (by simp [Wmat, h])
      have hrow : ∀ i, ∀ j j', Wmat i j ≠ 0 → Wmat i j' ≠ 0 → j = j' := by
        intro i j j' hj hj'
        have h1 : e i = Sum.inl j := by
          by_contra h; apply hj; simp [Wmat, h]
        have h2 : e i = Sum.inl j' := by
          by_contra h; apply hj'; simp [Wmat, h]
        rw [h1] at h2
        simpa using h2
      have hcol : ∀ j, ∀ i i', Wmat i j ≠ 0 → Wmat i' j ≠ 0 → i = i' := by
        intro j i i' hi hi'
        have h1 : e i = Sum.inl j := by
          by_contra h; apply hi; simp [Wmat, h]
        have h2 : e i' = Sum.inl j := by
          by_contra h; apply hi'; simp [Wmat, h]
        exact e.injective (by rw [h1, h2])
      have hbound : ∀ I J, submatrixNorm Wmat I J ≤ 1 := fun I J =>
        statopia_math_node_154337137_0d6ae6e6 W m Wmat h01 hrow hcol I J
      have hS : SSNN.splitNormProduct Θ = SSNN.ssnpFactor Θ 0 := by
        simp [SSNN.splitNormProduct, Θ]
      rw [hS]
      unfold SSNN.ssnpFactor
      refine Real.sSup_le (fun c hc => ?_) (by norm_num)
      obtain ⟨I, J, -, -, rfl⟩ := hc
      exact hbound I J
    · intro x hx
      funext j
      simp only [SSNN.eval, SSNN.evalAux, Θ, Wmat]
      simp
      have key : ∀ (a : Fin m ⊕ Fin (W - m)),
          (∑ k : Fin (Θ.dim 0), (if a = Sum.inl k then x k else 0)) =
            (match a with | Sum.inl i => x i | Sum.inr _ => 0) := by
        intro a
        rcases a with i | t
        · simp
        · simp
      exact key (e j)
  · -- clause (ii): the scored coordinate selection W → m (dual)
    let Wmat' : Matrix (Fin m) (Fin W) ℝ := fun i j => if e.symm (Sum.inl i) = j then (1 : ℝ) else 0
    let Θ' : SSNN :=
      { depth := 0
        dim := fun n => match n with | 0 => W | _ => m
        weight := fun j => match j with | 0 => Wmat' | _ => 0
        bias := fun _ => 0 }
    refine ⟨Θ', rfl, rfl, rfl, rfl, ?_, ?_⟩
    · have h01 : ∀ i j, Wmat' i j = 0 ∨ Wmat' i j = 1 := by
        intro i j
        by_cases h : e.symm (Sum.inl i) = j
        · exact Or.inr (by simp [Wmat', h])
        · exact Or.inl (by simp [Wmat', h])
      have hrow : ∀ i, ∀ j j', Wmat' i j ≠ 0 → Wmat' i j' ≠ 0 → j = j' := by
        intro i j j' hj hj'
        have h1 : e.symm (Sum.inl i) = j := by
          by_contra h; apply hj; simp [Wmat', h]
        have h2 : e.symm (Sum.inl i) = j' := by
          by_contra h; apply hj'; simp [Wmat', h]
        rw [h1] at h2
        exact h2
      have hcol : ∀ j, ∀ i i', Wmat' i j ≠ 0 → Wmat' i' j ≠ 0 → i = i' := by
        intro j i i' hi hi'
        have h1 : e.symm (Sum.inl i) = j := by
          by_contra h; apply hi; simp [Wmat', h]
        have h2 : e.symm (Sum.inl i') = j := by
          by_contra h; apply hi'; simp [Wmat', h]
        have h3 : e.symm (Sum.inl i) = e.symm (Sum.inl i') := by rw [h1, h2]
        have h4 : Sum.inl i = Sum.inl i' := e.symm.injective h3
        simpa using h4
      have hbound : ∀ I J, submatrixNorm Wmat' I J ≤ 1 := fun I J =>
        statopia_math_node_154337137_0d6ae6e6 m W Wmat' h01 hrow hcol I J
      have hS : SSNN.splitNormProduct Θ' = SSNN.ssnpFactor Θ' 0 := by
        simp [SSNN.splitNormProduct, Θ']
      rw [hS]
      unfold SSNN.ssnpFactor
      refine Real.sSup_le (fun c hc => ?_) (by norm_num)
      obtain ⟨I, J, -, -, rfl⟩ := hc
      exact hbound I J
    · intro y hy
      funext i
      simp only [SSNN.eval, SSNN.evalAux, Θ', Wmat']
      simp
  /- @proof-region region.target-node.session.3c39767dabf5b635 end -/

end
end Statlib.Imported

