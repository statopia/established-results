import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2498682842_6ea51a52_4be52687
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3991659383_9639b946_aeee96b0
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4017677425_b5a12e6c_a8a170bd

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
theorem statopia_math_node_1533997102_41e09a54 : ∀ (Theta1 Theta2 : SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth →
      Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hW1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (e2 : Theta.dim j = Theta1.dim j)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta1.weight j (Fin.cast e1 i) (Fin.cast e2 q))
    (hB1 : ∀ (j : ℕ), j < Theta1.depth →
      ∀ (e1 : Theta.dim (j + 1) = Theta1.dim (j + 1)) (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta1.bias j (Fin.cast e1 i))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast h12.symm p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast h12.symm p)) + Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q = Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i)),
    splitNormProduct Theta ≤ splitNormProduct Theta1 * splitNormProduct Theta2 := by
  /- @proof-region region.target-node.session.b22f9667dff53d90 begin -/
  intro Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hW1 hB1 hWf hBf hW2 hB2
  have hTheta_split :
      splitNormProduct Theta
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j)
          * ssnpFactor Theta Theta1.depth
          * (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + 1 + t)) := by
    unfold splitNormProduct
    rw [hdepth]
    rw [show Theta1.depth + Theta2.depth + 1 = Theta1.depth + (Theta2.depth + 1) by omega]
    rw [Finset.prod_range_add]
    rw [Finset.prod_range_succ']
    rw [show (∏ x ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (x + 1)))
          = (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + 1 + t)) from by
      apply Finset.prod_congr rfl
      intro x hx
      have h : Theta1.depth + (x + 1) = Theta1.depth + 1 + x := by omega
      rw [h]]
    simp only [Nat.add_zero]
    ring
  have hTheta1_split :
      splitNormProduct Theta1
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
          * ssnpFactor Theta1 Theta1.depth := by
    unfold splitNormProduct
    rw [Finset.prod_range_succ]
  have hTheta2_split :
      splitNormProduct Theta2
        = ssnpFactor Theta2 0
          * (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (t + 1)) := by
    unfold splitNormProduct
    rw [Finset.prod_range_succ']
    ring
  have hAprod :
      (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j)
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j < Theta1.depth := Finset.mem_range.mp hj
    exact statopia_math_node_4017677425_b5a12e6c Theta Theta1 j j
      (by omega) (le_of_lt hj')
      (by constructor <;> intro h <;> omega)
      Iff.rfl
      (hdim1 (j + 1) (by omega))
      (hdim1 j (by omega))
      (fun _ => hdim1 (j - 1) (by omega))
      (fun i q => hW1 j hj' (hdim1 (j + 1) (by omega)) (hdim1 j (by omega)) i q)
      (fun i => hB1 j hj' (hdim1 (j + 1) (by omega)) i)
      (fun hn i q => hW1 (j - 1) (by omega) (hdim1 ((j - 1) + 1) (by omega)) (hdim1 (j - 1) (by omega)) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q)
      (fun hn i => hB1 (j - 1) (by omega) (hdim1 ((j - 1) + 1) (by omega)) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i))
  have hBprod_le :
      (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + 1 + t))
        ≤ (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (t + 1)) :=
    statopia_math_node_3991659383_9639b946 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hWf hBf hW2 hB2
  have hfused :
      ssnpFactor Theta Theta1.depth
        ≤ ssnpFactor Theta1 Theta1.depth * ssnpFactor Theta2 0 := by
    exact statopia_math_node_2498682842_6ea51a52 Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hW1 hB1 hWf hBf
  have hadm_ne : ∀ (Θ : SSNN) (m : ℕ), (admSet Θ m).Nonempty := by
    intro Θ m
    cases m with
    | zero => exact ⟨Finset.univ, by simp [admSet]⟩
    | succ n =>
        show (if n = Θ.depth then ({(I : Finset (Fin (Θ.dim (n + 1)))) | I = Finset.univ})
              else {(I : Finset (Fin (Θ.dim (n + 1)))) |
                ∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Θ n i ≠ -(rowPair Θ n j)}).Nonempty
        by_cases h : n = Θ.depth
        · rw [if_pos h]
          exact ⟨Finset.univ, rfl⟩
        · rw [if_neg h]
          exact ⟨∅, by simp⟩
  have hsubnn : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p)) (J : Finset (Fin q)),
      0 ≤ submatrixNorm W I J := by
    intro p q W I J
    unfold submatrixNorm
    split_ifs with h
    · simp only [matOpNorm]; exact norm_nonneg _
    · exact le_refl 0
  have hssnp_nonneg : ∀ (Θ : SSNN) (j : ℕ), 0 ≤ ssnpFactor Θ j := by
    intro Θ j
    unfold ssnpFactor
    set S : Set ℝ := {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
        I ∈ admSet Θ (j + 1) ∧ J ∈ admSet Θ j ∧ c = submatrixNorm (Θ.weight j) I J} with hS
    have hBdd : BddAbove S := by
      have hsub : S ⊆ Set.range (fun (IJ : Finset (Fin (Θ.dim (j + 1))) × Finset (Fin (Θ.dim j))) =>
          submatrixNorm (Θ.weight j) IJ.1 IJ.2) := by
        intro c hc
        rw [hS] at hc
        obtain ⟨I, J, hI, hJ, rfl⟩ := hc
        exact ⟨(I, J), rfl⟩
      exact (Set.finite_range _).bddAbove.mono hsub
    have hne : S.Nonempty := by
      obtain ⟨I, hI⟩ := hadm_ne Θ (j + 1)
      obtain ⟨J, hJ⟩ := hadm_ne Θ j
      refine ⟨submatrixNorm (Θ.weight j) I J, ?_⟩
      rw [hS]
      exact ⟨I, J, hI, hJ, rfl⟩
    obtain ⟨b, hb⟩ := hne
    refine le_csSup_of_le hBdd hb ?_
    rw [hS] at hb
    obtain ⟨I, J, hI, hJ, rfl⟩ := hb
    exact hsubnn (Θ.weight j) I J
  have hA1nn : 0 ≤ ∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j :=
    Finset.prod_nonneg (fun j _ => hssnp_nonneg Theta1 j)
  have hB1nn : 0 ≤ ∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (t + 1) :=
    Finset.prod_nonneg (fun t _ => hssnp_nonneg Theta2 (t + 1))
  have hBTnn : 0 ≤ ∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + 1 + t) :=
    Finset.prod_nonneg (fun t _ => hssnp_nonneg Theta (Theta1.depth + 1 + t))
  have hF1nn : 0 ≤ ssnpFactor Theta1 Theta1.depth := hssnp_nonneg Theta1 Theta1.depth
  have hF2nn : 0 ≤ ssnpFactor Theta2 0 := hssnp_nonneg Theta2 0
  rw [hTheta_split, hTheta1_split, hTheta2_split, hAprod]
  calc (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
            * ssnpFactor Theta Theta1.depth
            * (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + 1 + t))
      ≤ (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
            * (ssnpFactor Theta1 Theta1.depth * ssnpFactor Theta2 0)
            * (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + 1 + t)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfused hA1nn) hBTnn
    _ ≤ (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
            * (ssnpFactor Theta1 Theta1.depth * ssnpFactor Theta2 0)
            * (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (t + 1)) := by
        exact mul_le_mul_of_nonneg_left hBprod_le (mul_nonneg hA1nn (mul_nonneg hF1nn hF2nn))
    _ = ((∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
            * ssnpFactor Theta1 Theta1.depth)
          * (ssnpFactor Theta2 0
            * (∏ t ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (t + 1))) := by ring
  /- @proof-region region.target-node.session.b22f9667dff53d90 end -/

end
end Statlib.Imported

