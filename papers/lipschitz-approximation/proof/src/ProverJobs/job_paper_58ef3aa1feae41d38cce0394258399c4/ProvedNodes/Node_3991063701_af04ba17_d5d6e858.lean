import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2383519326_7fc8ffa8_c30c7f69
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_262468944_cd2cc80d_17490672
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3361588898_b8fc09a4_02ee19ea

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
theorem statopia_math_node_3991063701_af04ba17 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f) (w : Fin d → ℕ)
    (hw : (((∑ j : Fin d, w j) : ℕ) : ℝ) + 1 < s) (k : Fin d),
    (∀ (M : List (Fin d)),
        M <:+ dirList (fun j : Fin d => if j.val < k.val then w j else 0) →
      ∀ y ∈ unitCube d,
        DifferentiableWithinAt ℝ
          (List.foldr coordDerivWithin
            (List.foldr coordDerivWithin f
              (dirList (fun j : Fin d => if j.val < k.val then 0 else w j))) M)
          (unitCube d) y) ∧
    (∀ (M : List (Fin d)),
        M <:+ dirList (fun j : Fin d => if j.val < k.val then w j else 0) →
      M.length < (dirList (fun j : Fin d => if j.val < k.val then w j else 0)).length →
      ∀ y ∈ unitCube d,
        DifferentiableWithinAt ℝ
          (coordDerivWithin k
            (List.foldr coordDerivWithin
              (List.foldr coordDerivWithin f
                (dirList (fun j : Fin d => if j.val < k.val then 0 else w j))) M))
          (unitCube d) y) ∧
    (∀ (M : List (Fin d)) (j : Fin d),
        (j :: M) <:+ dirList (fun j : Fin d => if j.val < k.val then w j else 0) →
      ∀ y ∈ unitCube d,
        ContinuousWithinAt
          (coordDerivWithin k
            (coordDerivWithin j
              (List.foldr coordDerivWithin
                (List.foldr coordDerivWithin f
                  (dirList (fun j : Fin d => if j.val < k.val then 0 else w j))) M)))
          (unitCube d) y) := by
  /- @proof-region region.target-node.session.224713ef52a665c3 begin -/
  intro d hd s hs f hf w hw k
  set lo : Fin d → ℕ := fun j => if j.val < k.val then w j else 0 with hlo
  set up : Fin d → ℕ := fun j => if j.val < k.val then 0 else w j with hup
  set G : (Fin d → ℝ) → ℝ := List.foldr coordDerivWithin f (dirList up) with hG
  have hlo_up : ∀ j, lo j + up j = w j := by
    intro j
    simp only [hlo, hup]
    split <;> simp
  have hsum_split : (∑ j, lo j) + (∑ j, up j) = ∑ j, w j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hlo_up j)
  have hpos : (0 : ℤ) < Int.ceil s := by
    have h1 : (0 : ℝ) < (Int.ceil s : ℝ) := lt_of_lt_of_le hs (Int.le_ceil s)
    exact_mod_cast h1
  have hord : ((holderOrder s : ℕ) : ℤ) = Int.ceil s - 1 := by
    unfold holderOrder
    exact Int.toNat_of_nonneg (by omega)
  have hord' : (holderOrder s : ℝ) + 1 = (Int.ceil s : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hord
    push_cast at h
    linarith
  have hs_le : s ≤ (holderOrder s : ℝ) + 1 := by linarith [Int.le_ceil s]
  have hm_lt : (∑ j, w j) < holderOrder s := by
    have h2 : (((∑ j, w j) : ℕ) : ℝ) < ((holderOrder s : ℕ) : ℝ) := by linarith [hw, hs_le]
    exact_mod_cast h2
  obtain ⟨hA, hC, hB⟩ := statopia_math_node_2383519326_7fc8ffa8 d hd
  have hrepr : ∀ (M : List (Fin d)), M <:+ dirList lo →
      ∃ v : Fin d → ℕ, (∀ i, v i ≤ lo i) ∧ M.length = ∑ i, v i ∧
        List.foldr coordDerivWithin G M = partialDeriv (v + up) f := by
    intro M hM
    obtain ⟨v, hv_eq, hv_le, hv_len⟩ := hA lo M hM
    refine ⟨v, hv_le, hv_len, ?_⟩
    have hside : ∀ i j : Fin d, v i ≠ 0 → up j ≠ 0 → i.val ≤ j.val := by
      intro i j hi hj
      have hli : lo i ≠ 0 := by
        intro h
        have hle : v i ≤ lo i := hv_le i
        rw [h] at hle
        exact hi (le_antisymm hle (Nat.zero_le _))
      have hsi : i.val < k.val := by
        by_contra hc
        exact hli (by simp only [hlo, if_neg hc])
      have hsj : k.val ≤ j.val := by
        by_contra hc
        push_neg at hc
        exact hj (by simp only [hup, if_pos hc])
      exact le_trans (le_of_lt hsi) hsj
    have hfold : List.foldr coordDerivWithin G M
        = List.foldr coordDerivWithin f (M ++ dirList up) :=
      List.foldr_append.symm
    rw [hfold, ← hv_eq, ← hB v up hside]
    rfl
  obtain ⟨_, hDiff, hCont⟩ := statopia_math_node_262468944_cd2cc80d d hd s hs f hf
  refine ⟨?_, ?_, ?_⟩
  · intro M hM y hy
    obtain ⟨v, hv_le, _, hfun⟩ := hrepr M hM
    have hsum_lt : (∑ i, (v + up) i) < holderOrder s := by
      have h1 : (∑ i, (v + up) i) = (∑ i, v i) + (∑ i, up i) := Finset.sum_add_distrib
      have h2 : (∑ i, v i) ≤ (∑ i, lo i) := Finset.sum_le_sum (fun i _ => hv_le i)
      omega
    rw [hfun]
    exact hf.1 (v + up) hsum_lt y hy
  · intro M hM hlt y hy
    obtain ⟨v, hv_le, hv_len, hfun⟩ := hrepr M hM
    have horder : (∑ i, (v + up) i) + 1 < holderOrder s := by
      have h1 : (∑ i, (v + up) i) = (∑ i, v i) + (∑ i, up i) := Finset.sum_add_distrib
      rw [h1]
      have h2 : (∑ i, v i) ≤ (∑ i, lo i) := Finset.sum_le_sum (fun i _ => hv_le i)
      have h3 : M.length = ∑ i, v i := hv_len
      have h4 : (dirList lo).length = ∑ i, lo i := hC lo
      omega
    rw [hfun]
    exact hDiff (v + up) k horder y hy
  · intro M j hM y hy
    obtain ⟨v', hv'_le, _, hv'_fun⟩ := hrepr (j :: M) hM
    have hstep : coordDerivWithin j (List.foldr coordDerivWithin G M)
        = partialDeriv (v' + up) f := by
      have hd1 : coordDerivWithin j (List.foldr coordDerivWithin G M)
          = List.foldr coordDerivWithin G (j :: M) := rfl
      rw [hd1, hv'_fun]
    have horder : (∑ i, (v' + up) i) + 1 ≤ holderOrder s := by
      have h1 : (∑ i, (v' + up) i) = (∑ i, v' i) + (∑ i, up i) := Finset.sum_add_distrib
      rw [h1]
      have h2 : (∑ i, v' i) ≤ (∑ i, lo i) := Finset.sum_le_sum (fun i _ => hv'_le i)
      omega
    rw [hstep]
    exact hCont (v' + up) k horder y hy
  /- @proof-region region.target-node.session.224713ef52a665c3 end -/

end
end Statlib.Imported

