import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1336947591_2991e5bc_dbf52620

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_2520867973_7d7a88b7 : ∀ (P a c : ℕ)
    (W : Matrix (Fin a) (Fin c) ℝ) (b : Fin a → ℝ),
    let What : Matrix (Fin (P * a)) (Fin (P * c)) ℝ :=
      fun u u' =>
        if ((finProdFinEquiv (m := P) (n := a)).symm u).1 =
            ((finProdFinEquiv (m := P) (n := c)).symm u').1
        then W (((finProdFinEquiv (m := P) (n := a)).symm u).2)
               (((finProdFinEquiv (m := P) (n := c)).symm u').2)
        else 0
    let bhat : Fin (P * a) → ℝ :=
      fun u => b ((finProdFinEquiv (m := P) (n := a)).symm u).2
    (∀ I : Finset (Fin (P * a)), I ∈ admissibleIdx What bhat → ∀ p : Fin P,
        (Finset.univ.filter (fun i : Fin a =>
          finProdFinEquiv (m := P) (n := a) (p, i) ∈ I)) ∈ admissibleIdx W b) ∧
      (∀ (K : Finset (Finset (Fin c))) (J0 : Finset (Finset (Fin (P * c)))),
        (∀ J ∈ J0, ∀ p : Fin P,
          (Finset.univ.filter (fun j : Fin c =>
            finProdFinEquiv (m := P) (n := c) (p, j) ∈ J)) ∈ K) →
        ssnpNorm (admissibleIdx What bhat) J0 What ≤
          ssnpNorm (admissibleIdx W b) K W) := by
  /- @proof-region region.target-node.session.c911eec70ee049d8 begin -/
  intro P a c W b
  dsimp only
  set What : Matrix (Fin (P * a)) (Fin (P * c)) ℝ := fun u u' =>
    if ((finProdFinEquiv (m := P) (n := a)).symm u).1 = ((finProdFinEquiv (m := P) (n := c)).symm u').1
      then W (((finProdFinEquiv (m := P) (n := a)).symm u).2) (((finProdFinEquiv (m := P) (n := c)).symm u').2)
      else 0 with hWhat
  set bhat : Fin (P * a) → ℝ := fun u => b (((finProdFinEquiv (m := P) (n := a)).symm u).2) with hbhat
  have hsR1 : ∀ (p : Fin P) (i : Fin a),
      ((finProdFinEquiv (m := P) (n := a)).symm (finProdFinEquiv (p, i))).1 = p :=
    fun p i => by rw [Equiv.symm_apply_apply]
  have hsR2 : ∀ (p : Fin P) (i : Fin a),
      ((finProdFinEquiv (m := P) (n := a)).symm (finProdFinEquiv (p, i))).2 = i :=
    fun p i => by rw [Equiv.symm_apply_apply]
  have hWval : ∀ (p : Fin P) (q : Fin a) (u' : Fin (P * c)),
      What (finProdFinEquiv (p, q)) u'
        = (if p = ((finProdFinEquiv (m := P) (n := c)).symm u').1
            then W q ((finProdFinEquiv (m := P) (n := c)).symm u').2 else 0) := by
    intro p q u'
    show (if ((finProdFinEquiv (m := P) (n := a)).symm (finProdFinEquiv (p, q))).1
            = ((finProdFinEquiv (m := P) (n := c)).symm u').1
          then W (((finProdFinEquiv (m := P) (n := a)).symm (finProdFinEquiv (p, q))).2)
            (((finProdFinEquiv (m := P) (n := c)).symm u').2) else 0)
        = (if p = ((finProdFinEquiv (m := P) (n := c)).symm u').1
            then W q ((finProdFinEquiv (m := P) (n := c)).symm u').2 else 0)
    rw [hsR1 p q, hsR2 p q]
  have hadm : ∀ (I : Finset (Fin (P * a))), I ∈ admissibleIdx What bhat →
      ∀ p : Fin P,
        (Finset.univ.filter (fun i : Fin a => finProdFinEquiv (p, i) ∈ I)) ∈ admissibleIdx W b := by
    intro I hI p
    simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      Finset.mem_univ, true_and] at hI ⊢
    intro i hi j hj hij hneg
    refine hI (finProdFinEquiv (p, i)) hi (finProdFinEquiv (p, j)) hj ?_ ?_
    · intro hEq
      exact hij (by simpa using congrArg (finProdFinEquiv (m := P) (n := a)).symm hEq)
    · have hW1 : What (finProdFinEquiv (p, i)) = -What (finProdFinEquiv (p, j)) := by
        funext col
        show What (finProdFinEquiv (p, i)) col = -What (finProdFinEquiv (p, j)) col
        rw [hWval p i col, hWval p j col]
        by_cases hc : p = ((finProdFinEquiv (m := P) (n := c)).symm col).1
        · rw [if_pos hc, if_pos hc]
          exact congrFun (congrArg Prod.fst hneg) _
        · rw [if_neg hc, if_neg hc]
          exact neg_zero.symm
      have hb1 : bhat (finProdFinEquiv (p, i)) = -bhat (finProdFinEquiv (p, j)) := by
        have hbi : bhat (finProdFinEquiv (p, i)) = b i := by
          show b (((finProdFinEquiv (m := P) (n := a)).symm (finProdFinEquiv (p, i))).2) = b i
          rw [hsR2 p i]
        have hbj : bhat (finProdFinEquiv (p, j)) = b j := by
          show b (((finProdFinEquiv (m := P) (n := a)).symm (finProdFinEquiv (p, j))).2) = b j
          rw [hsR2 p j]
        rw [hbi, hbj]
        exact congrArg Prod.snd hneg
      exact Prod.ext hW1 hb1
  constructor
  · exact hadm
  · intro K J0 hK
    have hnonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ), 0 ≤ opNormSpectral A := by
      intro ι κ _ _ A
      refine Real.sSup_nonneg ?_
      rintro c ⟨x, -, rfl⟩
      exact Real.sqrt_nonneg _
    have hblk : ∀ (I : Finset (Fin (P * a))) (J : Finset (Fin (P * c))) (M : ℝ), 0 ≤ M →
        (∀ p : Fin P,
          opNormSpectral (W.submatrix
            (fun i : ↥(Finset.univ.filter (fun i : Fin a => finProdFinEquiv (p, i) ∈ I)) => (i : Fin a))
            (fun j : ↥(Finset.univ.filter (fun j : Fin c => finProdFinEquiv (p, j) ∈ J)) => (j : Fin c))) ≤ M) →
        opNormSpectral (What.submatrix (fun i : ↥I => (i : Fin (P * a)))
          (fun j : ↥J => (j : Fin (P * c)))) ≤ M := by
      intro I J M hM hblocks
      exact statopia_math_node_1336947591_2991e5bc P a c W I J M hM hblocks
    have hbdd : BddAbove {d : ℝ | ∃ I ∈ admissibleIdx W b, ∃ J ∈ K,
        d = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J => (j : Fin c)))} := by
      refine ⟨∑ I ∈ admissibleIdx W b, ∑ J ∈ K,
        opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J => (j : Fin c))), ?_⟩
      rintro d ⟨I, hI, J, hJ, rfl⟩
      have hinner : ∀ I' : Finset (Fin a), 0 ≤ ∑ J' ∈ K,
          opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin a)) (fun j : ↥J' => (j : Fin c))) :=
        fun I' => Finset.sum_nonneg (fun J' _ => hnonneg _)
      have h2 : opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J => (j : Fin c)))
          ≤ ∑ J' ∈ K, opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J' => (j : Fin c))) :=
        Finset.single_le_sum (f := fun (J' : Finset (Fin c)) => opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J' => (j : Fin c)))) (fun J' _ => hnonneg _) hJ
      have h1 : ∑ J' ∈ K, opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J' => (j : Fin c)))
          ≤ ∑ I' ∈ admissibleIdx W b, ∑ J' ∈ K, opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin a)) (fun j : ↥J' => (j : Fin c))) :=
        Finset.single_le_sum (f := fun (I' : Finset (Fin a)) => ∑ J' ∈ K, opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin a)) (fun j : ↥J' => (j : Fin c)))) (fun I' _ => hinner I') hI
      exact h2.trans h1
    simp only [ssnpNorm]
    refine Real.sSup_le ?_ ?_
    · rintro c ⟨I, hI, J, hJ, rfl⟩
      refine hblk I J (ssnpNorm (admissibleIdx W b) K W) ?_ ?_
      · simp only [ssnpNorm]
        refine Real.sSup_nonneg ?_
        rintro c ⟨I', -, J', -, rfl⟩
        exact hnonneg _
      · intro p
        exact le_csSup hbdd ⟨_, hadm I hI p, _, hK J hJ p, rfl⟩
    · refine Real.sSup_nonneg ?_
      rintro c ⟨I, -, J, -, rfl⟩
      exact hnonneg _
  /- @proof-region region.target-node.session.c911eec70ee049d8 end -/

end Statlib.Imported

