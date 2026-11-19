import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1697061030_a59862ca_637fbfda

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
theorem statopia_math_node_4035449227_f3d83bb5 : ∀ (m : ℕ) (hm : 1 ≤ m) (Theta : SSNN),
    splitNormProduct
        { depth := Theta.depth
          dim := fun l => ∑ _b : Fin m, Theta.dim l
          weight := fun n r c =>
            if h : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).1 =
                   ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1 then
              Theta.weight n
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2
                (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) h.symm)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2)
            else 0
          bias := fun n r =>
            Theta.bias n
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2 } ≤
      splitNormProduct Theta := by
  /- @proof-region region.target-node.session.c2c177656cfeef5a begin -/
  intro m hm Theta
  set Pi : SSNN :=
    { depth := Theta.depth
      dim := fun l => ∑ _b : Fin m, Theta.dim l
      weight := fun n r c =>
        if h : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).1 =
               ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1 then
          Theta.weight n
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2
            (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) h.symm)
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2)
        else 0
      bias := fun n r =>
        Theta.bias n
          ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2 } with hPi
  have hdepth : Pi.depth = Theta.depth := rfl
  have hcast : ∀ {N : ℕ} (p : N = N) (a : Fin N), Fin.cast p a = a := by
    intro N p a
    cases p
    exact Fin.cast_eq_self a
  have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)), 0 ≤ submatrixNorm W I J := by
    intro p q W I J
    unfold submatrixNorm
    split_ifs with h
    · simp only [matOpNorm]
      exact norm_nonneg _
    · exact le_refl 0
  have hadm_zero : ∀ (Θ : SSNN) (I : Finset (Fin (Θ.dim 0))),
      I ∈ admSet Θ 0 ↔ I = Finset.univ := by
    intro Θ I
    exact Iff.rfl
  have hadm_succ_univ : ∀ (Θ : SSNN) (k : ℕ) (I : Finset (Fin (Θ.dim (k + 1)))),
      k = Θ.depth → (I ∈ admSet Θ (k + 1) ↔ I = Finset.univ) := by
    intro Θ k I h
    simp only [admSet]
    rw [if_pos h]
    exact Iff.rfl
  have hadm_succ_gen : ∀ (Θ : SSNN) (k : ℕ) (I : Finset (Fin (Θ.dim (k + 1)))),
      ¬ k = Θ.depth →
        (I ∈ admSet Θ (k + 1) ↔
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Θ k i ≠ -(rowPair Θ k j))) := by
    intro Θ k I h
    simp only [admSet]
    rw [if_neg h]
    exact Iff.rfl
  have hweight_eval : ∀ (n : ℕ) (b : Fin m) (i : Fin (Theta.dim (n + 1)))
      (z : Sigma fun x : Fin m => Fin (Theta.dim n)),
      Pi.weight n
          (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
            (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
          (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) z)
        = (if _h : b = z.1 then
            Theta.weight n i (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) _h.symm) z.2)
          else 0) := by
    intro n b i z
    dsimp only [Pi]
    by_cases hbb : b = z.1
    · have hcond : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm
          (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
            (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))).1 =
          ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) z)).1 := by
        simp only [Equiv.symm_apply_apply]
        exact hbb
      rw [dif_pos hcond]
      rw [dif_pos hbb]
      simp only [Equiv.symm_apply_apply, hcast]
    · have hcond : ¬ (((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm
          (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
            (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))).1 =
          ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) z)).1) := by
        simp only [Equiv.symm_apply_apply]
        exact hbb
      rw [dif_neg hcond]
      rw [dif_neg hbb]
  have hrowTransfer : ∀ (n : ℕ) (b : Fin m) (i j : Fin (Theta.dim (n + 1))),
      rowPair Theta n i = -(rowPair Theta n j) →
        rowPair Pi n
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
          = -(rowPair Pi n
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))) := by
    intro n b i j h
    have hW : ∀ c : Fin (Theta.dim n), Theta.weight n i c = -(Theta.weight n j c) :=
      fun c => congrFun (congrArg Prod.fst h) c
    have hB : Theta.bias n i = -(Theta.bias n j) := congrArg Prod.snd h
    refine Prod.ext ?_ ?_
    · funext c
      show Pi.weight n
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) c
          = -(Pi.weight n
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) c)
      have hc : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
          ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c) = c :=
        Equiv.apply_symm_apply _ c
      rw [← hc]
      by_cases hbb : b
          = ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1
      · have h1 : Pi.weight n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c))
            = Theta.weight n i
                (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) hbb.symm)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2) := by
          rw [hweight_eval n b i
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
          rw [dif_pos hbb]
        have h2 : Pi.weight n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c))
            = Theta.weight n j
                (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) hbb.symm)
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2) := by
          rw [hweight_eval n b j
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
          rw [dif_pos hbb]
        rw [h1, h2]
        exact hW _
      · have h1 : Pi.weight n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)) = 0 := by
          rw [hweight_eval n b i
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
          rw [dif_neg hbb]
        have h2 : Pi.weight n
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
              (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)) = 0 := by
          rw [hweight_eval n b j
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c)]
          rw [dif_neg hbb]
        rw [h1, h2]
        simp
    · show Pi.bias n
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1))))
          = -(Pi.bias n
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
              (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))))
      dsimp only [Pi]
      simp only [Equiv.symm_apply_apply]
      exact hB
  have hadm : ∀ (n : ℕ) (I : Finset (Fin (Pi.dim n))), I ∈ admSet Pi n → ∀ b : Fin m,
      (Finset.univ.filter (fun t : Fin (Theta.dim n) =>
        finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
          (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim n)) ∈ I)) ∈ admSet Theta n := by
    intro n I hI b
    cases n with
    | zero =>
      show (Finset.univ.filter (fun t : Fin (Theta.dim 0) =>
        finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0)
          (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim 0)) ∈ I)) ∈ admSet Theta 0
      have hIu : I = Finset.univ := (hadm_zero Pi I).1 hI
      have hfil : (Finset.univ.filter (fun t : Fin (Theta.dim 0) =>
          finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0)
            (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim 0)) ∈ I)) = Finset.univ := by
        rw [hIu]
        simp
      rw [hfil]
      exact (hadm_zero Theta Finset.univ).2 rfl
    | succ k =>
      show (Finset.univ.filter (fun t : Fin (Theta.dim (k + 1)) =>
        finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
          (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I)) ∈ admSet Theta (k + 1)
      by_cases hk : k = Theta.depth
      · have hkPi : k = Pi.depth := hk.trans hdepth.symm
        have hIu : I = Finset.univ := (hadm_succ_univ Pi k I hkPi).1 hI
        have hfil : (Finset.univ.filter (fun t : Fin (Theta.dim (k + 1)) =>
            finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
              (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I)) = Finset.univ := by
          rw [hIu]
          simp
        rw [hfil]
        exact (hadm_succ_univ Theta k Finset.univ hk).2 rfl
      · have hkPi : ¬ k = Pi.depth := fun h => hk (h.trans hdepth)
        have hgen : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Pi k i ≠ -(rowPair Pi k j) :=
          (hadm_succ_gen Pi k I hkPi).1 hI
        refine (hadm_succ_gen Theta k _ hk).2 ?_
        intro i hi j hj hij hrow
        have hiI : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
            (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I :=
          (Finset.mem_filter.mp hi).2
        have hjI : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
            (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) ∈ I :=
          (Finset.mem_filter.mp hj).2
        have hne : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
              (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1)))
            ≠ finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1))
              (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) := by
          intro huv
          apply hij
          have h2 : (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))) = ⟨b, j⟩ := by
            rw [← Equiv.symm_apply_apply
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1)))
                (⟨b, i⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1))),
              ← Equiv.symm_apply_apply
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (k + 1)))
                (⟨b, j⟩ : Sigma fun x : Fin m => Fin (Theta.dim (k + 1)))]
            rw [huv]
          exact congrArg Sigma.snd h2
        exact hgen _ hiI _ hjI hne (hrowTransfer k b i j hrow)
  have hbdd_theta : ∀ n : ℕ,
      BddAbove {c : ℝ | ∃ (I : Finset (Fin (Theta.dim (n + 1))))
        (J : Finset (Fin (Theta.dim n))),
        I ∈ admSet Theta (n + 1) ∧ J ∈ admSet Theta n ∧
          c = submatrixNorm (Theta.weight n) I J} := by
    intro n
    refine Set.Finite.bddAbove ?_
    refine Set.Finite.subset
      (Set.finite_range (fun z : Finset (Fin (Theta.dim (n + 1))) × Finset (Fin (Theta.dim n)) =>
        submatrixNorm (Theta.weight n) z.1 z.2)) ?_
    rintro c ⟨I, J, -, -, rfl⟩
    exact ⟨(I, J), rfl⟩
  have hfactor : ∀ n : ℕ, ssnpFactor Pi n ≤ ssnpFactor Theta n := by
    intro n
    refine Real.sSup_le ?_ ?_
    · rintro c ⟨I, J, hI, hJ, rfl⟩
      have hblk : submatrixNorm (Pi.weight n) I J ≤
          ⨆ b : Fin m,
            submatrixNorm (Theta.weight n)
              (Finset.univ.filter (fun t : Fin (Theta.dim (n + 1)) =>
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                  (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) ∈ I))
              (Finset.univ.filter (fun t : Fin (Theta.dim n) =>
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                  (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim n))) ∈ J)) :=
        statopia_math_node_1697061030_a59862ca m hm
          (fun _ : Fin m => Theta.dim (n + 1)) (fun _ : Fin m => Theta.dim n)
          (fun _ : Fin m => Theta.weight n) I J
      refine le_trans hblk ?_
      refine Real.iSup_le ?_ ?_
      · intro b
        have hmem : submatrixNorm (Theta.weight n)
              (Finset.univ.filter (fun t : Fin (Theta.dim (n + 1)) =>
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))
                  (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim (n + 1)))) ∈ I))
              (Finset.univ.filter (fun t : Fin (Theta.dim n) =>
                (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                  (⟨b, t⟩ : Sigma fun x : Fin m => Fin (Theta.dim n))) ∈ J)) ∈
            {c : ℝ | ∃ (I' : Finset (Fin (Theta.dim (n + 1))))
              (J' : Finset (Fin (Theta.dim n))),
              I' ∈ admSet Theta (n + 1) ∧ J' ∈ admSet Theta n ∧
                c = submatrixNorm (Theta.weight n) I' J'} :=
          ⟨_, _, hadm (n + 1) I hI b, hadm n J hJ b, rfl⟩
        exact (Real.isLUB_sSup ⟨_, hmem⟩ (hbdd_theta n)).1 hmem
      · exact Real.sSup_nonneg (fun x hx => by
          obtain ⟨I', J', -, -, rfl⟩ := hx
          exact hsub_nonneg _ _ _)
    · exact Real.sSup_nonneg (fun x hx => by
        obtain ⟨I', J', -, -, rfl⟩ := hx
        exact hsub_nonneg _ _ _)
  have hfinal : splitNormProduct Pi ≤ splitNormProduct Theta := by
    simp only [splitNormProduct, hdepth]
    refine Finset.prod_le_prod ?_ ?_
    · intro j hj
      exact Real.sSup_nonneg (fun x hx => by
        obtain ⟨I, J, -, -, rfl⟩ := hx
        exact hsub_nonneg _ _ _)
    · intro j hj
      exact hfactor j
  exact hfinal
  /- @proof-region region.target-node.session.c2c177656cfeef5a end -/

end
end Statlib.Imported

