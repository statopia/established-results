import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem input_cross_statopia_math_node_2498682842_6ea51a52 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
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
            Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) + Theta2.bias 0 (Fin.cast e1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := by
  /- @proof-region region.target-node.session.2ae987aedbd23560 begin -/
  intro Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hW1 hB1 hWf hBf
  have e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1 := by
    simpa using hdim2 0 (Nat.zero_le Theta2.depth)
  have e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth := hdim1 Theta1.depth le_rfl
  have hrow_transfer_J : ∀ (n : ℕ) (hn : n < Theta1.depth)
      (e1 : Theta.dim (n + 1) = Theta1.dim (n + 1)) (e2' : Theta.dim n = Theta1.dim n)
      (i j : Fin (Theta.dim (n + 1))),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta1 n (Fin.cast e1 i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta1 n (Fin.cast e1 j)) →
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta n i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta n j) := by
    intro n hn e1 e2' i j hij
    have hWl : ∀ q : Fin (Theta.dim n),
        Theta.weight n i q = Theta1.weight n (Fin.cast e1 i) (Fin.cast e2' q) :=
      fun q => hW1 n hn e1 e2' i q
    have hWr : ∀ q : Fin (Theta.dim n),
        Theta.weight n j q = Theta1.weight n (Fin.cast e1 j) (Fin.cast e2' q) :=
      fun q => hW1 n hn e1 e2' j q
    have hBl : Theta.bias n i = Theta1.bias n (Fin.cast e1 i) := hB1 n hn e1 i
    have hBr : Theta.bias n j = Theta1.bias n (Fin.cast e1 j) := hB1 n hn e1 j
    refine Prod.ext ?_ ?_
    · funext q
      show Theta.weight n i q = -Theta.weight n j q
      rw [hWl q, hWr q]
      have h3 := congrArg (fun z => z.1 (Fin.cast e2' q)) hij
      simpa using h3
    · show Theta.bias n i = -Theta.bias n j
      rw [hBl, hBr]
      have h3 := congrArg (fun z => z.2) hij
      simpa using h3
  have hJadm2 : ∀ (n : ℕ) (hn : n ≤ Theta1.depth) (e : Theta.dim n = Theta1.dim n)
      (K : Finset (Fin (Theta.dim n))),
      K ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta n → K.image (Fin.cast e) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 n := by
    intro n
    cases n with
    | zero =>
      intro hn e K hK
      have hKuniv : K = Finset.univ := by
        simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] using hK
      rw [hKuniv]
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      apply Finset.eq_univ_of_forall
      intro b
      exact Finset.mem_image.mpr ⟨Fin.cast e.symm b, Finset.mem_univ _, Fin.ext rfl⟩
    | succ m =>
      intro hn e K hK
      have hKcond : ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta m j) := by
        have h := hK
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
        rw [if_neg (by omega : ¬ m = Theta.depth)] at h
        exact h
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      rw [if_neg (by omega : ¬ m = Theta1.depth)]
      intro i hi j hj hij
      obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hj
      intro hcontra
      exact (hKcond i0 hi0 j0 hj0 (fun h => hij (by rw [h])))
        (hrow_transfer_J m (by omega) e (hdim1 m (by omega)) i0 j0 hcontra)
  have hW : ∀ (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q) := hWf e1 e2
  have hB : ∀ (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) + Theta2.bias 0 (Fin.cast e1 i) :=
    hBf e1
  have matOpNorm_nonneg : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    intro m n _ _ _ A
    exact norm_nonneg _
  have matOpNorm_mul_le : ∀ {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
      [DecidableEq n] [DecidableEq l] (A : Matrix m n ℝ) (B : Matrix n l ℝ),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
    intro m n l _ _ _ _ _ A B
    have hcomp : ∀ x : EuclideanSpace ℝ l,
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B))) x =
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
            ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x) := by
      intro x
      ext i
      show ((Matrix.toEuclideanLin (A * B)) x).ofLp i =
        ((Matrix.toEuclideanLin A) ((Matrix.toEuclideanLin B) x)).ofLp i
      rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply,
        Matrix.ofLp_toEuclideanLin_apply, ← Matrix.mulVec_mulVec]
    have hbound : ∀ x : EuclideanSpace ℝ l,
        ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B))) x‖
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B * ‖x‖ := by
      intro x
      rw [hcomp x]
      calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
              ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x)‖
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A *
              ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
              (matOpNorm_nonneg A)
        _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B * ‖x‖ := by ring
    exact ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (matOpNorm_nonneg A) (matOpNorm_nonneg B)) hbound
  let G : (I : Finset (Fin (Theta.dim (Theta1.depth + 1)))) →
      Matrix ↥I (Fin (Theta2.dim 0)) ℝ :=
    fun I i p => Theta2.weight 0 (Fin.cast e1 (i : Fin (Theta.dim (Theta1.depth + 1)))) p
  let F : (J : Finset (Fin (Theta.dim Theta1.depth))) →
      Matrix (Fin (Theta2.dim 0)) ↥J ℝ :=
    fun J p q => Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p)
      (Fin.cast e2 (q : Fin (Theta.dim Theta1.depth)))
  have hmat : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
      (J : Finset (Fin (Theta.dim Theta1.depth))),
      ((fun (i : ↥I) (q : ↥J) =>
          Theta.weight Theta1.depth (i : Fin (Theta.dim (Theta1.depth + 1)))
            (q : Fin (Theta.dim Theta1.depth))) : Matrix ↥I ↥J ℝ) = G I * F J := by
    intro I J
    funext i q
    rw [Matrix.mul_apply]
    exact hW (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth))
  have hstep : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
      (J : Finset (Fin (Theta.dim Theta1.depth))),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) := by
    intro I J
    by_cases hIJ : I.Nonempty ∧ J.Nonempty
    · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      rw [if_pos hIJ]
      rw [hmat I J]
      exact matOpNorm_mul_le _ _
    · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      rw [if_neg hIJ]
      exact mul_nonneg (matOpNorm_nonneg _) (matOpNorm_nonneg _)
  have admSet_nonempty : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ n).Nonempty := by
    intro Θ n
    cases n with
    | zero => exact ⟨Finset.univ, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]⟩
    | succ k =>
      by_cases hk : k = Θ.depth
      · exact ⟨Finset.univ, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hk]⟩
      · exact ⟨∅, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hk]⟩
  have submatrixNorm_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ)
      (I : Finset (Fin p)) (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
    intro p q W I J
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    by_cases h : I.Nonempty ∧ J.Nonempty
    · rw [if_pos h]
      exact matOpNorm_nonneg _
    · rw [if_neg h]
  have bddAbove_ssnp : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), BddAbove {c : ℝ |
      ∃ (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j ∧
          c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J} := by
    intro Θ j
    have hfin : {c : ℝ | ∃ (I : Finset (Fin (Θ.dim (j + 1))))
        (J : Finset (Fin (Θ.dim j))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j ∧
          c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J}.Finite :=
      (Set.finite_range (fun p : Finset (Fin (Θ.dim (j + 1))) × Finset (Fin (Θ.dim j)) =>
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) p.1 p.2)).subset (by
          rintro c ⟨I, J, hI, hJ, rfl⟩
          exact ⟨(I, J), rfl⟩)
    exact hfin.bddAbove
  have nonempty_ssnp : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), {c : ℝ |
      ∃ (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j ∧
          c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J}.Nonempty := by
    intro Θ j
    obtain ⟨I, hI⟩ := admSet_nonempty Θ (j + 1)
    obtain ⟨J, hJ⟩ := admSet_nonempty Θ j
    exact ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J, I, J, hI, hJ, rfl⟩
  have le_ssnp : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ) (I : Finset (Fin (Θ.dim (j + 1))))
      (J : Finset (Fin (Θ.dim j))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (j + 1) → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ j →
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Θ.weight j) I J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j := by
    intro Θ j I J hI hJ
    exact (Real.isLUB_sSup (nonempty_ssnp Θ j) (bddAbove_ssnp Θ j)).1
      ⟨I, J, hI, hJ, rfl⟩
  have hfac2 : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    obtain ⟨I0, hI0⟩ := admSet_nonempty Theta2 1
    exact Real.sSup_nonneg' ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta2.weight 0) I0 Finset.univ,
      ⟨I0, Finset.univ, hI0, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet], rfl⟩, submatrixNorm_nonneg _ _ _⟩
  have hfac1 : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    obtain ⟨J0, hJ0⟩ := admSet_nonempty Theta1 Theta1.depth
    exact Real.sSup_nonneg' ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta1.weight Theta1.depth) Finset.univ J0,
      ⟨Finset.univ, J0, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet], hJ0, rfl⟩, submatrixNorm_nonneg _ _ _⟩
  have reindexE_norm : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
      (u : EuclideanSpace ℝ β'),
      ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ) u‖ = ‖u‖ := by
    intro β β' _ _ ψ u
    exact LinearIsometryEquiv.norm_map _ u
  have reindexE_ofLp : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
      (u : EuclideanSpace ℝ β') (j : β),
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ) u).ofLp j = u.ofLp (ψ.symm j) := by
    intro β β' _ _ ψ u j
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    simp
  have reindexE_symm : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
      (z : EuclideanSpace ℝ β) (i : β'),
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ).symm z).ofLp i = z.ofLp (ψ i) := by
    intro β β' _ _ ψ z i
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    rw [LinearIsometryEquiv.piLpCongrLeft_apply]
    simp
  have sum_reindex : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β) (f : β → ℝ),
      (∑ j : β, f j) = ∑ j' : β', f (ψ j') := by
    intro β β' _ _ ψ f
    refine Finset.sum_bij (fun (a : β) (_ : a ∈ Finset.univ) => ψ.symm a) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact ψ.symm.injective h
    · intro b _
      exact ⟨ψ b, Finset.mem_univ _, by simp⟩
    · intro a _
      simp
  have submatrix_mulVec_reindex : ∀ {α α' β β' : Type} [Fintype β] [Fintype β']
      (g : α' → α) (f : β' ≃ β) (A : Matrix α β ℝ) (v : β' → ℝ) (i : α'),
      (A.submatrix g (fun j => f j)).mulVec v i = (A.mulVec (fun j => v (f.symm j))) (g i) := by
    intro α α' β β' _ _ g f A v i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [sum_reindex f (fun j => A (g i) j * v (f.symm j))]
    simp
  have reindexE_apply_symm : ∀ {β β' : Type} [Fintype β] [Fintype β'] (ψ : β' ≃ β)
      (z : EuclideanSpace ℝ β),
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ)
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ψ).symm z) = z := by
    intro β β' _ _ ψ z
    ext i
    rw [reindexE_ofLp, reindexE_symm]
    simp
  have matOpNorm_submatrix_equiv : ∀ {α α' β β' : Type} [Fintype α] [Fintype α']
      [Fintype β] [Fintype β'] [DecidableEq β] [DecidableEq β']
      (e : α' ≃ α) (f : β' ≃ β) (A : Matrix α β ℝ),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    intro α α' β β' _ _ _ _ _ _ e f A
    have hpt : ∀ x : EuclideanSpace ℝ β',
        (LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j)))) x =
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
            ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
              ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x)) := by
      intro x
      ext i
      show ((Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j))) x).ofLp i =
        (((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
          ((Matrix.toEuclideanLin A)
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x))).ofLp i)
      rw [reindexE_symm]
      rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply]
      rw [show ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x).ofLp =
          fun j => x.ofLp (f.symm j) from funext (fun j => reindexE_ofLp f x j)]
      exact submatrix_mulVec_reindex (fun i => e i) f A x.ofLp i
    have hle1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
      refine ContinuousLinearMap.opNorm_le_bound _ (matOpNorm_nonneg A) ?_
      intro x
      rw [hpt x, LinearIsometryEquiv.piLpCongrLeft_symm, reindexE_norm]
      calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
              ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x)‖
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f) x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * ‖x‖ := by rw [reindexE_norm]
    have hle2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (matOpNorm_nonneg _) ?_
      intro y
      have h := hpt ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y)
      have h2 := reindexE_apply_symm f y
      rw [h2] at h
      have hid : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) y =
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)
            ((LinearMap.toContinuousLinearMap
              (Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j))))
              ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y)) := by
        rw [h]
        exact (reindexE_apply_symm e ((LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin A)) y)).symm
      rw [hid, reindexE_norm]
      calc ‖(LinearMap.toContinuousLinearMap
              (Matrix.toEuclideanLin (A.submatrix (fun i => e i) (fun j => f j))))
              ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y)‖
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) *
              ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ f).symm y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix (fun i => e i) (fun j => f j)) * ‖y‖ := by
            rw [LinearIsometryEquiv.piLpCongrLeft_symm, reindexE_norm]
    exact le_antisymm hle1 hle2
  have hrow_transfer : ∀ (i j : Fin (Theta.dim (Theta1.depth + 1))),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 0 (Fin.cast e1 i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta2 0 (Fin.cast e1 j)) →
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth j) := by
    intro i j hij
    have hW2 : ∀ p : Fin (Theta2.dim 0),
        Theta2.weight 0 (Fin.cast e1 i) p = -Theta2.weight 0 (Fin.cast e1 j) p := by
      intro p
      have h := congrArg (fun z => z.1 p) hij
      simpa using h
    have hB2 : Theta2.bias 0 (Fin.cast e1 i) = -Theta2.bias 0 (Fin.cast e1 j) := by
      have h := congrArg (fun z => z.2) hij
      simpa using h
    have hsumW : ∀ q : Fin (Theta.dim Theta1.depth),
        (∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 i) p *
              Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q))
          = -(∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast e1 j) p *
              Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q)) := by
      intro q
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun p _ => by rw [hW2 p]; ring)
    have hsumB : (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p))
        = -(∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e1 j) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun p _ => by rw [hW2 p]; ring)
    refine Prod.ext ?_ ?_
    · funext q
      show Theta.weight Theta1.depth i q = -Theta.weight Theta1.depth j q
      rw [hW i q, hW j q]
      exact hsumW q
    · show Theta.bias Theta1.depth i = -Theta.bias Theta1.depth j
      rw [hB i, hB j, hsumB, hB2]
      ring
  have hIimage_adm : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1)))),
      I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + 1) →
      I.image (Fin.cast e1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 (0 + 1) := by
    intro I hI
    by_cases h2 : Theta2.depth = 0
    · have hIuniv : I = Finset.univ := by
        have h := hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
        rw [if_pos (by omega : Theta1.depth = Theta.depth)] at h
        exact h
      rw [hIuniv]
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      rw [if_pos (by omega : (0 : ℕ) = Theta2.depth)]
      apply Finset.eq_univ_of_forall
      intro b
      exact Finset.mem_image.mpr ⟨Fin.cast e1.symm b, Finset.mem_univ _, Fin.ext rfl⟩
    · have hIcond : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta Theta1.depth j) := by
        have h := hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] at h
        rw [if_neg (by omega : ¬ Theta1.depth = Theta.depth)] at h
        exact h
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      rw [if_neg (by omega : ¬ (0 : ℕ) = Theta2.depth)]
      intro i hi j hj hij
      obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j0, hj0, rfl⟩ := Finset.mem_image.mp hj
      intro hcontra
      exact (hIcond i0 hi0 j0 hj0 (fun h => hij (by rw [h]))) (hrow_transfer i0 j0 hcontra)
  have matOpNorm_eq_zero_of_norm_zero : ∀ {m n : Type} [Fintype m] [Fintype n]
      [DecidableEq n] (A : Matrix m n ℝ),
      ((∀ z : EuclideanSpace ℝ m, ‖z‖ = 0) ∨ (∀ x : EuclideanSpace ℝ n, ‖x‖ = 0)) →
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A = 0 := by
    intro m n _ _ _ A h
    rcases h with h | h
    · refine le_antisymm ?_ (matOpNorm_nonneg A)
      refine ContinuousLinearMap.opNorm_le_bound _ le_rfl ?_
      intro x
      rw [h]
      simp
    · refine le_antisymm ?_ (matOpNorm_nonneg A)
      refine ContinuousLinearMap.opNorm_le_bound _ le_rfl ?_
      intro x
      have h1 := ContinuousLinearMap.le_opNorm
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x
      rw [h x, mul_zero] at h1
      rw [h x, mul_zero]
      exact h1
  have hIside : ∀ (I : Finset (Fin (Theta.dim (Theta1.depth + 1)))),
      I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + 1) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := by
    intro I hI
    have hadm := hIimage_adm I hI
    have huniv0 : (Finset.univ : Finset (Fin (Theta2.dim 0))) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta2 0 := by
      simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
    have memI' : ∀ i : ↥I,
        Fin.cast e1 (i : Fin (Theta.dim (Theta1.depth + 1))) ∈ I.image (Fin.cast e1) :=
      fun i => Finset.mem_image.mpr ⟨(i : Fin (Theta.dim (Theta1.depth + 1))), i.2, rfl⟩
    let eII : ↥I ≃ ↥(I.image (Fin.cast e1)) :=
      Equiv.ofBijective
        (fun i : ↥I => (⟨Fin.cast e1 (i : Fin (Theta.dim (Theta1.depth + 1))), memI' i⟩ :
          ↥(I.image (Fin.cast e1))))
        ⟨fun i1 i2 hh => Subtype.ext
            (Fin.ext (a := (i1 : Fin (Theta.dim (Theta1.depth + 1))))
              (b := (i2 : Fin (Theta.dim (Theta1.depth + 1))))
              (congrArg (fun z : Fin (Theta2.dim 1) => z.val) (congrArg
                (fun z : ↥(I.image (Fin.cast e1)) => (z : Fin (Theta2.dim 1))) hh))),
          fun i' => by
            obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp i'.2
            exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
    let eC : Fin (Theta2.dim 0) ≃ ↥(Finset.univ : Finset (Fin (Theta2.dim 0))) :=
      { toFun := fun j => ⟨j, Finset.mem_univ j⟩
        invFun := fun j => (j : Fin (Theta2.dim 0))
        left_inv := fun j => rfl
        right_inv := fun j => rfl }
    let B : Matrix ↥(I.image (Fin.cast e1)) ↥(Finset.univ : Finset (Fin (Theta2.dim 0))) ℝ :=
      fun i j => Theta2.weight 0 (i : Fin (Theta2.dim 1)) (j : Fin (Theta2.dim 0))
    have hGeq : (G I : Matrix ↥I (Fin (Theta2.dim 0)) ℝ) =
        B.submatrix (fun i => eII i) (fun j => eC j) := by
      funext i j
      rfl
    have heq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
      rw [hGeq, matOpNorm_submatrix_equiv eII eC B]
    by_cases hne : (I.image (Fin.cast e1)).Nonempty ∧
        (Finset.univ : Finset (Fin (Theta2.dim 0))).Nonempty
    · have hsub : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta2.weight 0) (I.image (Fin.cast e1)) Finset.univ =
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_pos hne]
      rw [heq, ← hsub]
      exact le_ssnp Theta2 0 (I.image (Fin.cast e1)) Finset.univ hadm huniv0
    · have hzero : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) = 0 := by
        rw [heq]
        refine matOpNorm_eq_zero_of_norm_zero B ?_
        by_cases hemp : I.image (Fin.cast e1) = ∅
        · left
          intro z
          rw [EuclideanSpace.norm_eq]
          have hsum : (∑ i : ↥(I.image (Fin.cast e1)), ‖z.ofLp i‖ ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro xi hxi
            obtain ⟨a, ha⟩ := xi
            rw [hemp] at ha
            simp at ha
          rw [hsum]
          simp
        · right
          have huniv : ¬ (Finset.univ : Finset (Fin (Theta2.dim 0))).Nonempty := by
            intro huu
            exact hne ⟨Finset.nonempty_iff_ne_empty.mpr hemp, huu⟩
          intro x
          rw [EuclideanSpace.norm_eq]
          have hdim0 : Theta2.dim 0 = 0 := by
            rcases Nat.eq_zero_or_pos (Theta2.dim 0) with h | h
            · exact h
            · exact absurd ⟨⟨0, h⟩, Finset.mem_univ _⟩ huniv
          have hsum : (∑ i : ↥(Finset.univ : Finset (Fin (Theta2.dim 0))),
              ‖x.ofLp i‖ ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro xi hxi
            obtain ⟨a, ha⟩ := xi
            have h1 : a.val < Theta2.dim 0 := a.isLt
            have h2 : a.val < 0 := by omega
            exact absurd h2 (Nat.not_lt_zero _)
          rw [hsum]
          simp
      rw [hzero]
      exact hfac2
  have hJside : ∀ (J : Finset (Fin (Theta.dim Theta1.depth))),
      J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta Theta1.depth → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth := by
    intro J hJ
    have hadm := hJadm2 Theta1.depth le_rfl e2 J hJ
    have huniv1 : (Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))) ∈
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta1 (Theta1.depth + 1) := by
      simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
    have memJ : ∀ q : ↥J,
        Fin.cast e2 (q : Fin (Theta.dim Theta1.depth)) ∈ J.image (Fin.cast e2) :=
      fun q => Finset.mem_image.mpr ⟨(q : Fin (Theta.dim Theta1.depth)), q.2, rfl⟩
    let eJ : ↥J ≃ ↥(J.image (Fin.cast e2)) :=
      Equiv.ofBijective
        (fun q : ↥J => (⟨Fin.cast e2 (q : Fin (Theta.dim Theta1.depth)), memJ q⟩ :
          ↥(J.image (Fin.cast e2))))
        ⟨fun q1 q2 hh => Subtype.ext
            (Fin.ext (a := (q1 : Fin (Theta.dim Theta1.depth)))
              (b := (q2 : Fin (Theta.dim Theta1.depth)))
              (congrArg (fun z : Fin (Theta1.dim Theta1.depth) => z.val) (congrArg
                (fun z : ↥(J.image (Fin.cast e2)) => (z : Fin (Theta1.dim Theta1.depth))) hh))),
          fun q' => by
            obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp q'.2
            exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
    let eR : Fin (Theta2.dim 0) ≃
        ↥(Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))) :=
      { toFun := fun p => ⟨Fin.cast h12.symm p, Finset.mem_univ _⟩
        invFun := fun i => Fin.cast h12 (i : Fin (Theta1.dim (Theta1.depth + 1)))
        left_inv := fun p => Fin.ext rfl
        right_inv := fun i => Subtype.ext (Fin.ext rfl) }
    let B : Matrix ↥(Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1))))
        ↥(J.image (Fin.cast e2)) ℝ :=
      fun i j => Theta1.weight Theta1.depth (i : Fin (Theta1.dim (Theta1.depth + 1)))
        (j : Fin (Theta1.dim Theta1.depth))
    have hGeq : (F J : Matrix (Fin (Theta2.dim 0)) ↥J ℝ) =
        B.submatrix (fun p => eR p) (fun q => eJ q) := by
      funext p q
      rfl
    have heq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
      rw [hGeq, matOpNorm_submatrix_equiv eR eJ B]
    by_cases hne : (Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))).Nonempty ∧
        (J.image (Fin.cast e2)).Nonempty
    · have hsub : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta1.weight Theta1.depth) Finset.univ
          (J.image (Fin.cast e2)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        rw [if_pos hne]
      rw [heq, ← hsub]
      exact le_ssnp Theta1 Theta1.depth Finset.univ (J.image (Fin.cast e2)) huniv1 hadm
    · have hzero : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) = 0 := by
        rw [heq]
        refine matOpNorm_eq_zero_of_norm_zero B ?_
        by_cases hemp : J.image (Fin.cast e2) = ∅
        · right
          intro x
          rw [EuclideanSpace.norm_eq]
          have hsum : (∑ i : ↥(J.image (Fin.cast e2)), ‖x.ofLp i‖ ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro xi hxi
            obtain ⟨a, ha⟩ := xi
            rw [hemp] at ha
            simp at ha
          rw [hsum]
          simp
        · left
          have huniv : ¬ (Finset.univ :
              Finset (Fin (Theta1.dim (Theta1.depth + 1)))).Nonempty := by
            intro huu
            exact hne ⟨huu, Finset.nonempty_iff_ne_empty.mpr hemp⟩
          intro z
          rw [EuclideanSpace.norm_eq]
          have hdim0 : Theta1.dim (Theta1.depth + 1) = 0 := by
            rcases Nat.eq_zero_or_pos (Theta1.dim (Theta1.depth + 1)) with h | h
            · exact h
            · exact absurd ⟨⟨0, h⟩, Finset.mem_univ _⟩ huniv
          have hsum : (∑ i : ↥(Finset.univ : Finset (Fin (Theta1.dim (Theta1.depth + 1)))),
              ‖z.ofLp i‖ ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro xi hxi
            obtain ⟨a, ha⟩ := xi
            have h1 : a.val < Theta1.dim (Theta1.depth + 1) := a.isLt
            have h2 : a.val < 0 := by omega
            exact absurd h2 (Nat.not_lt_zero _)
          rw [hsum]
          simp
      rw [hzero]
      exact hfac1
  have hS : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta Theta1.depth = sSup {c : ℝ |
      ∃ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
        (J : Finset (Fin (Theta.dim Theta1.depth))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (Theta1.depth + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta Theta1.depth ∧
          c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J} := rfl
  rw [hS]
  refine Real.sSup_le ?_ (mul_nonneg hfac1 hfac2)
  rintro c ⟨I, J, hI, hJ, rfl⟩
  calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight Theta1.depth) I J
      ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (G I) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) := hstep I J
    _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (F J) :=
        mul_le_mul_of_nonneg_right (hIside I hI) (matOpNorm_nonneg (F J))
    _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth :=
        mul_le_mul_of_nonneg_left (hJside J hJ) hfac2
    _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta1 Theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 0 := mul_comm _ _
  /- @proof-region region.target-node.session.2ae987aedbd23560 end -/

end
end Statlib.Imported

