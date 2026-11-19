import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2197174128_c9dafde2_5461dfd4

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
theorem statopia_math_node_3700780020_1a3983ba : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
      (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
      (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → H ≤ B →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 1) =>
          Θ.eval (fun j : Fin (Θ.dim 0) =>
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
          @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
            (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
      splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2) := by
  /- @proof-region region.target-node.session.3dc9e460c1e712ab begin -/
  intro n B α β hB hαβ
  classical
  by_cases hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) = 0
  · let Θ : SSNN :=
      { depth := 2, dim := (fun _ => n + 1),
        weight := (fun j => if j = 0 then 1 else if j = 1 then 1 else
          (fun (i q : Fin (n + 1)) => if i = q ∧ i ≠ 0 then 1 else 0)),
        bias := (fun _ _ => 0) }
    have hdepth : Θ.depth = 2 := rfl
    have hdim0 : Θ.dim 0 = n + 1 := rfl
    have hdim3 : Θ.dim 3 = n + 1 := rfl
    have hout : Θ.dim (Θ.depth + 1) = n + 1 := rfl
    refine ⟨Θ, hdepth, hdim0, hdim3, hout, ?_, ?_, ?_⟩
    · intro j hj
      have hdj : Θ.dim j = n + 1 := rfl
      omega
    · intro H z hH hHB hz
      have hR0 : ∀ k : Fin n, B / (β k - α k) = 0 := by
        have hterm : ∀ k : Fin n, (B / (β k - α k)) ^ 2 = 0 := by
          intro k
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (B / (β i - α i)))).1
            hR k (Finset.mem_univ k)
        intro k
        have hk : (B / (β k - α k)) * (B / (β k - α k)) = 0 := by
          rw [← pow_two]; exact hterm k
        exact mul_self_eq_zero.1 hk
      have hU : (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) = 0 := by
        simp [hR0]
      have hmin : min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) = 0 := by
        rw [hU, min_eq_right hH]
      rw [hmin]
      set x : Fin (Θ.dim 0) → ℝ := fun j => @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast hdim0 j) with hxdef
      have hx_cons : ∀ j : Fin (n + 1), x j = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z j := fun j => rfl
      have hx : ∀ j : Fin (n + 1), 0 ≤ x j := by
        intro j
        rw [hx_cons j]
        refine Fin.cases ?_ (fun k => ?_) j
        · rw [Fin.cons_zero]; exact hH
        · rw [Fin.cons_succ]; exact (hz k).1
      have he1 : Θ.evalAux 1 x = x := by
        funext i
        show max ((∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) + Θ.bias 0 i) 0 = x i
        have hwi : (∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) = x i := by
          have hw : Θ.weight 0 = (1 : Matrix (Fin (Θ.dim 1)) (Fin (Θ.dim 0)) ℝ) := by simp [Θ]
          rw [hw]
          show (1 : Matrix (Fin (Θ.dim 1)) (Fin (Θ.dim 0)) ℝ).mulVec x i = x i
          rw [Matrix.one_mulVec]
        have hbi : Θ.bias 0 i = 0 := by simp [Θ]
        rw [hwi, hbi, add_zero]
        exact max_eq_left (hx i)
      have he2 : Θ.evalAux 2 x = x := by
        funext i
        show max ((∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * Θ.evalAux 1 x q) + Θ.bias 1 i) 0 = x i
        rw [he1]
        have hwi : (∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * x q) = x i := by
          have hw : Θ.weight 1 = (1 : Matrix (Fin (Θ.dim 2)) (Fin (Θ.dim 1)) ℝ) := by simp [Θ]
          rw [hw]
          show (1 : Matrix (Fin (Θ.dim 2)) (Fin (Θ.dim 1)) ℝ).mulVec x i = x i
          rw [Matrix.one_mulVec]
        have hbi : Θ.bias 1 i = 0 := by simp [Θ]
        rw [hwi, hbi, add_zero]
        exact max_eq_left (hx i)
      have he3 : Θ.evalAux 3 x = fun i => (if i ≠ 0 then x i else 0) := by
        funext i
        show ((∑ q : Fin (Θ.dim 2), Θ.weight 2 i q * Θ.evalAux 2 x q) + Θ.bias 2 i) = (if i ≠ 0 then x i else 0)
        rw [he2]
        have hbi : Θ.bias 2 i = 0 := by simp [Θ]
        rw [hbi, add_zero]
        have hw2 : Θ.weight 2 = (fun (i' q : Fin (n + 1)) => if i' = q ∧ i' ≠ 0 then (1 : ℝ) else 0) := rfl
        rw [hw2]
        rw [Finset.sum_eq_single i (fun b _ hb => by have hib : i ≠ b := fun h => hb h.symm; simp [hib]) (fun hi => absurd (Finset.mem_univ i) hi)]
        simp
      have heval : Θ.eval x = Θ.evalAux 3 x := rfl
      funext i
      rw [heval, he3]
      show (if i ≠ 0 then x i else 0) = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) 0 z i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [Fin.cons_zero]
      · rw [if_pos (Fin.succ_ne_zero k), hx_cons (Fin.succ k)]
        simp only [Fin.cons_succ]
    · rw [hR]
      simp only [add_zero, Real.sqrt_one]
      have hnonneg : ∀ j ∈ Finset.range (Θ.depth + 1), 0 ≤ ssnpFactor Θ j := by
        intro j hj
        apply Real.sSup_nonneg
        rintro c ⟨I, J, hI, hJ, rfl⟩
        unfold submatrixNorm
        split
        · unfold matOpNorm; exact norm_nonneg _
        · exact le_refl 0
      have hdiag : ∀ (v : Fin (n + 1) → ℝ), (∀ i, |v i| ≤ 1) →
          ∀ (I J : Finset (Fin (n + 1))),
          submatrixNorm (Matrix.diagonal v) I J ≤ 1 := by
        intro v hv I J
        rw [submatrixNorm]
        split
        · set A : Matrix ↥I ↥J ℝ := (fun (i : ↥I) (j : ↥J) => Matrix.diagonal v i j) with hAdef
          unfold matOpNorm
          refine ContinuousLinearMap.opNorm_le_bound
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) (M := 1) (by norm_num) ?_
          intro x
          rw [one_mul]
          have hL : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x
              = (Matrix.toEuclideanLin A) x := rfl
          rw [hL]
          have hsq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
            have hLnorm : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = ∑ i : ↥I, (A.mulVec x.ofLp i) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanLin_apply]
              simp only [Real.norm_eq_abs, sq_abs]
            have hxnorm : ‖x‖ ^ 2 = ∑ j : ↥J, (x.ofLp j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp only [Real.norm_eq_abs, sq_abs]
            rw [hLnorm, hxnorm]
            set y : ↥J → ℝ := x.ofLp with hy
            have hper : ∀ i : ↥I, (A.mulVec y i) ^ 2 ≤ ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) := by
              intro i
              have hAij : ∀ j : ↥J, A i j = (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i else 0) :=
                fun j => by rw [hAdef]; simp [Matrix.diagonal]
              have hvi : (v i) ^ 2 ≤ 1 := by
                have h1 := hv (i : Fin (n + 1))
                have h2 := abs_le.1 h1
                nlinarith [h2.1, h2.2]
              have hmv : A.mulVec y i = ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i * y j else 0) := by
                simp only [Matrix.mulVec, dotProduct]
                apply Finset.sum_congr rfl
                intro j _
                rw [hAij j]
                split_ifs <;> ring
              rw [hmv]
              by_cases hex : ∃ j : ↥J, (i : Fin (n + 1)) = (j : Fin (n + 1))
              · obtain ⟨j0, hj0⟩ := hex
                have huniq : ∀ j : ↥J, (i : Fin (n + 1)) = (j : Fin (n + 1)) → j = j0 := by
                  intro j hj; exact Subtype.ext (by rw [← hj, hj0])
                have hLsum : (∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i * y j else 0)) = v i * y j0 := by
                  rw [Finset.sum_eq_single j0 (fun j _ hjne => by rw [if_neg (fun h => hjne (huniq j h))]) (fun h => absurd (Finset.mem_univ j0) h), if_pos hj0]
                have hRsum : (∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0)) = (y j0) ^ 2 := by
                  rw [Finset.sum_eq_single j0 (fun j _ hjne => by rw [if_neg (fun h => hjne (huniq j h))]) (fun h => absurd (Finset.mem_univ j0) h), if_pos hj0]
                rw [hLsum, hRsum]
                nlinarith [hvi, sq_nonneg (y j0)]
              · have hz : ∀ j : ↥J, ¬ ((i : Fin (n + 1)) = (j : Fin (n + 1))) := fun j h => hex ⟨j, h⟩
                rw [Finset.sum_eq_zero (fun j _ => if_neg (hz j))]
                rw [Finset.sum_eq_zero (fun j _ => if_neg (hz j))]
                simp
            calc ∑ i : ↥I, (A.mulVec y i) ^ 2
                ≤ ∑ i : ↥I, ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) :=
                  Finset.sum_le_sum (fun i _ => hper i)
              _ = ∑ j : ↥J, ∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) :=
                  Finset.sum_comm
              _ ≤ ∑ j : ↥J, (y j) ^ 2 := by
                  apply Finset.sum_le_sum
                  intro j _
                  have hcard : (Finset.univ.filter (fun i : ↥I => (i : Fin (n + 1)) = (j : Fin (n + 1)))).card ≤ 1 := by
                    rw [Finset.card_le_one]
                    intro a ha b hb
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                    exact Subtype.ext (by rw [ha, hb])
                  have hcount : (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (1 : ℝ) else 0)) ≤ 1 := by
                    rw [Finset.sum_boole]
                    exact_mod_cast hcard
                  calc (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0))
                      = (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (1 : ℝ) else 0)) * (y j) ^ 2 := by
                        rw [Finset.sum_mul]
                        apply Finset.sum_congr rfl
                        intro i _
                        split_ifs <;> ring
                    _ ≤ 1 * (y j) ^ 2 := mul_le_mul_of_nonneg_right hcount (sq_nonneg (y j))
                    _ = (y j) ^ 2 := one_mul _
          nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) x), norm_nonneg x]
        · exact zero_le_one
      have hfac : ∀ j ∈ Finset.range (Θ.depth + 1), ssnpFactor Θ j ≤ 1 := by
        intro j hj
        have hj2 : j ≤ Θ.depth := by simpa using Finset.mem_range.1 hj
        have hjn : j < 3 := by
          have hd : Θ.depth = 2 := rfl
          omega
        interval_cases j
        · refine Real.sSup_le ?_ (by norm_num)
          rintro c ⟨I, J, hI, hJ, rfl⟩
          have hw : Θ.weight 0 = Matrix.diagonal (fun _ : Fin (n + 1) => (1 : ℝ)) := by
            funext a b; simp [Θ, Matrix.diagonal, Matrix.one_apply]
          rw [hw]
          exact hdiag (fun _ => 1) (fun i => by simp) I J
        · refine Real.sSup_le ?_ (by norm_num)
          rintro c ⟨I, J, hI, hJ, rfl⟩
          have hw : Θ.weight 1 = Matrix.diagonal (fun _ : Fin (n + 1) => (1 : ℝ)) := by
            funext a b; simp [Θ, Matrix.diagonal, Matrix.one_apply]
          rw [hw]
          exact hdiag (fun _ => 1) (fun i => by simp) I J
        · refine Real.sSup_le ?_ (by norm_num)
          rintro c ⟨I, J, hI, hJ, rfl⟩
          have hw : Θ.weight 2 = Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : ℝ) else 1) := by
            funext a b; by_cases hab : a = b <;> by_cases ha0 : a = 0 <;> simp [Θ, Matrix.diagonal, hab, ha0]
          rw [hw]
          exact hdiag (fun i => if i = 0 then 0 else 1) (fun i => by by_cases hi : i = 0 <;> simp [hi]) I J
      exact Finset.prod_le_one hnonneg hfac
  · exact statopia_math_node_2197174128_c9dafde2 n B α β hB hαβ hR
  /- @proof-region region.target-node.session.3dc9e460c1e712ab end -/

end
end Statlib.Imported

