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
open scoped Matrix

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
theorem statopia_math_node_3345600802_ddfd03e1 : ∀ (J : Finset (Fin 4))
    (hJ : ¬ ((1 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J)),
    submatrixNorm
      (!![Real.sqrt (1 / 2), Real.sqrt (1 / 2), Real.sqrt (1 / 2), 0;
         0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℝ)
      (Finset.univ : Finset (Fin 2)) J ≤ 1 := by
  /- @proof-region region.target-node.session.7246c0a818fd8040 begin -/
  intro J hJ
  classical
  set s : ℝ := Real.sqrt (1 / 2) with hsdef
  have hss : s * s = 1 / 2 := by
    rw [hsdef, ← pow_two]
    exact Real.sq_sqrt (by norm_num)
  set W : Matrix (Fin 2) (Fin 4) ℝ := !![s, s, s, 0; 0, 0, 0, 1] with hW
  have hW00 : W 0 0 = s := by rw [hW]; simp
  have hW01 : W 0 1 = s := by rw [hW]; simp
  have hW02 : W 0 2 = s := by rw [hW]; simp
  have hW03 : W 0 3 = 0 := by rw [hW]; simp
  have hW10 : W 1 0 = 0 := by rw [hW]; simp
  have hW11 : W 1 1 = 0 := by rw [hW]; simp
  have hW12 : W 1 2 = 0 := by rw [hW]; simp
  have hW13 : W 1 3 = 1 := by rw [hW]; simp
  by_cases hne : J.Nonempty
  · rw [submatrixNorm, if_pos ⟨⟨0, Finset.mem_univ 0⟩, hne⟩]
    set M : Matrix (↥(Finset.univ : Finset (Fin 2))) (↥J) ℝ := fun i j => W ↑i ↑j with hM
    unfold matOpNorm
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro x
    rw [one_mul]
    set y : Fin 4 → ℝ := fun k => if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0 with hy
    have hy_mem : ∀ (k : Fin 4) (hk : k ∈ J), y k = x.ofLp ⟨k, hk⟩ := by
      intro k hk
      simp only [hy, dif_pos hk]
    have hy_not : ∀ (k : Fin 4), k ∉ J → y k = 0 := by
      intro k hk
      simp only [hy, dif_neg hk]
    have hrow : ∀ i : ↥(Finset.univ : Finset (Fin 2)),
        (∑ j : ↥J, W ↑i ↑j * x.ofLp j) = ∑ k : Fin 4, W ↑i k * y k := by
      intro i
      calc (∑ j : ↥J, W ↑i ↑j * x.ofLp j)
          = ∑ j : ↥J, W ↑i ↑j * y ↑j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [hy_mem ↑j j.2]
        _ = ∑ k : Fin 4, W ↑i k * y k :=
            Eq.trans (Finset.sum_coe_sort J (fun k => W ↑i k * y k))
              (Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by simp [hy, hk]))
    have hkey : ∀ i : ↥(Finset.univ : Finset (Fin 2)),
        ‖((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x).ofLp i‖ ^ 2
          = (∑ j : ↥J, W ↑i ↑j * x.ofLp j) ^ 2 := by
      intro i
      rw [LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toEuclideanLin_apply,
        Real.norm_eq_abs, sq_abs]
      simp only [Matrix.mulVec, dotProduct]
      rfl
    have hfx : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2
        = (s * (y 0 + y 1 + y 2)) ^ 2 + (y 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hkey, hrow]
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
        (fun i : Fin 2 => (∑ k : Fin 4, W i k * y k) ^ 2)]
      rw [Fin.sum_univ_two]
      have e0 : (∑ k : Fin 4, W 0 k * y k) = s * (y 0 + y 1 + y 2) := by
        rw [Fin.sum_univ_four, hW00, hW01, hW02, hW03]
        ring
      have e1 : (∑ k : Fin 4, W 1 k * y k) = y 3 := by
        rw [Fin.sum_univ_four, hW10, hW11, hW12, hW13]
        ring
      rw [e0, e1]
    have hxnorm : ‖x‖ ^ 2 = ∑ k : Fin 4, (y k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (∑ j : ↥J, (y ↑j) ^ 2) = ∑ k : Fin 4, (y k) ^ 2 :=
        Eq.trans (Finset.sum_coe_sort J (fun k => (y k) ^ 2))
          (Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by simp [hy, hk]))
      rw [← h1]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
      simp only [hy_mem ↑j j.2]
    have h12 : y 1 * y 2 = 0 := by
      rcases not_and_or.mp hJ with h | h
      · rw [hy_not 1 h]; ring
      · rw [hy_not 2 h]; ring
    have hsq : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hfx, hxnorm, Fin.sum_univ_four]
      have hineq : (y 0 + y 1 + y 2) ^ 2 ≤ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
        nlinarith [sq_nonneg (y 0 - y 1 - y 2), h12]
      have hs2 : s ^ 2 = 1 / 2 := by rw [pow_two]; exact hss
      have hsq1 : (s * (y 0 + y 1 + y 2)) ^ 2 = (1 / 2) * (y 0 + y 1 + y 2) ^ 2 := by
        rw [mul_pow, hs2]
      rw [hsq1]
      nlinarith [hineq]
    calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖
        = Real.sqrt (‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
  · rw [submatrixNorm, if_neg (fun h => hne h.2)]
    norm_num
  /- @proof-region region.target-node.session.7246c0a818fd8040 end -/

end
end Statlib.Imported

