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
theorem statopia_math_node_1077073016_1a861ee7 : ∀ (I J : Finset (Fin 4))
    (hI : ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I))
    (hJ : ¬ ((2 : Fin 4) ∈ J ∧ (3 : Fin 4) ∈ J)),
    submatrixNorm
      (!![Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         Real.sqrt (1 / 2), 0, Real.sqrt (1 / 2), Real.sqrt (1 / 2);
         -Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) I J ≤ 1 := by
  /- @proof-region region.target-node.session.716c50438b7c4c41 begin -/
  intro I J hI hJ
  set s : ℝ := Real.sqrt (1 / 2) with hs
  rw [submatrixNorm]
  by_cases hIJ : I.Nonempty ∧ J.Nonempty
  · simp only [hIJ, if_true]
    rw [matOpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    simp only [LinearMap.coe_toContinuousLinearMap', one_mul]
    have hs2 : s * s = 1 / 2 := by
      rw [hs, ← pow_two]
      exact Real.sq_sqrt (by norm_num)
    have expand4 : ∀ (f : Fin 4 → ℝ), (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
      intro f
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp
      ring
    have toF4 : ∀ (t : Finset (Fin 4)) (g : Fin 4 → ℝ),
        (∑ i : ↥t, g ↑i) = ∑ i : Fin 4, if i ∈ t then g i else 0 := by
      intro t g
      have h1 : (∑ i : ↥t, g ↑i) = ∑ i ∈ t, g i :=
        (Finset.sum_subtype t (fun x => Iff.rfl) g).symm
      have h2 : (∑ i ∈ t, g i) = ∑ i : Fin 4, if i ∈ t then g i else 0 := by
        conv_lhs => rw [show t = Finset.univ.filter (fun i : Fin 4 => i ∈ t) from by ext i; simp]
        rw [Finset.sum_filter]
      rw [h1, h2]
    set W : Matrix (Fin 4) (Fin 4) ℝ :=
      !![s, 0, -s, -s; s, 0, s, s; -s, 0, -s, -s; 0, 1, 0, 0] with hW
    show ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => W ↑i ↑j)) x‖ ≤ ‖x‖
    set M : Matrix ↥I ↥J ℝ := fun (i : ↥I) (j : ↥J) => W ↑i ↑j with hM
    have hXex : ∃ X : Fin 4 → ℝ, (∀ (j : Fin 4) (hj : j ∈ J), X j = x.ofLp ⟨j, hj⟩) ∧
        (∀ j : Fin 4, j ∉ J → X j = 0) := by
      refine ⟨fun j => if h : j ∈ J then x.ofLp ⟨j, h⟩ else 0, ?_, ?_⟩
      · intro j hj
        exact dif_pos hj
      · intro j hj
        exact dif_neg hj
    obtain ⟨X, hXin, hXout⟩ := hXex
    have hX23 : X 2 * X 3 = 0 := by
      rcases not_and_or.mp hJ with h2 | h3
      · rw [hXout 2 h2, zero_mul]
      · rw [hXout 3 h3, mul_zero]
    have hV : (X 2 + X 3) ^ 2 = (X 2) ^ 2 + (X 3) ^ 2 := by nlinarith [hX23]
    have hR : ‖x‖ ^ 2 = ∑ j : Fin 4, (X j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [show (∑ j : ↥J, (x.ofLp j) ^ 2) = ∑ j : ↥J, (X ↑j) ^ 2 from
        Finset.sum_congr rfl (fun j _ => by rw [hXin ↑j j.property])]
      rw [toF4 J (fun j => (X j) ^ 2)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j ∈ J
      · simp only [hj, if_true]
      · simp only [hj, if_false, hXout j hj]
        ring
    have hMx : ∀ i : ↥I, ((Matrix.toEuclideanLin M) x).ofLp i = ∑ j : Fin 4, W ↑i j * X j := by
      intro i
      rw [hM, Matrix.ofLp_toEuclideanLin_apply]
      have step0 : (Matrix.mulVec (fun (i : ↥I) (j : ↥J) => W ↑i ↑j) x.ofLp) i
          = ∑ j : ↥J, W ↑i ↑j * x.ofLp j := rfl
      have step1 : (∑ j : ↥J, W ↑i ↑j * x.ofLp j) = ∑ j : ↥J, W ↑i ↑j * X ↑j :=
        Finset.sum_congr rfl (fun j _ => by rw [hXin ↑j j.property])
      have step2 : (∑ j : ↥J, W ↑i ↑j * X ↑j) = ∑ j : Fin 4, W ↑i j * X j := by
        rw [← Finset.sum_subtype J (fun x => Iff.rfl) (fun j => W ↑i j * X j)]
        exact Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [hXout j hj])
      rw [step0, step1, step2]
    have hL : ‖(Matrix.toEuclideanLin M) x‖ ^ 2
        = ∑ i : Fin 4, if i ∈ I then (∑ j : Fin 4, W i j * X j) ^ 2 else 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hMx]
      rw [toF4 I (fun i => (∑ j : Fin 4, W i j * X j) ^ 2)]
    have hMain : (∑ i : Fin 4, if i ∈ I then (∑ j : Fin 4, W i j * X j) ^ 2 else 0)
        ≤ ∑ j : Fin 4, (X j) ^ 2 := by
      have hs2' : s ^ 2 = 1 / 2 := by rw [pow_two]; exact hs2
      have hl0 : (∑ j : Fin 4, W 0 j * X j) = s * (X 0 - (X 2 + X 3)) := by
        rw [expand4, hW]; simp; ring
      have hl1 : (∑ j : Fin 4, W 1 j * X j) = s * (X 0 + (X 2 + X 3)) := by
        rw [expand4, hW]; simp; ring
      have hl2 : (∑ j : Fin 4, W 2 j * X j) = s * (-(X 0 + (X 2 + X 3))) := by
        rw [expand4, hW]; simp; ring
      have hl3 : (∑ j : Fin 4, W 3 j * X j) = X 1 := by
        rw [expand4, hW]; simp
      have hb0 : (∑ j : Fin 4, W 0 j * X j) ^ 2 = (1 / 2) * (X 0 - (X 2 + X 3)) ^ 2 := by
        rw [hl0, mul_pow, hs2']
      have hb1 : (∑ j : Fin 4, W 1 j * X j) ^ 2 = (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2 := by
        rw [hl1, mul_pow, hs2']
      have hb2 : (∑ j : Fin 4, W 2 j * X j) ^ 2 = (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2 := by
        rw [hl2, mul_pow, hs2']
        ring
      have hb3 : (∑ j : Fin 4, W 3 j * X j) ^ 2 = (X 1) ^ 2 := by rw [hl3]
      have kpair : (1 / 2) * (X 0 - (X 2 + X 3)) ^ 2 + (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2
          = (X 0) ^ 2 + (X 2 + X 3) ^ 2 := by ring
      have ksub : (1 / 2) * (X 0 - (X 2 + X 3)) ^ 2 ≤ (X 0) ^ 2 + (X 2 + X 3) ^ 2 := by
        nlinarith [sq_nonneg (X 0 + (X 2 + X 3))]
      have kadd : (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2 ≤ (X 0) ^ 2 + (X 2 + X 3) ^ 2 := by
        nlinarith [sq_nonneg (X 0 - (X 2 + X 3))]
      have hone : (if (3 : Fin 4) ∈ I then (X 1) ^ 2 else 0) ≤ (X 1) ^ 2 := by
        split_ifs with h
        · exact le_rfl
        · exact sq_nonneg (X 1)
      have hR4 : (∑ j : Fin 4, (X j) ^ 2)
          = (X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2 := by rw [expand4]
      rw [hR4, expand4, hb0, hb1, hb2, hb3]
      by_cases hc0 : (0 : Fin 4) ∈ I
      · by_cases hc1 : (1 : Fin 4) ∈ I
        · have hc2 : (2 : Fin 4) ∉ I := fun h => hI ⟨hc1, h⟩
          simp only [hc0, hc1, hc2, if_true, if_false]
          rw [kpair, hV]
          linarith [hone]
        · by_cases hc2 : (2 : Fin 4) ∈ I
          · simp only [hc0, hc1, hc2, if_true, if_false]
            linarith [kpair, hone, hV]
          · simp only [hc0, hc1, hc2, if_true, if_false]
            linarith [ksub, hone, hV]
      · by_cases hc1 : (1 : Fin 4) ∈ I
        · have hc2 : (2 : Fin 4) ∉ I := fun h => hI ⟨hc1, h⟩
          simp only [hc0, hc1, hc2, if_true, if_false]
          linarith [kadd, hone, hV]
        · by_cases hc2 : (2 : Fin 4) ∈ I
          · simp only [hc0, hc1, hc2, if_true, if_false]
            linarith [kadd, hone, hV]
          · simp only [hc0, hc1, hc2, if_true, if_false]
            linarith [hone, sq_nonneg (X 0), sq_nonneg (X 2), sq_nonneg (X 3)]
    have hsq : ‖(Matrix.toEuclideanLin M) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hL, hR]
      exact hMain
    have hfin := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg x)] at hfin
    exact hfin
  · rw [if_neg hIJ]
    exact zero_le_one
  /- @proof-region region.target-node.session.716c50438b7c4c41 end -/

end
end Statlib.Imported

