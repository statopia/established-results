import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2858162697_c5e3dd2b : ∀ (D : ℕ) (hD : 1 ≤ D),
    (let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
     let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
     let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
       Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
         if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
         else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
         else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
               else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
               else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
     let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
       fun (i : Fin (dimfun (l + 1))) =>
         if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
         else if l = D then - (a D) ^ 2
         else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
     let Θ : Net D := ⟨dimfun, Wt, bt⟩
     layerNorm Θ 0 ≤ Real.sqrt 2) := by
  /- @proof-region region.target-node.session.76c9302155534ccf begin -/
  intro D hD
  let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
  let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
  let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
    Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
      if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
      else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
      else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
            else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
            else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
  let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
    fun (i : Fin (dimfun (l + 1))) =>
      if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
      else if l = D then - (a D) ^ 2
      else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
  let Θ : Net D := ⟨dimfun, Wt, bt⟩
  show layerNorm Θ 0 ≤ Real.sqrt 2
  unfold layerNorm
  refine Real.sSup_le ?_ (Real.sqrt_nonneg 2)
  intro x hx
  obtain ⟨I, hI, J, hJ, rfl⟩ := hx
  have hdim0 : dimfun 0 = 1 := by simp [dimfun]
  have hdim1 : dimfun 1 = 3 := by
    simp only [dimfun]
    rw [if_neg (by omega : ¬ (1 = 0)), if_neg (by omega : ¬ (1 = D + 1))]
  have hΘdim0 : Θ.dim 0 = 1 := by simpa using hdim0
  have hΘdim1 : Θ.dim (0 + 1) = 3 := by simpa using hdim1
  have hJfam : fam Θ 0 = {Finset.univ} := by unfold fam; simp
  have hJeq : J = Finset.univ := by
    rw [hJfam] at hJ
    simpa using hJ
  have hJcard : J.card = 1 := by
    rw [hJeq, hΘdim0]; simp
  have hIadm : I ∈ admissibleIdx (Θ.W 0) (Θ.b 0) := by
    have h := hI
    unfold fam at h
    rw [dif_neg (by omega : ¬ ((0 + 1) = 0)),
        dif_neg (by omega : ¬ ((0 + 1) = D + 1))] at h
    simpa using h
  have hIadm' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ((Θ.W 0) i, (Θ.b 0) i) ≠ -((Θ.W 0) j, (Θ.b 0) j) := by
    have h := hIadm
    unfold admissibleIdx at h
    exact (Finset.mem_filter.mp h).2
  let i0 : Fin (Θ.dim (0 + 1)) := ⟨0, by rw [hΘdim1]; norm_num⟩
  let i1 : Fin (Θ.dim (0 + 1)) := ⟨1, by rw [hΘdim1]; norm_num⟩
  have hrow0 : (Θ.W 0) i0 = fun _ => (1 : ℝ) := by
    funext j
    change (Wt 0) i0 j = 1
    simp [Wt, i0, Matrix.of_apply]
  have hrow1 : (Θ.W 0) i1 = fun _ => (-1 : ℝ) := by
    funext j
    change (Wt 0) i1 j = -1
    simp [Wt, i1, Matrix.of_apply]
  have hb0 : (Θ.b 0) i0 = -(1 / 2 : ℝ) := by
    change (bt 0) i0 = -(1 / 2 : ℝ)
    simp [bt, i0]
  have hb1 : (Θ.b 0) i1 = (1 / 2 : ℝ) := by
    change (bt 0) i1 = (1 / 2 : ℝ)
    simp [bt, i1]
  have hW : (Θ.W 0) i0 = -((Θ.W 0) i1) := by rw [hrow0, hrow1]; funext j; simp
  have hbs : (Θ.b 0) i0 = -((Θ.b 0) i1) := by rw [hb0, hb1]
  have heqval : ((Θ.W 0) i0, (Θ.b 0) i0) = -((Θ.W 0) i1, (Θ.b 0) i1) := by
    rw [hW, hbs]
    rfl
  have hInot : ¬ (i0 ∈ I ∧ i1 ∈ I) := by
    rintro ⟨hi0, hi1⟩
    exact (hIadm' i0 hi0 i1 hi1 (by simp [i0, i1])) heqval
  have hIle3 : I.card ≤ 3 := by
    have h := Finset.card_le_card (Finset.subset_univ I)
    rw [Finset.card_univ, Fintype.card_fin] at h
    calc I.card ≤ Θ.dim (0 + 1) := h
      _ = 3 := hΘdim1
  have hIne3 : I.card ≠ 3 := by
    intro hc
    have hcard : (Finset.univ : Finset (Fin (Θ.dim (0 + 1)))).card ≤ I.card := by
      have e : (Finset.univ : Finset (Fin (Θ.dim (0 + 1)))).card = 3 := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact hΘdim1
      omega
    have hIuniv : I = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ I) hcard
    exact hInot ⟨by rw [hIuniv]; exact Finset.mem_univ i0, by rw [hIuniv]; exact Finset.mem_univ i1⟩
  have hIcard : I.card ≤ 2 := by omega
  unfold subOpNorm
  set M : Matrix (↥I) (↥J) ℝ := fun (i : ↥I) (j : ↥J) => (Θ.W 0) i j with hM
  set f : EuclideanSpace ℝ ↥J →L[ℝ] EuclideanSpace ℝ ↥I :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M with hf
  refine ContinuousLinearMap.opNorm_le_bound f (Real.sqrt_nonneg 2) ?_
  intro x
  have hofLp : ∀ i : ↥I, (f x).ofLp i = (M.mulVec x.ofLp) i := by
    intro i
    rw [hf, LinearEquiv.trans_apply]
    change ((Matrix.toEuclideanLin M) x).ofLp i = M.mulVec x.ofLp i
    rw [Matrix.ofLp_toEuclideanLin_apply]
  have hM1 : ∀ (i : ↥I) (j : ↥J), (M i j) ^ 2 = (1:ℝ) := by
    intro i j
    change (if (i : Fin (Θ.dim (0+1))).val = 0 then (1:ℝ) else if (i : Fin (Θ.dim (0+1))).val = 1 then -1 else 1) ^ 2 = 1
    rcases eq_or_ne (i : Fin (Θ.dim (0+1))).val 0 with h | h
    · rw [if_pos h]; norm_num
    · rw [if_neg h]
      rcases eq_or_ne (i : Fin (Θ.dim (0+1))).val 1 with h2 | h2
      · rw [if_pos h2]; norm_num
      · rw [if_neg h2]; norm_num
  have hsum1 : ∀ i : ↥I, (∑ j : ↥J, (M i j) ^ 2) = (1:ℝ) := by
    intro i
    rw [show (∑ j : ↥J, (M i j) ^ 2) = (∑ _j : ↥J, (1:ℝ)) from Finset.sum_congr rfl (fun j _ => hM1 i j)]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hJcard]
  have hsum2 : (∑ j : ↥J, (x.ofLp j) ^ 2) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i : ↥I, (M.mulVec x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥J) (fun j => M i j) (fun j => x.ofLp j)
    rw [hsum1 i, hsum2, one_mul] at hcs
    show (∑ j : ↥J, M i j * x.ofLp j) ^ 2 ≤ ‖x‖ ^ 2
    exact hcs
  have hmain : ‖f x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : ↥I, ‖(f x).ofLp i‖ ^ 2
        = ∑ i : ↥I, (M.mulVec x.ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hofLp i]
          simp only [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : ↥I, ‖x‖ ^ 2 := Finset.sum_le_sum (fun i _ => hrow i)
      _ = (I.card : ℝ) * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ 2 * ‖x‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖x‖)
          exact_mod_cast hIcard
  have hR : (√2 * ‖x‖) * (√2 * ‖x‖) = 2 * ‖x‖ ^ 2 := by
    rw [← pow_two, mul_pow, Real.sq_sqrt (by norm_num)]
  refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)) ?_
  rw [hR, ← pow_two]
  exact hmain
  /- @proof-region region.target-node.session.76c9302155534ccf end -/

end Statlib.Imported

