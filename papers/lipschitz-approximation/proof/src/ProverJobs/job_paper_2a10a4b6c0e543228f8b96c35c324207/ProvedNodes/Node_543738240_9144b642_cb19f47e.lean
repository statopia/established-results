import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_543738240_9144b642 : ∀ (d L : ℕ) (N : LNN.FNNRep d L) (a Q : ℕ → ℝ)
    (ha : ∀ k, 0 < a k) (hQ : ∀ k, 0 < Q k) (k : ℕ),
    ({ p := N.p
       hp_pos := N.hp_pos
       hp_zero := N.hp_zero
       hp_last := N.hp_last
       W := fun l => a l • N.W l
       b := fun l i => Q l * N.b l i } : LNN.FNNRep d L).ssnpLayer k
      = a k * N.ssnpLayer k := by
  /- @proof-region region.target-node.session.2bd1945196f4e6b2 begin -/
  intro d L N a Q ha hQ k
  let M : LNN.FNNRep d L :=
    { p := N.p, hp_pos := N.hp_pos, hp_zero := N.hp_zero, hp_last := N.hp_last,
      W := fun l => a l • N.W l, b := fun l i => Q l * N.b l i }
  change M.ssnpLayer k = a k * N.ssnpLayer k
  classical
  have hkey : ∀ (l : ℕ) (v v' : Fin (N.p l) → ℝ) (s s' : ℝ),
      ((a l • v, Q l * s) = -((a l • v'), Q l * s') ↔ (v, s) = -(v', s')) := by
    intro l v v' s s'
    constructor
    · intro h
      have h1 : a l • v = -(a l • v') := by
        have := congrArg Prod.fst h
        simpa [Prod.neg_mk] using this
      have h2 : Q l * s = -(Q l * s') := by
        have := congrArg Prod.snd h
        simpa [Prod.neg_mk] using this
      have hv : v = -v' := by
        have hh : a l • v = a l • (-v') := by rw [h1, smul_neg]
        funext t
        have hc := congrFun hh t
        simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hc ⊢
        exact mul_left_cancel₀ (ne_of_gt (ha l)) hc
      have hs : s = -s' := by
        have hh : Q l * s = Q l * (-s') := by rw [h2, mul_neg]
        exact mul_left_cancel₀ (ne_of_gt (hQ l)) hh
      rw [hv, hs, Prod.neg_mk]
    · intro h
      have h1 : v = -v' := by
        have := congrArg Prod.fst h
        simpa using this
      have h2 : s = -s' := by
        have := congrArg Prod.snd h
        simpa using this
      rw [Prod.neg_mk, h1, h2, smul_neg, mul_neg]
  have hadm : ∀ l, admissibleRows (M.W l) (M.b l) = admissibleRows (N.W l) (N.b l) := by
    intro l
    unfold admissibleRows
    apply Finset.filter_congr
    intro I hI
    constructor
    · intro hpred i hi j hj hij hN
      exact hpred i hi j hj hij
        ((hkey l (N.W l i) (N.W l j) (N.b l i) (N.b l j)).mpr hN)
    · intro hpred i hi j hj hij hM
      exact hpred i hi j hj hij
        ((hkey l (N.W l i) (N.W l j) (N.b l i) (N.b l j)).mp hM)
  have hrowAbove : ∀ l, M.rowFamAbove l = N.rowFamAbove l := by
    intro l
    by_cases h : l + 1 = L + 1
    · simp [rowFamAbove, h]
    · simp only [rowFamAbove, if_neg h, hadm l]
  have hrowFam : ∀ l, M.rowFam l = N.rowFam l := by
    intro l
    by_cases h : l = 0
    · simp [rowFam, h]
    · simp only [rowFam, dif_neg h, hadm (l - 1)]
  have hsub : ∀ (I : Finset (Fin (N.p (k + 1)))) (J : Finset (Fin (N.p k))),
      subOpNorm (M.W k) I J = a k * subOpNorm (N.W k) I J := by
    intro I J
    show subOpNorm (a k • N.W k) I J = a k * subOpNorm (N.W k) I J
    unfold subOpNorm
    have hpt : ∀ x : Fin (N.p k) → ℝ,
        Real.sqrt (∑ i ∈ I, (Matrix.mulVec (a k • N.W k) x i) ^ 2)
          = a k * Real.sqrt (∑ i ∈ I, (Matrix.mulVec (N.W k) x i) ^ 2) := by
      intro x
      have h1 : Matrix.mulVec (a k • N.W k) x = a k • Matrix.mulVec (N.W k) x :=
        Matrix.smul_mulVec (a k) (N.W k) x
      rw [h1]
      have hsum : (∑ i ∈ I, ((a k • Matrix.mulVec (N.W k) x) i) ^ 2)
          = (a k) ^ 2 * (∑ i ∈ I, (Matrix.mulVec (N.W k) x i) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [hsum]
      have hS : 0 ≤ (∑ i ∈ I, (Matrix.mulVec (N.W k) x i) ^ 2) :=
        Finset.sum_nonneg (fun i _ => sq_nonneg (Matrix.mulVec (N.W k) x i))
      have hx : 0 ≤ (a k) ^ 2 * (∑ i ∈ I, (Matrix.mulVec (N.W k) x i) ^ 2) :=
        mul_nonneg (sq_nonneg (a k)) hS
      have hy : 0 ≤ a k * Real.sqrt (∑ i ∈ I, (Matrix.mulVec (N.W k) x i) ^ 2) :=
        mul_nonneg (le_of_lt (ha k)) (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_iff_eq_sq hx hy).mpr (by rw [mul_pow, Real.sq_sqrt hS])
    set T : Set ℝ :=
      (fun x : Fin (N.p k) → ℝ =>
        Real.sqrt (∑ i ∈ I, (Matrix.mulVec (N.W k) x i) ^ 2)) ''
      {x : Fin (N.p k) → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0} with hT
    have himg : ((fun x : Fin (N.p k) → ℝ =>
        Real.sqrt (∑ i ∈ I, (Matrix.mulVec (a k • N.W k) x i) ^ 2)) ''
      {x : Fin (N.p k) → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0})
        = (fun y => a k * y) '' T := by
      rw [hT, Set.image_image]
      apply Set.image_congr
      intro x _
      simpa only [Function.comp_apply] using hpt x
    rw [himg]
    have h2 := Real.sSup_smul_of_nonneg (le_of_lt (ha k)) T
    simp only [smul_eq_mul] at h2
    rw [← h2]
    congr 1
  have hSset : {c : ℝ | ∃ I ∈ M.rowFamAbove k, ∃ J ∈ M.rowFam k, c = subOpNorm (M.W k) I J}
      = (fun d => a k * d) ''
        {c : ℝ | ∃ I ∈ N.rowFamAbove k, ∃ J ∈ N.rowFam k, c = subOpNorm (N.W k) I J} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨I, hI, J, hJ, hc⟩
      rw [hrowAbove k] at hI
      rw [hrowFam k] at hJ
      exact ⟨subOpNorm (N.W k) I J, ⟨I, hI, J, hJ, rfl⟩, (hsub I J).symm.trans hc.symm⟩
    · rintro ⟨d, ⟨I, hI, J, hJ, hd⟩, hcd⟩
      exact ⟨I, by rwa [hrowAbove k], J, by rwa [hrowFam k], by rw [← hcd, hd, hsub I J]⟩
  show sSup {c : ℝ | ∃ I ∈ M.rowFamAbove k, ∃ J ∈ M.rowFam k, c = subOpNorm (M.W k) I J}
      = a k * sSup {c : ℝ | ∃ I ∈ N.rowFamAbove k, ∃ J ∈ N.rowFam k, c = subOpNorm (N.W k) I J}
  rw [hSset]
  have h3 := Real.sSup_smul_of_nonneg (le_of_lt (ha k))
    {c : ℝ | ∃ I ∈ N.rowFamAbove k, ∃ J ∈ N.rowFam k, c = subOpNorm (N.W k) I J}
  simp only [smul_eq_mul] at h3
  rw [← h3]
  congr 1
  /- @proof-region region.target-node.session.2bd1945196f4e6b2 end -/

end

end Statlib.Imported

