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
theorem statopia_math_node_878591599_60407021 : ∀ (m n : ℕ) (M : Matrix (Fin (3 * m)) (Fin (3 * n)) ℝ)
    (I : Finset (Fin (3 * m))) (J : Finset (Fin (3 * n))) (L : ℝ)
    (hL : 0 ≤ L)
    (hblock : ∀ (i : Fin (3 * m)) (j : Fin (3 * n)),
      (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 → M i j = 0)
    (hdiag : ∀ c : Fin 3,
      ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (fun (a : ↥((I.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image
              (fun i => (finProdFinEquiv.symm i).2)))
             (b : ↥((J.filter (fun j => (finProdFinEquiv.symm j).1 = c)).image
              (fun j => (finProdFinEquiv.symm j).2))) =>
          M (finProdFinEquiv (c, a)) (finProdFinEquiv (c, b)))‖ ≤ L),
    ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (fun (a : ↥I) (b : ↥J) => M a b)‖ ≤ L := by
  /- @proof-region region.target-node.session.1678aa73152b2a38 begin -/
  classical
  intro m n M I J L hL hblock hdiag
  let Jc : Fin 3 → Finset (Fin n) := fun c =>
    (J.filter (fun j => (finProdFinEquiv.symm j).1 = c)).image (fun j => (finProdFinEquiv.symm j).2)
  let Ic : Fin 3 → Finset (Fin m) := fun c =>
    (I.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image (fun i => (finProdFinEquiv.symm i).2)
  have mem_gen : ∀ (k : ℕ) (S : Finset (Fin (3 * k))) (c : Fin 3) (p : Fin k),
      p ∈ (S.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image (fun i => (finProdFinEquiv.symm i).2)
        ↔ finProdFinEquiv (c, p) ∈ S := by
    intro k S c p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hjp⟩
      rw [Finset.mem_filter] at hj
      have key : (c, p) = finProdFinEquiv.symm j := Prod.ext hj.2.symm hjp.symm
      rw [key, Equiv.apply_symm_apply]
      exact hj.1
    · intro hp
      exact ⟨finProdFinEquiv (c, p), by
        rw [Finset.mem_filter]
        exact ⟨hp, by rw [Equiv.symm_apply_apply]⟩, by rw [Equiv.symm_apply_apply]⟩
  have fiber_gen : ∀ (k : ℕ) (S : Finset (Fin (3 * k))) (F : ↥S → ℝ) (c : Fin 3),
      ∑ a' : ↥((S.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image (fun i => (finProdFinEquiv.symm i).2)),
        F ⟨finProdFinEquiv (c, a'.1), (mem_gen k S c a'.1).mp a'.2⟩
        = ((Finset.univ : Finset ↥S).filter (fun b => (finProdFinEquiv.symm b.1).1 = c)).sum F := by
    intro k S F c
    refine Finset.sum_bij (fun a' => fun _ =>
      (⟨finProdFinEquiv (c, a'.1), (mem_gen k S c a'.1).mp a'.2⟩ : ↥S)) ?_ ?_ ?_ ?_
    · intro a' _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Equiv.symm_apply_apply]
    · intro a1 _ a2 _ h
      apply Subtype.ext
      have h1 : (c, a1.1) = (c, a2.1) :=
        finProdFinEquiv.injective (by simpa using congrArg Subtype.val h)
      exact ((Prod.mk.injEq c a1.1 c a2.1).mp h1).2
    · intro b hb
      have hbc : (finProdFinEquiv.symm b.1).1 = c := by simpa using hb
      refine ⟨⟨(finProdFinEquiv.symm b.1).2, (mem_gen k S c _).mpr ?_⟩, Finset.mem_univ _, ?_⟩
      · show finProdFinEquiv (c, (finProdFinEquiv.symm b.1).2) ∈ S
        rw [show (c, (finProdFinEquiv.symm b.1).2) = finProdFinEquiv.symm b.1 from Prod.ext hbc.symm rfl,
          Equiv.apply_symm_apply]
        exact b.2
      · apply Subtype.ext
        show finProdFinEquiv (c, (finProdFinEquiv.symm b.1).2) = b.1
        rw [show (c, (finProdFinEquiv.symm b.1).2) = finProdFinEquiv.symm b.1 from Prod.ext hbc.symm rfl,
          Equiv.apply_symm_apply]
    · intro a' _
      rfl
  have split_gen : ∀ (k : ℕ) (S : Finset (Fin (3 * k))) (F : ↥S → ℝ),
      ∑ b : ↥S, F b
        = ∑ c : Fin 3, ∑ a' : ↥((S.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image (fun i => (finProdFinEquiv.symm i).2)),
            F ⟨finProdFinEquiv (c, a'.1), (mem_gen k S c a'.1).mp a'.2⟩ := by
    intro k S F
    rw [(Finset.sum_fiberwise (Finset.univ : Finset ↥S)
      (fun b : ↥S => (finProdFinEquiv.symm b.1).1) F).symm]
    exact Finset.sum_congr rfl (fun c _ => (fiber_gen k S F c).symm)
  have sum_split_J : ∀ (F : ↥J → ℝ), ∑ b : ↥J, F b
      = ∑ c : Fin 3, ∑ a' : ↥(Jc c), F ⟨finProdFinEquiv (c, a'.1), (mem_gen n J c a'.1).mp a'.2⟩ :=
    fun F => split_gen n J F
  have sum_split_I : ∀ (F : ↥I → ℝ), ∑ b : ↥I, F b
      = ∑ c : Fin 3, ∑ a' : ↥(Ic c), F ⟨finProdFinEquiv (c, a'.1), (mem_gen m I c a'.1).mp a'.2⟩ :=
    fun F => split_gen m I F
  let T : EuclideanSpace ℝ ↥J →L[ℝ] EuclideanSpace ℝ ↥I :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (fun (a : ↥I) (b : ↥J) => M a b)
  change ‖T‖ ≤ L
  refine ContinuousLinearMap.opNorm_le_bound (f := T) (M := L) hL ?_
  intro x
  have hTapply : ∀ (i : ↥I), (T x).ofLp i = ∑ b : ↥J, M i b * x.ofLp b := by
    intro i
    have hb : T x = (Matrix.toEuclideanLin (fun (a : ↥I) (b : ↥J) => M a b)) x := rfl
    rw [hb, Matrix.ofLp_toEuclideanLin_apply]
    rfl
  let xc : (c : Fin 3) → EuclideanSpace ℝ ↥(Jc c) := fun c =>
    WithLp.toLp 2 (fun a' : ↥(Jc c) =>
      x.ofLp ⟨finProdFinEquiv (c, a'.1), (mem_gen n J c a'.1).mp a'.2⟩)
  have hx_norm : ‖x‖ ^ 2 = ∑ c : Fin 3, ‖xc c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_split_J (fun b => ‖x.ofLp b‖ ^ 2)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [EuclideanSpace.norm_sq_eq]
  let Tc : (c : Fin 3) → EuclideanSpace ℝ ↥(Jc c) →L[ℝ] EuclideanSpace ℝ ↥(Ic c) := fun c =>
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (fun (a : ↥(Ic c)) (b : ↥(Jc c)) => M (finProdFinEquiv (c, ↑a)) (finProdFinEquiv (c, ↑b)))
  have hTc : ∀ c : Fin 3, ‖Tc c‖ ≤ L := fun c => hdiag c
  have hTx_norm : ‖T x‖ ^ 2 = ∑ c : Fin 3, ‖Tc c (xc c)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_split_I (fun a => ‖(T x).ofLp a‖ ^ 2)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    have h1 : (T x).ofLp ⟨finProdFinEquiv (c, a'.1), (mem_gen m I c a'.1).mp a'.2⟩
        = ∑ b : ↥J, M (finProdFinEquiv (c, a'.1)) b * x.ofLp b := by
      rw [hTapply]
    have h2 : (Tc c (xc c)).ofLp a'
        = ∑ b' : ↥(Jc c),
            M (finProdFinEquiv (c, a'.1)) (finProdFinEquiv (c, b'.1)) * (xc c).ofLp b' := by
      have hb : Tc c (xc c) = (Matrix.toEuclideanLin (fun (a : ↥(Ic c)) (b : ↥(Jc c)) =>
          M (finProdFinEquiv (c, ↑a)) (finProdFinEquiv (c, ↑b)))) (xc c) := rfl
      rw [hb, Matrix.ofLp_toEuclideanLin_apply]
      rfl
    have Hsum : (∑ b : ↥J, M (finProdFinEquiv (c, a'.1)) b * x.ofLp b)
        = (∑ b' : ↥(Jc c),
            M (finProdFinEquiv (c, a'.1)) (finProdFinEquiv (c, b'.1)) * (xc c).ofLp b') := by
      have hsub : (∑ b : ↥J, M (finProdFinEquiv (c, a'.1)) b * x.ofLp b)
          = ∑ b ∈ (Finset.univ : Finset ↥J).filter (fun b => (finProdFinEquiv.symm b.1).1 = c),
              M (finProdFinEquiv (c, a'.1)) b * x.ofLp b := by
        refine (Finset.sum_subset (fun x _ => Finset.mem_univ x) ?_).symm
        intro b _ hb
        have hbc : (finProdFinEquiv.symm b.1).1 ≠ c :=
          fun hc => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hzero : M (finProdFinEquiv (c, a'.1)) ↑b = 0 := by
          apply hblock
          rw [show (finProdFinEquiv.symm (finProdFinEquiv (c, a'.1))).1 = c from by
            rw [Equiv.symm_apply_apply]]
          exact fun h => hbc h.symm
        rw [hzero, zero_mul]
      rw [hsub, ← fiber_gen n J (fun b => M (finProdFinEquiv (c, a'.1)) b * x.ofLp b) c]
    rw [h1, h2, Hsum]
  have hSumBound : ∑ c : Fin 3, ‖Tc c (xc c)‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
    calc ∑ c : Fin 3, ‖Tc c (xc c)‖ ^ 2
        ≤ ∑ c : Fin 3, (L * ‖xc c‖) ^ 2 := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          have hb1 : ‖Tc c (xc c)‖ ≤ L * ‖xc c‖ :=
            le_trans (ContinuousLinearMap.le_opNorm (Tc c) (xc c))
              (mul_le_mul_of_nonneg_right (hTc c) (norm_nonneg (xc c)))
          rw [pow_two, pow_two]
          exact mul_self_le_mul_self (norm_nonneg (Tc c (xc c))) hb1
      _ = L ^ 2 * ∑ c : Fin 3, ‖xc c‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [mul_pow]
      _ = (L * ‖x‖) ^ 2 := by
          rw [← hx_norm, ← mul_pow]
  have hmain : ‖T x‖ ^ 2 ≤ (L * ‖x‖) ^ 2 := by
    rw [hTx_norm]
    exact hSumBound
  calc ‖T x‖ = Real.sqrt (‖T x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (T x))).symm
    _ ≤ Real.sqrt ((L * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hmain
    _ = L * ‖x‖ := Real.sqrt_sq (mul_nonneg hL (norm_nonneg x))
  /- @proof-region region.target-node.session.1678aa73152b2a38 end -/

end Statlib.Imported

