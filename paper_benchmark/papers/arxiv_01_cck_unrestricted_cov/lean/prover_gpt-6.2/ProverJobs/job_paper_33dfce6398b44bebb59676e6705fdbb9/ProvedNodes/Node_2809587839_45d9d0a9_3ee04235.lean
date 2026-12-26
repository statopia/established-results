import Lean
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Vocabulary
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Base
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.ProvedNodes.Node_2430257885_0a6f2775_0d934ce7

namespace PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem unique_cube_bound_45d9d0a9 : ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (B : Fin m → Fin n → ℝ) (a : Fin m → ℝ)
    (sigmaSq b : ℝ) (hSigma : 0 < sigmaSq) (hb : 0 < b)
    (hLower : ∀ alpha : Fin m, sigmaSq ≤ ∑ i : Fin n, (B alpha i) ^ 2)
    (hCoord : ∀ (alpha : Fin m) (i : Fin n), |B alpha i| ≤ b),
    let s : (Fin n → Bool) → Fin n → ℝ :=
      fun x i => 2 * (if x i then (1 : ℝ) else 0) - 1
    let avg : ((Fin n → Bool) → ℝ) → ℝ :=
      fun G => (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * ∑ x : Fin n → Bool, G x
    let L : Fin m → (Fin n → Bool) → ℝ :=
      fun alpha x => ∑ i : Fin n, B alpha i * s x i
    let F : (Fin n → Bool) → ℝ := fun x => ⨆ alpha : Fin m, (L alpha x - a alpha)
    let Z : (Fin n → Bool) → ℝ := fun x => max 0 (⨆ alpha : Fin m, L alpha x)
    ∀ (hUnique : ∀ x : Fin n → Bool, ∃ alpha : Fin m, ∀ beta : Fin m,
        beta ≠ alpha → L beta x - a beta < L alpha x - a alpha)
      (t h : ℝ) (hh : 0 ≤ h),
      sigmaSq * avg (fun x => if t ≤ F x ∧ F x ≤ t + h then 1 else 0) ≤
        (h + 8 * b) * avg Z := by
  /- @proof-region region.target-node.session.ef8d543c259a1d88 begin -/
  classical
  intro n m hn hm B a sigmaSq b hSigma hb hLower hCoord s avg L F Z hUnique t h hh
  choose active hAct using hUnique
  let X := Fin n → Bool
  let H := h + 8 * b
  let psi : ℝ → ℝ := fun y => min 1 (max 0 ((y - (t - 6 * b)) / H))
  let I : ℝ → ℝ := fun y => if t ≤ y ∧ y ≤ t + h then 1 else 0
  let U : Fin n → X → ℝ := fun i x => psi (F x) * B (active x) i * s x i
  let W : Fin n → X → ℝ := fun i x => I (F x) * (B (active x) i) ^ 2
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hPsi0 (y : ℝ) : 0 ≤ psi y := by
    dsimp [psi]
    exact le_min (by norm_num) (by positivity)
  have hPsi1 (y : ℝ) : psi y ≤ 1 := by
    dsimp [psi]
    exact min_le_left _ _
  have hSignP (x : X) (i : Fin n) (hx : x i = true) : s x i = 1 := by
    dsimp [s]
    norm_num [hx]
  have hSignM (x : X) (i : Fin n) (hx : x i = false) : s x i = -1 := by
    dsimp [s]
    norm_num [hx]
  have hEdge (i : Fin n) (xp xm : X) (hp : xp i = true) (hm' : xm i = false)
      (hsame : ∀ j : Fin n, j ≠ i → xp j = xm j) :
      W i xp + W i xm ≤ H * (U i xp + U i xm) := by
    let p : Fin m → ℝ := fun alpha => B alpha i
    let q : Fin m → ℝ := fun alpha =>
      (∑ j ∈ Finset.univ.erase i, B alpha j * s xp j) - a alpha
    have hsp := hSignP xp i hp
    have hsm := hSignM xm i hm'
    have hBranch (x : X) (heq : ∀ j : Fin n, j ≠ i → x j = xp j) (alpha : Fin m) :
        p alpha * s x i + q alpha = L alpha x - a alpha := by
      have hErase : (∑ j ∈ Finset.univ.erase i, B alpha j * s xp j) =
          ∑ j ∈ Finset.univ.erase i, B alpha j * s x j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := heq j (Finset.mem_erase.mp hj).1
        have hs : s x j = s xp j := by simp only [s, hj']
        rw [hs]
      have hSplit := Finset.sum_erase_add Finset.univ (fun j => B alpha j * s x j)
        (Finset.mem_univ i)
      change B alpha i * s x i + ((∑ j ∈ Finset.univ.erase i, B alpha j * s xp j) - a alpha) =
        (∑ j, B alpha j * s x j) - a alpha
      rw [hErase, ← hSplit]
      ring
    have hBP (alpha : Fin m) : p alpha * 1 + q alpha = L alpha xp - a alpha := by
      simpa only [hsp] using hBranch xp (fun _ _ => rfl) alpha
    have hBM (alpha : Fin m) : p alpha * (-1) + q alpha = L alpha xm - a alpha := by
      simpa only [hsm] using hBranch xm (fun j hj => (hsame j hj).symm) alpha
    have hMP (beta : Fin m) (hne : beta ≠ active xp) :
        p beta * 1 + q beta < p (active xp) * 1 + q (active xp) := by
      rw [hBP, hBP]
      exact hAct xp beta hne
    have hMM (beta : Fin m) (hne : beta ≠ active xm) :
        p beta * (-1) + q beta < p (active xm) * (-1) + q (active xm) := by
      rw [hBM, hBM]
      exact hAct xm beta hne
    have he := padded_ramp_edge_0a6f2775 m hm p q b hb (fun alpha => hCoord alpha i)
      (active xm) (active xp) hMM hMP t h hh
    let f : ℝ → ℝ := fun u => ⨆ alpha : Fin m, (p alpha * u + q alpha)
    have hFP : f 1 = F xp := by simp only [f, F, hBP]
    have hFM : f (-1) = F xm := by simp only [f, F, hBM]
    change (I (f 1) * p (active xp) ^ 2 + I (f (-1)) * p (active xm) ^ 2) / 2 ≤
      H * ((psi (f 1) * p (active xp) - psi (f (-1)) * p (active xm)) / 2) at he
    rw [hFP, hFM, ← mul_div_assoc] at he
    have he' := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp he
    simpa only [W, U, p, hsp, hsm, mul_one, mul_neg_one, sub_eq_add_neg] using he'
  let flip (i : Fin n) (x : X) : X := fun j => if j = i then !(x j) else x j
  have hFlip (i : Fin n) (x : X) : flip i (flip i x) = x := by
    funext j
    by_cases hj : j = i <;> simp [flip, hj]
  let perm (i : Fin n) : X ≃ X :=
    { toFun := flip i, invFun := flip i, left_inv := hFlip i, right_inv := hFlip i }
  have hPair (i : Fin n) (x : X) :
      W i x + W i (flip i x) ≤ H * (U i x + U i (flip i x)) := by
    cases hx : x i with
    | false =>
      have hp : flip i x i = true := by simp [flip, hx]
      have he := hEdge i (flip i x) x hp hx (fun j hj => by simp [flip, hj])
      simpa only [add_comm] using he
    | true =>
      have hm' : flip i x i = false := by simp [flip, hx]
      exact hEdge i x (flip i x) hx hm' (fun j hj => by simp [flip, hj])
  have hSumCoord (i : Fin n) : (∑ x : X, W i x) ≤ H * ∑ x : X, U i x := by
    have hSW : (∑ x : X, W i (flip i x)) = ∑ x : X, W i x :=
      (perm i).sum_comp (W i)
    have hSU : (∑ x : X, U i (flip i x)) = ∑ x : X, U i x :=
      (perm i).sum_comp (U i)
    have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) => hPair i x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hSW, hSU] at hs
    linarith only [hs]
  have hSumAll : (∑ x : X, ∑ i : Fin n, W i x) ≤ H * ∑ x : X, ∑ i : Fin n, U i x := by
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hSumCoord i)
    rw [← Finset.mul_sum] at hs
    rw [Finset.sum_comm (f := fun x i => W i x), Finset.sum_comm (f := fun x i => U i x)]
    exact hs
  have hW (x : X) : sigmaSq * I (F x) ≤ ∑ i : Fin n, W i x := by
    by_cases hx : t ≤ F x ∧ F x ≤ t + h
    · simpa only [W, I, if_pos hx, mul_one, one_mul] using hLower (active x)
    · simp [W, I, hx]
  have hU (x : X) : (∑ i : Fin n, U i x) ≤ Z x := by
    have hEq : (∑ i : Fin n, U i x) = psi (F x) * L (active x) x := by
      change (∑ i : Fin n, psi (F x) * B (active x) i * s x i) =
        psi (F x) * ∑ i : Fin n, B (active x) i * s x i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hEq]
    by_cases hx : L (active x) x ≤ 0
    · have h0 : 0 ≤ Z x := by dsimp [Z]; positivity
      exact (mul_nonpos_of_nonneg_of_nonpos (hPsi0 _) hx).trans h0
    · have hLe : L (active x) x ≤ ⨆ alpha : Fin m, L alpha x :=
        le_ciSup (Finite.bddAbove_range (fun alpha : Fin m => L alpha x)) (active x)
      calc
        psi (F x) * L (active x) x ≤ 1 * L (active x) x :=
          mul_le_mul_of_nonneg_right (hPsi1 _) (le_of_lt (lt_of_not_ge hx))
        _ = L (active x) x := by ring
        _ ≤ Z x := by
          change L (active x) x ≤ max 0 (⨆ alpha : Fin m, L alpha x)
          exact hLe.trans (by exact le_sup_right)
  have hTotal : sigmaSq * (∑ x : X, I (F x)) ≤ H * ∑ x : X, Z x := by
    calc
      sigmaSq * (∑ x : X, I (F x)) ≤ ∑ x : X, ∑ i : Fin n, W i x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun x _ => hW x)
      _ ≤ H * ∑ x : X, ∑ i : Fin n, U i x := hSumAll
      _ ≤ H * ∑ x : X, Z x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hU x)) hH
  let K : ℝ := (Fintype.card X : ℝ)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change sigmaSq * (K * ∑ x : X, I (F x)) ≤ H * (K * ∑ x : X, Z x)
  calc
    sigmaSq * (K * ∑ x : X, I (F x)) = K * (sigmaSq * ∑ x : X, I (F x)) := by ring
    _ ≤ K * (H * ∑ x : X, Z x) := mul_le_mul_of_nonneg_left hTotal hK
    _ = H * (K * ∑ x : X, Z x) := by ring
  /- @proof-region region.target-node.session.ef8d543c259a1d88 end -/

end Statlib.Imported

