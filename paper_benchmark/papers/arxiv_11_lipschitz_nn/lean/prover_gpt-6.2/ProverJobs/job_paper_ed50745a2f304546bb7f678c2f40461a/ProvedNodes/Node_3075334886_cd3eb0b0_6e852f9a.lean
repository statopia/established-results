import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Vocabulary
import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Base

open scoped BigOperators
open MeasureTheory
open Statlib.Imported
open Statlib.Imported.MaskedTent
open Statlib.Imported.MaskedTent.ReLUNet
open MaskedTent

open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Statlib.Imported
open MaskedTent

set_option autoImplicit false in
theorem scaled_tent_front_cd3eb0b0 : ∀ (d : ℕ) (hd : 2 ≤ d) (c t h : ℝ) (M beta : Fin (d - 1) → ℝ)
    (hS : 0 < Real.sqrt (c ^ 2 + ∑ k : Fin (d - 1), M k ^ 2)),
    let S : ℝ := Real.sqrt (c ^ 2 + ∑ k : Fin (d - 1), M k ^ 2)
    ∃ (U : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ)
      (a : Fin (2 * d + 2) → ℝ)
      (A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ)
      (b : Fin (d + 2) → ℝ),
      (∀ (H : ℝ) (w : Fin d → ℝ), 0 ≤ H → (∀ i : Fin d, 0 ≤ w i) →
        let x : ℝ := w ⟨0, by omega⟩
        let z : Fin (d - 1) → ℝ := fun k => w ⟨k.val + 1, by have hk := k.isLt; omega⟩
        let v : ℝ := tentProfile c t h x - ∑ k : Fin (d - 1), M k * relu (beta k - z k)
        let hinge : Fin (2 * d + 2) → ℝ := fun i =>
          relu (Matrix.mulVec U (Fin.cons H w) i + a i)
        Matrix.mulVec A hinge + b = Fin.cons H (Fin.cons v w)) ∧
      (∀ J : Finset (Fin (2 * d + 2)),
        (∀ i j : Fin (2 * d + 2), i ∈ J → j ∈ J → i ≠ j →
          (U i, a i) ≠ (-U j, -a j)) →
        (∀ xi : Fin (d + 1) → ℝ,
          (∑ i ∈ J, (Matrix.mulVec U xi i) ^ 2) ≤
            (1 + S ^ 2) * (∑ j : Fin (d + 1), xi j ^ 2)) ∧
        (∀ eta : Fin (2 * d + 2) → ℝ, (∀ j : Fin (2 * d + 2), j ∉ J → eta j = 0) →
          (∑ i : Fin (d + 2), (Matrix.mulVec A eta i) ^ 2) ≤
            (∑ j : Fin (2 * d + 2), eta j ^ 2))) := by
  /- @proof-region region.target-node.session.7a42e59fa51bbffb begin -/
  classical
  intro d hd c t h M beta hS
  dsimp only
  let S := Real.sqrt (c ^ 2 + ∑ k, M k ^ 2)
  change 0 < S at hS
  have hS2 : S ^ 2 = c ^ 2 + ∑ k, M k ^ 2 := by
    apply Real.sq_sqrt
    positivity
  let T := Fin 2 ⊕ Fin (d - 1)
  let I := Fin (d + 1) ⊕ T
  let e : I ≃ Fin (2 * d + 2) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by omega))
  let copy (j : Fin (d + 1)) := e (Sum.inl j)
  let gate (l : T) := e (Sum.inr l)
  let x0 : Fin d := ⟨0, by omega⟩
  let z0 (k : Fin (d - 1)) : Fin d := ⟨k.val + 1, by have := k.isLt; omega⟩
  let p : T := Sum.inl 0
  let q : T := Sum.inl 1
  let src : T → Fin (d + 1) := Sum.elim (fun _ => x0.succ) (fun k => (z0 k).succ)
  let scale : T → ℝ := Sum.elim (fun i => if i = 0 then S else -S) (fun _ => -S)
  let bias : T → ℝ := Sum.elim (fun i => if i = 0 then -(S*t) else S*t) (fun k => S*beta k)
  let weight : T → ℝ := Sum.elim (fun _ => -c/S) (fun k => -M k/S)
  let oneRow (j : Fin (d + 1)) (s : ℝ) (k : Fin (d + 1)) := if j = k then s else 0
  let row : I → Fin (d + 1) → ℝ := Sum.elim (fun j => oneRow j 1) (fun l => oneRow (src l) (scale l))
  let U : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i => row (e.symm i)
  let a : Fin (2 * d + 2) → ℝ := fun i => Sum.elim (fun _ => 0) bias (e.symm i)
  let co (j : Fin (d + 1)) (i : Fin (2 * d + 2)) : ℝ := if copy j = i then 1 else 0
  let valRow (i : Fin (2 * d + 2)) : ℝ := Sum.elim (fun _ => 0) weight (e.symm i)
  let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ :=
    Fin.cons (co 0) (Fin.cons valRow (fun j : Fin d => co j.succ))
  let b : Fin (d + 2) → ℝ := Fin.cons 0 (Fin.cons (c*h/2) (fun _ : Fin d => 0))
  have splitI (f : Fin (2 * d + 2) → ℝ) :
      ∑ i, f i = (∑ j, f (copy j)) + ∑ l, f (gate l) := by
    rw [← e.sum_comp f]
    exact Fintype.sum_sum_type (fun i => f (e i))
  have splitT (f : T → ℝ) : ∑ l, f l = f p + f q + ∑ k, f (Sum.inr k) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  have oneEval (j : Fin (d + 1)) (s : ℝ) (xi : Fin (d + 1) → ℝ) :
      (∑ k, oneRow j s k * xi k) = s * xi j := by
    simpa only [oneRow, ite_mul, zero_mul] using Fintype.sum_ite_eq j (fun k => s * xi k)
  have uCopy (xi : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
      U.mulVec xi (copy j) = xi j := by
    simpa only [Matrix.mulVec, dotProduct, U, copy, Equiv.symm_apply_apply, row, Sum.elim_inl, one_mul] using
      oneEval j 1 xi
  have uGate (xi : Fin (d + 1) → ℝ) (l : T) :
      U.mulVec xi (gate l) = scale l * xi (src l) := by
    simpa only [Matrix.mulVec, dotProduct, U, gate, Equiv.symm_apply_apply, row, Sum.elim_inr] using
      oneEval (src l) (scale l) xi
  have aCopy (j : Fin (d + 1)) : a (copy j) = 0 := by simp [a, copy]
  have aGate (l : T) : a (gate l) = bias l := by simp [a, gate]
  have coEval (eta : Fin (2 * d + 2) → ℝ) (j : Fin (d + 1)) :
      (∑ i, co j i * eta i) = eta (copy j) := by
    simpa only [co, ite_mul, zero_mul, one_mul] using Fintype.sum_ite_eq (copy j) eta
  have valEval (eta : Fin (2 * d + 2) → ℝ) :
      (∑ i, valRow i * eta i) = ∑ l, weight l * eta (gate l) := by
    rw [splitI]
    simp [valRow, copy, gate]
  have outH (eta : Fin (2 * d + 2) → ℝ) : A.mulVec eta 0 = eta (copy 0) := by
    simpa only [Matrix.mulVec, dotProduct, A, Fin.cons_zero] using coEval eta 0
  have outV (eta : Fin (2 * d + 2) → ℝ) : A.mulVec eta (0 : Fin (d + 1)).succ = ∑ l, weight l * eta (gate l) := by
    simpa only [Matrix.mulVec, dotProduct, A, Fin.cons_succ, Fin.cons_zero] using valEval eta
  have outW (eta : Fin (2 * d + 2) → ℝ) (j : Fin d) :
      A.mulVec eta j.succ.succ = eta (copy j.succ) := by
    simpa only [Matrix.mulVec, dotProduct, A, Fin.cons_succ] using coEval eta j.succ
  refine ⟨U, a, A, b, ?_, ?_⟩
  · intro H w hH hw
    let X : Fin (d + 1) → ℝ := Fin.cons H w
    let eta := fun i => relu (U.mulVec X i + a i)
    change A.mulVec eta + b = Fin.cons H (Fin.cons
      (tentProfile c t h (w x0) - ∑ k, M k * relu (beta k - w (z0 k))) w)
    have sh (r : ℝ) : relu (S * r) = S * relu r := by
      by_cases hr : 0 ≤ r
      · simp [relu, max_eq_left hr, max_eq_left (mul_nonneg hS.le hr)]
      · have hr' := le_of_not_ge hr
        simp [relu, max_eq_right hr', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hS.le hr')]
    have hc (j : Fin (d + 1)) : eta (copy j) = X j := by
      have hn : 0 ≤ X j := by
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa [X] using hH
        · simpa [X] using hw k
      simp [eta, uCopy, aCopy, relu, max_eq_left hn]
    have hp : eta (gate p) = S * relu (w x0 - t) := by
      simp only [eta, uGate, aGate, src, scale, bias, p, Sum.elim_inl, if_true, X, Fin.cons_succ]
      rw [← sh]
      congr 1
      ring
    have hq : eta (gate q) = S * relu (t - w x0) := by
      simp only [eta, uGate, aGate, src, scale, bias, q, Sum.elim_inl, X, Fin.cons_succ]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [if_neg h10, if_neg h10, ← sh]
      congr 1
      ring
    have hm (k : Fin (d - 1)) : eta (gate (Sum.inr k)) = S * relu (beta k - w (z0 k)) := by
      simp only [eta, uGate, aGate, src, scale, bias, Sum.elim_inr, X, Fin.cons_succ]
      rw [← sh]
      congr 1
      ring
    have cancel (r y : ℝ) : (-r / S) * (S * y) = -r * y := by
      field_simp [hS.ne']
    have masks : (∑ k, weight (Sum.inr k) * eta (gate (Sum.inr k))) =
        -(∑ k, M k * relu (beta k - w (z0 k))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hm]
      change (-M k / S) * (S * relu _) = _
      rw [cancel, neg_mul]
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · change A.mulVec eta 0 + b 0 = H
      rw [outH, hc]
      simp [X, b]
    · change A.mulVec eta (0 : Fin (d + 1)).succ + c*h/2 = _
      rw [outV, splitT, hp, hq, masks]
      change (-c/S) * (S * relu (w x0 - t)) + (-c/S) * (S * relu (t - w x0)) + _ + _ = _
      rw [cancel, cancel]
      simp only [Fin.cons_succ, Fin.cons_zero, tentProfile]
      ring
    · change A.mulVec eta k.succ.succ + b k.succ.succ = _
      rw [outW, hc]
      simp [X, b]
  · intro J hJ
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have pNeq : gate p ≠ gate q := by
      intro hh
      have hh' : (Sum.inr (Sum.inl (0 : Fin 2)) : I) = Sum.inr (Sum.inl 1) := e.injective hh
      injection hh' with hh''
      injection hh'' with hh'''
      exact h10 hh'''.symm
    have opp : (U (gate p), a (gate p)) = (-U (gate q), -a (gate q)) := by
      apply Prod.ext
      · funext j
        simp only [U, gate, Equiv.symm_apply_apply, row, Sum.elim_inr, p, q, src,
          Sum.elim_inl, scale, if_true, if_neg h10, Pi.neg_apply, oneRow]
        split_ifs <;> simp
      · rw [aGate, aGate]
        simp [p, q, bias, h10]
    have excl : ¬ (gate p ∈ J ∧ gate q ∈ J) :=
      fun hh => hJ (gate p) (gate q) hh.1 hh.2 pNeq opp
    let keep (i : Fin (2 * d + 2)) (r : ℝ) : ℝ := if i ∈ J then r else 0
    have keepLe (i : Fin (2 * d + 2)) (r : ℝ) (hr : 0 ≤ r) : keep i r ≤ r := by
      by_cases hi : i ∈ J <;> simp [keep, hi, hr]
    have tentLe (r : ℝ) (hr : 0 ≤ r) : keep (gate p) r + keep (gate q) r ≤ r := by
      by_cases hp : gate p ∈ J
      · have hq : gate q ∉ J := fun hq => excl ⟨hp, hq⟩
        simp [keep, hp, hq]
      · simpa only [keep, if_neg hp, zero_add] using keepLe (gate q) r hr
    have sumKeep (f : Fin (2 * d + 2) → ℝ) : ∑ i ∈ J, f i = ∑ i, keep i (f i) := by
      have he : (Finset.univ.filter fun i => i ∈ J) = J := by ext i; simp
      rw [← Finset.sum_filter, he]
    have splitZ (f : Fin d → ℝ) : ∑ j, f j = f x0 + ∑ k, f (z0 k) := by
      let ez : Fin (d - 1 + 1) ≃ Fin d := finCongr (by omega)
      rw [← ez.sum_comp f, Fin.sum_univ_succ]
      rfl
    constructor
    · intro xi
      have tp : (U.mulVec xi (gate p)) ^ 2 = S ^ 2 * xi x0.succ ^ 2 := by
        rw [uGate]
        simp only [p, src, scale, Sum.elim_inl, if_true, mul_pow]
      have tq : (U.mulVec xi (gate q)) ^ 2 = S ^ 2 * xi x0.succ ^ 2 := by
        rw [uGate]
        simp only [q, src, scale, Sum.elim_inl, if_neg h10, mul_pow, neg_sq]
      have tm (k : Fin (d - 1)) : (U.mulVec xi (gate (Sum.inr k))) ^ 2 =
          S ^ 2 * xi (z0 k).succ ^ 2 := by
        rw [uGate]
        simp only [src, scale, Sum.elim_inr, mul_pow, neg_sq]
      have gateLe : (∑ l, keep (gate l) ((U.mulVec xi (gate l)) ^ 2)) ≤
          S ^ 2 * (∑ j : Fin d, xi j.succ ^ 2) := by
        rw [splitT, tp, tq, splitZ, mul_add, Finset.mul_sum]
        apply add_le_add (tentLe _ (by positivity))
        apply Finset.sum_le_sum
        intro k _
        rw [tm]
        exact keepLe _ _ (by positivity)
      rw [sumKeep, splitI]
      calc
        _ ≤ (∑ j, xi j ^ 2) + S ^ 2 * (∑ j : Fin d, xi j.succ ^ 2) := by
          apply add_le_add _ gateLe
          apply Finset.sum_le_sum
          intro j _
          rw [uCopy]
          exact keepLe _ _ (sq_nonneg _)
        _ ≤ (1 + S ^ 2) * (∑ j, xi j ^ 2) := by
          rw [Fin.sum_univ_succ (fun j => xi j ^ 2)]
          nlinarith [mul_nonneg (sq_nonneg S) (sq_nonneg (xi 0))]
    · intro eta heta
      let wt (l : T) := keep (gate l) (weight l)
      have wtSq (l : T) : wt l ^ 2 = keep (gate l) (weight l ^ 2) := by
        by_cases hl : gate l ∈ J <;> simp [wt, keep, hl]
      have wtEval (l : T) : weight l * eta (gate l) = wt l * eta (gate l) := by
        by_cases hl : gate l ∈ J
        · simp [wt, keep, hl]
        · simp [heta _ hl]
      have weightSq (r : ℝ) : (-r / S) ^ 2 = r ^ 2 / S ^ 2 := by
        rw [div_pow, neg_sq]
      have wtLe : (∑ l, wt l ^ 2) ≤ 1 := by
        simp only [wtSq]
        rw [splitT]
        change keep (gate p) ((-c/S)^2) + keep (gate q) ((-c/S)^2) +
          (∑ k, keep (gate (Sum.inr k)) ((-M k/S)^2)) ≤ 1
        calc
          _ ≤ (-c/S)^2 + ∑ k, (-M k/S)^2 := by
            apply add_le_add (tentLe _ (sq_nonneg _))
            exact Finset.sum_le_sum (fun k _ => keepLe _ _ (sq_nonneg _))
          _ = 1 := by
            simp only [weightSq]
            rw [← Finset.sum_div, ← add_div, ← hS2, div_self (pow_ne_zero _ hS.ne')]
      have vLe : (A.mulVec eta (0 : Fin (d + 1)).succ) ^ 2 ≤ ∑ l, eta (gate l) ^ 2 := by
        rw [outV]
        simp only [wtEval]
        calc
          _ ≤ (∑ l, wt l ^ 2) * ∑ l, eta (gate l) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ wt (fun l => eta (gate l))
          _ ≤ _ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right wtLe
              (Finset.sum_nonneg (fun l _ => sq_nonneg (eta (gate l))))
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, splitI]
      simp only [outH, outW]
      rw [Fin.sum_univ_succ (fun j => eta (copy j) ^ 2)]
      linarith only [vLe]
  /- @proof-region region.target-node.session.7a42e59fa51bbffb end -/

end Statlib.Imported

end
