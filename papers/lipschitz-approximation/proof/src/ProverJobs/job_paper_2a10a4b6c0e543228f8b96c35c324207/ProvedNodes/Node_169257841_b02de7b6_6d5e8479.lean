import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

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
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported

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
theorem statopia_math_node_169257841_b02de7b6 : ∀ (d Wmax D : ℕ) (p q : ℕ → ℕ)
    (h0 : p 0 = d) (hout : p (D + 1) = 1)
    (hq0 : q 0 = d) (hql : q (D + 1) = 1)
    (hqpos : ∀ n, n ≤ D + 1 → 0 < q n)
    (hqle : ∀ n, n ≤ D + 1 → q n ≤ Wmax)
    (hpq : ∀ n, n ≤ D + 1 → p n ≤ q n)
    (Theta : SSNP.Representation D p)
    (x : Fin d → ℝ),
      (LNN.FNNRep.toFun
          ({ p := q
             hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
             hp_zero := hq0
             hp_last := hql
             W := fun n (i : Fin (q (n + 1))) (j : Fin (q n)) =>
               if hn : n < D + 1 then
                 (if hi : (i : ℕ) < p (n + 1) then
                   (if hj : (j : ℕ) < p n then
                     Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩
                    else 0)
                  else 0)
                else 0
             b := fun n (i : Fin (q (n + 1))) =>
               if hn : n < D + 1 then
                 (if hi : (i : ℕ) < p (n + 1) then
                   Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩
                  else 0)
                else 0 } : LNN.FNNRep d D)) x =
        SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0) := by
  /- @proof-region region.target-node.session.7c0d97435445029b begin -/
  intro d Wmax D p q h0 hout hq0 hql hqpos hqle hpq Theta x
  let R : LNN.FNNRep d D :=
    { p := q
      hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
      hp_zero := hq0
      hp_last := hql
      W := fun n (i : Fin (q (n + 1))) (j : Fin (q n)) =>
        if hn : n < D + 1 then
          (if hi : (i : ℕ) < p (n + 1) then
            (if hj : (j : ℕ) < p n then
              Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩
             else 0)
           else 0)
        else 0
      b := fun n (i : Fin (q (n + 1))) =>
        if hn : n < D + 1 then
          (if hi : (i : ℕ) < p (n + 1) then
            Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩
           else 0)
        else 0 }
  change LNN.FNNRep.toFun R x =
    SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0)
  have hRp : R.p = q := rfl
  have hev0 : R.evalAux 0 = (fun (y : Fin (q 0) → ℝ) => y) := rfl
  have hevS : ∀ (k : ℕ), R.evalAux (k + 1) =
      fun (y : Fin (q 0) → ℝ) (i : Fin (q (k + 1))) =>
        max ((Matrix.mulVec (R.W k) (R.evalAux k y)) i + R.b k i) 0 := fun k => rfl
  have hnf0 : SSNP.netFunAux D p Theta (0 : Fin (D + 2)) = (fun (y : Fin (p 0) → ℝ) => y) := rfl
  have step1 : ∀ (n m : ℕ) (g : Fin m → ℝ), m ≤ n →
      (∑ i : Fin m, g i) =
        ∑ j : Fin n, (if h : (j : ℕ) < m then g ⟨(j : ℕ), h⟩ else 0) := by
    intro n m g hmn
    set F : ℕ → ℝ := fun x => if h : x < m then g ⟨x, h⟩ else 0 with hF
    have hL : (∑ i : Fin m, g i) = (Finset.range m).sum F := by
      rw [← Fin.sum_univ_eq_sum_range F m]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [hF, dif_pos i.isLt]
      try rfl
    have hR : (∑ j : Fin n, (if h : (j : ℕ) < m then g ⟨(j : ℕ), h⟩ else 0))
        = (Finset.range n).sum F := by
      rw [← Fin.sum_univ_eq_sum_range F n]
    have hmid : ∀ (N : ℕ), m ≤ N →
        (Finset.range N).sum F = (Finset.range m).sum F := by
      intro N
      induction N with
      | zero =>
        intro hN
        have hm0 : m = 0 := by omega
        rw [hm0]
      | succ k ih =>
        intro hN
        rw [Finset.sum_range_succ]
        by_cases hk : m ≤ k
        · rw [ih hk]
          simp only [dif_neg (show ¬ k < m by omega), add_zero]
        · have hmk : m = k + 1 := by omega
          have hEq : Finset.range m = Finset.range (k + 1) := by rw [hmk]
          rw [hEq, Finset.sum_range_succ]
          try rfl
    exact hL.trans ((hmid n hmn).symm.trans hR.symm)
  have hrelu : ∀ (z : ℝ), SSNP.relu z = max z 0 := fun z => rfl
  have hnfS : ∀ (k : ℕ) (hk : k + 1 < D + 2) (y : Fin (p 0) → ℝ),
      SSNP.netFunAux D p Theta ⟨k + 1, hk⟩ y =
        (if k + 1 = D + 1
         then (fun j => (Theta.W ⟨k, by omega⟩).mulVec (SSNP.netFunAux D p Theta ⟨k, by omega⟩ y) j + Theta.b ⟨k, by omega⟩ j)
         else SSNP.reluVec (fun j => (Theta.W ⟨k, by omega⟩).mulVec (SSNP.netFunAux D p Theta ⟨k, by omega⟩ y) j + Theta.b ⟨k, by omega⟩ j)) := by
    intro k hk y
    rfl
  change (fun i => (R.W D).mulVec (R.evalAux D (fun j => x (Fin.cast R.hp_zero j))) i + R.b D i)
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩ =
      SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0)
  set x' : Fin (p 0) → ℝ := fun i => x (Fin.cast h0 i) with hx'
  set yR : Fin (R.p 0) → ℝ := fun j => x (Fin.cast R.hp_zero j) with hyR
  have hRWeq : ∀ (k : ℕ) (hk : k < D + 1) (i : Fin (q (k + 1))) (hi : (i : ℕ) < p (k + 1)) (j : Fin (q k)),
      R.W k i j = if hj : (j : ℕ) < p k then Theta.W ⟨k, hk⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0 := by
    intro k hk i hi j
    rw [show R.W k i j = (if hn : k < D + 1 then (if hi' : (i : ℕ) < p (k + 1) then (if hj : (j : ℕ) < p k then Theta.W ⟨k, hn⟩ ⟨(i : ℕ), hi'⟩ ⟨(j : ℕ), hj⟩ else 0) else 0) else 0) from rfl]
    rw [dif_pos hk, dif_pos hi]
  have hRbeq : ∀ (k : ℕ) (hk : k < D + 1) (i : Fin (q (k + 1))) (hi : (i : ℕ) < p (k + 1)),
      R.b k i = Theta.b ⟨k, hk⟩ ⟨(i : ℕ), hi⟩ := by
    intro k hk i hi
    rw [show R.b k i = (if hn : k < D + 1 then (if hi' : (i : ℕ) < p (k + 1) then Theta.b ⟨k, hn⟩ ⟨(i : ℕ), hi'⟩ else 0) else 0) from rfl]
    rw [dif_pos hk, dif_pos hi]
  have step3 : ∀ (k : ℕ) (hkD : k ≤ D) (j : Fin (p k)),
      R.evalAux k yR ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (hpq k (Nat.le_trans hkD (by omega : D ≤ D + 1)))⟩ =
        SSNP.netFunAux D p Theta ⟨k, Nat.lt_of_le_of_lt hkD (by omega : D < D + 2)⟩ x' j := by
    intro k
    induction k with
    | zero =>
      intro _ j
      show x (Fin.cast R.hp_zero ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (hpq 0 (by omega))⟩) = x (Fin.cast h0 j)
      rfl
    | succ k ih =>
      intro hk j
      have hk' : k ≤ D := by omega
      have hkD : k < D + 1 := by omega
      have hi : (j : ℕ) < p (k + 1) := j.isLt
      have hpqk1 : p (k + 1) ≤ q (k + 1) := hpq (k + 1) (by omega)
      have hiQ : (j : ℕ) < q (k + 1) := Nat.lt_of_lt_of_le hi hpqk1
      have hkW : k < D + 2 := by omega
      have hsum : (R.W k).mulVec (R.evalAux k yR) ⟨(j : ℕ), hiQ⟩
          = (Theta.W ⟨k, hkD⟩).mulVec (SSNP.netFunAux D p Theta ⟨k, hkW⟩ x') ⟨(j : ℕ), hi⟩ := by
        set g : Fin (p k) → ℝ := fun j' => Theta.W ⟨k, hkD⟩ ⟨(j : ℕ), hi⟩ j' * R.evalAux k yR ⟨(j' : ℕ), Nat.lt_of_lt_of_le j'.isLt (hpq k (by omega))⟩ with hg
        have e1 : (R.W k).mulVec (R.evalAux k yR) ⟨(j : ℕ), hiQ⟩
            = ∑ jj : Fin (q k), R.W k ⟨(j : ℕ), hiQ⟩ jj * R.evalAux k yR jj := rfl
        rw [e1]
        have e2 : (∑ jj : Fin (q k), R.W k ⟨(j : ℕ), hiQ⟩ jj * R.evalAux k yR jj)
            = ∑ jj : Fin (q k), (if h : (jj : ℕ) < p k then g ⟨(jj : ℕ), h⟩ else 0) := by
          refine Finset.sum_congr rfl ?_
          intro jj _
          by_cases hj : (jj : ℕ) < p k
          · rw [hRWeq k hkD ⟨(j : ℕ), hiQ⟩ hi jj]
            simp only [dif_pos hj, hg]
            try rfl
          · rw [hRWeq k hkD ⟨(j : ℕ), hiQ⟩ hi jj]
            simp only [dif_neg hj, zero_mul]
        rw [e2]
        rw [(step1 (q k) (p k) g (hpq k (by omega))).symm]
        have e3 : (∑ j' : Fin (p k), g j')
            = (Theta.W ⟨k, hkD⟩).mulVec (SSNP.netFunAux D p Theta ⟨k, hkW⟩ x') ⟨(j : ℕ), hi⟩ := by
          rw [show (∑ j' : Fin (p k), g j')
              = ∑ j' : Fin (p k), Theta.W ⟨k, hkD⟩ ⟨(j : ℕ), hi⟩ j' * SSNP.netFunAux D p Theta ⟨k, hkW⟩ x' j' from by
            refine Finset.sum_congr rfl ?_
            intro j' _
            simp only [hg]
            rw [ih hk' j']]
          rfl
        rw [e3]
      rw [hevS k]
      show max ((R.W k).mulVec (R.evalAux k yR) ⟨(j : ℕ), hiQ⟩ + R.b k ⟨(j : ℕ), hiQ⟩) 0
          = SSNP.netFunAux D p Theta ⟨k + 1, by omega⟩ x' j
      rw [hsum, hRbeq k hkD ⟨(j : ℕ), hiQ⟩ hi, hnfS k (by omega) x',
        if_neg (show ¬ (k + 1 = D + 1) by omega)]
      rfl
  have hD : D < D + 1 := by omega
  have hDW : D < D + 2 := by omega
  have hDW' : D + 1 < D + 2 := by omega
  have hi0 : 0 < p (D + 1) := by rw [hout]; exact Nat.zero_lt_one
  have hmul : (R.W D).mulVec (R.evalAux D yR) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩
      = (Theta.W ⟨D, hD⟩).mulVec (SSNP.netFunAux D p Theta ⟨D, hDW⟩ x') ⟨0, hi0⟩ := by
    set g : Fin (p D) → ℝ := fun j' => Theta.W ⟨D, hD⟩ ⟨0, hi0⟩ j'
      * R.evalAux D yR ⟨(j' : ℕ), Nat.lt_of_lt_of_le j'.isLt (hpq D (Nat.le_trans (le_refl D) (by omega : D ≤ D + 1)))⟩ with hg
    have e1 : (R.W D).mulVec (R.evalAux D yR) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩
        = ∑ jj : Fin (q D), R.W D ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩ jj * R.evalAux D yR jj := rfl
    rw [e1]
    have e2 : (∑ jj : Fin (q D), R.W D ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩ jj * R.evalAux D yR jj)
        = ∑ jj : Fin (q D), (if h : (jj : ℕ) < p D then g ⟨(jj : ℕ), h⟩ else 0) := by
      refine Finset.sum_congr rfl ?_
      intro jj _
      by_cases hj : (jj : ℕ) < p D
      · rw [hRWeq D hD ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩ hi0 jj]
        simp only [dif_pos hj, hg]
        try rfl
      · rw [hRWeq D hD ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩ hi0 jj]
        simp only [dif_neg hj, zero_mul]
    rw [e2]
    rw [(step1 (q D) (p D) g (hpq D (by omega))).symm]
    have e3 : (∑ j' : Fin (p D), g j')
        = (Theta.W ⟨D, hD⟩).mulVec (SSNP.netFunAux D p Theta ⟨D, hDW⟩ x') ⟨0, hi0⟩ := by
      rw [show (∑ j' : Fin (p D), g j')
          = ∑ j' : Fin (p D), Theta.W ⟨D, hD⟩ ⟨0, hi0⟩ j' * SSNP.netFunAux D p Theta ⟨D, hDW⟩ x' j' from by
        refine Finset.sum_congr rfl ?_
        intro j' _
        simp only [hg]
        rw [step3 D (le_refl D) j']]
      rfl
    rw [e3]
  have hbias : R.b D ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩ = Theta.b ⟨D, hD⟩ ⟨0, hi0⟩ :=
    hRbeq D hD ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩ hi0
  have hnetfun : SSNP.netFun Theta x' (Fin.cast hout.symm 0)
      = (Theta.W ⟨D, hD⟩).mulVec (SSNP.netFunAux D p Theta ⟨D, hDW⟩ x') ⟨0, hi0⟩ + Theta.b ⟨D, hD⟩ ⟨0, hi0⟩ := by
    rw [show SSNP.netFun Theta x' (Fin.cast hout.symm 0)
        = SSNP.netFunAux D p Theta ⟨D + 1, hDW'⟩ x' (Fin.cast hout.symm 0) from rfl]
    rw [hnfS D hDW' x']
    rw [if_pos (show D + 1 = D + 1 from rfl)]
    rfl
  show (R.W D).mulVec (R.evalAux D yR) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩
      + R.b D ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (R.hp_pos (D + 1) le_rfl)⟩
      = SSNP.netFun Theta x' (Fin.cast hout.symm 0)
  rw [hmul, hbias, hnetfun]
  /- @proof-region region.target-node.session.7c0d97435445029b end -/

end

end Statlib.Imported

