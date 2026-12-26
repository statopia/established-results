import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_341080027_8692ec9b_413552a2

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem single_scaled_register_update_f476ba8f : ∀ (d W H : ℕ) (hd : 1 ≤ d) (hW : 1 ≤ W) (hdW : d ≤ W) (hDepth : 1 ≤ H)
    (Gamma b : ℝ) (hGamma : 0 < Gamma) (hb : 0 ≤ b)
    (P : ReLUNet d H) (hWidth : ∀ k : Fin (H + 2), P.p k.val ≤ W)
    (hSplit : P.ssnp ≤ Gamma),
    ∃ Q : VectorReLUNet (d + 1) (d + 1) (H + 1),
      Q.width ≤ W + d + 1 ∧ Q.ssnp ≤ 1 + b * Gamma ∧
        ∀ (x : Fin d → ℝ) (s : ℝ),
          (∀ i : Fin d, 0 ≤ x i) → 0 ≤ s → 0 ≤ s + b * P.eval x →
            Q.eval (Fin.snoc x s) = Fin.snoc x (s + b * P.eval x) := by
  /- @proof-region region.target-node.session.3d02068226f92b91 begin -/
  intro d W H hd hW hdW hDepth Gamma b hGamma hb P hWidth hSplit
  classical
  let V : VectorReLUNet d 1 H :=
    ⟨P.p, P.inputWidth, P.outputWidth, P.positiveWidth, P.weight, P.bias⟩
  have hadm (k : ℕ) (I : Finset (Fin (P.p k))) : V.admissible k I = P.admissible k I := by
    cases k <;> rfl
  have hfactor (k : Fin (H + 1)) : V.layerSSNP k = P.layerSSNP k := by
    unfold VectorReLUNet.layerSSNP ReLUNet.layerSSNP
    change sSup {a : ℝ | ∃ I J, V.admissible (k.val + 1) I ∧ V.admissible k.val J ∧
      a = P.submatrixNorm k I J} = _
    simp only [hadm]
    rfl
  have hVsplit : V.ssnp ≤ Gamma := by
    simpa only [VectorReLUNet.ssnp, ReLUNet.ssnp, hfactor] using hSplit
  have hhidden (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ H) :
      V.hiddenEval x k hk = P.hiddenEval x k hk := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      simp only [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval, ih (by omega)]
      rfl
  have hVeval (x : Fin d → ℝ) : V.eval x 0 = P.eval x := by
    unfold VectorReLUNet.eval ReLUNet.eval
    rw [hhidden]
    rfl
  let E : Set (Fin (d + 1) → ℝ) := {z | ∃ (x : Fin d → ℝ) (s : ℝ),
    (∀ i, 0 ≤ x i) ∧ 0 ≤ s ∧ 0 ≤ s + b * P.eval x ∧ z = Fin.snoc x s}
  have hpadded (R : VectorReLUNet (d + 1) (d + 1) H)
      (hRwidth : R.width ≤ W + d + 1) (hRsplit : R.ssnp ≤ 1 + b * Gamma)
      (hReval : ∀ (x : Fin d → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ s →
        0 ≤ s + b * P.eval x → R.eval (Fin.snoc x s) = Fin.snoc x (s + b * P.eval x)) :
      ∃ Q : VectorReLUNet (d + 1) (d + 1) (H + 1),
        Q.width ≤ W + d + 1 ∧ Q.ssnp ≤ 1 + b * Gamma ∧
        ∀ (x : Fin d → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ s →
          0 ≤ s + b * P.eval x → Q.eval (Fin.snoc x s) = Fin.snoc x (s + b * P.eval x) := by
    have hlower : ∃ c : Fin (d + 1) → ℝ, ∀ z ∈ E, ∀ i, c i ≤ R.eval z i := by
      refine ⟨fun _ => 0, ?_⟩
      rintro z ⟨x, s, hx, hs, hsum, rfl⟩ i
      rw [hReval x s hx hs hsum]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hsum
      · simpa using hx j
    obtain ⟨Q, hQeval, hQwidth, hQsplit, _⟩ :=
      split_network_calculus_91b1ecb8.2.2.1 (d+1) (d+1) H R E 1 hlower
    refine ⟨Q, hQwidth.trans hRwidth, hQsplit.trans hRsplit, ?_⟩
    intro x s hx hs hsum
    exact (hQeval ⟨x, s, hx, hs, hsum, rfl⟩).trans (hReval x s hx hs hsum)
  have hlift (A : VectorReLUNet d 1 H)
      (hAwidth : ∀ k : Fin (H + 2), A.p k.val ≤ W) :
      ∃ R : VectorReLUNet (d + 1) (d + 1) H,
        R.width ≤ W + d + 1 ∧
        (∀ (x : Fin d → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ s →
          R.eval (Fin.snoc x s) = Fin.snoc x (s + b * A.eval x 0)) ∧
        R.layerSSNP 0 ≤ Real.sqrt (1 + (A.layerSSNP 0)^2) ∧
        (∀ k : Fin (H + 1), 0 < k.val → k.val < H →
          R.layerSSNP k ≤ max 1 (A.layerSSNP k)) ∧
        R.layerSSNP (Fin.last H) ≤ Real.sqrt (1 + (b * A.layerSSNP (Fin.last H))^2) := by
    let p (k : ℕ) : ℕ := (if 0 < k ∧ k ≤ H then A.p k else 0) + (d + 1)
    have pin : p 0 = d + 1 := by simp [p]
    have pout : p (H + 1) = d + 1 := by simp [p]
    let split (l : ℕ) (hl : 0 < l) (hl' : l ≤ H) :
        (Fin (A.p l) ⊕ Fin (d + 1)) ≃ Fin (p l) := by
      simpa only [p, if_pos (And.intro hl hl')] using
        (finSumFinEquiv : (Fin (A.p l) ⊕ Fin (d + 1)) ≃ Fin (A.p l + (d + 1)))
    let r (k : Fin (H + 1)) (j : Fin (d + 1)) : Fin (p k.val) :=
      if hk : k.val = 0 then Fin.cast ((congrArg p hk).trans pin).symm j
      else split k.val (Nat.pos_of_ne_zero hk) (Nat.le_of_lt_succ k.isLt) (Sum.inr j)
    let a (k : Fin (H + 1)) (i : Fin (A.p k.val)) : Fin (p k.val) :=
      if hk : k.val = 0 then
        r k (Fin.castSucc (Fin.cast ((congrArg A.p hk).trans A.inputWidth) i))
      else split k.val (Nat.pos_of_ne_zero hk) (Nat.le_of_lt_succ k.isLt) (Sum.inl i)
    let outA (k : Fin (H + 1)) (hk : k.val = H) : Fin (A.p (k.val + 1)) :=
      Fin.cast ((congrArg (fun t => A.p (t + 1)) hk).trans A.outputWidth).symm (0 : Fin 1)
    let outR (k : Fin (H + 1)) (hk : k.val = H) (i : Fin (p (k.val + 1))) :
        Fin (d + 1) := Fin.cast ((congrArg (fun t => p (t + 1)) hk).trans pout) i
    let B (k : Fin (H + 1)) (i : Fin (A.p (k.val + 1))) (j : Fin (p k.val)) : ℝ :=
      ∑ t : Fin (A.p k.val), if j = a k t then A.weight k i t else 0
    let C (k : Fin (H + 1)) (i : Fin (d + 1)) (j : Fin (p k.val)) : ℝ :=
      if j = r k i then 1 else 0
    let R : VectorReLUNet (d + 1) (d + 1) H :=
      { p := p
        inputWidth := pin
        outputWidth := pout
        positiveWidth := fun k => by dsimp [p]; omega
        weight := fun k i j => if hk : k.val < H then
          Sum.elim (fun t => B k t j) (fun t => C k t j)
            ((split (k.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk)).symm i)
          else
            let hk' : k.val = H := by have := k.isLt; omega
            let l := outR k hk' i
            C k l j + b * B k (outA k hk') j * (if l = Fin.last d then 1 else 0)
        bias := fun k i => if hk : k.val < H then
          Sum.elim (A.bias k) (fun _ => 0)
            ((split (k.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk)).symm i)
          else
            let hk' : k.val = H := by have := k.isLt; omega
            b * A.bias k (outA k hk') * (if outR k hk' i = Fin.last d then 1 else 0) }
    have hB (k : Fin (H + 1)) (i : Fin (A.p (k.val + 1))) (z : Fin (p k.val) → ℝ) :
        (∑ j, B k i j * z j) = (A.weight k).mulVec (z ∘ a k) i := by
      simp only [B, Finset.sum_mul, Matrix.mulVec, dotProduct, Function.comp_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      simp [ite_mul]
    have hC (k : Fin (H + 1)) (i : Fin (d + 1)) (z : Fin (p k.val) → ℝ) :
        (∑ j, C k i j * z j) = z (r k i) := by
      simp [C, ite_mul]
    have hM (k : Fin (H + 1)) (hk : k.val < H) (z : Fin (p k.val) → ℝ)
        (i : Fin (A.p (k.val + 1))) :
        (R.weight k).mulVec z (split (k.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk) (.inl i)) =
          (A.weight k).mulVec (z ∘ a k) i := by
      simpa [Matrix.mulVec, dotProduct, R, hk] using hB k i z
    have hBias (k : Fin (H + 1)) (hk : k.val < H) (i : Fin (A.p (k.val + 1))) :
        R.bias k (split (k.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk) (.inl i)) = A.bias k i := by
      simp [R, hk]
    have hReg (k : Fin (H + 1)) (hk : k.val < H) (z : Fin (p k.val) → ℝ)
        (i : Fin (d + 1)) :
        (R.weight k).mulVec z (split (k.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk) (.inr i)) =
          z (r k i) := by
      simpa [Matrix.mulVec, dotProduct, R, hk] using hC k i z
    have hRegBias (k : Fin (H + 1)) (hk : k.val < H) (i : Fin (d + 1)) :
        R.bias k (split (k.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt hk) (.inr i)) = 0 := by
      simp [R, hk]
    have hLast (z : Fin (p H) → ℝ) (i : Fin (d + 1)) :
        (R.weight (Fin.last H)).mulVec z (Fin.cast pout.symm i) = z (r (Fin.last H) i) +
          b * (A.weight (Fin.last H)).mulVec (z ∘ a (Fin.last H)) (Fin.cast A.outputWidth.symm 0) *
            (if i = Fin.last d then 1 else 0) := by
      have hw (j : Fin (p H)) : R.weight (Fin.last H) (Fin.cast pout.symm i) j =
          C (Fin.last H) i j + b * B (Fin.last H) (Fin.cast A.outputWidth.symm 0) j *
            (if i = Fin.last d then 1 else 0) := by
        change (if hk : H < H then _ else _) = _
        rw [dif_neg (Nat.lt_irrefl H)]
        rfl
      unfold Matrix.mulVec dotProduct at *
      simp only [hw, add_mul, Finset.sum_add_distrib]
      rw [hC]
      congr 1
      by_cases hi : i = Fin.last d
      · simp only [hi, if_true, mul_one, mul_assoc, ← Finset.mul_sum]
        exact congrArg (b * ·) (hB (Fin.last H) (Fin.cast A.outputWidth.symm 0) z)
      · simp [hi]
    have hLastBias (i : Fin (d + 1)) :
        R.bias (Fin.last H) (Fin.cast pout.symm i) =
          b * A.bias (Fin.last H) (Fin.cast A.outputWidth.symm 0) * (if i = Fin.last d then 1 else 0) := by
      change (if hk : H < H then _ else _) = _
      rw [dif_neg (Nat.lt_irrefl H)]
      rfl
    have hRwidth : R.width ≤ W + d + 1 := by
      unfold VectorReLUNet.width
      apply Finset.sup_le
      intro k hk
      change p k.val ≤ W + d + 1
      dsimp [p]
      split <;> have := hAwidth k <;> omega
    refine ⟨R, hRwidth, ?_, register_lift_layer_bounds_8692ec9b d H hDepth b hb A R split
      hM hBias hReg hLast⟩
    intro x s hx hs
    let t : Fin (d + 1) → ℝ := Fin.snoc x s
    have ht (i : Fin (d + 1)) : 0 ≤ t i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [t] using hs
      · simpa [t] using hx j
    have haff {m n L : ℕ} (N : VectorReLUNet m n L) (k : Fin (L + 1))
        (z : Fin (N.p k.val) → ℝ) (i : Fin (N.p (k.val + 1))) :
        N.affine k z i = (N.weight k).mulVec z i + N.bias k i := rfl
    have hstate (l : ℕ) (hl : l ≤ H) :
        let k : Fin (H + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
        (∀ i, R.hiddenEval t l hl (r k i) = t i) ∧
        (R.hiddenEval t l hl ∘ a k = A.hiddenEval x l hl) := by
      induction l with
      | zero =>
        dsimp only
        constructor
        · intro i
          simp [r, R, VectorReLUNet.hiddenEval]
        · funext i
          simp [a, r, R, t, VectorReLUNet.hiddenEval]
      | succ l ih =>
        have hlt : l < H := by omega
        let k : Fin (H + 1) := ⟨l, by omega⟩
        obtain ⟨hiReg, hiA⟩ := ih (by omega)
        dsimp only at hiReg hiA ⊢
        constructor
        · intro i
          simp only [r, dif_neg (Nat.succ_ne_zero l), VectorReLUNet.hiddenEval, haff]
          rw [hReg k hlt, hRegBias k hlt, add_zero, hiReg i, max_eq_left (ht i)]
        · funext i
          simp only [Function.comp_apply, a, dif_neg (Nat.succ_ne_zero l),
            VectorReLUNet.hiddenEval, haff]
          rw [hM k hlt, hBias k hlt, hiA]
    obtain ⟨htLast, huLast⟩ := hstate H le_rfl
    have hr (i : Fin (d + 1)) : R.eval t i =
        t i + b * A.eval x 0 * (if i = Fin.last d then 1 else 0) := by
      let z := R.hiddenEval t H le_rfl
      change (R.weight (Fin.last H)).mulVec z (Fin.cast pout.symm i) +
        R.bias (Fin.last H) (Fin.cast pout.symm i) = _
      rw [hLast z i, hLastBias i]
      change z (r (Fin.last H) i) + b * (A.weight (Fin.last H)).mulVec
        (z ∘ a (Fin.last H)) (Fin.cast A.outputWidth.symm 0) * _ + _ = _
      have hzr : z (r (Fin.last H) i) = t i := htLast i
      have hza : z ∘ a (Fin.last H) = A.hiddenEval x H le_rfl := huLast
      rw [hzr, hza]
      unfold VectorReLUNet.eval
      rw [haff]
      change t i + b * (A.weight (Fin.last H)).mulVec (A.hiddenEval x H le_rfl)
        (Fin.cast A.outputWidth.symm 0) * _ + _ =
          t i + b * ((A.weight (Fin.last H)).mulVec (A.hiddenEval x H le_rfl)
            (Fin.cast A.outputWidth.symm 0) + A.bias (Fin.last H) (Fin.cast A.outputWidth.symm 0)) * _
      ring
    funext i
    change R.eval t i = _
    rw [hr]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [t]
    · simp [t, Fin.castSucc_ne_last]
  have hchoose (A : VectorReLUNet d 1 H) (l : ℕ) (i : Fin (A.p l)) :
      ∃ I : Finset (Fin (A.p l)), i ∈ I ∧ A.admissible l I := by
    cases l with
    | zero => exact ⟨Finset.univ, Finset.mem_univ _, rfl⟩
    | succ l =>
      by_cases hl : l < H
      · refine ⟨{i}, by simp, ?_⟩
        simp [VectorReLUNet.admissible, hl]
      · exact ⟨Finset.univ, Finset.mem_univ _, by simp [VectorReLUNet.admissible, hl]⟩
  have hsub_le (A : VectorReLUNet d 1 H) (k : Fin (H + 1))
      (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val)))
      (hI : A.admissible (k.val + 1) I) (hJ : A.admissible k.val J) :
      A.submatrixNorm k I J ≤ A.layerSSNP k := by
    unfold VectorReLUNet.layerSSNP
    refine le_csSup ?_ ?_
    swap
    · exact ⟨I, J, hI, hJ, rfl⟩
    apply Set.Finite.bddAbove
    apply (Set.finite_range (fun IJ : Finset (Fin (A.p (k.val + 1))) × Finset (Fin (A.p k.val)) =>
      A.submatrixNorm k IJ.1 IJ.2)).subset
    rintro _ ⟨I', J', _, _, rfl⟩
    exact ⟨(I', J'), rfl⟩
  have hsub_nonneg (A : VectorReLUNet d 1 H) (k : Fin (H + 1))
      (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val))) :
      0 ≤ A.submatrixNorm k I J := by
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have hlayer_nonneg (A : VectorReLUNet d 1 H) (k : Fin (H + 1)) : 0 ≤ A.layerSSNP k := by
    have ki : k.val + 1 < H + 2 := by have := k.isLt; omega
    have kj : k.val < H + 2 := by have := k.isLt; omega
    let i : Fin (A.p (k.val + 1)) := ⟨0, A.positiveWidth ⟨k.val+1, ki⟩⟩
    let j : Fin (A.p k.val) := ⟨0, A.positiveWidth ⟨k.val, kj⟩⟩
    obtain ⟨I, _, hI⟩ := hchoose A _ i
    obtain ⟨J, _, hJ⟩ := hchoose A _ j
    exact (hsub_nonneg A k I J).trans (hsub_le A k I J hI hJ)
  have hzero_weight (A : VectorReLUNet d 1 H) (k : Fin (H + 1))
      (hk : A.layerSSNP k = 0) : A.weight k = 0 := by
    ext i j
    obtain ⟨I, hi, hI⟩ := hchoose A _ i
    obtain ⟨J, hj, hJ⟩ := hchoose A _ j
    have hI' : I ≠ ∅ := by rintro rfl; simpa using hi
    have hJ' : J ≠ ∅ := by rintro rfl; simpa using hj
    have hN : A.submatrixNorm k I J = 0 :=
      le_antisymm ((hsub_le A k I J hI hJ).trans_eq hk) (hsub_nonneg A k I J)
    let M := (A.weight k).submatrix (fun a : {a // a ∈ I} => a.val)
      (fun a : {a // a ∈ J} => a.val)
    have hn : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ = 0 := by
      simpa only [VectorReLUNet.submatrixNorm, hI', hJ', or_self, if_false] using hN
    have hm : M = 0 := by
      apply Matrix.toEuclideanLin.injective
      simpa using congrArg (fun f => f.toLinearMap) (norm_eq_zero.mp hn)
    exact congrFun (congrFun hm ⟨i, hi⟩) ⟨j, hj⟩
  have hconst_of_zero (hzero : V.ssnp = 0) : ∀ x y, V.eval x = V.eval y := by
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hzero
    have hweight := hzero_weight V k hk
    have ha (v w : Fin (V.p k.val) → ℝ) : V.affine k v = V.affine k w := by
      funext i
      simp [VectorReLUNet.affine, hweight]
    intro x y
    by_cases hlast : k.val = H
    · have hke : k = (⟨H, Nat.lt_succ_self H⟩ : Fin (H+1)) := Fin.ext hlast
      subst k
      unfold VectorReLUNet.eval
      funext i
      rw [ha]
    · have hstates (l : ℕ) (hl : l ≤ H) (hne : k.val < l) :
          V.hiddenEval x l hl = V.hiddenEval y l hl := by
        induction l with
        | zero => omega
        | succ l ih =>
          by_cases he : k.val = l
          · have hke : k = (⟨l, by omega⟩ : Fin (H+1)) := Fin.ext he
            rw [hke] at ha
            funext i
            simp only [VectorReLUNet.hiddenEval]
            rw [ha]
          · funext i
            simp only [VectorReLUNet.hiddenEval, ih (by omega) (by omega)]
      unfold VectorReLUNet.eval
      rw [hstates H le_rfl (by have := k.isLt; omega)]
  have hprod (R : VectorReLUNet (d + 1) (d + 1) H) (v : ℝ) (hv : 0 ≤ v)
      (hfirst : R.layerSSNP 0 ≤ v) (hlast : R.layerSSNP (Fin.last H) ≤ v)
      (hmiddle : ∀ k : Fin (H + 1), 0 < k.val → k.val < H → R.layerSSNP k ≤ 1) :
      R.ssnp ≤ v^2 := by
    have hnonneg (k : Fin (H+1)) : 0 ≤ R.layerSSNP k := by
      unfold VectorReLUNet.layerSSNP
      apply Real.sSup_nonneg
      rintro _ ⟨I, J, _, _, rfl⟩
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    let g (k : Fin (H+1)) := if k = 0 ∨ k = Fin.last H then v else 1
    have hg (k : Fin (H+1)) : R.layerSSNP k ≤ g k := by
      by_cases h0 : k = 0
      · simpa [g, h0] using hfirst
      by_cases hL : k = Fin.last H
      · simpa [g, hL] using hlast
      have h0' : 0 < k.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
      have hL' : k.val < H := by
        have hn : k.val ≠ H := fun h => hL (Fin.ext h)
        have := k.isLt
        omega
      simpa [g, h0, hL] using hmiddle k h0' hL'
    have hne : (Fin.last H : Fin (H + 1)) ≠ 0 := by
      intro he
      have he' := congrArg Fin.val he
      simp at he'
      omega
    have hmem : Fin.last H ∈ (Finset.univ : Finset (Fin (H+1))).erase 0 :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hone : (∏ k ∈ ((Finset.univ : Finset (Fin (H+1))).erase 0).erase (Fin.last H), g k) = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      have hkL := (Finset.mem_erase.mp hk).1
      have hk0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [g, hkL, hk0]
    have hgprod : (∏ k, g k) = v^2 := by
      rw [← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ 0),
        ← Finset.prod_erase_mul _ g hmem, hone]
      simp [g, pow_two]
    unfold VectorReLUNet.ssnp
    exact (Finset.prod_le_prod (fun k _ => hnonneg k) (fun k _ => hg k)).trans_eq hgprod
  by_cases hpos : 0 < b * V.ssnp
  · have hVpos : 0 < V.ssnp := by
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hb h)) hpos
    let c := Real.sqrt (b * V.ssnp)
    have hc : 0 < c := Real.sqrt_pos.mpr hpos
    have hc2 : c ^ 2 = b * V.ssnp := Real.sq_sqrt hpos.le
    have hlastC : b * (V.ssnp / c) = c := by
      have hh : b * (V.ssnp / c) * c = b * V.ssnp := by
        rw [mul_assoc, div_mul_cancel₀ _ hc.ne']
      nlinarith
    obtain ⟨A, hAeval, hAwidth, hAlayer⟩ :=
      split_network_calculus_91b1ecb8.2.2.2 d 1 H V c (by omega) hVpos hc
    obtain ⟨R, hRw, hRe, hR0, hRm, hRL⟩ := hlift A (fun k => (hAwidth k).trans_le (hWidth k))
    have hA0 : A.layerSSNP 0 = c := by simpa using hAlayer 0
    have hAL : A.layerSSNP (Fin.last H) = V.ssnp / c := by
      have h : H ≠ 0 := by omega
      simpa [h] using hAlayer (Fin.last H)
    have hprod' : R.ssnp ≤ (Real.sqrt (1 + c^2))^2 := by
      apply hprod R _ (Real.sqrt_nonneg _)
      · simpa only [hA0] using hR0
      · simpa only [hAL, hlastC] using hRL
      · intro k h0 hL
        have hAk : A.layerSSNP k = 1 := by
          simpa [h0.ne', hL.ne] using hAlayer k
        simpa [hAk] using hRm k h0 hL
    apply hpadded R hRw
    · rw [Real.sq_sqrt (by positivity), hc2] at hprod'
      exact hprod'.trans (by linarith [mul_le_mul_of_nonneg_left hVsplit hb])
    · intro x s hx hs _
      simpa only [hAeval, hVeval] using hRe x s hx hs
  · have heq (x : Fin d → ℝ) : b * P.eval x = b * P.eval (fun _ => 0) := by
      by_cases h0 : b = 0
      · simp [h0]
      have hVs : V.ssnp = 0 := by
        have hnn : 0 ≤ V.ssnp := Finset.prod_nonneg (fun k _ => hlayer_nonneg V k)
        by_contra hne
        exact hpos (mul_pos (lt_of_le_of_ne hb (Ne.symm h0)) (lt_of_le_of_ne hnn (Ne.symm hne)))
      rw [← hVeval, ← hVeval, hconst_of_zero hVs x (fun _ => 0)]
    let A : VectorReLUNet d 1 H :=
      { V with weight := fun _ => 0, bias := fun _ _ => P.eval (fun _ => 0) }
    have hAsub (k : Fin (H+1)) (I : Finset (Fin (A.p (k.val+1))))
        (J : Finset (Fin (A.p k.val))) : A.submatrixNorm k I J = 0 := by
      unfold VectorReLUNet.submatrixNorm
      split
      · rfl
      · change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((0 : Matrix (Fin (A.p (k.val+1))) (Fin (A.p k.val)) ℝ).submatrix
            (fun a : {a // a ∈ I} => a.val) (fun a : {a // a ∈ J} => a.val)))‖ = 0
        simp
    have hAlayer (k : Fin (H+1)) : A.layerSSNP k = 0 := by
      apply le_antisymm _ (hlayer_nonneg A k)
      unfold VectorReLUNet.layerSSNP
      apply csSup_le
      · have ki : k.val + 1 < H + 2 := by have := k.isLt; omega
        have kj : k.val < H + 2 := by have := k.isLt; omega
        let i : Fin (A.p (k.val+1)) := ⟨0, A.positiveWidth ⟨k.val+1, ki⟩⟩
        let j : Fin (A.p k.val) := ⟨0, A.positiveWidth ⟨k.val, kj⟩⟩
        obtain ⟨I, _, hI⟩ := hchoose A _ i
        obtain ⟨J, _, hJ⟩ := hchoose A _ j
        exact ⟨_, I, J, hI, hJ, rfl⟩
      · rintro _ ⟨I, J, _, _, rfl⟩
        rw [hAsub]
    have hAeval (x : Fin d → ℝ) : A.eval x 0 = P.eval (fun _ => 0) := by
      simp [VectorReLUNet.eval, VectorReLUNet.affine, A]
    obtain ⟨R, hRw, hRe, hR0, hRm, hRL⟩ := hlift A hWidth
    have hprod' : R.ssnp ≤ (1 : ℝ)^2 := by
      apply hprod R 1 (by norm_num)
      · simpa [hAlayer] using hR0
      · simpa [hAlayer] using hRL
      · intro k h0 hL
        simpa [hAlayer] using hRm k h0 hL
    apply hpadded R hRw
    · calc
        R.ssnp ≤ 1 := by simpa using hprod'
        _ ≤ 1 + b * Gamma := by linarith [mul_nonneg hb hGamma.le]
    · intro x s hx hs _
      rw [hRe x s hx hs, hAeval, heq x]
  /- @proof-region region.target-node.session.3d02068226f92b91 end -/

end

end Statlib.Imported
