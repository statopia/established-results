import HighOrderAcc
import ScalarOps

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! ## Sharpened high-order component bounds and serial accumulation -/

lemma depth_highFeat (d K : ℕ) (τ : GridNode d K) :
    (highFeat d K τ).depth = 2 := by
  simp [highFeat, ActNet.depth_comp, ActNet.start, ActNet.depth]

lemma width_highFeat_le (d K : ℕ) (τ : GridNode d K) :
    (highFeat d K τ).width ≤ 4 * d := by
  unfold highFeat
  refine (ActNet.width_comp _ _).trans ?_
  have h1 : (ActNet.start (highL1 d K τ)).width ≤ 4 * d := by
    simp [ActNet.start, ActNet.width]
    omega
  have h2 : (ActNet.start (highL2 d)).width ≤ 4 * d := by
    simp [ActNet.start, ActNet.width]
    omega
  exact max_le h1 h2

lemma depth_highLocalBaseNet (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) :
    (highLocalBaseNet d u K α τ M).depth =
      highPadBits (d + u) * (M + highPadLog (d + u) + 2) + 4 := by
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  have hB : 1 ≤ B := le_trans hM (Nat.le_add_right M _)
  have h1 : (ActNet.append (highFeat d K τ) (highBranchLayer d u K α τ)).depth = 3 := by
    rw [ActNet.depth_append, depth_highFeat]
  have h2 : (ActNet.append (ActNet.par (highBranchCount α) (prodCore B m))
      (projScalarLayer (highBranchCount α))).depth = m * (B + 2) + 1 := by
    rw [ActNet.depth_append, ActNet.depth_par, depth_prodCore hB]
  unfold highLocalBaseNet highLocalAct
  rw [ActNet.depth_finish]
  simp only [ActNet.depth_comp, h1, h2, m, B]
  ring

lemma width_highLocalBaseNet_le (d u K : ℕ) (hd : 1 ≤ d) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) :
    (highLocalBaseNet d u K α τ M).width ≤
      max (4 * d) (11 * highBranchCount α * highPadPower (d + u)) := by
  let m := highPadBits (d + u)
  let q := highBranchCount α
  let P := highPadPower (d + u)
  have hpad : P = 2 ^ m := rfl
  have hfeat := width_highFeat_le d K τ
  have hreg : (ActNet.append (highFeat d K τ) (highBranchLayer d u K α τ)).width ≤
      max (4 * d) (q * P) := by
    rw [ActNet.width_append]
    exact max_le (hfeat.trans (le_max_left _ _)) (le_max_right _ _)
  have hcore : (prodCore (M + highPadLog (d + u)) m).width ≤ 10 * P := by
    simpa [hpad, P] using width_prodCore_le (M + highPadLog (d + u)) m
  have hpar : (ActNet.par q (prodCore (M + highPadLog (d + u)) m)).width ≤ 10 * q * P := by
    calc
      (ActNet.par q (prodCore (M + highPadLog (d + u)) m)).width
          ≤ q * (prodCore (M + highPadLog (d + u)) m).width :=
              ActNet.width_par_le (n := q) _
      _ ≤ q * (10 * P) := Nat.mul_le_mul_left q hcore
      _ = 10 * q * P := by ring
  have hproj : (ActNet.append (ActNet.par q (prodCore (M + highPadLog (d + u)) m))
      (projScalarLayer q)).width ≤ max (10 * q * P) q := by
    rw [ActNet.width_append]
    exact max_le (hpar.trans (le_max_left _ _)) (le_max_right _ _)
  have hcomp : (highLocalAct d u K α τ M).width ≤
      max (max (4 * d) (q * P)) (max (10 * q * P) q) := by
    unfold highLocalAct
    apply le_trans (ActNet.width_comp _ _)
    apply max_le
    · exact hreg.trans (le_max_left _ _)
    · exact hproj.trans (le_max_right _ _)
  unfold highLocalBaseNet
  rw [ActNet.width_finish]
  apply max_le
  · refine hcomp.trans ?_
    have hP1 : 1 ≤ P := highPadPower_pos (d + u)
    have hqP_le : q * P ≤ 11 * q * P := by nlinarith
    have h10_le : 10 * q * P ≤ 11 * q * P := by nlinarith
    have hq_le : q ≤ 11 * q * P := Nat.le_trans (Nat.le_mul_of_pos_right q hP1) hqP_le
    apply max_le
    · apply max_le
      · exact le_max_left _ _
      · exact hqP_le.trans (le_max_right _ _)
    · apply max_le
      · exact h10_le.trans (le_max_right _ _)
      · exact hq_le.trans (le_max_right _ _)
  · have h4 : 1 ≤ 4 * d := by omega
    exact h4.trans (le_max_left _ _)

lemma highLocalBaseNet_ssnpp_le_const (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) :
    Net.ssnpp (highLocalBaseNet d u K α τ M) ≤
      ((((d : ℝ) * Real.sqrt (4 * (d : ℝ))) *
          (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ)))) *
        ((3 * (d : ℝ)) *
          Real.sqrt ((highBranchCount α * highPadPower (d + u) : ℕ) : ℝ)) *
        (3 * Real.sqrt (2 * Real.exp 1)) ^ highPadBits (d + u) *
        (highBranchCount α : ℝ)) *
      ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  let q := highBranchCount α
  let P := highPadPower (d + u)
  let A0 : ℝ := ((d : ℝ) * Real.sqrt (4 * (d : ℝ))) *
      (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ))) *
      (3 * (d : ℝ) * Real.sqrt ((q * P : ℕ) : ℝ))
  have hA0 : 0 ≤ A0 := by dsimp [A0]; positivity
  have hq : (0 : ℝ) ≤ q := by positivity
  have hK : (0 : ℝ) ≤ K := by positivity
  have hKr : (0 : ℝ) ≤ ((K : ℝ)⁻¹) ^ multiOrder α := by positivity
  have hB0 : 1 ≤ B := le_trans hM (Nat.le_add_right M _)
  have hbink : binFactor B ^ m ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ m :=
    pow_le_pow_left₀ (binFactor_nonneg B) (binFactor_le hB0) m
  have hbin0 : 0 ≤ binFactor B ^ m := pow_nonneg (binFactor_nonneg B) m
  have hbase := highLocalBaseNet_ssnpp_le d u K α τ M hM
  let C : ℝ := A0 * (3 * Real.sqrt (2 * Real.exp 1)) ^ m * (q : ℝ)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hstep1 :
      Net.ssnpp (highLocalBaseNet d u K α τ M) ≤
        ((K : ℝ) * A0) * binFactor B ^ m *
          (((K : ℝ)⁻¹) ^ multiOrder α * (q : ℝ)) := by
    simpa [m, B, q, P, A0, mul_assoc, mul_comm, mul_left_comm] using hbase
  have hstep2 :
      ((K : ℝ) * A0) * binFactor B ^ m *
          (((K : ℝ)⁻¹) ^ multiOrder α * (q : ℝ)) ≤
        ((K : ℝ) * A0) * (3 * Real.sqrt (2 * Real.exp 1)) ^ m *
          (((K : ℝ)⁻¹) ^ multiOrder α * (q : ℝ)) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbink (by positivity)) (by positivity)
  have hstep3 :
      ((K : ℝ) * A0) * (3 * Real.sqrt (2 * Real.exp 1)) ^ m *
          (((K : ℝ)⁻¹) ^ multiOrder α * (q : ℝ)) =
        C * ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) := by
    dsimp [C]
    ring
  exact hstep1.trans (hstep2.trans hstep3.le)

lemma mul_pow_inv_le_pow_inv_neg (K d r : ℕ) (hK : 1 ≤ K) (hr : d + 1 ≤ r) :
    (K : ℝ) * ((K : ℝ)⁻¹) ^ r ≤ ((K : ℝ)⁻¹) ^ d := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKinv0 : 0 ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hK0.le
  have hKinv1 : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  have hpow : ((K : ℝ)⁻¹) ^ r ≤ ((K : ℝ)⁻¹) ^ (d + 1) :=
    pow_le_pow_of_le_one hKinv0 hKinv1 hr
  have heq : (K : ℝ) * ((K : ℝ)⁻¹) ^ (d + 1) = ((K : ℝ)⁻¹) ^ d := by
    rw [pow_succ]
    calc
      (K : ℝ) * (((K : ℝ)⁻¹) ^ d * (K : ℝ)⁻¹)
          = ((K : ℝ) * (K : ℝ)⁻¹) * ((K : ℝ)⁻¹) ^ d := by ring
      _ = ((K : ℝ)⁻¹) ^ d := by rw [mul_inv_cancel₀ hK0.ne', one_mul]
  calc
    (K : ℝ) * ((K : ℝ)⁻¹) ^ r
        ≤ (K : ℝ) * ((K : ℝ)⁻¹) ^ (d + 1) :=
          mul_le_mul_of_nonneg_left hpow hK0.le
    _ = ((K : ℝ)⁻¹) ^ d := heq

end LipschitzNN

namespace LipschitzNN

namespace HighOrderSerial

noncomputable def initLayer (d : ℕ) : Layer (1 + d) d where
  W := Matrix.of fun r j =>
    if r.val = 0 then 0 else if j.val = r.val - 1 then 1 else 0
  b := fun r => if r.val = 0 then 1 else 0

noncomputable def readoutLayer (d : ℕ) : Layer 1 (1 + d) where
  W := Matrix.of fun _ j => if j.val = 0 then 1 else 0
  b := fun _ => -1

lemma readoutLayer_apply (d : ℕ) (z : Fin (1 + d) → ℝ) :
    (readoutLayer d).apply z 0 = z 0 - 1 := by
  classical
  rw [Layer.apply]
  simp only [readoutLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply, Pi.neg_apply]
  let j0 : Fin (1 + d) := 0
  rw [Finset.sum_eq_single j0]
  · simp [j0]
    ring
  · intro j _ hj
    have hjval : j.val ≠ 0 := by
      intro h
      exact hj (Fin.ext h)
    simp [hjval]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j0))

lemma initLayer_apply_zero (d : ℕ) (x : Fin d → ℝ) :
    (initLayer d).apply x ⟨0, by omega⟩ = 1 := by
  classical
  rw [Layer.apply]
  simp only [initLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  simp

lemma initLayer_apply_natAdd (d : ℕ) (x : Fin d → ℝ) (j : Fin d) :
    (initLayer d).apply x (Fin.natAdd 1 j) = x j := by
  classical
  rw [Layer.apply]
  simp only [initLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  have hval : (Fin.natAdd 1 j).val = j.val + 1 := by
    rw [Fin.val_natAdd]
    omega
  have hne : (Fin.natAdd 1 j).val ≠ 0 := by omega
  simp only [hne, if_false]
  rw [Finset.sum_eq_single j]
  · have hcond : j.val = (Fin.natAdd 1 j).val - 1 := by omega
    rw [if_pos hcond]
    simp
  · intro k _ hk
    have hkj : k.val ≠ j.val := fun h => hk (Fin.ext h)
    have hne' : k.val ≠ (Fin.natAdd 1 j).val - 1 := by omega
    rw [if_neg hne']
    simp
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

lemma initLayer_apply_zero_coord (d : ℕ) (x : Fin d → ℝ) (i : Fin (1 + d))
    (hi : i.val = 0) : (initLayer d).apply x i = 1 := by
  have hieq : i = (⟨0, by omega⟩ : Fin (1 + d)) := Fin.ext hi
  simpa [hieq] using initLayer_apply_zero d x

lemma initLayer_apply_nonzero (d : ℕ) (x : Fin d → ℝ) (i : Fin (1 + d))
    (hi : i.val ≠ 0) :
    (initLayer d).apply x i = x ⟨i.val - 1, by omega⟩ := by
  classical
  rw [Layer.apply]
  simp only [initLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  simp only [hi, if_false]
  let j : Fin d := ⟨i.val - 1, by omega⟩
  rw [Finset.sum_eq_single j]
  · have hsub : i.val - 1 = j.val := rfl
    simp [hsub]
  · intro k _ hk
    have hne' : k.val ≠ i.val - 1 := by
      intro hEq
      exact hk (Fin.ext hEq)
    simp [hne']
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

lemma initLayer_range (d : ℕ) {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i)
    (i : Fin (1 + d)) : 0 ≤ (initLayer d).apply x i := by
  by_cases hi : i.val = 0
  · rw [initLayer_apply_zero_coord d x i hi]; norm_num
  · rw [initLayer_apply_nonzero d x i hi]
    exact hx _

lemma initLayer_tail (d : ℕ) (x : Fin d → ℝ) :
    Layer.tailPart 1 d ((initLayer d).apply x) = x := by
  funext j
  exact initLayer_apply_natAdd d x j

lemma eval_start_initLayer (d : ℕ) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ActNet.evalVec (ActNet.start (initLayer d)) x = (initLayer d).apply x := by
  funext i
  simp only [ActNet.start, ActNet.evalVec_relu, reluVec, ActNet.evalVec_id,
    initLayer_range d hx i, max_eq_left]

lemma initLayer_bound (d : ℕ) : Layer.Bound (initLayer d).W (initLayer d).b 1 := by
  classical
  refine Layer.rowBound (initLayer d).W (initLayer d).b 1 (by norm_num) ?_ ?_
  · intro i j hij _hnot
    refine Finset.sum_eq_zero ?_
    intro k _
    simp only [initLayer, Matrix.of_apply]
    by_cases hi : i.val = 0
    · rw [if_pos hi]
      ring
    · by_cases hj : j.val = 0
      · rw [if_pos hj]
        ring
      · rw [if_neg hi, if_neg hj]
        by_cases hk : k.val = i.val - 1
        · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hjne : k.val ≠ j.val - 1 := by
            have hilt : i.val < 1 + d := i.isLt
            have hjlt : j.val < 1 + d := j.isLt
            omega
          rw [if_pos hk, if_neg hjne]
          ring
        · rw [if_neg hk]
          ring
  · intro i
    simp only [initLayer, Matrix.of_apply]
    by_cases hi : i.val = 0
    · have hsum : (∑ k : Fin d,
          (if i.val = 0 then (0 : ℝ) else
            if k.val = i.val - 1 then 1 else 0) ^ 2) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro k _
        rw [if_pos hi]
        simp
      rw [hsum]
      norm_num
    · have hilt : i.val < 1 + d := i.isLt
      let j0 : Fin d := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · rw [if_neg hi]
        have hcond : j0.val = i.val - 1 := rfl
        rw [if_pos hcond]
      · intro k _ hk
        rw [if_neg hi]
        have hkne : k.val ≠ i.val - 1 := fun h => hk (Fin.ext h)
        rw [if_neg hkne]
        norm_num
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j0))

lemma readoutLayer_bound (d : ℕ) :
    Layer.Bound (readoutLayer d).W (readoutLayer d).b 1 := by
  classical
  refine Layer.rowBound (readoutLayer d).W (readoutLayer d).b 1 (by norm_num) ?_ ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i
    simp only [readoutLayer, Matrix.of_apply]
    let j0 : Fin (1 + d) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro j _ hj
      have hjne : j.val ≠ 0 := by
        intro h
        exact hj (Fin.ext h)
      rw [if_neg hjne]
      simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j0))

lemma start_initLayer_fineBound (d : ℕ) :
    ActNet.FineBound (ActNet.start (initLayer d)) {Finset.univ} 1 := by
  simpa [ActNet.start] using
    (ActNet.FineBound.relu (initLayer d) (ActNet.id (1 + d))
      ({Finset.univ} : Finset (Finset (Fin d))) (1 : ℝ) (1 : ℝ)
      (by norm_num) (by norm_num)
      (Layer.boundOn_of_bound (initLayer_bound d) _)
      (ActNet.FineBound.id (1 + d) _))

lemma readoutLayer_boundOn (d : ℕ) (prev : Finset (Finset (Fin (1 + d)))) :
    Layer.BoundOn (readoutLayer d).W (readoutLayer d).b prev 1 :=
  Layer.boundOn_of_bound (readoutLayer_bound d) prev

noncomputable def highUniformConst (d u : ℕ) : ℝ :=
  let m := highPadBits (d + u)
  let P : ℝ := ((highPadPower (d + u) : ℕ) : ℝ)
  let Q : ℝ := ((2 ^ d : ℕ) : ℝ)
  (((d : ℝ) * Real.sqrt (4 * (d : ℝ))) *
      (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ))) *
      (3 * (d : ℝ) * Real.sqrt (Q * P)) *
      (3 * Real.sqrt (2 * Real.exp 1)) ^ m * Q)

lemma highUniformConst_pos (d u : ℕ) (hd : 1 ≤ d) : 0 < highUniformConst d u := by
  dsimp [highUniformConst]
  have hP : (0 : ℝ) < (highPadPower (d + u) : ℕ) := by
    exact_mod_cast highPadPower_pos (d + u)
  have hQ : (0 : ℝ) < (2 ^ d : ℕ) := by positivity
  positivity

lemma highLocalBaseNet_ssnpp_le_uniform (d u K : ℕ) (hd : 1 ≤ d)
    (α : MultiIndex d) (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) :
    Net.ssnpp (highLocalBaseNet d u K α τ M) ≤
      highUniformConst d u * ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) := by
  classical
  let m := highPadBits (d + u)
  let P : ℝ := ((highPadPower (d + u) : ℕ) : ℝ)
  let Q : ℝ := ((2 ^ d : ℕ) : ℝ)
  let q : ℝ := highBranchCount α
  let A : ℝ := (d : ℝ) * Real.sqrt (4 * (d : ℝ)) *
      (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ)))
  let B : ℝ := 3 * Real.sqrt (2 * Real.exp 1)
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq_le : q ≤ Q := by
    dsimp [q, Q]
    have hcard : highActiveCard α ≤ d := high_sum_active_card_le α
    have hpow : highBranchCount α ≤ 2 ^ d := by
      unfold highBranchCount
      exact Nat.pow_le_pow_right (by norm_num) hcard
    exact_mod_cast hpow
  have hsqrt : Real.sqrt (q * P) ≤ Real.sqrt (Q * P) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hq_le hP0)
  have hinner : 3 * (d : ℝ) * Real.sqrt (q * P) ≤
      3 * (d : ℝ) * Real.sqrt (Q * P) :=
    mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hAq : A * (3 * (d : ℝ) * Real.sqrt (q * P)) ≤
      A * (3 * (d : ℝ) * Real.sqrt (Q * P)) :=
    mul_le_mul_of_nonneg_left hinner hA0
  have hBpow0 : 0 ≤ B ^ m := pow_nonneg hB0 m
  have hprefix : A * (3 * (d : ℝ) * Real.sqrt (q * P)) * B ^ m ≤
      A * (3 * (d : ℝ) * Real.sqrt (Q * P)) * B ^ m :=
    mul_le_mul_of_nonneg_right hAq hBpow0
  have hconst : A * (3 * (d : ℝ) * Real.sqrt (q * P)) * B ^ m * q ≤
      A * (3 * (d : ℝ) * Real.sqrt (Q * P)) * B ^ m * Q := by
    exact mul_le_mul hprefix hq_le (by positivity) (by positivity)
  have hbase := highLocalBaseNet_ssnpp_le_const d u K α τ M hM
  have hKnonneg : 0 ≤ (K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α := by positivity
  have hmain : Net.ssnpp (highLocalBaseNet d u K α τ M) ≤
      (A * (3 * (d : ℝ) * Real.sqrt (q * P)) * B ^ m * q) *
        ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) := by
    simpa only [m, P, q, A, B, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using hbase
  have hstep : (A * (3 * (d : ℝ) * Real.sqrt (q * P)) * B ^ m * q) *
        ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) ≤
      highUniformConst d u * ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) := by
    exact mul_le_mul_of_nonneg_right hconst hKnonneg
  exact hmain.trans hstep

noncomputable def highGamma (d u K : ℕ) (α : MultiIndex d) : ℝ :=
  highUniformConst d u * ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α)

lemma highGamma_pos (d u K : ℕ) (hd : 1 ≤ d) (hK : 0 < K) (α : MultiIndex d) :
    0 < highGamma d u K α := by
  dsimp [highGamma]
  have hC := highUniformConst_pos d u hd
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hKr : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α := by positivity
  positivity

noncomputable def highDepthConst (d u : ℕ) : ℕ :=
  2 ^ d * (highPadBits (d + u) * (highPadLog (d + u) + 2) + 6)

noncomputable def highWidthConst (d u : ℕ) : ℕ :=
  max 2 (max (4 * d) (11 * 2 ^ d * highPadPower (d + u)) + (d + 1))

noncomputable def highGammaConst (d u : ℕ) : ℝ :=
  Real.exp (highUniformConst d u * ((2 : ℝ) ^ d))

lemma highDepthConst_pos (d u : ℕ) : 0 < highDepthConst d u := by
  unfold highDepthConst
  positivity

lemma highGammaConst_ge_one (d u : ℕ) (hd : 1 ≤ d) : 1 ≤ highGammaConst d u := by
  unfold highGammaConst
  have hC := highUniformConst_pos d u hd
  have hpow : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  exact Real.one_le_exp (le_of_lt (mul_pos hC hpow))

noncomputable def gridList (d K : ℕ) : List (GridNode d K) :=
  (Finset.univ : Finset (GridNode d K)).toList

lemma gridList_sum (d K : ℕ) (f : GridNode d K → ℝ) :
    ((gridList d K).map f).sum = ∑ τ : GridNode d K, f τ := by
  classical
  have hg : gridList d K = (Finset.univ : Finset (GridNode d K)).toList := rfl
  rw [hg, ← List.sum_toFinset f (Finset.nodup_toList _)]
  simp

/-- One localized high-order Taylor contribution at a grid vertex. -/
noncomputable def highTaylorComponent (d K : ℕ) (α : MultiIndex d)
    (f : E d → ℝ) (τ : GridNode d K) (x : E d) : ℝ :=
  highCoeff d K α f τ *
    (Psi d K τ x *
      monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i))

/-- The grid-localized high-order Taylor component indexed by `α`. -/
noncomputable def highTaylor (d K : ℕ) (α : MultiIndex d)
    (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ τ : GridNode d K, highTaylorComponent d K α f τ x

lemma highTaylor_eq_sum_gridList (d K : ℕ) (α : MultiIndex d)
    (f : E d → ℝ) (x : E d) :
    highTaylor d K α f x = ((gridList d K).map
      (fun τ => highTaylorComponent d K α f τ x)).sum := by
  classical
  simpa [highTaylor] using (gridList_sum d K (fun τ => highTaylorComponent d K α f τ x)).symm

lemma highTaylor_eq_taylorAlpha (d K : ℕ) (α : MultiIndex d)
    (f : E d → ℝ) (x : E d) :
    highTaylor d K α f x = taylorAlpha (K := K) α f x := by
  classical
  unfold highTaylor highTaylorComponent highCoeff taylorAlpha taylorTerm
  refine Finset.sum_congr rfl ?_
  intro τ _
  ring

lemma card_gridNode (d K : ℕ) : Fintype.card (GridNode d K) = (K + 1) ^ d := by
  simp [GridNode]

noncomputable def accHigh (d : ℕ) : Fin (1 + d) := ⟨0, by omega⟩

noncomputable def highTermNet (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ)
    (M : ℕ) (τ : GridNode d K) : Net d 1 :=
  if highCoeff d K α f τ = 0 then Net.zeroNet d
  else Net.scaleFinal (highCoeff d K α f τ) (highLocalBaseNet d u K α τ M)

noncomputable def highTermWeight (d K : ℕ) (α : MultiIndex d) (f : E d → ℝ)
    (τ : GridNode d K) : ℝ :=
  if highCoeff d K α f τ = 0 then 0 else 1

noncomputable def highTerms (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ) (M : ℕ) :
    List (Net d 1 × ℝ) :=
  (gridList d K).map (fun τ => (highTermNet d u K α f M τ, highTermWeight d K α f τ))

noncomputable def highSerialAct (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ) (M : ℕ) :
    ActNet d (1 + d) :=
  ActNet.comp (ActNet.start (initLayer d))
    (ActNet.serialUpdates 1 d (accHigh d) (highGamma d u K α) (highTerms d u K α f M))

noncomputable def highSerialNet (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ) (M : ℕ) :
    Net d 1 :=
  ActNet.finish (highSerialAct d u K α f M) (readoutLayer d)

lemma highTermNet_depth_le (d u K : ℕ) (hd : 1 ≤ d) (α : MultiIndex d) (f : E d → ℝ)
    (M : ℕ) (τ : GridNode d K) :
    (highTermNet d u K α f M τ).depth ≤ (highLocalBaseNet d u K α τ M).depth := by
  classical
  by_cases hc : highCoeff d K α f τ = 0
  · simp [highTermNet, hc, Net.zeroNet, Net.depth]
  · simp [highTermNet, hc, Net.depth_scaleFinal]

lemma highTermNet_width_le (d u K : ℕ) (hd : 1 ≤ d) (α : MultiIndex d) (f : E d → ℝ)
    (M : ℕ) (τ : GridNode d K) :
    (highTermNet d u K α f M τ).width ≤
      max (4 * d) (11 * highBranchCount α * highPadPower (d + u)) := by
  classical
  let W := max (4 * d) (11 * highBranchCount α * highPadPower (d + u))
  have h4 : 1 ≤ 4 * d := by omega
  by_cases hc : highCoeff d K α f τ = 0
  · have hzero : (highTermNet d u K α f M τ).width = max d 1 := by
      simp [highTermNet, hc, Net.zeroNet, Net.width]
    rw [hzero]
    exact max_le (by omega) (h4.trans (le_max_left _ _))
  · have hloc := width_highLocalBaseNet_le d u K hd α τ M
    simpa [highTermNet, hc, Net.width_scaleFinal, W] using hloc

lemma highTermNet_hpos (d u K : ℕ) (hd : 1 ≤ d) (hK : 0 < K) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) (τ : GridNode d K) :
    match highTermNet d u K α f M τ with
    | .affine _ => True
    | .relu _ _ => 0 < Net.ssnpp (highTermNet d u K α f M τ) := by
  classical
  by_cases hc : highCoeff d K α f τ = 0
  · simp [highTermNet, hc, Net.zeroNet]
  · have hnonzero := highLocalBaseNet_hasNonzero d u K hK (by omega) α τ M
    have hscale := scaleFinal_hasNonzero (highCoeff d K α f τ) hc
      (highLocalBaseNet d u K α τ M) hnonzero
    have hpos := Net.ssnpp_pos_of_allLayersNonzero
      (Net.scaleFinal (highCoeff d K α f τ) (highLocalBaseNet d u K α τ M))
      (by omega : 0 < d) hscale
    have hsspos : 0 < Net.ssnpp (highTermNet d u K α f M τ) := by
      simpa [highTermNet, hc] using hpos
    cases hnet : highTermNet d u K α f M τ with
    | affine L => trivial
    | relu L rest => simpa [hnet] using hsspos

lemma highTermNet_ssnpp_le_gamma (d u K : ℕ) (s : ℝ) (hd : 1 ≤ d) (hK : 0 < K)
    (α : MultiIndex d) (f : E d → ℝ) (M : ℕ) (hM : 1 ≤ M) (τ : GridNode d K)
    (hf : InHolder d s 1 f) (hord : multiOrder α ≤ holderOrder s) :
    Net.ssnpp (highTermNet d u K α f M τ) ≤ highGamma d u K α := by
  classical
  by_cases hc : highCoeff d K α f τ = 0
  · rw [show highTermNet d u K α f M τ = Net.zeroNet d by simp [highTermNet, hc]]
    rw [Net.ssnpp_zeroNet]
    exact (le_of_lt (highGamma_pos d u K hd hK α))
  · have hloc := highLocalBaseNet_ssnpp_le_uniform d u K hd α τ M hM
    have hscale := Net.ssnpp_scaleFinal_le_abs (highCoeff d K α f τ)
      (highLocalBaseNet d u K α τ M)
    have hcoeff := highCoeff_abs_le_one hf K hK α τ hord
    have hss : Net.ssnpp (highTermNet d u K α f M τ) ≤
        highGamma d u K α := by
      calc
        Net.ssnpp (highTermNet d u K α f M τ)
            = Net.ssnpp (Net.scaleFinal (highCoeff d K α f τ)
                (highLocalBaseNet d u K α τ M)) := by simp [highTermNet, hc]
        _ ≤ |highCoeff d K α f τ| * Net.ssnpp (highLocalBaseNet d u K α τ M) := hscale
        _ ≤ 1 * (highUniformConst d u * ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α)) := by
              exact mul_le_mul hcoeff hloc
                (by dsimp [Net.ssnpp]; exact Net.ssnppAux_nonneg _ _ _)
                (by norm_num)
        _ = highGamma d u K α := by simp [highGamma]
    exact hss

lemma serialUpdates_depth_le (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ)
    (terms : List (Net d 1 × ℝ)) :
    ActNet.depth (ActNet.serialUpdates q d acc Γ terms) ≤
      (terms.map (fun p => p.1.depth + 1)).sum := by
  induction terms with
  | nil => simp [ActNet.serialUpdates, ActNet.depth]
  | cons p rest ih =>
      rcases p with ⟨net, a⟩
      simp only [ActNet.serialUpdates, ActNet.depth_comp, List.map_cons, List.sum_cons]
      have hu := serialUpdateAct_depth_le q d acc a Γ net
      omega

lemma serialUpdates_width_le (q d : ℕ) (acc : Fin (q + d)) (Γ : ℝ) (Q : ℕ)
    (terms : List (Net d 1 × ℝ)) (hbase : q + d ≤ Q)
    (hterms : ∀ net a, (net, a) ∈ terms → q + d + net.width ≤ Q) :
    ActNet.width (ActNet.serialUpdates q d acc Γ terms) ≤ Q := by
  induction terms with
  | nil => simpa [ActNet.serialUpdates, ActNet.width] using hbase
  | cons p rest ih =>
      rcases p with ⟨net, a⟩
      have htail : ∀ net' a', (net', a') ∈ rest → q + d + net'.width ≤ Q := by
        intro net' a' hmem
        exact hterms net' a' (by simp [hmem])
      have hrec := ih htail
      have hupd := serialUpdateAct_width_le q d acc a Γ net
      have hterm := hterms net a (by simp)
      rw [ActNet.serialUpdates]
      apply le_trans (ActNet.width_comp _ _)
      exact max_le (by omega) hrec

lemma list_sum_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (C : ℕ)
    (h : ∀ a ∈ l, f a ≤ C) :
    (l.map f).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := h a (by simp)
      have hr : ∀ b ∈ rest, f b ≤ C := by
        intro b hb
        exact h b (by simp [hb])
      have hrec := ih hr
      nlinarith

lemma list_sum_take_le_sum (l : List ℝ) (k : ℕ) (h : ∀ x ∈ l, 0 ≤ x) :
    (l.take k).sum ≤ l.sum := by
  have htake : 0 ≤ (l.take k).sum :=
    List.sum_nonneg (by
      intro x hx
      exact h x (List.mem_of_mem_take hx))
  have hdrop : 0 ≤ (l.drop k).sum :=
    List.sum_nonneg (by
      intro x hx
      exact h x (List.mem_of_mem_drop hx))
  have hdecomp : l.sum = (l.take k).sum + (l.drop k).sum := by
    rw [← List.sum_append, List.take_append_drop]
  linarith

lemma list_abs_sum_le_sum_abs (l : List ℝ) :
    |l.sum| ≤ (l.map (fun z => |z|)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.sum_cons, List.map_cons]
      calc
        |a + rest.sum| ≤ |a| + |rest.sum| := abs_add_le _ _
        _ ≤ |a| + (rest.map (fun z => |z|)).sum := by linarith

lemma list_sum_map_le_length_mul_real {α : Type*} (l : List α) (g : α → ℝ) (C : ℝ)
    (hg0 : ∀ a ∈ l, 0 ≤ g a) (hgC : ∀ a ∈ l, g a ≤ C) :
    (l.map g).sum ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha0 := hg0 a (by simp)
      have haC := hgC a (by simp)
      have hr0 : ∀ b ∈ rest, 0 ≤ g b := by
        intro b hb
        exact hg0 b (by simp [hb])
      have hrC : ∀ b ∈ rest, g b ≤ C := by
        intro b hb
        exact hgC b (by simp [hb])
      have hrec := ih hr0 hrC
      nlinarith

lemma highTerms_length (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ) (M : ℕ) :
    (highTerms d u K α f M).length = (K + 1) ^ d := by
  classical
  simp [highTerms, gridList, card_gridNode]

lemma highTermWeight_nonneg (d K : ℕ) (α : MultiIndex d) (f : E d → ℝ)
    (τ : GridNode d K) : 0 ≤ highTermWeight d K α f τ := by
  classical
  by_cases hc : highCoeff d K α f τ = 0 <;> simp [highTermWeight, hc]

lemma highTermWeight_le_one (d K : ℕ) (α : MultiIndex d) (f : E d → ℝ)
    (τ : GridNode d K) : highTermWeight d K α f τ ≤ 1 := by
  classical
  by_cases hc : highCoeff d K α f τ = 0 <;> simp [highTermWeight, hc]

lemma highTermWeight_mem_zero_or_one (d K : ℕ) (α : MultiIndex d) (f : E d → ℝ)
    (τ : GridNode d K) :
    highTermWeight d K α f τ = 0 ∨ highTermWeight d K α f τ = 1 := by
  classical
  by_cases hc : highCoeff d K α f τ = 0
  · left; simp [highTermWeight, hc]
  · right; simp [highTermWeight, hc]

lemma highTermWeight_mul_eval (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ)
    (M : ℕ) (τ : GridNode d K) (x : E d) :
    highTermWeight d K α f τ * Net.eval (highTermNet d u K α f M τ) x =
      highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x := by
  classical
  by_cases hc : highCoeff d K α f τ = 0
  · simp [highTermWeight, highTermNet, hc]
  · simp [highTermWeight, highTermNet, hc, Net.eval_scaleFinal]

lemma pow_two_mul_inv_pow_le_half (d K r : ℕ) (hK : 2 ≤ K) (hr : d + 1 ≤ r) :
    (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ r ≤ (1 / 2 : ℝ) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2pow : (2 : ℝ) ^ d ≤ (K : ℝ) ^ d :=
    pow_le_pow_left₀ (by norm_num) hK2 d
  have hinv_base : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hinv_pow : ((K : ℝ)⁻¹) ^ r ≤ ((K : ℝ)⁻¹) ^ (d + 1) :=
    pow_le_pow_of_le_one (by positivity) hinv_base hr
  have hmul : (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ r ≤
      (K : ℝ) ^ d * ((K : ℝ)⁻¹) ^ (d + 1) :=
    mul_le_mul h2pow hinv_pow (by positivity) (pow_nonneg (by positivity) d)
  have heq : (K : ℝ) ^ d * ((K : ℝ)⁻¹) ^ (d + 1) = (K : ℝ)⁻¹ := by
    rw [pow_succ]
    calc
      (K : ℝ) ^ d * (((K : ℝ)⁻¹) ^ d * (K : ℝ)⁻¹)
          = ((K : ℝ) * (K : ℝ)⁻¹) ^ d * (K : ℝ)⁻¹ := by
              rw [mul_pow]
              ring
      _ = (K : ℝ)⁻¹ := by rw [mul_inv_cancel₀ hK0.ne', one_pow, one_mul]
  have hinv_half : (K : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hK2
  exact hmul.trans (heq.le.trans hinv_half)

lemma highTerms_abs_sum_le_half (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ) (M : ℕ)
    (hK : 2 ≤ K) (hM : 1 ≤ M) (hru : multiOrder α ≤ u)
    (s : ℝ) (hf : InHolder d s 1 f) (hord : multiOrder α ≤ holderOrder s)
    (hr : d + 1 ≤ multiOrder α) {x : E d} (hx : x ∈ cube d) :
    ((highTerms d u K α f M).map
      (fun p => |p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0|)).sum ≤ (1 / 2 : ℝ) := by
  classical
  let xv : Fin d → ℝ := fun i => x.ofLp i
  let g : GridNode d K → ℝ := fun τ =>
    |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x|
  have hmap : ((highTerms d u K α f M).map
        (fun p => |p.2 * Net.evalVec p.1 xv 0|)).sum =
      ((gridList d K).map g).sum := by
    simp only [highTerms, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro τ _hτ
    simp only [Function.comp_apply, g]
    have hev : Net.evalVec (highTermNet d u K α f M τ) xv 0 =
        Net.eval (highTermNet d u K α f M τ) x := by
      rfl
    rw [hev, highTermWeight_mul_eval]
  rw [hmap, gridList_sum]
  let support : Finset (GridNode d K) :=
    Finset.univ.filter (fun τ : GridNode d K => 0 < Psi d K τ x)
  have hsum_eq : (∑ τ : GridNode d K,
        |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x|) =
      ∑ τ ∈ support,
        |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x| := by
    symm
    apply Finset.sum_subset
    · intro τ _; simp
    · intro τ _ hnot
      have hnotpos : ¬ 0 < Psi d K τ x := by simpa [support] using hnot
      have hpsi0 : Psi d K τ x = 0 :=
        le_antisymm (le_of_not_gt hnotpos) (Psi_nonneg τ x)
      have hbase0 := highLocalBaseNet_zero_of_Psi_zero d u K α τ M hM x hpsi0
      simp [hbase0]
  have hKpos : 0 < K := by omega
  have hcrow : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by norm_num
  calc
    (∑ τ : GridNode d K,
        |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x|)
        = ∑ τ ∈ support,
            |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x| := hsum_eq
    _ ≤ ∑ _τ ∈ support, ((K : ℝ)⁻¹) ^ multiOrder α := by
          apply Finset.sum_le_sum
          intro τ hτ
          have hcoeff := highCoeff_abs_le_one hf K hKpos α τ hord
          have hrange := highLocalBaseNet_range d u K α τ M hM x hru
          have hbase0 : 0 ≤ |Net.eval (highLocalBaseNet d u K α τ M) x| := abs_nonneg _
          calc
            |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x|
                = |highCoeff d K α f τ| *
                    |Net.eval (highLocalBaseNet d u K α τ M) x| := abs_mul _ _
            _ ≤ 1 * ((K : ℝ)⁻¹) ^ multiOrder α :=
                  mul_le_mul hcoeff hrange hbase0 (by norm_num)
            _ = ((K : ℝ)⁻¹) ^ multiOrder α := one_mul _
    _ = (support.card : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ d : ℕ) : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast highPsi_support_card_le d K hKpos hx
    _ = (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α := by rw [hcrow]
    _ ≤ (1 / 2 : ℝ) := pow_two_mul_inv_pow_le_half d K (multiOrder α) hK hr

lemma highTerms_prefix_abs_le_half (d u K : ℕ) (s : ℝ) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) (hK : 2 ≤ K) (hM : 1 ≤ M) (hru : multiOrder α ≤ u)
    (hf : InHolder d s 1 f) (hord : multiOrder α ≤ holderOrder s)
    (hr : d + 1 ≤ multiOrder α) {x : E d} (hx : x ∈ cube d)
    {pref rest : List (Net d 1 × ℝ)}
    (hpref : pref ++ rest = highTerms d u K α f M) :
    |(pref.map (fun p =>
        p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).sum| ≤ (1 / 2 : ℝ) := by
  classical
  let vals : List ℝ := (highTerms d u K α f M).map
    (fun p => p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)
  have hval_nonneg : ∀ y ∈ vals.map (fun z => |z|), 0 ≤ y := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨z, _hz, rfl⟩
    exact abs_nonneg z
  have hpref_map : pref.map (fun p =>
      p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) = vals.take pref.length := by
    have h := congrArg (List.map (fun p : Net d 1 × ℝ =>
      p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)) hpref
    simp only [List.map_append] at h
    have hleft : List.map (fun p : Net d 1 × ℝ =>
        p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) pref ++
        List.map (fun p : Net d 1 × ℝ =>
          p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) rest = vals := by
      simpa [vals] using h
    calc
      List.map (fun p : Net d 1 × ℝ =>
          p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) pref
          = (List.map (fun p : Net d 1 × ℝ =>
              p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) pref ++
              List.map (fun p : Net d 1 × ℝ =>
                p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) rest).take
                (List.map (fun p : Net d 1 × ℝ =>
                  p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) pref).length := by
            rw [List.take_left]
      _ = vals.take pref.length := by
            rw [hleft]
            simp [List.length_map]
  have hprefix : |(pref.map (fun p =>
      p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).sum| ≤
      ((pref.map (fun p =>
        p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).map (fun z => |z|)).sum := by
    exact list_abs_sum_le_sum_abs _
  have hmaplen : ((pref.map (fun p =>
      p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).map (fun z => |z|)) =
      (vals.map (fun z => |z|)).take pref.length := by
    rw [hpref_map, List.map_take]
  have hcalc := list_sum_take_le_sum (vals.map (fun z => |z|)) pref.length hval_nonneg
  have hfull := highTerms_abs_sum_le_half d u K α f M hK hM hru s hf hord hr hx
  have hfull_vals : (vals.map (fun z => |z|)).sum ≤ (1 / 2 : ℝ) := by
    have hmap_eq : vals.map (fun z => |z|) =
        (highTerms d u K α f M).map (fun p =>
          |p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0|) := by
      dsimp [vals]
      rw [List.map_map]
      rfl
    rw [hmap_eq]
    exact hfull
  refine hprefix.trans ?_
  rw [hmaplen]
  exact hcalc.trans hfull_vals

lemma highTerms_sum_eval (d u K : ℕ) (α : MultiIndex d) (f : E d → ℝ) (M : ℕ)
    (x : E d) :
    ((highTerms d u K α f M).map (fun p =>
      p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).sum =
      ∑ τ : GridNode d K,
        highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x := by
  classical
  have hmap : (highTerms d u K α f M).map (fun p =>
        p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0) =
      (gridList d K).map (fun τ : GridNode d K =>
        highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x) := by
    simp only [highTerms, List.map_map]
    apply List.map_congr_left
    intro τ _hτ
    simp only [Function.comp_apply]
    have hev : Net.evalVec (highTermNet d u K α f M τ)
        (fun i => x.ofLp i) 0 = Net.eval (highTermNet d u K α f M τ) x := rfl
    rw [hev, highTermWeight_mul_eval]
  rw [hmap, gridList_sum]

lemma highSerialNet_eval (d u K : ℕ) (s : ℝ) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) (hd : 1 ≤ d) (hK : 2 ≤ K) (hM : 1 ≤ M)
    (hru : multiOrder α ≤ u)
    (hf : InHolder d s 1 f) (hord : multiOrder α ≤ holderOrder s)
    (hr : d + 1 ≤ multiOrder α) {x : E d} (hx : x ∈ cube d) :
    Net.eval (highSerialNet d u K α f M) x =
      ∑ τ : GridNode d K,
        highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x := by
  classical
  let xv : Fin d → ℝ := fun i => x.ofLp i
  let st : Fin (1 + d) → ℝ := (initLayer d).apply xv
  let terms := highTerms d u K α f M
  let Γ := highGamma d u K α
  have hKpos : 0 < K := by omega
  have hΓpos : 0 < Γ := highGamma_pos d u K hd hKpos α
  have hacc : (accHigh d).val < 1 := by simp [accHigh]
  have hstate : ∀ i, 0 ≤ st i :=
    initLayer_range d (fun i => (hx i).1)
  have hpos : ∀ net a, (net, a) ∈ terms →
      match net with | .affine _ => True | .relu _ _ => 0 < Net.ssnpp net := by
    intro net a hmem
    rcases List.mem_map.mp hmem with ⟨τ, _hτ, hpair⟩
    injection hpair with hnet ha
    subst net
    subst a
    exact highTermNet_hpos d u K hd hKpos α f M τ
  have ha : ∀ net a, (net, a) ∈ terms → 0 ≤ a := by
    intro net a hmem
    rcases List.mem_map.mp hmem with ⟨τ, _hτ, hpair⟩
    injection hpair with hnet ha
    subst a
    exact highTermWeight_nonneg d K α f τ
  have hpart : ∀ (pref rest : List (Net d 1 × ℝ)), pref ++ rest = terms →
      0 ≤ st (accHigh d) + (pref.map
        (fun p => p.2 * Net.evalVec p.1
          (Layer.tailPart 1 d st) 0)).sum := by
    intro pref rest hpref
    have hst0 : st (accHigh d) = 1 := by
      simpa [st, accHigh] using initLayer_apply_zero d xv
    have htail : Layer.tailPart 1 d st = xv := initLayer_tail d xv
    have hpabs := highTerms_prefix_abs_le_half d u K s α f M hK hM hru hf hord hr hx
      (pref := pref) (rest := rest) (by simpa [terms] using hpref)
    have hpabs' : |(pref.map (fun p =>
        p.2 * Net.evalVec p.1 (Layer.tailPart 1 d st) 0)).sum| ≤ (1 / 2 : ℝ) := by
      simpa [htail] using hpabs
    have hlow := (abs_le.mp hpabs').1
    linarith
  have hser := ActNet.evalVec_serialUpdates 1 d (accHigh d) Γ terms st
    hacc hstate hΓpos hpos ha hpart
  have hstart : ActNet.evalVec (ActNet.start (initLayer d)) xv = st :=
    eval_start_initLayer d xv (fun i => (hx i).1)
  have hact : ActNet.evalVec (highSerialAct d u K α f M) xv =
      Function.update st (accHigh d)
        (st (accHigh d) + (terms.map (fun p =>
          p.2 * Net.evalVec p.1 (Layer.tailPart 1 d st) 0)).sum) := by
    rw [highSerialAct, ActNet.evalVec_comp, hstart]
    exact hser
  have htail : Layer.tailPart 1 d st = xv := initLayer_tail d xv
  have hsum_terms : (terms.map (fun p =>
      p.2 * Net.evalVec p.1 (Layer.tailPart 1 d st) 0)).sum =
      (terms.map (fun p =>
        p.2 * Net.evalVec p.1 xv 0)).sum := by
    rw [htail]
  have hsum := highTerms_sum_eval d u K α f M x
  rw [Net.eval, highSerialNet, ActNet.evalVec_finish, hact]
  have hsum' : (terms.map (fun p =>
      p.2 * Net.evalVec p.1 (Layer.tailPart 1 d st) 0)).sum =
      ∑ τ : GridNode d K,
        highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x := by
    rw [hsum_terms]
    exact hsum
  rw [readoutLayer_apply]
  let S : ℝ := ∑ τ : GridNode d K,
    highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x
  have hupd : Function.update st (accHigh d)
      (st (accHigh d) + (terms.map (fun p =>
        p.2 * Net.evalVec p.1 (Layer.tailPart 1 d st) 0)).sum)
        (0 : Fin (1 + d)) = 1 + S := by
    have hzero : (0 : Fin (1 + d)) = accHigh d := by
      apply Fin.ext
      simp [accHigh]
    have hst0 : st (accHigh d) = 1 := by
      simpa [st, accHigh] using initLayer_apply_zero d xv
    rw [hzero, Function.update_self, hst0, hsum']
  rw [hupd]
  ring

lemma highLocal_eval_sub_taylor (d u K : ℕ) (s : ℝ) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) (τ : GridNode d K) (x : E d)
    (hK : 0 < K) (hM : 1 ≤ M) (hru : multiOrder α ≤ u)
    (hf : InHolder d s 1 f) (hord : multiOrder α ≤ holderOrder s) :
    |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
      highTaylorComponent d K α f τ x| ≤
      ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := by
  let c := highCoeff d K α f τ
  let t : ℝ := Psi d K τ x *
    monoPow α (fun i => x.ofLp i - (gridPoint d K τ).ofLp i)
  have herr0 := highLocalBaseNet_error d u K α τ M hM x hK hru
  have hexact := highLocal_exact d u K α τ x hK hru
  have hbase_err : |Net.eval (highLocalBaseNet d u K α τ M) x - t| ≤
      ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := by
    dsimp [t]
    rw [← hexact]
    exact herr0
  have hcoeff := highCoeff_abs_le_one hf K hK α τ hord
  have he0 : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := by positivity
  calc
    |c * Net.eval (highLocalBaseNet d u K α τ M) x -
        highTaylorComponent d K α f τ x|
        = |c * (Net.eval (highLocalBaseNet d u K α τ M) x - t)| := by
            have heq : c * Net.eval (highLocalBaseNet d u K α τ M) x -
                highTaylorComponent d K α f τ x =
                c * (Net.eval (highLocalBaseNet d u K α τ M) x - t) := by
              simp [c, t, highTaylorComponent, mul_sub]
            rw [heq]
    _ = |c| * |Net.eval (highLocalBaseNet d u K α τ M) x - t| := abs_mul _ _
    _ ≤ 1 * (((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M)) :=
          mul_le_mul hcoeff hbase_err (abs_nonneg _) (by norm_num)
    _ = ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := one_mul _

lemma highSerialNet_error (d u K : ℕ) (s : ℝ) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) (hd : 1 ≤ d) (hK : 2 ≤ K) (hM : 1 ≤ M)
    (hru : multiOrder α ≤ u) (hf : InHolder d s 1 f)
    (hord : multiOrder α ≤ holderOrder s) (hr : d + 1 ≤ multiOrder α)
    {x : E d} (hx : x ∈ cube d) :
    |Net.eval (highSerialNet d u K α f M) x - highTaylor d K α f x| ≤
      (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := by
  classical
  have hKpos : 0 < K := by omega
  rw [highSerialNet_eval d u K s α f M hd hK hM hru hf hord hr hx, highTaylor,
    ← Finset.sum_sub_distrib]
  have habs0 := Finset.abs_sum_le_sum_abs
    (fun τ : GridNode d K =>
      highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
        highTaylorComponent d K α f τ x) Finset.univ
  have habs : |∑ τ : GridNode d K,
      (highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
        highTaylorComponent d K α f τ x)| ≤
      ∑ τ : GridNode d K,
        |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
          highTaylorComponent d K α f τ x| := by
    simpa using habs0
  refine habs.trans ?_
  let support : Finset (GridNode d K) :=
    Finset.univ.filter (fun τ : GridNode d K => 0 < Psi d K τ x)
  have hsum_eq : (∑ τ : GridNode d K,
        |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
          highTaylorComponent d K α f τ x|) =
      ∑ τ ∈ support,
        |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
          highTaylorComponent d K α f τ x| := by
    symm
    apply Finset.sum_subset
    · intro τ _; simp
    · intro τ _ hnot
      have hnotpos : ¬ 0 < Psi d K τ x := by simpa [support] using hnot
      have hpsi0 : Psi d K τ x = 0 :=
        le_antisymm (le_of_not_gt hnotpos) (Psi_nonneg τ x)
      have hbase0 := highLocalBaseNet_zero_of_Psi_zero d u K α τ M hM x hpsi0
      simp [hbase0, highTaylorComponent, hpsi0]
  have hC0 : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := by positivity
  calc
    (∑ τ : GridNode d K,
        |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
          highTaylorComponent d K α f τ x|)
        = ∑ τ ∈ support,
            |highCoeff d K α f τ * Net.eval (highLocalBaseNet d u K α τ M) x -
              highTaylorComponent d K α f τ x| := hsum_eq
    _ ≤ ∑ _τ ∈ support,
          ((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M) := by
          apply Finset.sum_le_sum
          intro τ _hτ
          exact highLocal_eval_sub_taylor d u K s α f M τ x
            hKpos hM hru hf hord
    _ = (support.card : ℝ) *
          (((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ d : ℕ) : ℝ) *
          (((K : ℝ)⁻¹) ^ multiOrder α * (1 / 2 : ℝ) ^ (2 * M)) := by
          apply mul_le_mul_of_nonneg_right _ hC0
          exact_mod_cast highPsi_support_card_le d K hKpos hx
    _ = (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α *
          (1 / 2 : ℝ) ^ (2 * M) := by
          rw [show ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d by norm_num]
          ring

lemma depth_highSerialNet_le (d u K : ℕ) (hd : 1 ≤ d) (hK : 0 < K) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    (highSerialNet d u K α f M).depth ≤
      2 ^ d * (highPadBits (d + u) * (highPadLog (d + u) + 2) + 6) *
        K ^ d * (M + 1) := by
  classical
  let τ0 : GridNode d K := 0
  let D := (highLocalBaseNet d u K α τ0 M).depth
  let N : ℕ := (K + 1) ^ d
  let C : ℕ := highPadBits (d + u) * (highPadLog (d + u) + 2) + 6
  have htermsDepth : ∀ p ∈ highTerms d u K α f M, p.1.depth + 1 ≤ D + 1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨τ, hτ, rfl⟩
    have hle := highTermNet_depth_le d u K hd α f M τ
    have hloc := depth_highLocalBaseNet d u K α τ M hM
    have hloc0 := depth_highLocalBaseNet d u K α τ0 M hM
    dsimp [D]
    rw [hloc] at hle
    rw [hloc0]
    omega
  have hsum := list_sum_le_length_mul (highTerms d u K α f M)
    (fun p => p.1.depth + 1) (D + 1) htermsDepth
  have hlen := highTerms_length d u K α f M
  have hser := serialUpdates_depth_le 1 d (accHigh d) (highGamma d u K α)
    (highTerms d u K α f M)
  have hfinish : (highSerialNet d u K α f M).depth =
      (highSerialAct d u K α f M).depth := by
    simp [highSerialNet, ActNet.depth_finish]
  have hact : (highSerialAct d u K α f M).depth =
      1 + ActNet.depth (ActNet.serialUpdates 1 d (accHigh d)
        (highGamma d u K α) (highTerms d u K α f M)) := by
    simp [highSerialAct, ActNet.depth_comp, ActNet.start, ActNet.depth]
  have hstep1 : (highSerialNet d u K α f M).depth ≤ 1 + N * (D + 1) := by
    rw [hfinish, hact]
    have hser2 := hser.trans hsum
    rw [hlen] at hser2
    have hser3 : ActNet.depth (ActNet.serialUpdates 1 d (accHigh d)
        (highGamma d u K α) (highTerms d u K α f M)) ≤ N * (D + 1) := by
      simpa [N] using hser2
    omega
  have hD : D + 2 ≤ C * (M + 1) := by
    dsimp [D, C]
    rw [depth_highLocalBaseNet d u K α τ0 M hM]
    let m := highPadBits (d + u)
    let L := highPadLog (d + u)
    change m * (M + L + 2) + 4 + 2 ≤ (m * (L + 2) + 6) * (M + 1)
    calc
      m * (M + L + 2) + 4 + 2 = m * M + (m * (L + 2) + 6) := by ring
      _ ≤ (m * (L + 2) + 6) * M + (m * (L + 2) + 6) := by
            have hmL : m ≤ m * (L + 2) := by
              exact Nat.le_mul_of_pos_right m (by omega : 0 < L + 2)
            have hmUl : m ≤ m * (L + 2) + 6 := hmL.trans (Nat.le_add_right _ 6)
            have hmM : m * M ≤ (m * (L + 2) + 6) * M :=
              Nat.mul_le_mul_right M hmUl
            omega
      _ = (m * (L + 2) + 6) * (M + 1) := by ring
  have hN1 : 1 ≤ N := by
    dsimp [N]
    have hpos : 0 < (K + 1) ^ d := pow_pos (Nat.succ_pos K) d
    omega
  have hstep2 : 1 + N * (D + 1) ≤ N * (D + 2) := by
    have : 1 ≤ N := hN1
    nlinarith
  have hKD : (K + 1) ^ d ≤ 2 ^ d * K ^ d := by
    have hK1 : 1 ≤ K := by omega
    have hbase : K + 1 ≤ 2 * K := by omega
    have hpow : (K + 1) ^ d ≤ (2 * K) ^ d :=
      Nat.pow_le_pow_left hbase d
    simpa [mul_pow] using hpow
  have hstep3 : N * (D + 2) ≤ (2 ^ d * K ^ d) * (C * (M + 1)) := by
    dsimp [N]
    exact mul_le_mul hKD hD (by omega) (by positivity)
  calc
    (highSerialNet d u K α f M).depth
        ≤ 1 + N * (D + 1) := hstep1
    _ ≤ N * (D + 2) := hstep2
    _ ≤ (2 ^ d * K ^ d) * (C * (M + 1)) := hstep3
    _ = 2 ^ d * (highPadBits (d + u) * (highPadLog (d + u) + 2) + 6) *
          K ^ d * (M + 1) := by dsimp [C]; ring

lemma width_highSerialNet_le (d u K : ℕ) (hd : 1 ≤ d) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) :
    (highSerialNet d u K α f M).width ≤
      max (4 * d) (11 * highBranchCount α * highPadPower (d + u)) + (d + 1) := by
  classical
  let B := max (4 * d) (11 * highBranchCount α * highPadPower (d + u))
  let Q := B + (1 + d)
  have hbase : 1 + d ≤ Q := by omega
  have hterms : ∀ net a, (net, a) ∈ highTerms d u K α f M → 1 + d + net.width ≤ Q := by
    intro net a hmem
    rcases List.mem_map.mp hmem with ⟨τ, _hτ, hpair⟩
    injection hpair with hnet ha
    subst net
    have hw := highTermNet_width_le d u K hd α f M τ
    have hB : (highTermNet d u K α f M τ).width ≤ B := by simpa [B] using hw
    dsimp [Q]
    omega
  have hser := serialUpdates_width_le 1 d (accHigh d) (highGamma d u K α) Q
    (highTerms d u K α f M) hbase hterms
  have hstart : ActNet.width (ActNet.start (initLayer d)) ≤ Q := by
    have : ActNet.width (ActNet.start (initLayer d)) = 1 + d := by
      simp [ActNet.start, ActNet.width]
    rw [this]
    exact hbase
  have hact : ActNet.width (highSerialAct d u K α f M) ≤ Q := by
    unfold highSerialAct
    exact (ActNet.width_comp _ _).trans (max_le hstart hser)
  have h1Q : 1 ≤ Q := by dsimp [Q, B]; omega
  have hfin : (highSerialNet d u K α f M).width ≤ Q := by
    unfold highSerialNet
    rw [ActNet.width_finish]
    exact max_le hact (by omega)
  have hfinal : max (4 * d) (11 * highBranchCount α * highPadPower (d + u)) + (d + 1) =
      B + (1 + d) := by dsimp [B]; omega
  rw [hfinal]
  exact hfin

lemma list_prod_le_pow_of_nonneg (l : List ℝ) (x : ℝ) (hx0 : 0 ≤ x)
    (h : ∀ a ∈ l, 0 ≤ a ∧ a ≤ x) : l.prod ≤ x ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ]
      have ha := h a (by simp)
      have hr : ∀ b ∈ rest, 0 ≤ b ∧ b ≤ x := by
        intro b hb
        exact h b (by simp [hb])
      have hrec := ih hr
      have hxpow : 0 ≤ x ^ rest.length := pow_nonneg hx0 _
      calc
        a * rest.prod ≤ x * x ^ rest.length :=
          mul_le_mul ha.2 hrec (List.prod_nonneg (by
            intro b hb; exact (hr b hb).1)) hx0
        _ = x ^ rest.length * x := by ring
        _ = x ^ (rest.length + 1) := by rw [pow_succ]

lemma highTerms_prod_le_exp (d u K : ℕ) (hd : 1 ≤ d) (hK : 0 < K) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) (hr : d + 1 ≤ multiOrder α) :
    ((highTerms d u K α f M).map
        (fun p => 1 + p.2 * highGamma d u K α)).prod ≤
      Real.exp (highUniformConst d u * ((2 : ℝ) ^ d)) := by
  classical
  let Γ := highGamma d u K α
  let C := highUniformConst d u
  let N := (K + 1) ^ d
  have hΓpos : 0 < Γ := highGamma_pos d u K hd hK α
  have hΓ0 : 0 ≤ Γ := le_of_lt hΓpos
  have hCpos : 0 < C := highUniformConst_pos d u hd
  have hC0 : 0 ≤ C := le_of_lt hCpos
  have hfac : ∀ x ∈ (highTerms d u K α f M).map (fun p => 1 + p.2 * Γ),
      x ≤ 1 + Γ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨net, a⟩, hmem, rfl⟩
    rcases List.mem_map.mp hmem with ⟨τ, _hτ, hpair⟩
    injection hpair with _hnet ha
    subst a
    have ha0 := highTermWeight_nonneg d K α f τ
    have ha1 := highTermWeight_le_one d K α f τ
    have hle : highTermWeight d K α f τ * Γ ≤ Γ :=
      mul_le_of_le_one_left hΓ0 ha1
    linarith
  have hfac0 : ∀ x ∈ (highTerms d u K α f M).map (fun p => 1 + p.2 * Γ),
      0 ≤ x ∧ x ≤ 1 + Γ := by
    intro x hx
    constructor
    · rcases List.mem_map.mp hx with ⟨⟨net, a⟩, hmem, rfl⟩
      rcases List.mem_map.mp hmem with ⟨τ, _hτ, hpair⟩
      injection hpair with _hnet ha
      subst a
      have ha0 := highTermWeight_nonneg d K α f τ
      have := mul_nonneg ha0 hΓ0
      linarith
    · exact hfac x hx
  have hprod1raw := list_prod_le_pow_of_nonneg
    ((highTerms d u K α f M).map (fun p => 1 + p.2 * Γ)) (1 + Γ)
    (by linarith) hfac0
  have hlenmap : ((highTerms d u K α f M).map (fun p => 1 + p.2 * Γ)).length =
      (highTerms d u K α f M).length := by simp
  have hprod1 : ((highTerms d u K α f M).map (fun p => 1 + p.2 * Γ)).prod ≤
      (1 + Γ) ^ (highTerms d u K α f M).length := by
    simpa [hlenmap] using hprod1raw
  have hlen := highTerms_length d u K α f M
  rw [hlen] at hprod1
  have hexp1 : 1 + Γ ≤ Real.exp Γ := by
    have h := Real.add_one_le_exp Γ
    linarith
  have hpowexp : (1 + Γ) ^ N ≤ (Real.exp Γ) ^ N :=
    pow_le_pow_left₀ (by linarith) hexp1 N
  have hNΓ : (N : ℝ) * Γ ≤ C * ((2 : ℝ) ^ d) := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
    have hNK : ((K + 1 : ℕ) ^ d : ℝ) ≤ ((2 : ℝ) ^ d) * (K : ℝ) ^ d := by
      have hb : K + 1 ≤ 2 * K := by omega
      have hnat : (K + 1) ^ d ≤ 2 ^ d * K ^ d := by
        have := Nat.pow_le_pow_left hb d
        simpa [mul_pow] using this
      exact_mod_cast hnat
    have hKpow : (K : ℝ) ^ (d + 1) ≤ (K : ℝ) ^ multiOrder α :=
      pow_le_pow_right₀ hK1 hr
    have hinv0 : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α := by positivity
    have hKmul : (K : ℝ) ^ (d + 1) * ((K : ℝ)⁻¹) ^ multiOrder α ≤ 1 := by
      calc
        (K : ℝ) ^ (d + 1) * ((K : ℝ)⁻¹) ^ multiOrder α
            ≤ (K : ℝ) ^ multiOrder α * ((K : ℝ)⁻¹) ^ multiOrder α :=
              mul_le_mul_of_nonneg_right hKpow hinv0
        _ = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hKne, one_pow]
    have hbase : ((K + 1 : ℕ) ^ d : ℝ) *
        ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) ≤ ((2 : ℝ) ^ d) := by
      have h1 : ((K + 1 : ℕ) ^ d : ℝ) * (K : ℝ) ≤
          ((2 : ℝ) ^ d) * (K : ℝ) ^ (d + 1) := by
        have := mul_le_mul_of_nonneg_right hNK (show (0 : ℝ) ≤ K by positivity)
        calc
          ((K + 1 : ℕ) ^ d : ℝ) * (K : ℝ)
              ≤ (((2 : ℝ) ^ d) * (K : ℝ) ^ d) * (K : ℝ) := this
          _ = ((2 : ℝ) ^ d) * (K : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
      calc
        ((K + 1 : ℕ) ^ d : ℝ) * ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α)
            = (((K + 1 : ℕ) ^ d : ℝ) * (K : ℝ)) *
                ((K : ℝ)⁻¹) ^ multiOrder α := by ring
        _ ≤ (((2 : ℝ) ^ d) * (K : ℝ) ^ (d + 1)) *
                ((K : ℝ)⁻¹) ^ multiOrder α :=
              mul_le_mul_of_nonneg_right h1 hinv0
        _ = ((2 : ℝ) ^ d) *
              ((K : ℝ) ^ (d + 1) * ((K : ℝ)⁻¹) ^ multiOrder α) := by ring
        _ ≤ ((2 : ℝ) ^ d) * 1 :=
              mul_le_mul_of_nonneg_left hKmul (by positivity)
        _ = ((2 : ℝ) ^ d) := mul_one _
    have hNcast : (N : ℝ) = ((K + 1 : ℕ) ^ d : ℝ) := by simp [N]
    have hbase' : (N : ℝ) * ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α) ≤
        ((2 : ℝ) ^ d) := by simpa [N] using hbase
    calc
      (N : ℝ) * Γ = C * ((N : ℝ) *
          ((K : ℝ) * ((K : ℝ)⁻¹) ^ multiOrder α)) := by
            dsimp [Γ, highGamma]; ring
      _ ≤ C * ((2 : ℝ) ^ d) := mul_le_mul_of_nonneg_left hbase' hC0
  have hNΓ' : (N : ℝ) * Γ ≤ C * ((2 : ℝ) ^ d) := hNΓ
  calc
    ((highTerms d u K α f M).map (fun p => 1 + p.2 * Γ)).prod
        ≤ (1 + Γ) ^ N := hprod1
    _ ≤ (Real.exp Γ) ^ N := hpowexp
    _ = Real.exp ((N : ℝ) * Γ) := (Real.exp_nat_mul Γ N).symm
    _ ≤ Real.exp (C * ((2 : ℝ) ^ d)) := Real.exp_le_exp.mpr hNΓ'
    _ = Real.exp (highUniformConst d u * ((2 : ℝ) ^ d)) := rfl

lemma ssnpp_highSerialNet_le (d u K : ℕ) (s : ℝ) (hd : 1 ≤ d) (hK : 0 < K)
    (α : MultiIndex d) (f : E d → ℝ) (M : ℕ) (hM : 1 ≤ M) (hf : InHolder d s 1 f)
    (hord : multiOrder α ≤ holderOrder s) (hr : d + 1 ≤ multiOrder α) :
    Net.ssnpp (highSerialNet d u K α f M) ≤
      Real.exp (highUniformConst d u * ((2 : ℝ) ^ d)) := by
  classical
  let Γ := highGamma d u K α
  have hΓpos : 0 < Γ := highGamma_pos d u K hd hK α
  have hpos : ∀ net a, (net, a) ∈ highTerms d u K α f M →
      match net with
      | .affine _ => True
      | .relu _ _ => 0 < Net.ssnpp net := by
    intro net a hmem
    rcases List.mem_map.mp hmem with ⟨τ, _hτ, hpair⟩
    injection hpair with hnet ha
    subst net
    subst a
    exact highTermNet_hpos d u K hd hK α f M τ
  have ha : ∀ net a, (net, a) ∈ highTerms d u K α f M →
      0 ≤ a ∧ Net.ssnpp net ≤ Γ := by
    intro net a hmem
    rcases List.mem_map.mp hmem with ⟨τ, _hτ, hpair⟩
    injection hpair with hnet ha
    subst net
    subst a
    exact ⟨highTermWeight_nonneg d K α f τ,
      highTermNet_ssnpp_le_gamma d u K s hd hK α f M hM τ hf hord⟩
  have hserialFB := ActNet.fineBound_serialUpdates 1 d (accHigh d) Γ
    (highTerms d u K α f M) hΓpos hpos ha
  have hcompFB := ActNet.comp_fineBound (ActNet.start (initLayer d))
    (ActNet.serialUpdates 1 d (accHigh d) Γ (highTerms d u K α f M))
    (start_initLayer_fineBound d) hserialFB
  have hss := ActNet.ssnppAux_finish_le_fineBound
    (highSerialAct d u K α f M) (readoutLayer d)
    ({Finset.univ} : Finset (Finset (Fin d))) (singleton_univ_nonempty d)
    hcompFB (readoutLayer_boundOn d _)
  have hss' : Net.ssnpp (highSerialNet d u K α f M) ≤
      ((highTerms d u K α f M).map
        (fun p => 1 + p.2 * Γ)).prod := by
    simpa [highSerialNet, highSerialAct, Net.ssnpp, Γ, highGamma] using hss
  exact hss'.trans (highTerms_prod_le_exp d u K hd hK α f M hr)

lemma highSerialNet_width_le_const (d u K : ℕ) (hd : 1 ≤ d) (α : MultiIndex d)
    (f : E d → ℝ) (M : ℕ) :
    (highSerialNet d u K α f M).width ≤ highWidthConst d u := by
  classical
  have hcard : highActiveCard α ≤ d := high_sum_active_card_le α
  have hbc : highBranchCount α ≤ 2 ^ d := by
    unfold highBranchCount
    exact Nat.pow_le_pow_right (by norm_num) hcard
  let P := highPadPower (d + u)
  have hmul : 11 * highBranchCount α * P ≤ 11 * 2 ^ d * P :=
    Nat.mul_le_mul_right P (Nat.mul_le_mul_left 11 hbc)
  have hmax : max (4 * d) (11 * highBranchCount α * P) ≤
      max (4 * d) (11 * 2 ^ d * P) := by
    apply max_le
    · exact le_max_left _ _
    · exact hmul.trans (le_max_right _ _)
  have hbase := width_highSerialNet_le d u K hd α f M
  calc
    (highSerialNet d u K α f M).width
        ≤ max (4 * d) (11 * highBranchCount α * P) + (d + 1) := hbase
    _ ≤ max (4 * d) (11 * 2 ^ d * P) + (d + 1) :=
          Nat.add_le_add_right hmax (d + 1)
    _ ≤ highWidthConst d u := by
          unfold highWidthConst
          exact le_max_right _ _

lemma highSerialNet_depth_le_of_division (d u K : ℕ) (hd : 1 ≤ d) (hK : 0 < K)
    (α : MultiIndex d) (f : E d → ℝ)
    (hL : 2 * highDepthConst d u * K ^ d ≤ L) :
    (highSerialNet d u K α f
      (L / (2 * highDepthConst d u * K ^ d))).depth ≤ L := by
  let C := highDepthConst d u
  let r := C * K ^ d
  let q := 2 * r
  let M := L / q
  have hCpos : 0 < C := highDepthConst_pos d u
  have hKpos : 0 < K ^ d := pow_pos hK d
  have hrpos : 0 < r := mul_pos hCpos hKpos
  have hqpos : 0 < q := by dsimp [q]; omega
  have hM : M = L / (2 * highDepthConst d u * K ^ d) := by
    dsimp [M, q, r, C]
    rw [show 2 * highDepthConst d u * K ^ d = 2 * (highDepthConst d u * K ^ d) by ring]
  have hdep := depth_highSerialNet_le d u K hd hK α f M (by
    have hq_le_L : q ≤ L := by
      dsimp [q, r, C]
      simpa [mul_assoc] using hL
    exact Nat.one_le_div_iff hqpos |>.mpr hq_le_L)
  have hMcast : (M : ℝ) ≤ (L : ℝ) / (q : ℝ) := by
    simpa [M] using (Nat.cast_div_le (α := ℝ) (m := L) (n := q))
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hL_real : 2 * (r : ℝ) ≤ (L : ℝ) := by
    have h : 2 * (r : ℕ) ≤ L := by
      simpa [r, C, mul_assoc] using hL
    exact_mod_cast h
  have hr_le_half : (r : ℝ) ≤ (L : ℝ) / 2 := by linarith
  have hdepR : ((highSerialNet d u K α f M).depth : ℝ) ≤
      ((C : ℝ) * (K : ℝ) ^ d) * ((M : ℝ) + 1) := by
    have h := hdep
    dsimp [C] at h ⊢
    exact_mod_cast h
  have hCR : (C : ℝ) * (K : ℝ) ^ d = (r : ℝ) := by
    simp [r]
  have hqR : (q : ℝ) = 2 * (r : ℝ) := by
    dsimp [q, r]
    norm_num
  have hstep : ((M : ℝ) + 1) ≤ (L : ℝ) / (2 * (r : ℝ)) + 1 := by
    have hdiv : (L : ℝ) / (2 * (r : ℝ)) = (L : ℝ) / (q : ℝ) := by rw [hqR]
    rw [hdiv]
    linarith [hMcast]
  have hmul : (r : ℝ) * ((L : ℝ) / (2 * (r : ℝ)) + 1) =
      (L : ℝ) / 2 + (r : ℝ) := by
    field_simp [ne_of_gt hr_real_pos]
  have hfinalR : ((highSerialNet d u K α f M).depth : ℝ) ≤ (L : ℝ) := by
    calc
      ((highSerialNet d u K α f M).depth : ℝ)
          ≤ ((C : ℝ) * (K : ℝ) ^ d) * ((M : ℝ) + 1) := hdepR
      _ = (r : ℝ) * ((M : ℝ) + 1) := by rw [hCR]
      _ ≤ (r : ℝ) * ((L : ℝ) / (2 * (r : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left hstep (le_of_lt hr_real_pos)
      _ = (L : ℝ) / 2 + (r : ℝ) := hmul
      _ ≤ (L : ℝ) := by linarith
  have hfinal : (highSerialNet d u K α f M).depth ≤ L := by exact_mod_cast hfinalR
  simpa [hM] using hfinal

lemma half_pow_div_le (L r M : ℕ) (hr : 0 < r) (hM : M = L / (2 * r)) :
    (1 / 2 : ℝ) ^ (2 * M) ≤
      4 * Real.rpow (1 / 2 : ℝ) ((L : ℝ) / (r : ℝ)) := by
  let q := 2 * r
  have hqpos : 0 < q := by dsimp [q]; omega
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hdivmod : q * M + L % q = L := by
    have hMq : M = L / q := by rw [hM]
    rw [hMq]
    exact Nat.div_add_mod L q
  have hmodlt : L % q < q := Nat.mod_lt L hqpos
  have hLltNat : L < q * (M + 1) := by
    calc
      L = q * M + L % q := hdivmod.symm
      _ < q * M + q := Nat.add_lt_add_left hmodlt (q * M)
      _ = q * (M + 1) := by ring
  have hLlt : (L : ℝ) < (q : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hLltNat
  have hdivlt : (L : ℝ) / (q : ℝ) < (M : ℝ) + 1 := by
    rw [div_lt_iff₀ hqposR]
    linarith
  have hqR : (q : ℝ) = 2 * (r : ℝ) := by dsimp [q]; norm_num
  have hrposR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hratio : (L : ℝ) / (q : ℝ) = ((L : ℝ) / (r : ℝ)) / 2 := by
    rw [hqR]
    field_simp [ne_of_gt hrposR]
  have hexp : (L : ℝ) / (r : ℝ) - 2 ≤ (2 * M : ℕ) := by
    have h2 : (L : ℝ) / (r : ℝ) < 2 * ((M : ℝ) + 1) := by
      rw [hratio] at hdivlt
      linarith
    have h2' : (L : ℝ) / (r : ℝ) - 2 < 2 * (M : ℝ) := by linarith
    have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by norm_num
    rw [hcast]
    linarith
  have hpow_nat : (1 / 2 : ℝ) ^ (2 * M) =
      Real.rpow (1 / 2 : ℝ) ((2 * M : ℕ) : ℝ) := by
    exact (Real.rpow_natCast (x := (1 / 2 : ℝ)) (n := 2 * M)).symm
  have hmono : Real.rpow (1 / 2 : ℝ) ((2 * M : ℕ) : ℝ) ≤
      Real.rpow (1 / 2 : ℝ) ((L : ℝ) / (r : ℝ) - 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
  have hadd : Real.rpow (1 / 2 : ℝ) (((L : ℝ) / (r : ℝ) - 2)) =
      Real.rpow (1 / 2 : ℝ) ((L : ℝ) / (r : ℝ)) *
        Real.rpow (1 / 2 : ℝ) (-2 : ℝ) := by
    have hsum : (L : ℝ) / (r : ℝ) - 2 = (L : ℝ) / (r : ℝ) + (-2) := by ring
    rw [hsum]
    exact Real.rpow_add (x := (1 / 2 : ℝ)) (by norm_num) ((L : ℝ) / (r : ℝ)) (-2)
  have hneg : Real.rpow (1 / 2 : ℝ) (-2 : ℝ) = 4 := by
    change ((1 / 2 : ℝ) ^ (-2 : ℝ)) = 4
    rw [Real.rpow_neg (x := (1 / 2 : ℝ)) (by norm_num) (2 : ℝ), Real.rpow_ofNat]
    norm_num
  calc
    (1 / 2 : ℝ) ^ (2 * M)
        = Real.rpow (1 / 2 : ℝ) ((2 * M : ℕ) : ℝ) := hpow_nat
    _ ≤ Real.rpow (1 / 2 : ℝ) ((L : ℝ) / (r : ℝ) - 2) := hmono
    _ = Real.rpow (1 / 2 : ℝ) ((L : ℝ) / (r : ℝ)) *
          Real.rpow (1 / 2 : ℝ) (-2 : ℝ) := hadd
    _ = 4 * Real.rpow (1 / 2 : ℝ) ((L : ℝ) / (r : ℝ)) := by rw [hneg]; ring

theorem exists_highSerialNet_padded (d u K : ℕ) (s : ℝ) (α : MultiIndex d)
    (f : E d → ℝ) (L : ℕ) (hd : 1 ≤ d) (hK : 2 ≤ K)
    (hL : 2 * highDepthConst d u * K ^ d ≤ L) (hru : multiOrder α ≤ u)
    (hf : InHolder d s 1 f) (hord : multiOrder α ≤ holderOrder s)
    (hr : d + 1 ≤ multiOrder α) :
    ∃ net : Net d 1,
      net.depth = L ∧ net.width ≤ highWidthConst d u ∧
      Net.ssnpp net ≤ highGammaConst d u ∧
      ∀ x ∈ cube d,
        |Net.eval net x - highTaylor d K α f x| ≤
          (2 : ℝ) ^ (d + 2) * ((K : ℝ)⁻¹) ^ multiOrder α *
            Real.rpow (1 / 2 : ℝ)
              ((L : ℝ) / (((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d)) := by
  classical
  let C := highDepthConst d u
  let r := C * K ^ d
  let M := L / (2 * r)
  let base := highSerialNet d u K α f M
  have hCpos : 0 < C := highDepthConst_pos d u
  have hrpos : 0 < r := mul_pos hCpos (pow_pos (by omega : 0 < K) d)
  have hL' : 2 * C * K ^ d ≤ L := by simpa [C] using hL
  have hMr : M = L / (2 * r) := by rfl
  have hr_le_L : 2 * r ≤ L := by
    dsimp [r, C]
    simpa [mul_assoc] using hL
  have hM1 : 1 ≤ M := by
    dsimp [M]
    exact (Nat.one_le_div_iff (by dsimp [r]; omega)).mpr hr_le_L
  have hdepth : base.depth ≤ L := by
    simpa [base, M, r, C, mul_assoc] using (highSerialNet_depth_le_of_division d u K hd (by omega) α f
      (L := L) (by simpa [C] using hL))
  let net := Net.padToExactDepth base L
  refine ⟨net, ?_, ?_, ?_, ?_⟩
  · exact Net.padToExactDepth_depth base L hdepth
  · have hpad := Net.padToExactDepth_width base L hdepth
    have hbasew : base.width ≤ highWidthConst d u := by
      simpa [base] using highSerialNet_width_le_const d u K hd α f M
    have hmaxw : max 2 base.width ≤ highWidthConst d u := by
      unfold highWidthConst
      apply max_le
      · exact le_max_left _ _
      · exact hbasew
    exact hpad.trans hmaxw
  · have hpad := Net.padToExactDepth_ssnpp base L hdepth
    have hbases : base.ssnpp ≤ highGammaConst d u := by
      have hss := ssnpp_highSerialNet_le d u K s hd (by omega) α f M hM1 hf hord hr
      simpa [base, highGammaConst] using hss
    exact hpad.trans hbases
  · intro x hx
    have heval_pad : Net.eval net x = Net.eval base x :=
      Net.padToExactDepth_eval base L hdepth x
    rw [heval_pad]
    have hbase_err := highSerialNet_error d u K s α f M hd hK hM1 hru hf hord hr hx
    have hhalf := half_pow_div_le L r M hrpos hMr
    have hrcast : (r : ℝ) = ((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d := by
      dsimp [r, C]
      norm_num
    have hhalf' : (1 / 2 : ℝ) ^ (2 * M) ≤
        4 * Real.rpow (1 / 2 : ℝ)
          ((L : ℝ) / (((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d)) := by
      simpa [hrcast] using hhalf
    have hk0 : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α := by positivity
    have hstep : (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α *
          (1 / 2 : ℝ) ^ (2 * M) ≤
        (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α *
          (4 * Real.rpow (1 / 2 : ℝ)
            ((L : ℝ) / (((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d))) := by
      apply mul_le_mul_of_nonneg_left hhalf'
      positivity
    have hrew : (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α *
          (4 * Real.rpow (1 / 2 : ℝ)
            ((L : ℝ) / (((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d))) =
        (2 : ℝ) ^ (d + 2) * ((K : ℝ)⁻¹) ^ multiOrder α *
          Real.rpow (1 / 2 : ℝ)
            ((L : ℝ) / (((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d)) := by
      rw [pow_add]
      ring
    calc
      |Net.eval base x - highTaylor d K α f x|
          ≤ (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α *
              (1 / 2 : ℝ) ^ (2 * M) := by simpa [base] using hbase_err
      _ ≤ (2 : ℝ) ^ d * ((K : ℝ)⁻¹) ^ multiOrder α *
            (4 * Real.rpow (1 / 2 : ℝ)
              ((L : ℝ) / (((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d))) := hstep
      _ = (2 : ℝ) ^ (d + 2) * ((K : ℝ)⁻¹) ^ multiOrder α *
            Real.rpow (1 / 2 : ℝ)
              ((L : ℝ) / (((highDepthConst d u : ℕ) : ℝ) * (K : ℝ) ^ d)) := hrew

end HighOrderSerial

end LipschitzNN
