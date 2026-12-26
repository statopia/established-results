import Tight

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-- Dyadic step `a_i = 2^{-i}` (so `a_0 = 1` and `a_1 = 1/2`). -/
noncomputable def dyadicA (i : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ i

lemma dyadicA_pos (i : ℕ) : 0 < dyadicA i := by
  unfold dyadicA
  positivity

lemma dyadicA_nonneg (i : ℕ) : 0 ≤ dyadicA i := (dyadicA_pos i).le

@[simp] lemma dyadicA_zero : dyadicA 0 = 1 := by simp [dyadicA]

lemma dyadicA_succ (i : ℕ) : dyadicA (i + 1) = dyadicA i / 2 := by
  unfold dyadicA
  rw [pow_succ]
  ring

lemma dyadicA_le_one (i : ℕ) : dyadicA i ≤ 1 := by
  induction i with
  | zero => simp [dyadicA]
  | succ i ih =>
      rw [dyadicA_succ]
      nlinarith [dyadicA_nonneg i]

lemma dyadicA_le_half {i : ℕ} (hi : 1 ≤ i) : dyadicA i ≤ 1 / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [dyadicA_succ]
  nlinarith [dyadicA_le_one j]

lemma dyadicA_eq_two_mul_succ (i : ℕ) : dyadicA i = 2 * dyadicA (i + 1) := by
  rw [dyadicA_succ]
  ring

lemma dyadicA_sum_range_eq (m : ℕ) :
    (∑ i ∈ Finset.range m, dyadicA (i + 1)) = 1 - dyadicA m := by
  induction m with
  | zero => simp [dyadicA]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, dyadicA_eq_two_mul_succ m]
      ring

lemma dyadicA_sum_le_one (D : ℕ) :
    (∑ i ∈ Finset.range D, dyadicA (i + 1)) ≤ 1 := by
  rw [dyadicA_sum_range_eq D]
  have := dyadicA_nonneg D
  linarith

lemma dyadicA_sq_sum_le_one (D : ℕ) :
    (∑ i ∈ Finset.range D, (dyadicA (i + 1)) ^ 2) ≤ 1 := by
  calc
    (∑ i ∈ Finset.range D, (dyadicA (i + 1)) ^ 2)
        ≤ ∑ i ∈ Finset.range D, dyadicA (i + 1) / 2 := by
          refine Finset.sum_le_sum ?_
          intro i _
          have h0 := dyadicA_nonneg (i + 1)
          have h1 := dyadicA_le_half (i := i + 1) (by omega)
          nlinarith
    _ = (∑ i ∈ Finset.range D, dyadicA (i + 1)) / 2 := by
          rw [Finset.sum_div]
    _ ≤ 1 / 2 := by
          gcongr
          exact dyadicA_sum_le_one D
    _ ≤ 1 := by norm_num

/-- The first hidden layer of the sawtooth square network. -/
noncomputable def sqLayer1 : Layer 3 1 where
  W := Matrix.of fun i _ => if i.val = 1 then -1 else 1
  b := fun i => if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then (1 / 2 : ℝ) else 0

/-- A refinement layer `Z_i ↦ Z_{i+1}` and `u_{i-1} ↦ u_i`. -/
noncomputable def sqRefineLayer (i : ℕ) : Layer 3 3 where
  W := Matrix.of fun r c =>
    if r.val = 0 then (if c.val = 2 then 0 else -1)
    else if r.val = 1 then (if c.val = 2 then 0 else 1)
    else if c.val = 2 then 1 else dyadicA i
  b := fun r =>
    if r.val = 0 then dyadicA i / 2
    else if r.val = 1 then -(dyadicA i / 2)
    else -(dyadicA i) ^ 2

/-- Final affine readout of the sawtooth square network. -/
noncomputable def sqOutLayer (D : ℕ) : Layer 1 3 where
  W := Matrix.of fun _ c =>
    if c.val = 2 then 1 else dyadicA D
  b := fun _ => -(dyadicA D) ^ 2

/-- ActNet consisting of `D ≥ 1` hidden layers for the sawtooth construction. -/
noncomputable def sqActFrom : ℕ → ActNet 1 3
  | 0 => ActNet.start sqLayer1
  | k + 1 => ActNet.append (sqActFrom k) (sqRefineLayer (k + 1))

noncomputable def sqAct (D : ℕ) : ActNet 1 3 :=
  match D with
  | 0 => ActNet.start sqLayer1
  | D + 1 => sqActFrom D

noncomputable def squareNet (D : ℕ) : Net 1 1 :=
  ActNet.finish (sqAct D) (sqOutLayer D)

lemma depth_sqAct_from (k : ℕ) : (sqActFrom k).depth = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sqActFrom, ActNet.depth_append, ih, Nat.add_assoc]

lemma depth_sqAct {D : ℕ} (hD : 1 ≤ D) : (sqAct D).depth = D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simpa using depth_sqAct_from k

lemma width_sqAct_from (k : ℕ) : (sqActFrom k).width ≤ 3 := by
  induction k with
  | zero => simp [sqActFrom, ActNet.start, ActNet.width]
  | succ k ih =>
      rw [sqActFrom, ActNet.width_append]
      rw [max_le_iff]
      exact ⟨ih, by norm_num⟩

lemma width_sqAct {D : ℕ} (hD : 1 ≤ D) : (sqAct D).width ≤ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simpa [sqAct] using width_sqAct_from k

lemma width_squareNet {D : ℕ} : (squareNet D).width ≤ 3 := by
  unfold squareNet
  rw [ActNet.width_finish]
  cases D with
  | zero =>
      change max (ActNet.width (ActNet.start sqLayer1)) 1 ≤ 3
      change max (max 1 3) 1 ≤ 3
      norm_num
  | succ D =>
      have h := width_sqAct_from D
      change max (ActNet.width (sqActFrom D)) 1 ≤ 3
      exact max_le h (by norm_num)

lemma dyadicA_mul_two_pow (i : ℕ) : dyadicA i * (2 : ℝ) ^ i = 1 := by
  unfold dyadicA
  rw [← mul_pow]
  norm_num

lemma dyadicA_mul_two_pow_succ (i : ℕ) :
    dyadicA (i + 1) * (2 : ℝ) ^ i = (1 / 2 : ℝ) := by
  have h := dyadicA_mul_two_pow (i + 1)
  rw [pow_succ] at h
  nlinarith

/-- Doubling a fractional part. -/
lemma fract_two_mul {y : ℝ} :
    Int.fract (2 * y) =
      if Int.fract y < 1 / 2 then 2 * Int.fract y else 2 * Int.fract y - 1 := by
  set r := Int.fract y
  change Int.fract (2 * y) = if r < 1 / 2 then 2 * r else 2 * r - 1
  have hr0 : 0 ≤ r := Int.fract_nonneg y
  have hr1 : r < 1 := Int.fract_lt_one y
  have hy : y = (⌊y⌋ : ℝ) + r := (Int.floor_add_fract y).symm
  rw [hy]
  by_cases h : r < 1 / 2
  · rw [if_pos h]
    apply (Int.fract_eq_iff).2
    refine ⟨by linarith, by linarith, 2 * (⌊y⌋ : ℤ), ?_⟩
    push_cast
    ring
  · rw [if_neg h]
    apply (Int.fract_eq_iff).2
    refine ⟨by linarith, by linarith, 2 * (⌊y⌋ : ℤ) + 1, ?_⟩
    push_cast
    ring

/-- The paper's normalized dyadic sawtooth `Z_i` (`i ≥ 1`). -/
noncomputable def sawZ : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i + 1, x =>
        dyadicA (i + 1) -
        2 * dyadicA (i + 1) * |Int.fract ((2 : ℝ) ^ i * x) - (1 / 2 : ℝ)|

lemma sawZ_succ_apply (i : ℕ) (x : ℝ) :
    sawZ (i + 1) x =
      dyadicA (i + 1) -
        2 * dyadicA (i + 1) * |Int.fract ((2 : ℝ) ^ i * x) - (1 / 2 : ℝ)| := rfl

@[simp] lemma sawZ_zero (x : ℝ) : sawZ 0 x = 0 := rfl

lemma sawZ_nonneg {i : ℕ} (hi : 1 ≤ i) (x : ℝ) : 0 ≤ sawZ i x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  unfold sawZ
  have hr0 := Int.fract_nonneg ((2 : ℝ) ^ k * x)
  have hr1 := Int.fract_lt_one ((2 : ℝ) ^ k * x)
  have habs : |Int.fract ((2 : ℝ) ^ k * x) - (1 / 2 : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have ha := dyadicA_nonneg (k + 1)
  nlinarith

lemma sawZ_le_a {i : ℕ} (hi : 1 ≤ i) (x : ℝ) : sawZ i x ≤ dyadicA i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  unfold sawZ
  have hr0 := Int.fract_nonneg ((2 : ℝ) ^ k * x)
  have hr1 := Int.fract_lt_one ((2 : ℝ) ^ k * x)
  have habs : 0 ≤ |Int.fract ((2 : ℝ) ^ k * x) - (1 / 2 : ℝ)| := abs_nonneg _
  have ha := dyadicA_nonneg (k + 1)
  nlinarith

lemma sawZ_succ {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    sawZ (i + 1) x = dyadicA (i + 1) - |sawZ i x - dyadicA (i + 1)| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  set r := Int.fract ((2 : ℝ) ^ k * x)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hp : ((2 : ℝ) ^ (k + 1) * x) = 2 * ((2 : ℝ) ^ k * x) := by
    rw [pow_succ]
    ring
  have hfrac : Int.fract (2 * ((2 : ℝ) ^ k * x)) =
      if r < 1 / 2 then 2 * r else 2 * r - 1 := by
    simpa [r] using fract_two_mul (y := (2 : ℝ) ^ k * x)
  rw [sawZ_succ_apply (k + 1), sawZ_succ_apply k]
  rw [hp, hfrac]
  have ha : dyadicA (k + 2) = dyadicA (k + 1) / 2 := dyadicA_succ (k + 1)
  have hai : 0 < dyadicA (k + 1) := dyadicA_pos _
  rw [ha]
  by_cases h : r < 1 / 2
  · rw [if_pos h]
    have habsr : |r - (1 / 2 : ℝ)| = 1 / 2 - r := by
      rw [abs_of_nonpos]
      · ring
      · linarith
    rw [habsr]
    have hz : dyadicA (k + 1) - 2 * dyadicA (k + 1) * (1 / 2 - r) =
        2 * dyadicA (k + 1) * r := by ring
    rw [hz]
    have haz : |2 * dyadicA (k + 1) * r - dyadicA (k + 1) / 2| =
        dyadicA (k + 1) * |2 * r - (1 / 2 : ℝ)| := by
      calc
        |2 * dyadicA (k + 1) * r - dyadicA (k + 1) / 2|
            = |dyadicA (k + 1) * (2 * r - (1 / 2 : ℝ))| := by congr 1; ring
        _ = |dyadicA (k + 1)| * |2 * r - (1 / 2 : ℝ)| := abs_mul _ _
        _ = dyadicA (k + 1) * |2 * r - (1 / 2 : ℝ)| := by rw [abs_of_pos hai]
    rw [haz]
    ring
  · rw [if_neg h]
    have hge : (1 / 2 : ℝ) ≤ r := le_of_not_gt h
    have ha1 : |r - (1 / 2 : ℝ)| = r - 1 / 2 := by
      rw [abs_of_nonneg]
      linarith
    rw [ha1]
    have hz : dyadicA (k + 1) - 2 * dyadicA (k + 1) * (r - 1 / 2) =
        2 * dyadicA (k + 1) * (1 - r) := by ring
    rw [hz]
    have haz : |2 * dyadicA (k + 1) * (1 - r) - dyadicA (k + 1) / 2| =
        dyadicA (k + 1) * |2 * r - (3 / 2 : ℝ)| := by
      calc
        |2 * dyadicA (k + 1) * (1 - r) - dyadicA (k + 1) / 2|
            = |-(dyadicA (k + 1) * (2 * r - (3 / 2 : ℝ)))| := by congr 1; ring
        _ = |dyadicA (k + 1) * (2 * r - (3 / 2 : ℝ))| := abs_neg _
        _ = |dyadicA (k + 1)| * |2 * r - (3 / 2 : ℝ)| := abs_mul _ _
        _ = dyadicA (k + 1) * |2 * r - (3 / 2 : ℝ)| := by rw [abs_of_pos hai]
    rw [haz]
    ring

/-- The degree-one interpolant at dyadic resolution `2^{-i}`. -/
noncomputable def sqInterp (i : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 + (dyadicA i) ^ 2 * Int.fract ((2 : ℝ) ^ i * x) *
    (1 - Int.fract ((2 : ℝ) ^ i * x))

lemma sqInterp_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    sqInterp 0 x = x := by
  unfold sqInterp
  have hxlt : x < 1 ∨ x = 1 := lt_or_eq_of_le hx1
  rcases hxlt with hlt | rfl
  · have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨hx0, hlt⟩
    simp [dyadicA, hf]
    ring
  · simp [dyadicA]

lemma sqInterp_nonneg {i : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ sqInterp i x := by
  unfold sqInterp
  have hr0 := Int.fract_nonneg ((2 : ℝ) ^ i * x)
  have hr1 := Int.fract_lt_one ((2 : ℝ) ^ i * x)
  have hsq : 0 ≤ (dyadicA i) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ Int.fract ((2 : ℝ) ^ i * x) *
      (1 - Int.fract ((2 : ℝ) ^ i * x)) := by
    exact mul_nonneg hr0 (by linarith)
  exact add_nonneg (sq_nonneg x) (mul_nonneg (mul_nonneg hsq hr0) (by linarith))

lemma sqInterp_step (i : ℕ) (x : ℝ) :
    sqInterp i x - sqInterp (i + 1) x =
      dyadicA (i + 1) * sawZ (i + 1) x := by
  rw [sqInterp, sqInterp, sawZ_succ_apply i]
  set r := Int.fract ((2 : ℝ) ^ i * x)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hp : ((2 : ℝ) ^ (i + 1) * x) = 2 * ((2 : ℝ) ^ i * x) := by
    rw [pow_succ]
    ring
  have hfrac : Int.fract (2 * ((2 : ℝ) ^ i * x)) =
      if r < 1 / 2 then 2 * r else 2 * r - 1 := by
    simpa [r] using fract_two_mul (y := (2 : ℝ) ^ i * x)
  rw [hp, hfrac]
  have ha : dyadicA (i + 1) = dyadicA i / 2 := dyadicA_succ i
  by_cases h : r < 1 / 2
  · rw [if_pos h]
    have habs : |r - (1 / 2 : ℝ)| = 1 / 2 - r := by
      rw [abs_of_nonpos]
      · ring
      · linarith
    rw [habs]
    rw [ha]
    ring
  · rw [if_neg h]
    have hge : (1 / 2 : ℝ) ≤ r := le_of_not_gt h
    have habs : |r - (1 / 2 : ℝ)| = r - 1 / 2 := by
      rw [abs_of_nonneg]
      linarith
    rw [habs]
    rw [ha]
    ring

lemma sqInterp_error {i : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |sqInterp i x - x ^ 2| ≤ (dyadicA i) ^ 2 / 4 := by
  unfold sqInterp
  let r := Int.fract ((2 : ℝ) ^ i * x)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hprod0 : 0 ≤ r * (1 - r) := mul_nonneg hr0 (by linarith)
  have hprod1 : r * (1 - r) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (r - 1 / 2)]
  have hrewrite : x ^ 2 + (dyadicA i) ^ 2 * r * (1 - r) - x ^ 2 =
      (dyadicA i) ^ 2 * r * (1 - r) := by ring
  rw [hrewrite, abs_of_nonneg]
  · calc
      (dyadicA i) ^ 2 * r * (1 - r) = (dyadicA i) ^ 2 * (r * (1 - r)) := by ring
      _ ≤ (dyadicA i) ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hprod1 (sq_nonneg _)
      _ = (dyadicA i) ^ 2 / 4 := by ring
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) hr0) (by linarith)

lemma sawZ_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    sawZ 1 x = (1 / 2 : ℝ) - |x - (1 / 2 : ℝ)| := by
  unfold sawZ
  have hxlt : x < 1 ∨ x = 1 := lt_or_eq_of_le hx1
  rcases hxlt with hlt | rfl
  · have hf : Int.fract x = x := Int.fract_eq_self.2 ⟨hx0, hlt⟩
    simp [dyadicA, hf]
  · norm_num [dyadicA]

lemma dyadicA_first : dyadicA 1 = (1 / 2 : ℝ) := by
  simp [dyadicA]

lemma sqLayer1_apply (x : Fin 1 → ℝ) :
    sqLayer1.apply x 0 = x 0 - (1 / 2 : ℝ) ∧
    sqLayer1.apply x 1 = (1 / 2 : ℝ) - x 0 ∧
    sqLayer1.apply x 2 = x 0 := by
  constructor
  · simp [sqLayer1, Layer.apply, Matrix.mulVec, dotProduct]
    ring
  constructor
  · simp [sqLayer1, Layer.apply, Matrix.mulVec, dotProduct]
    ring
  · simp [sqLayer1, Layer.apply, Matrix.mulVec, dotProduct]

lemma sqRefineLayer_apply (i : ℕ) (z : Fin 3 → ℝ) :
    (sqRefineLayer i).apply z 0 = -z 0 - z 1 + dyadicA i / 2 ∧
    (sqRefineLayer i).apply z 1 = z 0 + z 1 - dyadicA i / 2 ∧
    (sqRefineLayer i).apply z 2 =
      dyadicA i * z 0 + dyadicA i * z 1 + z 2 - (dyadicA i) ^ 2 := by
  constructor
  · simp [sqRefineLayer, Layer.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  constructor
  · simp [sqRefineLayer, Layer.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [sqRefineLayer, Layer.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

lemma sqOutLayer_apply (D : ℕ) (z : Fin 3 → ℝ) :
    (sqOutLayer D).apply z 0 =
      dyadicA D * z 0 + dyadicA D * z 1 + z 2 - (dyadicA D) ^ 2 := by
  simp [sqOutLayer, Layer.apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma evalVec_sqActFrom (k : ℕ) (x : Fin 1 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) :
    dyadicA (k + 1) - ActNet.evalVec (sqActFrom k) x 0 -
        ActNet.evalVec (sqActFrom k) x 1 = sawZ (k + 1) (x 0) ∧
      ActNet.evalVec (sqActFrom k) x 2 = sqInterp k (x 0) ∧
      0 ≤ ActNet.evalVec (sqActFrom k) x 0 ∧
      0 ≤ ActNet.evalVec (sqActFrom k) x 1 ∧
      0 ≤ ActNet.evalVec (sqActFrom k) x 2 := by
  induction k with
  | zero =>
      have hx := sqLayer1_apply x
      have hy : ActNet.evalVec (sqActFrom 0) x =
          reluVec (sqLayer1.apply x) := by
        simp [sqActFrom, ActNet.start]
      rw [hy]
      have h0 : reluVec (sqLayer1.apply x) 0 = max (x 0 - 1 / 2) 0 := by
        simp [reluVec, hx.1]
      have h1 : reluVec (sqLayer1.apply x) 1 = max (1 / 2 - x 0) 0 := by
        simp [reluVec, hx.2.1]
      have h2 : reluVec (sqLayer1.apply x) 2 = x 0 := by
        simp [reluVec, hx.2.2, max_eq_left hx0]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h0, h1, dyadicA_first]
        have hr : max (x 0 - 1 / 2) 0 + max (1 / 2 - x 0) 0 = |x 0 - 1 / 2| := by
          have h := relu_add_neg (x 0 - (1 / 2 : ℝ))
          ring_nf at h ⊢
          exact h
        rw [show (1 / 2 : ℝ) - max (x 0 - 1 / 2) 0 - max (1 / 2 - x 0) 0 =
            (1 / 2 : ℝ) - (max (x 0 - 1 / 2) 0 + max (1 / 2 - x 0) 0) by ring]
        rw [hr, sawZ_one hx0 hx1]
      · rw [h2]
        exact (sqInterp_zero hx0 hx1).symm
      · rw [h0]; exact le_max_right _ _
      · rw [h1]; exact le_max_right _ _
      · rw [h2]; exact hx0
  | succ k ih =>
      rcases ih with ⟨ihZ, ihu, ih0, ih1, ih2⟩
      let z := ActNet.evalVec (sqActFrom k) x
      let A := sqRefineLayer (k + 1)
      have hzZ : dyadicA (k + 1) - z 0 - z 1 = sawZ (k + 1) (x 0) := ihZ
      have hzu : z 2 = sqInterp k (x 0) := ihu
      have hstep := sqInterp_step k (x 0)
      have hpre := sqRefineLayer_apply (k + 1) z
      have hq : reluVec (A.apply z) =
          fun i : Fin 3 => max (A.apply z i) 0 := rfl
      have hy : ActNet.evalVec (sqActFrom (k + 1)) x = reluVec (A.apply z) := by
        simp [sqActFrom, A, z, ActNet.evalVec_append]
      rw [hy]
      have h0 : reluVec (A.apply z) 0 =
          max (sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2) 0 := by
        rw [hq]
        change max (A.apply z 0) 0 = _
        rw [show A.apply z 0 = -z 0 - z 1 + dyadicA (k + 1) / 2 from hpre.1]
        rw [show -z 0 - z 1 + dyadicA (k + 1) / 2 =
            sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2 by linarith]
      have h1 : reluVec (A.apply z) 1 =
          max (dyadicA (k + 1) / 2 - sawZ (k + 1) (x 0)) 0 := by
        rw [hq]
        change max (A.apply z 1) 0 = _
        rw [show A.apply z 1 = z 0 + z 1 - dyadicA (k + 1) / 2 from hpre.2.1]
        rw [show z 0 + z 1 - dyadicA (k + 1) / 2 =
            dyadicA (k + 1) / 2 - sawZ (k + 1) (x 0) by linarith]
      have h2pre : A.apply z 2 = sqInterp (k + 1) (x 0) := by
        rw [hpre.2.2, hzu]
        rw [show dyadicA (k + 1) * z 0 + dyadicA (k + 1) * z 1 + sqInterp k (x 0) -
            (dyadicA (k + 1)) ^ 2 =
            sqInterp k (x 0) - dyadicA (k + 1) *
              (dyadicA (k + 1) - z 0 - z 1) by ring]
        rw [hzZ]
        linarith [hstep]
      have h2 : reluVec (A.apply z) 2 = sqInterp (k + 1) (x 0) := by
        rw [hq]
        change max (A.apply z 2) 0 = _
        rw [show A.apply z 2 = sqInterp (k + 1) (x 0) from h2pre]
        exact max_eq_left (sqInterp_nonneg hx0 hx1)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h0, h1]
        have hneg : dyadicA (k + 1) / 2 - sawZ (k + 1) (x 0) =
            -(sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2) := by ring
        rw [hneg]
        have hsum := relu_add_neg (sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2)
        rw [show dyadicA (k + 1 + 1) -
              max (sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2) 0 -
              max (-(sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2)) 0 =
            dyadicA (k + 2) -
              (max (sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2) 0 +
                max (-(sawZ (k + 1) (x 0) - dyadicA (k + 1) / 2)) 0) by
            rw [show k + 1 + 1 = k + 2 by omega]
            ring]
        rw [hsum]
        rw [dyadicA_succ (k + 1)]
        exact (sawZ_succ (i := k + 1) (by omega) (x 0)).symm
      · rw [h2]
      · rw [h0]; exact le_max_right _ _
      · rw [h1]; exact le_max_right _ _
      · rw [h2]; exact sqInterp_nonneg hx0 hx1

lemma evalVec_squareNet {D : ℕ} (hD : 1 ≤ D) (x : Fin 1 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) :
    Net.evalVec (squareNet D) x 0 = sqInterp D (x 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  have heval : Net.evalVec (squareNet (k + 1)) x =
      (sqOutLayer (k + 1)).apply (ActNet.evalVec (sqActFrom k) x) := by
    simp [squareNet, sqAct, ActNet.evalVec_finish]
  rw [heval, sqOutLayer_apply]
  rcases evalVec_sqActFrom k x hx0 hx1 with ⟨hZ, hu, _, _, _⟩
  have hstep := sqInterp_step k (x 0)
  rw [show dyadicA (k + 1) * (ActNet.evalVec (sqActFrom k) x 0) +
        dyadicA (k + 1) * (ActNet.evalVec (sqActFrom k) x 1) +
        (ActNet.evalVec (sqActFrom k) x 2) - (dyadicA (k + 1)) ^ 2 =
      (ActNet.evalVec (sqActFrom k) x 2) -
        dyadicA (k + 1) * (dyadicA (k + 1) -
          (ActNet.evalVec (sqActFrom k) x 0) -
          (ActNet.evalVec (sqActFrom k) x 1)) by ring]
  rw [hZ, hu]
  linarith

lemma dyadicA_sq_eq (D : ℕ) :
    (dyadicA D) ^ 2 = (1 / 2 : ℝ) ^ (2 * D) := by
  unfold dyadicA
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
  rw [← pow_mul]
  congr 1
  omega

lemma squareNet_eval {D : ℕ} (hD : 1 ≤ D) (x : E 1) (hx : x ∈ cube 1) :
    Net.eval (squareNet D) x = sqInterp D (x.ofLp 0) := by
  have hx0 : 0 ≤ x.ofLp 0 := (hx 0).1
  have hx1 : x.ofLp 0 ≤ 1 := (hx 0).2
  change Net.evalVec (squareNet D) (fun i : Fin 1 => x.ofLp i) 0 = _
  exact evalVec_squareNet hD (fun i : Fin 1 => x.ofLp i) hx0 hx1

lemma squareNet_error {D : ℕ} (hD : 1 ≤ D) (x : E 1) (hx : x ∈ cube 1) :
    |Net.eval (squareNet D) x - (x.ofLp 0) ^ 2| ≤ (1 / 2 : ℝ) ^ (2 * D) := by
  rw [squareNet_eval hD x hx]
  have hx0 : 0 ≤ x.ofLp 0 := (hx 0).1
  have hx1 : x.ofLp 0 ≤ 1 := (hx 0).2
  have h := sqInterp_error (i := D) hx0 hx1
  have ha := dyadicA_le_one D
  have ha0 := dyadicA_nonneg D
  have hsq : (dyadicA D) ^ 2 / 4 ≤ (1 / 2 : ℝ) ^ (2 * D) := by
    rw [dyadicA_sq_eq D]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ (2 * D) := by positivity
    nlinarith
  exact h.trans hsq

lemma sqInterp_le_one {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    sqInterp i x ≤ 1 := by
  unfold sqInterp
  let N : ℕ := 2 ^ i
  let s : ℝ := (2 : ℝ) ^ i * x
  let r : ℝ := Int.fract s
  let j : ℤ := ⌊s⌋
  change x ^ 2 + (dyadicA i) ^ 2 * r * (1 - r) ≤ 1
  have hNreal : (N : ℝ) = (2 : ℝ) ^ i := by simp [N]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rw [hNreal]
    positivity
  have hs0 : 0 ≤ s := mul_nonneg (hNreal ▸ hNpos.le) hx0
  have hsN : s ≤ (N : ℝ) := by
    rw [hNreal]
    dsimp [s]
    exact mul_le_of_le_one_right (by positivity) hx1
  have hr0 : 0 ≤ r := Int.fract_nonneg s
  have hr1 : r < 1 := Int.fract_lt_one s
  have hsfloor : s = (j : ℝ) + r := by
    dsimp [j, r]
    exact (Int.floor_add_fract s).symm
  have hj0 : 0 ≤ j := Int.floor_nonneg.2 hs0
  have hjN : j ≤ (N : ℤ) := by
    have hjNlt : j < (N : ℤ) + 1 := by
      rw [Int.floor_lt]
      have hcast : (((N : ℤ) + 1 : ℤ) : ℝ) = (N : ℝ) + 1 := by norm_num
      rw [hcast]
      exact lt_of_le_of_lt hsN (by linarith)
    omega
  have hsq0 : 0 ≤ (dyadicA i) ^ 2 := sq_nonneg _
  have hs_def : s = (2 : ℝ) ^ i * x := rfl
  have hxeq : x = dyadicA i * s := by
    rw [hs_def, ← mul_assoc, dyadicA_mul_two_pow, one_mul]
  have hx2 : x ^ 2 = (dyadicA i) ^ 2 * s ^ 2 := by
    rw [hxeq]
    ring
  have hbracket : s ^ 2 + r * (1 - r) ≤ (N : ℝ) ^ 2 := by
    rw [hsfloor]
    have hjr : (j : ℝ) ^ 2 + (2 * (j : ℝ) + 1) * r =
        ((j : ℝ) + r) ^ 2 + r * (1 - r) := by ring
    rw [← hjr]
    by_cases hr : r = 0
    · rw [hr]
      have hjN' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
      have hj0r : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
      nlinarith [sq_nonneg (j : ℝ), hjN', hj0r, mul_nonneg hj0r (sub_nonneg.mpr hjN')]
    · have hlt : j < N := by
        have hsr : s < (N : ℝ) := by
          refine lt_of_le_of_ne hsN ?_
          intro heq
          apply hr
          dsimp [r]
          rw [heq]
          exact Int.fract_natCast N
        exact (Int.floor_lt).mpr hsr
      have hj1 : j + 1 ≤ N := by omega
      have hj1r : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj1
      have hj0r : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
      have hcoef : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by nlinarith
      have hrr : (2 * (j : ℝ) + 1) * r ≤ 2 * (j : ℝ) + 1 := by
        have := mul_le_mul_of_nonneg_left hr1.le hcoef
        simpa using this
      have hjle : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN
      have hsqle : ((j : ℝ) + 1) ^ 2 ≤ (N : ℝ) ^ 2 := by
        refine pow_le_pow_left₀ ?_ hj1r 2
        nlinarith
      nlinarith [hrr, hsqle, hj0r]
  calc
    x ^ 2 + (dyadicA i) ^ 2 * r * (1 - r)
        = (dyadicA i) ^ 2 * (s ^ 2 + r * (1 - r)) := by
          rw [hx2]
          ring
    _ ≤ (dyadicA i) ^ 2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hbracket hsq0
    _ = 1 := by
      calc
        (dyadicA i) ^ 2 * (N : ℝ) ^ 2 = (dyadicA i * (N : ℝ)) ^ 2 := by ring
        _ = (dyadicA i * (2 : ℝ) ^ i) ^ 2 := by simp [N]
        _ = 1 := by rw [dyadicA_mul_two_pow]; norm_num



end LipschitzNN
