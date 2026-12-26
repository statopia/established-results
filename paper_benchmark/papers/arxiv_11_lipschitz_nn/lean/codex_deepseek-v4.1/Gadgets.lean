import ActNet

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

noncomputable def invSqrt2 : ℝ := 1 / Real.sqrt 2

lemma invSqrt2_sq : invSqrt2 ^ 2 = (1 / 2 : ℝ) := by
  unfold invSqrt2
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma invSqrt2_pos : 0 < invSqrt2 := by
  unfold invSqrt2
  positivity

lemma symm_finSumFinEquiv_inl {m n : ℕ} (i : Fin m) :
    finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i := by
  change finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)) = Sum.inl i
  exact Equiv.symm_apply_apply _ _

lemma symm_finSumFinEquiv_inr {m n : ℕ} (j : Fin n) :
    finSumFinEquiv.symm (Fin.natAdd m j) = Sum.inr j := by
  change finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)) = Sum.inr j
  exact Equiv.symm_apply_apply _ _

lemma finConcat_eta {m n : ℕ} (z : Fin (m + n) → ℝ) :
    z = Layer.finConcat (fun i : Fin m => z (Fin.castAdd n i))
      (fun j : Fin n => z (Fin.natAdd m j)) := by
  funext k
  cases hk : finSumFinEquiv.symm k with
  | inl i =>
      have hk' : k = finSumFinEquiv (Sum.inl i) := by
        rw [← hk, Equiv.apply_symm_apply]
      rw [hk']
      change z (Fin.castAdd n i) = Layer.finConcat
        (fun i : Fin m => z (Fin.castAdd n i))
        (fun j : Fin n => z (Fin.natAdd m j)) (Fin.castAdd n i)
      simp [Layer.finConcat, symm_finSumFinEquiv_inl]
  | inr j =>
      have hk' : k = finSumFinEquiv (Sum.inr j) := by
        rw [← hk, Equiv.apply_symm_apply]
      rw [hk']
      change z (Fin.natAdd m j) = Layer.finConcat
        (fun i : Fin m => z (Fin.castAdd n i))
        (fun j : Fin n => z (Fin.natAdd m j)) (Fin.natAdd m j)
      simp [Layer.finConcat, symm_finSumFinEquiv_inr]

lemma blockDiagFin_apply_ll {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₁) (j : Fin n₁) :
    Layer.blockDiagFin A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  change (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv
    (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = A i j
  simp [Matrix.reindex_apply, Matrix.fromBlocks]

lemma blockDiagFin_apply_rr {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₂) (j : Fin n₂) :
    Layer.blockDiagFin A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  change (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv
    (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = B i j
  simp [Matrix.reindex_apply, Matrix.fromBlocks]

lemma blockDiagFin_apply_lr {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₁) (j : Fin n₂) :
    Layer.blockDiagFin A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  change (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv
    (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
  simp [Matrix.reindex_apply, Matrix.fromBlocks]

lemma blockDiagFin_apply_rl {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₂) (j : Fin n₁) :
    Layer.blockDiagFin A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  change (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv
    (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0
  simp [Matrix.reindex_apply, Matrix.fromBlocks]

/-- The four top rows of the max/min first layer matrix. -/
noncomputable def maxMinVCore : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    if j.val = 0 then
      if i.val = 0 then invSqrt2 else if i.val = 1 then -invSqrt2
        else if i.val = 2 then invSqrt2 else -invSqrt2
    else
      if i.val = 0 then invSqrt2 else if i.val = 1 then -invSqrt2
        else if i.val = 2 then -invSqrt2 else invSqrt2

/-- The output row for the max/min module. -/
noncomputable def maxMinWCore (rho : ℝ) : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j =>
    if j.val = 0 then invSqrt2 else if j.val = 1 then -invSqrt2
      else if j.val = 2 then rho * invSqrt2 else rho * invSqrt2

noncomputable def maxMinV (m : ℕ) : Matrix (Fin (4 + m)) (Fin (2 + m)) ℝ :=
  Layer.blockDiagFin maxMinVCore (1 : Matrix (Fin m) (Fin m) ℝ)

noncomputable def maxMinW (rho : ℝ) (m : ℕ) :
    Matrix (Fin (1 + m)) (Fin (4 + m)) ℝ :=
  Layer.blockDiagFin (maxMinWCore rho) (1 : Matrix (Fin m) (Fin m) ℝ)

noncomputable def maxMinLayer1 (m : ℕ) : Layer (4 + m) (2 + m) :=
  ⟨maxMinV m, 0⟩

noncomputable def maxMinLayer2 (rho : ℝ) (m : ℕ) : Layer (1 + m) (4 + m) :=
  ⟨maxMinW rho m, 0⟩

/-- The one-hidden-layer max/min module of the paper. -/
noncomputable def maxMinNet (rho : ℝ) (m : ℕ) : Net (2 + m) (1 + m) :=
  ActNet.finish (ActNet.start (maxMinLayer1 m)) (maxMinLayer2 rho m)

lemma maxMinLayer1_apply {m : ℕ} (z : Fin (2 + m) → ℝ) :
    (maxMinLayer1 m).apply z = fun i : Fin (4 + m) =>
      match finSumFinEquiv.symm i with
      | Sum.inl i4 => (maxMinVCore *ᵥ fun j : Fin 2 => z (Fin.castAdd m j)) i4
      | Sum.inr j => z (Fin.natAdd 2 j) := by
  ext i
  simp only [Layer.apply, maxMinLayer1, Pi.add_apply, Pi.zero_apply, add_zero]
  let x : Fin 2 → ℝ := fun j => z (Fin.castAdd m j)
  let y : Fin m → ℝ := fun j => z (Fin.natAdd 2 j)
  have hz : z = Layer.finConcat x y := finConcat_eta z
  have hmul : maxMinV m *ᵥ z =
      Layer.finConcat (maxMinVCore *ᵥ x)
        ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) := by
    calc
      maxMinV m *ᵥ z = maxMinV m *ᵥ Layer.finConcat x y := by rw [hz]
      _ = Layer.finConcat (maxMinVCore *ᵥ x) ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) :=
        Layer.blockDiagFin_mulVec maxMinVCore (1 : Matrix (Fin m) (Fin m) ℝ) x y
  change (maxMinV m *ᵥ z) i = _
  rw [hmul]
  cases hi : finSumFinEquiv.symm i with
  | inl i4 => simp [Layer.finConcat, hi, x, y]
  | inr j => simp [Layer.finConcat, hi, x, y]

lemma maxMinLayer2_apply {m : ℕ} {rho : ℝ} (h : Fin (4 + m) → ℝ) :
    (maxMinLayer2 rho m).apply h = fun i : Fin (1 + m) =>
      match finSumFinEquiv.symm i with
      | Sum.inl i1 => (maxMinWCore rho *ᵥ (fun j : Fin 4 => h (Fin.castAdd m j))) i1
      | Sum.inr j => h (Fin.natAdd 4 j) := by
  ext i
  simp only [Layer.apply, maxMinLayer2, maxMinW, Pi.add_apply, Pi.zero_apply, add_zero]
  let x : Fin 4 → ℝ := fun j => h (Fin.castAdd m j)
  let y : Fin m → ℝ := fun j => h (Fin.natAdd 4 j)
  have hh : h = Layer.finConcat x y := finConcat_eta h
  have hmul : maxMinW rho m *ᵥ h =
      Layer.finConcat (maxMinWCore rho *ᵥ x)
        ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) := by
    calc
      maxMinW rho m *ᵥ h = maxMinW rho m *ᵥ Layer.finConcat x y := by rw [hh]
      _ = Layer.finConcat (maxMinWCore rho *ᵥ x)
          ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) :=
        Layer.blockDiagFin_mulVec (maxMinWCore rho) (1 : Matrix (Fin m) (Fin m) ℝ) x y
  change (maxMinW rho m *ᵥ h) i = _
  rw [hmul]
  cases hi : finSumFinEquiv.symm i with
  | inl i1 => simp [Layer.finConcat, hi, x, y]
  | inr j => simp [Layer.finConcat, hi, x, y]

lemma max_mul_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : max (c * x) 0 = c * max x 0 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left (mul_nonneg hc.le hx), max_eq_left hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hcx : c * x ≤ 0 := by nlinarith [mul_nonneg hc.le (show 0 ≤ -x by linarith)]
    rw [max_eq_right hcx, max_eq_right hx']
    ring

lemma relu_sub_neg (t : ℝ) : max t 0 - max (-t) 0 = t := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0)]
    ring
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [max_eq_right ht', max_eq_left (by linarith : 0 ≤ -t)]
    ring

lemma relu_add_neg (t : ℝ) : max t 0 + max (-t) 0 = |t| := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, max_eq_right (by linarith : -t ≤ 0), abs_of_nonneg ht]
    ring
  · have ht' : t ≤ 0 := le_of_not_ge ht
    rw [max_eq_right ht', max_eq_left (by linarith : 0 ≤ -t), abs_of_nonpos ht']
    ring

lemma maxMinHidden_apply {m : ℕ} (z : Fin (2 + m) → ℝ)
    (hw : ∀ j : Fin m, 0 ≤ z (Fin.natAdd 2 j)) (k : Fin (4 + m)) :
    reluVec ((maxMinLayer1 m).apply z) k =
      match finSumFinEquiv.symm k with
      | Sum.inl k4 =>
          if k4.val = 0 then max (invSqrt2 * (z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) 0
          else if k4.val = 1 then max (-invSqrt2 * (z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) 0
          else if k4.val = 2 then max (invSqrt2 * (z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) 0
          else max (-invSqrt2 * (z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) 0
      | Sum.inr j => z (Fin.natAdd 2 j) := by
  cases hk : finSumFinEquiv.symm k with
  | inl k4 =>
      have hk' : k = finSumFinEquiv (Sum.inl k4) := by rw [← hk, Equiv.apply_symm_apply]
      rw [hk']
      simp only [reluVec, maxMinLayer1_apply, Equiv.symm_apply_apply]
      fin_cases k4 <;>
        simp [maxMinVCore, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf
  | inr j =>
      have hk' : k = finSumFinEquiv (Sum.inr j) := by rw [← hk, Equiv.apply_symm_apply]
      rw [hk']
      simp only [reluVec, maxMinLayer1_apply, Equiv.symm_apply_apply]
      exact max_eq_left (hw j)

lemma maxMinHidden_top {m : ℕ} (z : Fin (2 + m) → ℝ)
    (hw : ∀ j : Fin m, 0 ≤ z (Fin.natAdd 2 j)) (k4 : Fin 4) :
    reluVec ((maxMinLayer1 m).apply z) (Fin.castAdd m k4) =
      if k4.val = 0 then max (invSqrt2 * (z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) 0
      else if k4.val = 1 then max (-invSqrt2 * (z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) 0
      else if k4.val = 2 then max (invSqrt2 * (z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) 0
      else max (-invSqrt2 * (z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) 0 := by
  rw [maxMinHidden_apply z hw (Fin.castAdd m k4), symm_finSumFinEquiv_inl]

lemma maxMinNet_evalVec {m : ℕ} {rho : ℝ} (hrho : rho = 1 ∨ rho = -1)
    (z : Fin (2 + m) → ℝ) (hw : ∀ j : Fin m, 0 ≤ z (Fin.natAdd 2 j)) :
    Net.evalVec (maxMinNet rho m) z = fun i : Fin (1 + m) =>
      match finSumFinEquiv.symm i with
      | Sum.inl _ =>
          (z (Fin.castAdd m 0) + z (Fin.castAdd m 1) +
            rho * |z (Fin.castAdd m 0) - z (Fin.castAdd m 1)|) / 2
      | Sum.inr j => z (Fin.natAdd 2 j) := by
  have hnet : Net.evalVec (maxMinNet rho m) z =
      (maxMinLayer2 rho m).apply (reluVec ((maxMinLayer1 m).apply z)) := by
    simp [maxMinNet, ActNet.finish, ActNet.start, Net.evalVec, Layer.apply]
  rw [hnet, maxMinLayer2_apply]
  ext i
  cases hi : finSumFinEquiv.symm i with
  | inr j =>
      simp only [hi]
      rw [maxMinHidden_apply z hw (Fin.natAdd 4 j), symm_finSumFinEquiv_inr]
  | inl i1 =>
      have hi1 : i1 = 0 := Subsingleton.elim _ _
      subst hi1
      simp only [hi, maxMinWCore, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp
      have h0 : reluVec ((maxMinLayer1 m).apply z) (Fin.castAdd m 0) =
          max (invSqrt2 * (z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) 0 := by
        rw [maxMinHidden_top z hw 0]; norm_num
      have h1 : reluVec ((maxMinLayer1 m).apply z) (Fin.castAdd m 1) =
          max (-invSqrt2 * (z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) 0 := by
        rw [maxMinHidden_top z hw 1]; norm_num
      have h2 : reluVec ((maxMinLayer1 m).apply z) (Fin.castAdd m 2) =
          max (invSqrt2 * (z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) 0 := by
        rw [maxMinHidden_top z hw 2]; norm_num
      have h3 : reluVec ((maxMinLayer1 m).apply z) (Fin.castAdd m 3) =
          max (-invSqrt2 * (z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) 0 := by
        rw [maxMinHidden_top z hw 3]; norm_num
      rw [h0, h1, h2, h3]
      have hs := invSqrt2_pos
      have hm1 : -invSqrt2 * (z (Fin.castAdd m 0) + z (Fin.castAdd m 1)) =
          invSqrt2 * (-(z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) := by ring
      have hm3 : -invSqrt2 * (z (Fin.castAdd m 0) - z (Fin.castAdd m 1)) =
          invSqrt2 * (-(z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) := by ring
      rw [hm1, hm3]
      rw [max_mul_pos hs, max_mul_pos hs, max_mul_pos hs, max_mul_pos hs]
      have hr1 : max (z (Fin.castAdd m 0) + z (Fin.castAdd m 1)) 0 -
          max (-(z (Fin.castAdd m 0) + z (Fin.castAdd m 1))) 0 =
          z (Fin.castAdd m 0) + z (Fin.castAdd m 1) := relu_sub_neg _
      have hr2 : max (z (Fin.castAdd m 0) - z (Fin.castAdd m 1)) 0 +
          max (-(z (Fin.castAdd m 0) - z (Fin.castAdd m 1))) 0 =
          |z (Fin.castAdd m 0) - z (Fin.castAdd m 1)| := relu_add_neg _
      have hr1' : max (z (Fin.castAdd m 0) + z (Fin.castAdd m 1)) 0 -
          max (-z (Fin.castAdd m 0) - z (Fin.castAdd m 1)) 0 =
          z (Fin.castAdd m 0) + z (Fin.castAdd m 1) := by
        have h := hr1
        rw [show -(z (Fin.castAdd m 0) + z (Fin.castAdd m 1)) =
          -z (Fin.castAdd m 0) - z (Fin.castAdd m 1) by ring] at h
        exact h
      have hr2' : max (z (Fin.castAdd m 0) - z (Fin.castAdd m 1)) 0 +
          max (-z (Fin.castAdd m 0) + z (Fin.castAdd m 1)) 0 =
          |z (Fin.castAdd m 0) - z (Fin.castAdd m 1)| := by
        have h := hr2
        rw [show -(z (Fin.castAdd m 0) - z (Fin.castAdd m 1)) =
          -z (Fin.castAdd m 0) + z (Fin.castAdd m 1) by ring] at h
        exact h
      have hsq := invSqrt2_sq
      rcases hrho with hrho | hrho
      · subst hrho
        ring_nf
        rw [hsq]
        nlinarith [hr1', hr2', hsq]
      · subst hrho
        ring_nf
        rw [hsq]
        nlinarith [hr1', hr2', hsq]

end LipschitzNN

