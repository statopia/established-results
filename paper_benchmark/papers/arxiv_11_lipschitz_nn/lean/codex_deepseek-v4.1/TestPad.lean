import Balanced
import Gadgets

set_option maxHeartbeats 1000000
open BigOperators
open scoped Matrix Matrix.Norms.L2Operator

namespace LipschitzNN

lemma finConcat_castAdd {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → ℝ) (i : Fin m) :
    Layer.finConcat v w (Fin.castAdd n i) = v i := by
  simp [Layer.finConcat]

lemma finConcat_natAdd {m n : ℕ} (v : Fin m → ℝ) (w : Fin n → ℝ) (j : Fin n) :
    Layer.finConcat v w (Fin.natAdd m j) = w j := by
  simp [Layer.finConcat]

lemma finConcat_addNat_same {m : ℕ} (v w : Fin m → ℝ) (j : Fin m) :
    Layer.finConcat v w (Fin.addNat j m) = w j := by
  rw [← Fin.natAdd_eq_addNat]
  exact finConcat_natAdd v w j

lemma symm_addNat_same {m : ℕ} (j : Fin m) :
    finSumFinEquiv.symm (Fin.addNat j m) = Sum.inr j := by
  rw [← Fin.natAdd_eq_addNat]
  exact symm_finSumFinEquiv_inr j

lemma symm_castAdd_same {m : ℕ} (i : Fin m) :
    finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i :=
  symm_finSumFinEquiv_inl i

noncomputable def splitPairLayer {m n : ℕ} (L : Layer m n) : Layer (m + m) n where
  W := Matrix.of fun i j =>
    match finSumFinEquiv.symm i with
    | Sum.inl a => L.W a j
    | Sum.inr a => -L.W a j
  b := fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl a => L.b a
    | Sum.inr a => -L.b a

noncomputable def splitReadout (m : ℕ) : Layer m (m + m) where
  W := Matrix.of fun i j =>
    match finSumFinEquiv.symm j with
    | Sum.inl a => if i = a then (1 : ℝ) else 0
    | Sum.inr a => if i = a then (-1 : ℝ) else 0
  b := 0

lemma splitPairLayer_apply {m n : ℕ} (L : Layer m n) (x : Fin n → ℝ) :
    (splitPairLayer L).apply x = Layer.finConcat (L.apply x) (-L.apply x) := by
  funext i
  cases h : finSumFinEquiv.symm i with
  | inl a =>
      have hi : i = Fin.castAdd m a := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      change ((∑ j : Fin n, (match finSumFinEquiv.symm (Fin.castAdd m a) with
          | Sum.inl a => L.W a j
          | Sum.inr a => -L.W a j) * x j) +
          (match finSumFinEquiv.symm (Fin.castAdd m a) with
          | Sum.inl a => L.b a
          | Sum.inr a => -L.b a)) = _
      simp [symm_castAdd_same, Layer.apply, Matrix.mulVec, dotProduct, finConcat_castAdd]
  | inr a =>
      have hi : i = Fin.addNat a m := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      change ((∑ j : Fin n, (match finSumFinEquiv.symm (Fin.addNat a m) with
          | Sum.inl a => L.W a j
          | Sum.inr a => -L.W a j) * x j) +
          (match finSumFinEquiv.symm (Fin.addNat a m) with
          | Sum.inl a => L.b a
          | Sum.inr a => -L.b a)) = _
      simp [symm_addNat_same, Layer.apply, Matrix.mulVec, dotProduct, finConcat_addNat_same]
      ring

lemma splitPairLayer_relu {m n : ℕ} (L : Layer m n) (x : Fin n → ℝ) :
    reluVec ((splitPairLayer L).apply x) =
      Layer.finConcat (reluVec (L.apply x)) (fun i => max (-L.apply x i) 0) := by
  funext i
  rw [splitPairLayer_apply]
  cases h : finSumFinEquiv.symm i with
  | inl a =>
      have hi : i = Fin.castAdd m a := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      simp [reluVec, finConcat_castAdd]
  | inr a =>
      have hi : i = Fin.addNat a m := by
        have := congrArg finSumFinEquiv h
        simpa using this
      subst hi
      simp [reluVec, finConcat_addNat_same]

lemma splitReadout_apply (m : ℕ) (x : Fin (m + m) → ℝ) :
    (splitReadout m).apply x = fun i : Fin m =>
      x (Fin.castAdd m i) - x (Fin.addNat i m) := by
  funext i
  change ((∑ j : Fin (m + m), (splitReadout m).W i j * x j) + 0) = _
  simp only [add_zero]
  rw [← Fintype.sum_equiv finSumFinEquiv
    (fun k : Fin m ⊕ Fin m =>
      match k with
      | Sum.inl a => (if i = a then (1 : ℝ) else 0) * x (Fin.castAdd m a)
      | Sum.inr a => (if i = a then (-1 : ℝ) else 0) * x (Fin.addNat a m))
    (fun k : Fin (m + m) => (splitReadout m).W i k * x k) ?_]
  · rw [Fintype.sum_sum_type]
    have hleft : (∑ a : Fin m, (if i = a then (1 : ℝ) else 0) * x (Fin.castAdd m a)) =
        x (Fin.castAdd m i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [Ne.symm hbi]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hright : (∑ a : Fin m, (if i = a then (-1 : ℝ) else 0) * x (Fin.addNat a m)) =
        -x (Fin.addNat i m) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [Ne.symm hbi]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hleft, hright]
    ring
  · intro k
    cases k with
    | inl a => simp [splitReadout, symm_castAdd_same]
    | inr a => simp [splitReadout, symm_addNat_same]

lemma split_pair_layer_apply_eval {m n : ℕ} (L : Layer m n) (x : Fin n → ℝ) :
    (splitReadout m).apply (reluVec ((splitPairLayer L).apply x)) =
      L.apply x := by
  rw [splitReadout_apply, splitPairLayer_relu]
  funext i
  rw [finConcat_castAdd, finConcat_addNat_same, reluVec]
  exact relu_sub_neg (L.apply x i)

end LipschitzNN
