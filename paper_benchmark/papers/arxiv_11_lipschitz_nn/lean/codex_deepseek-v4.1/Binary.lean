import SquareBound

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

/-! The three-way indexing used for parallel copies of a three-coordinate block. -/
abbrev BinIndex := Fin 3 ⊕ (Fin 3 ⊕ Fin 3)

noncomputable def binIndexEquiv : BinIndex ≃ Fin 9 :=
  (Equiv.sumCongr (Equiv.refl (Fin 3)) (finSumFinEquiv (m := 3) (n := 3))).trans
    (finSumFinEquiv (m := 3) (n := 6))

def binIndexGroup : BinIndex → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

def binIndexLocal : BinIndex → Fin 3
  | Sum.inl i => i
  | Sum.inr (Sum.inl i) => i
  | Sum.inr (Sum.inr i) => i

noncomputable def binHead (i : Fin 9) : BinIndex := binIndexEquiv.symm i
noncomputable def binIdxGroup (i : Fin 9) : Fin 3 := binIndexGroup (binHead i)
noncomputable def binIdxLocal (i : Fin 9) : Fin 3 := binIndexLocal (binHead i)

noncomputable def binTripleIndex (g : Fin 3) (r : Fin 3) : Fin 9 :=
  binIndexEquiv <|
    if g.val = 0 then Sum.inl r
    else if g.val = 1 then Sum.inr (Sum.inl r)
    else Sum.inr (Sum.inr r)

/-- Coordinates of one of the three parallel square branches. -/
noncomputable def binGroup (g : Fin 3) (z : Fin 9 → ℝ) : Fin 3 → ℝ :=
  fun r => z (binTripleIndex g r)

lemma binIdxGroup_tripleIndex (g r : Fin 3) : binIdxGroup (binTripleIndex g r) = g := by
  unfold binIdxGroup binIndexGroup binTripleIndex binHead
  rw [Equiv.symm_apply_apply]
  fin_cases g <;> simp [binIndexGroup]

lemma binIdxLocal_tripleIndex (g r : Fin 3) : binIdxLocal (binTripleIndex g r) = r := by
  unfold binIdxLocal binIndexLocal binTripleIndex binHead
  rw [Equiv.symm_apply_apply]
  fin_cases g <;> simp [binIndexLocal]

lemma binTripleIndex_injective : Function.Injective (Function.uncurry binTripleIndex) := by
  intro p q hpq
  apply Prod.ext
  · have hg := congrArg binIdxGroup hpq
    change binIdxGroup (binTripleIndex p.1 p.2) = binIdxGroup (binTripleIndex q.1 q.2) at hg
    simpa [binIdxGroup_tripleIndex] using hg
  · have hr := congrArg binIdxLocal hpq
    change binIdxLocal (binTripleIndex p.1 p.2) = binIdxLocal (binTripleIndex q.1 q.2) at hr
    simpa [binIdxLocal_tripleIndex] using hr

lemma binTripleIndex_group_local (h : BinIndex) :
    binTripleIndex (binIndexGroup h) (binIndexLocal h) = binIndexEquiv h := by
  cases h with
  | inl r => simp [binTripleIndex, binIndexGroup, binIndexLocal]
  | inr h =>
      cases h with
      | inl r => simp [binTripleIndex, binIndexGroup, binIndexLocal]
      | inr r => simp [binTripleIndex, binIndexGroup, binIndexLocal]

lemma binTripleIndex_idxGroup_idxLocal (i : Fin 9) :
    binTripleIndex (binIdxGroup i) (binIdxLocal i) = i := by
  unfold binIdxGroup binIdxLocal
  simpa [binHead] using binTripleIndex_group_local (binHead i)

lemma binTripleIndex_zero_ne_one (g : Fin 3) :
    binTripleIndex g 0 ≠ binTripleIndex g 1 := by
  intro h
  have hlocal := congrArg binIdxLocal h
  simp [binIdxLocal_tripleIndex] at hlocal

lemma sum_fin9_eq_triple (f : Fin 9 → ℝ) :
    (∑ i : Fin 9, f i) =
      ∑ g : Fin 3, ∑ r : Fin 3, f (binTripleIndex g r) := by
  classical
  let e : (Fin 3 × Fin 3) ≃ Fin 9 :=
    { toFun := fun p => binTripleIndex p.1 p.2
      invFun := fun i => (binIdxGroup i, binIdxLocal i)
      left_inv := by
        intro p
        exact Prod.ext (binIdxGroup_tripleIndex p.1 p.2)
          (binIdxLocal_tripleIndex p.1 p.2)
      right_inv := by
        intro i
        change binTripleIndex (binIndexGroup (binIndexEquiv.symm i))
          (binIndexLocal (binIndexEquiv.symm i)) = i
        rw [binTripleIndex_group_local, Equiv.apply_symm_apply] }
  rw [← Fintype.sum_equiv e (fun p : Fin 3 × Fin 3 => f (binTripleIndex p.1 p.2)) f (by intro p; rfl)]
  rw [Fintype.sum_prod_type]

noncomputable def binProdEquiv : (Fin 3 × Fin 3) ≃ Fin 9 where
  toFun := fun p => binTripleIndex p.1 p.2
  invFun := fun i => (binIdxGroup i, binIdxLocal i)
  left_inv := by
    intro p
    exact Prod.ext (binIdxGroup_tripleIndex p.1 p.2)
      (binIdxLocal_tripleIndex p.1 p.2)
  right_inv := by
    intro i
    exact binTripleIndex_idxGroup_idxLocal i

/-- The input affine matrix of the three-branch binary-product network. -/
noncomputable def binA : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 then (1 / 2 : ℝ)
    else if i.val = 1 then (if j.val = 0 then (1 / 2 : ℝ) else 0)
    else if j.val = 1 then (1 / 2 : ℝ) else 0

noncomputable def binCoeff : Fin 3 → ℝ
  | 0 => 2
  | 1 => -2
  | 2 => -2

noncomputable def binLayerFirst : Layer 9 2 where
  W := Matrix.of fun i k => sqLayer1.W (binIdxLocal i) 0 * binA (binIdxGroup i) k
  b := fun i => sqLayer1.b (binIdxLocal i)

noncomputable def binRefineLayer (i : ℕ) : Layer 9 9 where
  W := Matrix.of fun r c =>
    if binIdxGroup r = binIdxGroup c then
      (sqRefineLayer i).W (binIdxLocal r) (binIdxLocal c)
    else 0
  b := fun r => (sqRefineLayer i).b (binIdxLocal r)

noncomputable def binOutLayer (D : ℕ) : Layer 1 9 where
  W := Matrix.of fun _ j => binCoeff (binIdxGroup j) * (sqOutLayer D).W 0 (binIdxLocal j)
  b := fun _ => ∑ g : Fin 3, binCoeff g * (sqOutLayer D).b 0

lemma binLayerFirst_opposite_group (g : Fin 3) :
    OppositeRow binLayerFirst.W binLayerFirst.b
      (binTripleIndex g 0) (binTripleIndex g 1) := by
  constructor
  · funext k
    simp [binLayerFirst, binIdxGroup_tripleIndex, binIdxLocal_tripleIndex,
      sqLayer1, Matrix.of_apply]
  · simp [binLayerFirst, binIdxLocal_tripleIndex, sqLayer1]

lemma binRefineLayer_opposite_group (i : ℕ) (g : Fin 3) :
    OppositeRow (binRefineLayer i).W (binRefineLayer i).b
      (binTripleIndex g 0) (binTripleIndex g 1) := by
  constructor
  · funext c
    by_cases hg : g = binIdxGroup c
    · simp [binRefineLayer, hg, binIdxGroup_tripleIndex, binIdxLocal_tripleIndex,
        sqRefineLayer]
      split_ifs <;> norm_num
    · simp [binRefineLayer, hg, binIdxGroup_tripleIndex]
  · simp [binRefineLayer, binIdxLocal_tripleIndex, sqRefineLayer]

lemma admissible_omits_triple_zero_one {n : ℕ} {A : Matrix (Fin 9) (Fin n) ℝ}
    {b : Fin 9 → ℝ} {S : Finset (Fin 9)} {g : Fin 3}
    (hOpp : OppositeRow A b (binTripleIndex g 0) (binTripleIndex g 1))
    (hS : Admissible A b S) :
    binTripleIndex g 0 ∉ S ∨ binTripleIndex g 1 ∉ S := by
  by_contra h
  push_neg at h
  exact hS _ h.1 _ h.2 (binTripleIndex_zero_ne_one g) hOpp

noncomputable def binActFrom : ℕ → ActNet 2 9
  | 0 => ActNet.start binLayerFirst
  | k + 1 => ActNet.append (binActFrom k) (binRefineLayer (k + 1))

lemma tailPrev_binActFrom_omit (k : ℕ) {T : Finset (Fin 9)}
    (hT : T ∈ ActNet.tailPrev (binActFrom k) {Finset.univ}) (g : Fin 3) :
    binTripleIndex g 0 ∉ T ∨ binTripleIndex g 1 ∉ T := by
  cases k with
  | zero =>
      have hAd : Admissible binLayerFirst.W binLayerFirst.b T := by
        simpa [binActFrom, ActNet.start, ActNet.tailPrev, admissibleSets] using hT
      exact admissible_omits_triple_zero_one (binLayerFirst_opposite_group g) hAd
  | succ k =>
      have hAd : Admissible (binRefineLayer (k + 1)).W (binRefineLayer (k + 1)).b T := by
        simpa [binActFrom, ActNet.tailPrev_append, admissibleSets] using hT
      exact admissible_omits_triple_zero_one (binRefineLayer_opposite_group (k + 1) g) hAd

noncomputable def binAct (D : ℕ) : ActNet 2 9 :=
  match D with
  | 0 => ActNet.start binLayerFirst
  | D + 1 => binActFrom D

noncomputable def binaryNet (D : ℕ) : Net 2 1 :=
  ActNet.finish (binAct D) (binOutLayer D)

lemma depth_binActFrom (k : ℕ) : (binActFrom k).depth = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [binActFrom, ActNet.depth_append, ih, Nat.add_assoc]

lemma width_binActFrom (k : ℕ) : (binActFrom k).width ≤ 9 := by
  induction k with
  | zero => simp [binActFrom, ActNet.start, ActNet.width]
  | succ k ih =>
      rw [binActFrom, ActNet.width_append]
      exact max_le ih (by norm_num)

lemma depth_binAct {D : ℕ} (hD : 1 ≤ D) : (binAct D).depth = D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simpa [binAct] using depth_binActFrom k

lemma depth_binaryNet {D : ℕ} (hD : 1 ≤ D) : (binaryNet D).depth = D := by
  rw [binaryNet, ActNet.depth_finish, depth_binAct hD]

lemma width_binaryNet {D : ℕ} : (binaryNet D).width ≤ 9 := by
  unfold binaryNet
  rw [ActNet.width_finish]
  apply max_le _ (by norm_num)
  cases D with
  | zero => simpa [binAct] using width_binActFrom 0
  | succ k => simpa [binAct] using width_binActFrom k

lemma sum_subtype_univ_fin2 (f : Fin 2 → ℝ) :
    (∑ k : {j : Fin 2 // j ∈ (Finset.univ : Finset (Fin 2))}, f k.1) =
      f 0 + f 1 := by
  rw [Finset.sum_coe_sort]
  simp

lemma euclidean_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

lemma binLayerFirst_dot (x : Fin 2 → ℝ) (g r : Fin 3) :
    (∑ k : Fin 2, binLayerFirst.W (binTripleIndex g r) k * x k) =
      sqLayer1.W r 0 * (binA *ᵥ x) g := by
  simp only [binLayerFirst, Matrix.of_apply, binIdxGroup_tripleIndex,
    binIdxLocal_tripleIndex, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

lemma binLayerFirst_boundOn :
    Layer.BoundOn binLayerFirst.W binLayerFirst.b
      {Finset.univ} (Real.sqrt (3 / 2 : ℝ)) := by
  classical
  intro S T hS hT
  have hTuniv : T = Finset.univ := by simpa using hT
  subst hTuniv
  unfold submatrixNorm
  let B : Matrix {i // i ∈ S}
      {j : Fin 2 // j ∈ (Finset.univ : Finset (Fin 2))} ℝ :=
    binLayerFirst.W.submatrix (fun i : {i // i ∈ S} => i.1) (fun j => j.1)
  change ‖B‖ ≤ Real.sqrt (3 / 2 : ℝ)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
  intro x
  change ‖Matrix.toEuclideanLin B x‖ ≤ Real.sqrt (3 / 2 : ℝ) * ‖x‖
  let x2 : Fin 2 → ℝ := fun j => x.ofLp ⟨j, by simp⟩
  let y := Matrix.toEuclideanLin B x
  let rowVal : Fin 9 → ℝ := fun i =>
    ∑ j : Fin 2, binLayerFirst.W i j * x2 j
  have hxnorm : ‖x‖ ^ 2 = x2 0 ^ 2 + x2 1 ^ 2 := by
    rw [euclidean_norm_sq x]
    rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
      (fun j => (x.ofLp ⟨j, by simp⟩) ^ 2)]
    simp [x2]
  have hycoord : ∀ i : {i // i ∈ S}, y.ofLp i = rowVal i.1 := by
    intro i
    simp only [y, B, rowVal, x2, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [sum_subtype_univ_fin2 (fun j =>
      binLayerFirst.W i.1 j * x.ofLp ⟨j, by simp⟩)]
    simp [Fin.sum_univ_two]
  have hysq : ‖y‖ ^ 2 = ∑ i ∈ S, (rowVal i) ^ 2 := by
    rw [euclidean_norm_sq y]
    calc
      (∑ i : {i // i ∈ S}, (y.ofLp i) ^ 2)
          = ∑ i : {i // i ∈ S}, (rowVal i.1) ^ 2 := by
            exact Finset.sum_congr rfl (by intro i _; rw [hycoord i])
      _ = ∑ i ∈ S, (rowVal i) ^ 2 := Finset.sum_coe_sort S (fun i => (rowVal i) ^ 2)
  have hsumite : (∑ i ∈ S, (rowVal i) ^ 2) =
      ∑ i : Fin 9, if i ∈ S then (rowVal i) ^ 2 else 0 := by
    have h := (Finset.sum_filter (s := (Finset.univ : Finset (Fin 9)))
      (p := fun i => i ∈ S) (f := fun i => (rowVal i) ^ 2)).symm
    simpa using h
  have hrow_fin : ∀ g r : Fin 3,
      rowVal (binTripleIndex g r) = sqLayer1.W r 0 * (binA *ᵥ x2) g := by
    intro g r
    simp only [rowVal]
    exact binLayerFirst_dot x2 g r
  have hgroup : ∀ g : Fin 3,
      (∑ r : Fin 3,
        (if binTripleIndex g r ∈ S then (rowVal (binTripleIndex g r)) ^ 2 else 0)) ≤
        2 * ((binA *ᵥ x2) g) ^ 2 := by
    intro g
    have homit := admissible_omits_triple_zero_one (binLayerFirst_opposite_group g) hS
    have hsqrow : ∀ r : Fin 3,
        (rowVal (binTripleIndex g r)) ^ 2 = ((binA *ᵥ x2) g) ^ 2 := by
      intro r
      rw [hrow_fin]
      fin_cases r <;> simp [sqLayer1]
    rw [Fin.sum_univ_three]
    rcases homit with h0 | h1
    · simp [hsqrow, h0]
      split_ifs <;>
      nlinarith [sq_nonneg ((binA *ᵥ x2) g)]
    · simp [hsqrow, h1]
      split_ifs <;>
      nlinarith [sq_nonneg ((binA *ᵥ x2) g)]
  have hmain :
      (∑ g : Fin 3,
        ∑ r : Fin 3,
          (if binTripleIndex g r ∈ S then (rowVal (binTripleIndex g r)) ^ 2 else 0)) ≤
        (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
    calc
    (∑ g : Fin 3,
        ∑ r : Fin 3,
          (if binTripleIndex g r ∈ S then (rowVal (binTripleIndex g r)) ^ 2 else 0))
        ≤ ∑ g : Fin 3, 2 * ((binA *ᵥ x2) g) ^ 2 := by
          exact Finset.sum_le_sum (by intro g _; exact hgroup g)
    _ = 2 * (((binA *ᵥ x2) 0) ^ 2 + ((binA *ᵥ x2) 1) ^ 2 +
          ((binA *ᵥ x2) 2) ^ 2) := by simp [Fin.sum_univ_three]; ring
    _ = x2 0 ^ 2 + x2 0 * x2 1 + x2 1 ^ 2 := by
          have h0 : (binA *ᵥ x2) 0 = (x2 0 + x2 1) / 2 := by
            simp [binA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ring
          have h1 : (binA *ᵥ x2) 1 = x2 0 / 2 := by
            simp [binA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ring
          have h2 : (binA *ᵥ x2) 2 = x2 1 / 2 := by
            simp [binA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            ring
          rw [h0, h1, h2]
          ring
    _ ≤ (3 / 2 : ℝ) * (x2 0 ^ 2 + x2 1 ^ 2) := by
          nlinarith [sq_nonneg (x2 0 - x2 1)]
      _ = (3 / 2 : ℝ) * ‖x‖ ^ 2 := by rw [hxnorm]
  have hy2 : ‖y‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
    rw [hysq, hsumite, sum_fin9_eq_triple
      (fun i => if i ∈ S then (rowVal i) ^ 2 else 0)]
    exact hmain
  have hy_nonneg : 0 ≤ ‖y‖ := norm_nonneg y
  have hright_nonneg : 0 ≤ Real.sqrt (3 / 2 : ℝ) * ‖x‖ := by positivity
  have hsqle : ‖y‖ ^ 2 ≤ (Real.sqrt (3 / 2 : ℝ) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    simpa [mul_comm] using hy2
  rw [← Real.sqrt_sq hy_nonneg, ← Real.sqrt_sq hright_nonneg]
  exact Real.sqrt_le_sqrt hsqle

lemma submatrixNorm_blockTriple_le (A : Matrix (Fin 3) (Fin 3) ℝ)
    {f : ℝ} (hf : 0 ≤ f) (S T : Finset (Fin 9))
    (h : ∀ g : Fin 3,
      ‖A.submatrix (fun r : {r : Fin 3 // binTripleIndex g r ∈ S} => r.1)
          (fun c : {c : Fin 3 // binTripleIndex g c ∈ T} => c.1)‖ ≤ f) :
    submatrixNorm
      (Matrix.of fun i j =>
        if binIdxGroup i = binIdxGroup j then A (binIdxLocal i) (binIdxLocal j) else 0)
      S T ≤ f := by
  classical
  let M : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i j =>
    if binIdxGroup i = binIdxGroup j then A (binIdxLocal i) (binIdxLocal j) else 0
  let eSprod : {i // i ∈ S} ≃
      {p : Fin 3 × Fin 3 // binTripleIndex p.1 p.2 ∈ S} :=
    Equiv.subtypeEquiv binProdEquiv.symm (by
      intro i
      simp [binProdEquiv, binTripleIndex_idxGroup_idxLocal])
  let eTprod : {j // j ∈ T} ≃
      {p : Fin 3 × Fin 3 // binTripleIndex p.1 p.2 ∈ T} :=
    Equiv.subtypeEquiv binProdEquiv.symm (by
      intro j
      simp [binProdEquiv, binTripleIndex_idxGroup_idxLocal])
  let eS : {i // i ∈ S} ≃
      Σ g : Fin 3, {r : Fin 3 // binTripleIndex g r ∈ S} :=
    eSprod.trans (Equiv.subtypeProdEquivSigmaSubtype
      (fun g r => binTripleIndex g r ∈ S))
  let eT : {j // j ∈ T} ≃
      Σ g : Fin 3, {c : Fin 3 // binTripleIndex g c ∈ T} :=
    eTprod.trans (Equiv.subtypeProdEquivSigmaSubtype
      (fun g c => binTripleIndex g c ∈ T))
  let D0 : Matrix
      (Σ g : Fin 3, {r : Fin 3 // binTripleIndex g r ∈ S})
      (Σ g : Fin 3, {c : Fin 3 // binTripleIndex g c ∈ T}) ℝ :=
    Matrix.of fun p q => if p.1 = q.1 then A p.2.1 q.2.1 else 0
  have hB : D0.reindex eS.symm eT.symm =
      M.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    simp [D0, M, eS, eT, eSprod, eTprod, binProdEquiv,
      Equiv.subtypeProdEquivSigmaSubtype,
      Matrix.reindex_apply, Matrix.submatrix_apply,
      binIdxGroup_tripleIndex, binIdxLocal_tripleIndex]
  have hDnorm : ‖D0‖ = submatrixNorm M S T := by
    unfold submatrixNorm
    have hN := Matrix.norm_reindex_eq eS.symm eT.symm D0
    rw [hB] at hN
    exact hN.symm
  rw [← hDnorm]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hf ?_
  intro x
  change ‖Matrix.toEuclideanLin D0 x‖ ≤ f * ‖x‖
  let y := Matrix.toEuclideanLin D0 x
  let Ag : (g : Fin 3) → Matrix
      {r : Fin 3 // binTripleIndex g r ∈ S}
      {c : Fin 3 // binTripleIndex g c ∈ T} ℝ :=
    fun g => A.submatrix (fun r => r.1) (fun c => c.1)
  let xg : (g : Fin 3) → EuclideanSpace ℝ
      {c : Fin 3 // binTripleIndex g c ∈ T} :=
    fun g => WithLp.toLp 2 (fun c => x.ofLp ⟨g, c⟩)
  have hycoord (g : Fin 3) (r : {r : Fin 3 // binTripleIndex g r ∈ S}) :
      y.ofLp ⟨g, r⟩ = ((Ag g) *ᵥ (xg g).ofLp) r := by
    simp only [y, D0, Ag, xg, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_eq_single g]
    · simp
    · intro h hne
      have hgh : g ≠ h := Ne.symm hne
      simp [hgh]
  have hgroup (g : Fin 3) :
      (∑ r : {r : Fin 3 // binTripleIndex g r ∈ S}, (y.ofLp ⟨g, r⟩) ^ 2) ≤
        f ^ 2 * ‖xg g‖ ^ 2 := by
    have hnorm : ‖Matrix.toEuclideanLin (Ag g) (xg g)‖ ≤ f * ‖xg g‖ :=
      (Matrix.l2_opNorm_mulVec (Ag g) (xg g)).trans
        (mul_le_mul_of_nonneg_right (h g) (norm_nonneg _))
    have hsqgroup :
        (∑ r : {r : Fin 3 // binTripleIndex g r ∈ S}, (y.ofLp ⟨g, r⟩) ^ 2) =
          ‖Matrix.toEuclideanLin (Ag g) (xg g)‖ ^ 2 := by
      rw [euclidean_norm_sq]
      simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [hycoord g r]
    rw [hsqgroup]
    calc
      ‖Matrix.toEuclideanLin (Ag g) (xg g)‖ ^ 2
          ≤ (f * ‖xg g‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = f ^ 2 * ‖xg g‖ ^ 2 := by ring
  have hysq : ‖y‖ ^ 2 = ∑ g : Fin 3,
      ∑ r : {r : Fin 3 // binTripleIndex g r ∈ S}, (y.ofLp ⟨g, r⟩) ^ 2 := by
    rw [euclidean_norm_sq]
    rw [Fintype.sum_sigma]
  have hxsq : ‖x‖ ^ 2 = ∑ g : Fin 3, ‖xg g‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 = ∑ p : (Σ g : Fin 3, {c : Fin 3 // binTripleIndex g c ∈ T}),
          (x.ofLp p) ^ 2 := euclidean_norm_sq x
      _ = ∑ g : Fin 3, ∑ c : {c : Fin 3 // binTripleIndex g c ∈ T},
          (x.ofLp ⟨g, c⟩) ^ 2 := by rw [Fintype.sum_sigma]
      _ = ∑ g : Fin 3, ‖xg g‖ ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro g _
        rw [euclidean_norm_sq (xg g)]
  have hysqle : ‖y‖ ^ 2 ≤ (f * ‖x‖) ^ 2 := by
    calc
      ‖y‖ ^ 2 = ∑ g : Fin 3,
          ∑ r : {r : Fin 3 // binTripleIndex g r ∈ S}, (y.ofLp ⟨g, r⟩) ^ 2 := hysq
      _ ≤ ∑ g : Fin 3, f ^ 2 * ‖xg g‖ ^ 2 := by
        exact Finset.sum_le_sum (by intro g _; exact hgroup g)
      _ = f ^ 2 * ∑ g : Fin 3, ‖xg g‖ ^ 2 := by rw [Finset.mul_sum]
      _ = f ^ 2 * ‖x‖ ^ 2 := by rw [← hxsq]
      _ = (f * ‖x‖) ^ 2 := by ring
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hr0 : 0 ≤ f * ‖x‖ := mul_nonneg hf (norm_nonneg x)
  rw [← Real.sqrt_sq hy0, ← Real.sqrt_sq hr0]
  exact Real.sqrt_le_sqrt hysqle

lemma submatrixNorm_sqRefine_triple_le (i : ℕ) (S T : Finset (Fin 9)) (g : Fin 3)
    (hS : binTripleIndex g 0 ∉ S ∨ binTripleIndex g 1 ∉ S)
    (hT : binTripleIndex g 0 ∉ T ∨ binTripleIndex g 1 ∉ T) :
    ‖(sqRefineLayer i).W.submatrix
        (fun r : {r : Fin 3 // binTripleIndex g r ∈ S} => r.1)
        (fun c : {c : Fin 3 // binTripleIndex g c ∈ T} => c.1)‖ ≤
      sqRefineFactor i := by
  classical
  let S3 : Finset (Fin 3) := Finset.univ.filter (fun r => binTripleIndex g r ∈ S)
  let T3 : Finset (Fin 3) := Finset.univ.filter (fun r => binTripleIndex g r ∈ T)
  have hS3 : (0 : Fin 3) ∉ S3 ∨ (1 : Fin 3) ∉ S3 := by
    rcases hS with h0 | h1
    · left; simp [S3, h0]
    · right; simp [S3, h1]
  have hT3 : (0 : Fin 3) ∉ T3 ∨ (1 : Fin 3) ∉ T3 := by
    rcases hT with h0 | h1
    · left; simp [T3, h0]
    · right; simp [T3, h1]
  let eS : {r : Fin 3 // binTripleIndex g r ∈ S} ≃ {r : Fin 3 // r ∈ S3} :=
    Equiv.subtypeEquivRight (by intro r; simp [S3])
  let eT : {c : Fin 3 // binTripleIndex g c ∈ T} ≃ {c : Fin 3 // c ∈ T3} :=
    Equiv.subtypeEquivRight (by intro c; simp [T3])
  let B : Matrix {r : Fin 3 // r ∈ S3} {c : Fin 3 // c ∈ T3} ℝ :=
    (sqRefineLayer i).W.submatrix (fun r => r.1) (fun c => c.1)
  have hEq : B.reindex eS.symm eT.symm =
      (sqRefineLayer i).W.submatrix
        (fun r : {r : Fin 3 // binTripleIndex g r ∈ S} => r.1)
        (fun c : {c : Fin 3 // binTripleIndex g c ∈ T} => c.1) := by
    ext r c
    simp [B, eS, eT, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hnorm := Matrix.norm_reindex_eq eS.symm eT.symm B
  rw [hEq] at hnorm
  rw [hnorm]
  unfold sqRefineFactor
  exact submatrixNorm_sqRefine_le i hS3 hT3

lemma binRefineLayer_boundOn (i : ℕ) (prevFam : Finset (Finset (Fin 9)))
    (hprev : ∀ T ∈ prevFam, ∀ g : Fin 3,
      binTripleIndex g 0 ∉ T ∨ binTripleIndex g 1 ∉ T) :
    Layer.BoundOn (binRefineLayer i).W (binRefineLayer i).b
      prevFam (sqRefineFactor i) := by
  intro S T hS hT
  have hle : submatrixNorm
      (Matrix.of fun r c =>
        if binIdxGroup r = binIdxGroup c then
          (sqRefineLayer i).W (binIdxLocal r) (binIdxLocal c)
        else 0) S T ≤ sqRefineFactor i := by
    apply submatrixNorm_blockTriple_le (sqRefineLayer i).W
      (sqRefineFactor_nonneg i) S T
    intro g
    exact submatrixNorm_sqRefine_triple_le i S T g
      (admissible_omits_triple_zero_one (binRefineLayer_opposite_group i g) hS)
      (hprev T hT g)
  have hW : (binRefineLayer i).W = Matrix.of (fun r c =>
      if binIdxGroup r = binIdxGroup c then
        (sqRefineLayer i).W (binIdxLocal r) (binIdxLocal c)
      else 0) := rfl
  rw [hW]
  exact hle

lemma binLayerFirst_apply (x : Fin 2 → ℝ) (g r : Fin 3) :
    binLayerFirst.apply x (binTripleIndex g r) =
      sqLayer1.apply (fun _ : Fin 1 => (binA *ᵥ x) g) r := by
  simp only [Layer.apply, sqLayer1, binLayerFirst, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.add_apply, Fin.sum_univ_one]
  rw [binIdxGroup_tripleIndex, binIdxLocal_tripleIndex]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

lemma binRefineLayer_apply (i : ℕ) (z : Fin 9 → ℝ) (g r : Fin 3) :
    (binRefineLayer i).apply z (binTripleIndex g r) =
      (sqRefineLayer i).apply (binGroup g z) r := by
  classical
  simp only [Layer.apply, binRefineLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Pi.add_apply]
  have hsum : (∑ c : Fin 9,
      (if binIdxGroup (binTripleIndex g r) = binIdxGroup c then
        (sqRefineLayer i).W (binIdxLocal (binTripleIndex g r)) (binIdxLocal c)
      else 0) * z c) =
      ∑ h : Fin 3, ∑ q : Fin 3,
        (if binIdxGroup (binTripleIndex g r) = binIdxGroup (binTripleIndex h q) then
          (sqRefineLayer i).W (binIdxLocal (binTripleIndex g r))
            (binIdxLocal (binTripleIndex h q)) else 0) * z (binTripleIndex h q) :=
    sum_fin9_eq_triple _
  rw [hsum]
  rw [Fintype.sum_eq_single g]
  · simp only [binIdxGroup_tripleIndex, binIdxLocal_tripleIndex, if_true]
    rfl
  · intro h hne
    simp [binIdxGroup_tripleIndex, show g ≠ h from Ne.symm hne]

lemma binOutLayer_apply (D : ℕ) (z : Fin 9 → ℝ) :
    (binOutLayer D).apply z 0 =
      2 * (sqOutLayer D).apply (binGroup 0 z) 0 -
      2 * (sqOutLayer D).apply (binGroup 1 z) 0 -
      2 * (sqOutLayer D).apply (binGroup 2 z) 0 := by
  change ((binOutLayer D).W.mulVec z) 0 + (binOutLayer D).b 0 = _
  simp only [binOutLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  rw [sum_fin9_eq_triple]
  simp only [binIdxGroup_tripleIndex, binIdxLocal_tripleIndex]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ g : Fin 3,
      (∑ r : Fin 3,
          binCoeff g * (sqOutLayer D).W 0 r * z (binTripleIndex g r)) +
        binCoeff g * (sqOutLayer D).b 0 =
      binCoeff g * (sqOutLayer D).apply (binGroup g z) 0 := by
    intro g
    unfold Layer.apply
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro r _
    simp only [binGroup]
    ring
  have hsumg : (∑ g : Fin 3,
      ((∑ r : Fin 3,
        binCoeff g * (sqOutLayer D).W 0 r * z (binTripleIndex g r)) +
        binCoeff g * (sqOutLayer D).b 0)) =
      ∑ g : Fin 3, binCoeff g * (sqOutLayer D).apply (binGroup g z) 0 := by
    exact Finset.sum_congr rfl (by intro g _; exact hterm g)
  rw [hsumg]
  simp [Fin.sum_univ_three, binCoeff]
  ring

lemma binGroup_relu_first (x : Fin 2 → ℝ) (g : Fin 3) :
    binGroup g (reluVec (binLayerFirst.apply x)) =
      reluVec (sqLayer1.apply (fun _ : Fin 1 => (binA *ᵥ x) g)) := by
  funext r
  simp only [binGroup, reluVec, binLayerFirst_apply]

lemma binGroup_relu_refine (i : ℕ) (z : Fin 9 → ℝ) (g : Fin 3) :
    binGroup g (reluVec ((binRefineLayer i).apply z)) =
      reluVec ((sqRefineLayer i).apply (binGroup g z)) := by
  funext r
  simp only [binGroup, reluVec, binRefineLayer_apply]

lemma evalVec_binActFrom (k : ℕ) (x : Fin 2 → ℝ) (g : Fin 3) :
    binGroup g (ActNet.evalVec (binActFrom k) x) =
      ActNet.evalVec (sqActFrom k) (fun _ : Fin 1 => (binA *ᵥ x) g) := by
  induction k with
  | zero =>
      simp only [binActFrom, sqActFrom, ActNet.start, ActNet.evalVec_relu,
        ActNet.evalVec_id]
      exact binGroup_relu_first x g
  | succ k ih =>
      rw [binActFrom, sqActFrom, ActNet.evalVec_append, ActNet.evalVec_append]
      rw [binGroup_relu_refine]
      rw [ih]

lemma binAct_apply_group {D : ℕ} (hD : 1 ≤ D) (x : Fin 2 → ℝ) (g : Fin 3) :
    binGroup g (ActNet.evalVec (binAct D) x) =
      ActNet.evalVec (sqActFrom (D - 1)) (fun _ : Fin 1 => (binA *ᵥ x) g) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simpa [binAct] using evalVec_binActFrom k x g

lemma binA_mulVec_apply (x : Fin 2 → ℝ) :
    (binA *ᵥ x) 0 = (x 0 + x 1) / 2 ∧
    (binA *ᵥ x) 1 = x 0 / 2 ∧
    (binA *ᵥ x) 2 = x 1 / 2 := by
  constructor
  · simp only [Matrix.mulVec, dotProduct, binA, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
    ring
  constructor
  · simp only [Matrix.mulVec, dotProduct, binA, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
    ring
  · simp only [Matrix.mulVec, dotProduct, binA, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
    ring

lemma sqOutLayer_sqActFrom_eq {D : ℕ} (hD : 1 ≤ D) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (sqOutLayer D).apply
        (ActNet.evalVec (sqActFrom (D - 1)) (fun _ : Fin 1 => z)) 0 =
      sqInterp D z := by
  have h := evalVec_squareNet hD (fun _ : Fin 1 => z) hz0 hz1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  simpa [squareNet, sqAct, ActNet.evalVec_finish] using h

lemma binaryNet_eval {D : ℕ} (hD : 1 ≤ D) (x : Fin 2 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1)
    (hy0 : 0 ≤ x 1) (hy1 : x 1 ≤ 1) :
    Net.evalVec (binaryNet D) x 0 =
      2 * sqInterp D ((x 0 + x 1) / 2) -
      2 * sqInterp D (x 0 / 2) - 2 * sqInterp D (x 1 / 2) := by
  have heval : Net.evalVec (binaryNet D) x =
      (binOutLayer D).apply (ActNet.evalVec (binAct D) x) := by
    simp [binaryNet, ActNet.evalVec_finish]
  rw [heval, binOutLayer_apply]
  have hA := binA_mulVec_apply x
  have hz0 : 0 ≤ ((binA *ᵥ x) 0) := by rw [hA.1]; positivity
  have hz0' : (binA *ᵥ x) 0 ≤ 1 := by
    rw [hA.1]
    nlinarith
  have hz1 : 0 ≤ ((binA *ᵥ x) 1) := by rw [hA.2.1]; positivity
  have hz1' : (binA *ᵥ x) 1 ≤ 1 := by rw [hA.2.1]; nlinarith
  have hz2 : 0 ≤ ((binA *ᵥ x) 2) := by rw [hA.2.2]; positivity
  have hz2' : (binA *ᵥ x) 2 ≤ 1 := by rw [hA.2.2]; nlinarith
  rw [binAct_apply_group hD x 0, binAct_apply_group hD x 1, binAct_apply_group hD x 2]
  rw [sqOutLayer_sqActFrom_eq hD hz0 hz0', sqOutLayer_sqActFrom_eq hD hz1 hz1',
    sqOutLayer_sqActFrom_eq hD hz2 hz2']
  rw [hA.1, hA.2.1, hA.2.2]

lemma binaryNet_error {D : ℕ} (hD : 1 ≤ D) (x : Fin 2 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1)
    (hy0 : 0 ≤ x 1) (hy1 : x 1 ≤ 1) :
    |Net.evalVec (binaryNet D) x 0 - x 0 * x 1| ≤ 6 * (1 / 2 : ℝ) ^ (2 * D) := by
  rw [binaryNet_eval hD x hx0 hx1 hy0 hy1]
  let z0 : ℝ := (x 0 + x 1) / 2
  let z1 : ℝ := x 0 / 2
  let z2 : ℝ := x 1 / 2
  have hz00 : 0 ≤ z0 := by dsimp [z0]; positivity
  have hz01 : z0 ≤ 1 := by dsimp [z0]; nlinarith
  have hz10 : 0 ≤ z1 := by dsimp [z1]; positivity
  have hz11 : z1 ≤ 1 := by dsimp [z1]; nlinarith
  have hz20 : 0 ≤ z2 := by dsimp [z2]; positivity
  have hz21 : z2 ≤ 1 := by dsimp [z2]; nlinarith
  have h0 := sqInterp_error (i := D) hz00 hz01
  have h1 := sqInterp_error (i := D) hz10 hz11
  have h2 := sqInterp_error (i := D) hz20 hz21
  have hai : (dyadicA D) ^ 2 / 4 ≤ (1 / 2 : ℝ) ^ (2 * D) := by
    rw [dyadicA_sq_eq D]
    have hp : 0 ≤ (1 / 2 : ℝ) ^ (2 * D) := by positivity
    nlinarith [dyadicA_nonneg D, dyadicA_le_one D]
  have h0' : |sqInterp D z0 - z0 ^ 2| ≤ (1 / 2 : ℝ) ^ (2 * D) := h0.trans hai
  have h1' : |sqInterp D z1 - z1 ^ 2| ≤ (1 / 2 : ℝ) ^ (2 * D) := h1.trans hai
  have h2' : |sqInterp D z2 - z2 ^ 2| ≤ (1 / 2 : ℝ) ^ (2 * D) := h2.trans hai
  have hineq :
      |(2 * sqInterp D z0 - 2 * sqInterp D z1 - 2 * sqInterp D z2) - x 0 * x 1| ≤
        2 * |sqInterp D z0 - z0 ^ 2| + 2 * |sqInterp D z1 - z1 ^ 2| +
          2 * |sqInterp D z2 - z2 ^ 2| := by
    have hid : 2 * z0 ^ 2 - 2 * z1 ^ 2 - 2 * z2 ^ 2 = x 0 * x 1 := by
      dsimp [z0, z1, z2]
      ring
    rw [← hid]
    have hrewrite :
        (2 * sqInterp D z0 - 2 * sqInterp D z1 - 2 * sqInterp D z2) -
            (2 * z0 ^ 2 - 2 * z1 ^ 2 - 2 * z2 ^ 2) =
          2 * (sqInterp D z0 - z0 ^ 2) - 2 * (sqInterp D z1 - z1 ^ 2) -
            2 * (sqInterp D z2 - z2 ^ 2) := by ring
    rw [hrewrite]
    let A := 2 * (sqInterp D z0 - z0 ^ 2)
    let B := 2 * (sqInterp D z1 - z1 ^ 2)
    let C := 2 * (sqInterp D z2 - z2 ^ 2)
    have hAB := abs_sub A B
    have hABC := abs_sub (A - B) C
    have hCnonneg : 0 ≤ |C| := abs_nonneg C
    calc
      |A - B - C| ≤ |A - B| + |C| := hABC
      _ ≤ |A| + |B| + |C| := by linarith
      _ = 2 * |sqInterp D z0 - z0 ^ 2| + 2 * |sqInterp D z1 - z1 ^ 2| +
            2 * |sqInterp D z2 - z2 ^ 2| := by
            dsimp [A, B, C]
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum : 2 * |sqInterp D z0 - z0 ^ 2| + 2 * |sqInterp D z1 - z1 ^ 2| +
      2 * |sqInterp D z2 - z2 ^ 2| ≤ 6 * (1 / 2 : ℝ) ^ (2 * D) := by
    nlinarith [h0', h1', h2']
  dsimp [z0, z1, z2] at hineq hsum ⊢
  exact hineq.trans hsum

lemma binaryNet_zero_left {D : ℕ} (hD : 1 ≤ D) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Net.evalVec (binaryNet D) (fun i : Fin 2 => if i.val = 0 then 0 else y) 0 = 0 := by
  let x : Fin 2 → ℝ := fun i => if i.val = 0 then 0 else y
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = y := by simp [x]
  have hx0nonneg : 0 ≤ x 0 := by rw [hx0]
  have hx0le : x 0 ≤ 1 := by rw [hx0]; norm_num
  have hx1nonneg : 0 ≤ x 1 := by rw [hx1]; exact hy0
  have hx1le : x 1 ≤ 1 := by rw [hx1]; exact hy1
  rw [binaryNet_eval hD x hx0nonneg hx0le hx1nonneg hx1le]
  rw [hx0, hx1]
  have hz : sqInterp D 0 = 0 := sqInterp_zero_arg D
  have hhalf : (0 + y) / 2 = y / 2 := by ring
  have hzero : (0 : ℝ) / 2 = 0 := by norm_num
  rw [hhalf, hzero, hz]
  ring

lemma binaryNet_zero_right {D : ℕ} (hD : 1 ≤ D) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Net.evalVec (binaryNet D) (fun i : Fin 2 => if i.val = 1 then 0 else y) 0 = 0 := by
  let x : Fin 2 → ℝ := fun i => if i.val = 1 then 0 else y
  have hx0 : x 0 = y := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hx0nonneg : 0 ≤ x 0 := by rw [hx0]; exact hy0
  have hx0le : x 0 ≤ 1 := by rw [hx0]; exact hy1
  have hx1nonneg : 0 ≤ x 1 := by rw [hx1]
  have hx1le : x 1 ≤ 1 := by rw [hx1]; norm_num
  rw [binaryNet_eval hD x hx0nonneg hx0le hx1nonneg hx1le]
  rw [hx0, hx1]
  have hz : sqInterp D 0 = 0 := sqInterp_zero_arg D
  have hhalf : (y + 0) / 2 = y / 2 := by ring
  have hzero : (0 : ℝ) / 2 = 0 := by norm_num
  rw [hhalf, hzero, hz]
  ring


noncomputable def binOutFactor (D : ℕ) : ℝ := 2 * Real.sqrt 3 * sqOutFactor D

lemma binOutFactor_nonneg (D : ℕ) : 0 ≤ binOutFactor D := by
  unfold binOutFactor
  have := sqOutFactor_nonneg D
  positivity

lemma binOut_row_sq_le (D : ℕ) {T : Finset (Fin 9)}
    (hT : ∀ g : Fin 3, binTripleIndex g 0 ∉ T ∨ binTripleIndex g 1 ∉ T) :
    (∑ j ∈ T, ((binOutLayer D).W 0 j) ^ 2) ≤ (binOutFactor D) ^ 2 := by
  classical
  have hsqW : ∀ g r : Fin 3,
      ((binOutLayer D).W 0 (binTripleIndex g r)) ^ 2 =
        4 * ((sqOutLayer D).W 0 r) ^ 2 := by
    intro g r
    simp only [binOutLayer, Matrix.of_apply, binIdxGroup_tripleIndex,
      binIdxLocal_tripleIndex]
    have hc : (binCoeff g) ^ 2 = 4 := by
      fin_cases g <;> simp [binCoeff] <;> norm_num
    rw [mul_pow, hc]
  have hsum : (∑ j ∈ T, ((binOutLayer D).W 0 j) ^ 2) =
      ∑ g : Fin 3, ∑ r : Fin 3,
        (if binTripleIndex g r ∈ T
          then ((binOutLayer D).W 0 (binTripleIndex g r)) ^ 2 else 0) := by
    have h1 : (∑ j ∈ T, ((binOutLayer D).W 0 j) ^ 2) =
        ∑ j : Fin 9, if j ∈ T then ((binOutLayer D).W 0 j) ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [h1, sum_fin9_eq_triple]
  rw [hsum]
  have hgroup : ∀ g : Fin 3,
      (∑ r : Fin 3,
        (if binTripleIndex g r ∈ T
          then ((binOutLayer D).W 0 (binTripleIndex g r)) ^ 2 else 0)) ≤
        4 * (1 + (dyadicA D) ^ 2) := by
    intro g
    have hrew : (∑ r : Fin 3,
        (if binTripleIndex g r ∈ T
          then ((binOutLayer D).W 0 (binTripleIndex g r)) ^ 2 else 0)) =
        ∑ r : Fin 3,
          (if binTripleIndex g r ∈ T then 4 * ((sqOutLayer D).W 0 r) ^ 2 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases hr : binTripleIndex g r ∈ T
      · simp only [hr, if_true, hsqW g r]
      · simp [hr]
    rw [hrew, Fin.sum_univ_three]
    have h0 : ((sqOutLayer D).W 0 0) ^ 2 = (dyadicA D) ^ 2 := by simp [sqOutLayer]
    have h1 : ((sqOutLayer D).W 0 1) ^ 2 = (dyadicA D) ^ 2 := by simp [sqOutLayer]
    have h2 : ((sqOutLayer D).W 0 2) ^ 2 = 1 := by simp [sqOutLayer]
    rw [h0, h1, h2]
    rcases hT g with hg0 | hg1
    · rw [if_neg hg0]
      have e1 : (if binTripleIndex g 1 ∈ T then 4 * (dyadicA D) ^ 2 else 0) ≤
          4 * (dyadicA D) ^ 2 := by
        split_ifs <;> nlinarith [sq_nonneg (dyadicA D)]
      have e2 : (if binTripleIndex g 2 ∈ T then 4 * (1 : ℝ) else 0) ≤
          4 * (1 : ℝ) := by split_ifs <;> norm_num
      nlinarith [sq_nonneg (dyadicA D)]
    · rw [if_neg hg1]
      have e0 : (if binTripleIndex g 0 ∈ T then 4 * (dyadicA D) ^ 2 else 0) ≤
          4 * (dyadicA D) ^ 2 := by
        split_ifs <;> nlinarith [sq_nonneg (dyadicA D)]
      have e2 : (if binTripleIndex g 2 ∈ T then 4 * (1 : ℝ) else 0) ≤
          4 * (1 : ℝ) := by split_ifs <;> norm_num
      nlinarith [sq_nonneg (dyadicA D)]
  have htotal : (∑ g : Fin 3, ∑ r : Fin 3,
        (if binTripleIndex g r ∈ T
          then ((binOutLayer D).W 0 (binTripleIndex g r)) ^ 2 else 0)) ≤
      ∑ g : Fin 3, 4 * (1 + (dyadicA D) ^ 2) :=
    Finset.sum_le_sum (by intro g _; exact hgroup g)
  have h3 : (∑ g : Fin 3, 4 * (1 + (dyadicA D) ^ 2)) =
      12 * (1 + (dyadicA D) ^ 2) := by
    rw [Fin.sum_univ_three]
    ring
  have hfac : (binOutFactor D) ^ 2 = 12 * (1 + (dyadicA D) ^ 2) := by
    unfold binOutFactor sqOutFactor
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (dyadicA D) ^ 2)]
    ring
  calc
    (∑ g : Fin 3, ∑ r : Fin 3,
        (if binTripleIndex g r ∈ T
          then ((binOutLayer D).W 0 (binTripleIndex g r)) ^ 2 else 0))
        ≤ ∑ g : Fin 3, 4 * (1 + (dyadicA D) ^ 2) := htotal
    _ = 12 * (1 + (dyadicA D) ^ 2) := h3
    _ = (binOutFactor D) ^ 2 := hfac.symm

lemma binOutLayer_boundOn (D : ℕ) {prevFam : Finset (Finset (Fin 9))}
    (hprev : ∀ T ∈ prevFam, ∀ g : Fin 3,
      binTripleIndex g 0 ∉ T ∨ binTripleIndex g 1 ∉ T) :
    Layer.BoundOn (binOutLayer D).W (binOutLayer D).b prevFam (binOutFactor D) := by
  classical
  intro S T hS hT
  unfold submatrixNorm
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    (binOutLayer D).W.submatrix (fun i => i.1) (fun j => j.1)
  refine Matrix.norm_le_of_row_orth B (binOutFactor_nonneg D) ?_ ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i
    change (∑ j : {j // j ∈ T}, ((binOutLayer D).W i.1 j.1) ^ 2) ≤
      (binOutFactor D) ^ 2
    have hi : i.1 = (0 : Fin 1) := Subsingleton.elim _ _
    rw [Finset.sum_coe_sort T (fun j => ((binOutLayer D).W i.1 j) ^ 2), hi]
    exact binOut_row_sq_le D (hprev T hT)

lemma sqrt_three_halves_mul :
    Real.sqrt (3 / 2 : ℝ) * (2 * Real.sqrt 3) = 3 * Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hc2 : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hab : Real.sqrt (3 / 2 : ℝ) * Real.sqrt 2 = Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  have hmul : (Real.sqrt (3 / 2 : ℝ) * (2 * Real.sqrt 3)) * Real.sqrt 2 =
      3 * Real.sqrt 2 * Real.sqrt 2 := by
    calc
      (Real.sqrt (3 / 2 : ℝ) * (2 * Real.sqrt 3)) * Real.sqrt 2
          = 2 * (Real.sqrt (3 / 2 : ℝ) * Real.sqrt 2) * Real.sqrt 3 := by ring
      _ = 2 * Real.sqrt 3 * Real.sqrt 3 := by rw [hab]
      _ = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 2 * 3 := by rw [hc2]
      _ = 3 * (Real.sqrt 2 * Real.sqrt 2) := by rw [hb2]; norm_num
      _ = 3 * Real.sqrt 2 * Real.sqrt 2 := by ring
  exact mul_right_cancel₀ (ne_of_gt hpos) hmul

lemma binActFrom_fineBound (k : ℕ) :
    ActNet.FineBound (binActFrom k) {Finset.univ}
      (Real.sqrt (3 / 2 : ℝ) * ∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) := by
  induction k with
  | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      have hFid : ActNet.FineBound (ActNet.id 9)
          (admissibleSets binLayerFirst.W binLayerFirst.b) 1 :=
        ActNet.FineBound.id 9 _
      have hres := ActNet.FineBound.relu binLayerFirst (ActNet.id 9) {Finset.univ}
        (Real.sqrt (3 / 2 : ℝ)) 1 (Real.sqrt_nonneg _) (by norm_num)
        binLayerFirst_boundOn hFid
      simpa [binActFrom, ActNet.start] using hres
  | succ k ih =>
      let A := binRefineLayer (k + 1)
      have hBound : Layer.BoundOn A.W A.b
          (ActNet.tailPrev (binActFrom k) {Finset.univ}) (sqRefineFactor (k + 1)) :=
        binRefineLayer_boundOn (k + 1) _ (fun T hT g => tailPrev_binActFrom_omit k hT g)
      have hApp := ActNet.fineBound_append (binActFrom k) A ih
        (sqRefineFactor_nonneg (k + 1)) hBound
      simp only [binActFrom, Finset.prod_range_succ]
      simpa [A, mul_assoc] using hApp

lemma binaryNet_ssnpp_le (D : ℕ) (hD : 1 ≤ D) :
    Net.ssnpp (binaryNet D) ≤ 3 * Real.sqrt (2 * Real.exp 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  have hF : ActNet.FineBound (binActFrom k) {Finset.univ}
      (Real.sqrt (3 / 2 : ℝ) * ∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) :=
    binActFrom_fineBound k
  have hBound : Layer.BoundOn (binOutLayer (k + 1)).W (binOutLayer (k + 1)).b
      (ActNet.tailPrev (binActFrom k) {Finset.univ}) (binOutFactor (k + 1)) :=
    binOutLayer_boundOn (k + 1) (prevFam := ActNet.tailPrev (binActFrom k) {Finset.univ})
      (fun T hT g => tailPrev_binActFrom_omit k hT g)
  have hss := ActNet.ssnppAux_finish_le_fineBound (binActFrom k) (binOutLayer (k + 1))
    {Finset.univ} (by simp) hF hBound
  have hgoal : Net.ssnpp (binaryNet (k + 1)) =
      Net.ssnppAux (ActNet.finish (binActFrom k) (binOutLayer (k + 1)))
        {Finset.univ} (by simp) := by
    simp [binaryNet, binAct, Net.ssnpp]
  rw [hgoal]
  refine hss.trans ?_
  unfold binOutFactor
  have hrewrite : Real.sqrt (3 / 2 : ℝ) *
        (∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) *
        (2 * Real.sqrt 3 * sqOutFactor (k + 1)) =
      (Real.sqrt (3 / 2 : ℝ) * (2 * Real.sqrt 3)) *
        ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1)) := by
    ring
  rw [hrewrite, sqrt_three_halves_mul]
  have hprod := sqRefine_prod_le (k + 1) (by omega)
  have hprod' : Real.sqrt 2 *
      ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1)) ≤
      Real.sqrt (2 * Real.exp 1) := by
    simpa [mul_assoc] using hprod
  calc
    (3 * Real.sqrt 2) *
        ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1))
        = 3 * (Real.sqrt 2 *
            ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1))) := by
          ring
    _ ≤ 3 * Real.sqrt (2 * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hprod' (by norm_num)



lemma sqInterp_dyadic_formula (D : ℕ) (k : ℤ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    sqInterp D (dyadicA D * ((k : ℝ) + r)) =
      (dyadicA D) ^ 2 * ((k : ℝ) ^ 2 + (2 * (k : ℝ) + 1) * r) := by
  unfold sqInterp
  have h2D : (2 : ℝ) ^ D * dyadicA D = 1 := by
    rw [mul_comm]; exact dyadicA_mul_two_pow D
  have harg : (2 : ℝ) ^ D * (dyadicA D * ((k : ℝ) + r)) = (k : ℝ) + r := by
    rw [← mul_assoc, h2D, one_mul]
  rw [harg]
  have hfloor : ⌊(k : ℝ) + r⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor
    · linarith
    · linarith
  have hfrac : Int.fract ((k : ℝ) + r) = r := by
    have h := Int.floor_add_fract ((k : ℝ) + r)
    rw [hfloor] at h
    push_cast at h
    linarith
  rw [hfrac]
  ring

lemma dyadicA_succ_mul_two_pow (m : ℕ) :
    (2 : ℝ) ^ m * dyadicA (m + 1) = 1 / 2 := by
  have h := dyadicA_mul_two_pow (m + 1)
  have hp : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
  rw [hp] at h
  have hmul : 2 * ((2 : ℝ) ^ m * dyadicA (m + 1)) = 1 := by
    calc
      2 * ((2 : ℝ) ^ m * dyadicA (m + 1))
          = dyadicA (m + 1) * (2 * (2 : ℝ) ^ m) := by ring
      _ = 1 := h
  linarith

lemma binaryNet_le_mul {D : ℕ} (hD : 1 ≤ D) (x : Fin 2 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hy0 : 0 ≤ x 1) (hy1 : x 1 ≤ 1) :
    Net.evalVec (binaryNet D) x 0 ≤ x 0 * x 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  rw [binaryNet_eval (by omega : 1 ≤ m + 1) x hx0 hx1 hy0 hy1]
  let a := dyadicA (m + 1)
  let P : ℝ := (2 : ℝ) ^ m * x 0
  let Q : ℝ := (2 : ℝ) ^ m * x 1
  let p : ℤ := ⌊P⌋
  let q : ℤ := ⌊Q⌋
  let v : ℝ := Int.fract P
  let w : ℝ := Int.fract Q
  have hP : (p : ℝ) + v = P := by
    simpa [p, v, P] using (Int.floor_add_fract P).symm
  have hQ : (q : ℝ) + w = Q := by
    simpa [q, w, Q] using (Int.floor_add_fract Q).symm
  have hv0 : 0 ≤ v := Int.fract_nonneg P
  have hv1 : v < 1 := Int.fract_lt_one P
  have hw0 : 0 ≤ w := Int.fract_nonneg Q
  have hw1 : w < 1 := Int.fract_lt_one Q
  have hpow : (2 : ℝ) ^ m * a = 1 / 2 := by
    simpa [a] using dyadicA_succ_mul_two_pow m
  have hxeq : x 0 = 2 * a * ((p : ℝ) + v) := by
    have h := hP
    dsimp [P] at h
    have h2 : 2 * a * ((p : ℝ) + v) = 2 * a * ((2 : ℝ) ^ m * x 0) := by rw [h]
    have h3 : 2 * a * ((2 : ℝ) ^ m * x 0) =
        2 * ((2 : ℝ) ^ m * a) * x 0 := by ring
    rw [h3, hpow] at h2
    linarith
  have hyeq : x 1 = 2 * a * ((q : ℝ) + w) := by
    have h := hQ
    dsimp [Q] at h
    have h2 : 2 * a * ((q : ℝ) + w) = 2 * a * ((2 : ℝ) ^ m * x 1) := by rw [h]
    have h3 : 2 * a * ((2 : ℝ) ^ m * x 1) =
        2 * ((2 : ℝ) ^ m * a) * x 1 := by ring
    rw [h3, hpow] at h2
    linarith
  have hz1 : x 0 / 2 = a * ((p : ℝ) + v) := by rw [hxeq]; ring
  have hz2 : x 1 / 2 = a * ((q : ℝ) + w) := by rw [hyeq]; ring
  have hz0 : (x 0 + x 1) / 2 =
      a * (((p : ℝ) + (q : ℝ)) + (v + w)) := by
    rw [hxeq, hyeq]; ring
  have hxy : x 0 * x 1 = 4 * a ^ 2 * (((p : ℝ) + v) * ((q : ℝ) + w)) := by
    rw [hxeq, hyeq]; ring
  rw [hz1, hz2, hz0, hxy]
  by_cases hvw : v + w < 1
  · have hf0 : sqInterp (m + 1) (a * (((p : ℝ) + (q : ℝ)) + (v + w))) =
        a ^ 2 * (((p : ℝ) + (q : ℝ)) ^ 2 +
          (2 * ((p : ℝ) + (q : ℝ)) + 1) * (v + w)) := by
      have h := sqInterp_dyadic_formula (m + 1) (p + q) (v + w) (by linarith) hvw
      have hcast : (((p + q : ℤ) : ℝ)) = (p : ℝ) + (q : ℝ) := by push_cast; ring
      simpa [a, hcast] using h
    have hf1 : sqInterp (m + 1) (a * ((p : ℝ) + v)) =
        a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v) := by
      have h := sqInterp_dyadic_formula (m + 1) p v hv0 hv1
      simpa [a] using h
    have hf2 : sqInterp (m + 1) (a * ((q : ℝ) + w)) =
        a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w) := by
      have h := sqInterp_dyadic_formula (m + 1) q w hw0 hw1
      simpa [a] using h
    rw [hf0, hf1, hf2]
    have hdiff : 4 * a ^ 2 * (((p : ℝ) + v) * ((q : ℝ) + w)) -
        (2 * (a ^ 2 * (((p : ℝ) + (q : ℝ)) ^ 2 +
            (2 * ((p : ℝ) + (q : ℝ)) + 1) * (v + w))) -
          2 * (a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v)) -
          2 * (a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w))) =
        4 * a ^ 2 * (v * w) := by ring
    have hnonneg : 0 ≤ 4 * a ^ 2 * (v * w) := by
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hvw0 : 0 ≤ v * w := mul_nonneg hv0 hw0
      positivity
    linarith
  · have hvw1 : 1 ≤ v + w := le_of_not_gt hvw
    have hr0 : 0 ≤ v + w - 1 := by linarith
    have hr1 : v + w - 1 < 1 := by linarith
    have hf0 : sqInterp (m + 1) (a * (((p : ℝ) + (q : ℝ)) + (v + w))) =
        a ^ 2 * (((p : ℝ) + (q : ℝ) + 1) ^ 2 +
          (2 * ((p : ℝ) + (q : ℝ) + 1) + 1) * (v + w - 1)) := by
      have h := sqInterp_dyadic_formula (m + 1) (p + q + 1) (v + w - 1) hr0 hr1
      have hcast : (((p + q + 1 : ℤ) : ℝ)) = (p : ℝ) + (q : ℝ) + 1 := by push_cast; ring
      have harg : a * (((p : ℝ) + (q : ℝ)) + (v + w)) =
          dyadicA (m + 1) * ((((p + q + 1 : ℤ) : ℝ)) + (v + w - 1)) := by
        rw [hcast]
        simp only [a]
        ring
      rw [harg]
      simpa [a] using h
    have hf1 : sqInterp (m + 1) (a * ((p : ℝ) + v)) =
        a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v) := by
      have h := sqInterp_dyadic_formula (m + 1) p v hv0 hv1
      simpa [a] using h
    have hf2 : sqInterp (m + 1) (a * ((q : ℝ) + w)) =
        a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w) := by
      have h := sqInterp_dyadic_formula (m + 1) q w hw0 hw1
      simpa [a] using h
    rw [hf0, hf1, hf2]
    have hdiff : 4 * a ^ 2 * (((p : ℝ) + v) * ((q : ℝ) + w)) -
        (2 * (a ^ 2 * (((p : ℝ) + (q : ℝ) + 1) ^ 2 +
            (2 * ((p : ℝ) + (q : ℝ) + 1) + 1) * (v + w - 1))) -
          2 * (a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v)) -
          2 * (a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w))) =
        4 * a ^ 2 * ((1 - v) * (1 - w)) := by ring
    have hnonneg : 0 ≤ 4 * a ^ 2 * ((1 - v) * (1 - w)) := by
      have h1v : 0 ≤ 1 - v := by linarith
      have h1w : 0 ≤ 1 - w := by linarith
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      positivity
    linarith

lemma binaryNet_nonneg {D : ℕ} (hD : 1 ≤ D) (x : Fin 2 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hy0 : 0 ≤ x 1) (hy1 : x 1 ≤ 1) :
    0 ≤ Net.evalVec (binaryNet D) x 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  rw [binaryNet_eval (by omega : 1 ≤ m + 1) x hx0 hx1 hy0 hy1]
  let a := dyadicA (m + 1)
  let P : ℝ := (2 : ℝ) ^ m * x 0
  let Q : ℝ := (2 : ℝ) ^ m * x 1
  let p : ℤ := ⌊P⌋
  let q : ℤ := ⌊Q⌋
  let v : ℝ := Int.fract P
  let w : ℝ := Int.fract Q
  have hP : (p : ℝ) + v = P := by
    simpa [p, v, P] using (Int.floor_add_fract P).symm
  have hQ : (q : ℝ) + w = Q := by
    simpa [q, w, Q] using (Int.floor_add_fract Q).symm
  have hv0 : 0 ≤ v := Int.fract_nonneg P
  have hv1 : v < 1 := Int.fract_lt_one P
  have hw0 : 0 ≤ w := Int.fract_nonneg Q
  have hw1 : w < 1 := Int.fract_lt_one Q
  have hp0 : 0 ≤ (p : ℝ) := by
    have hP0 : 0 ≤ P := mul_nonneg (by positivity) hx0
    have : 0 ≤ p := Int.floor_nonneg.mpr hP0
    exact_mod_cast this
  have hq0 : 0 ≤ (q : ℝ) := by
    have hQ0 : 0 ≤ Q := mul_nonneg (by positivity) hy0
    have : 0 ≤ q := Int.floor_nonneg.mpr hQ0
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ m * a = 1 / 2 := by
    simpa [a] using dyadicA_succ_mul_two_pow m
  have hxeq : x 0 = 2 * a * ((p : ℝ) + v) := by
    have h := hP
    dsimp [P] at h
    have h2 : 2 * a * ((p : ℝ) + v) = 2 * a * ((2 : ℝ) ^ m * x 0) := by rw [h]
    have h3 : 2 * a * ((2 : ℝ) ^ m * x 0) =
        2 * ((2 : ℝ) ^ m * a) * x 0 := by ring
    rw [h3, hpow] at h2
    linarith
  have hyeq : x 1 = 2 * a * ((q : ℝ) + w) := by
    have h := hQ
    dsimp [Q] at h
    have h2 : 2 * a * ((q : ℝ) + w) = 2 * a * ((2 : ℝ) ^ m * x 1) := by rw [h]
    have h3 : 2 * a * ((2 : ℝ) ^ m * x 1) =
        2 * ((2 : ℝ) ^ m * a) * x 1 := by ring
    rw [h3, hpow] at h2
    linarith
  have hz1 : x 0 / 2 = a * ((p : ℝ) + v) := by rw [hxeq]; ring
  have hz2 : x 1 / 2 = a * ((q : ℝ) + w) := by rw [hyeq]; ring
  have hz0 : (x 0 + x 1) / 2 =
      a * (((p : ℝ) + (q : ℝ)) + (v + w)) := by
    rw [hxeq, hyeq]; ring
  have hxy : x 0 * x 1 = 4 * a ^ 2 * (((p : ℝ) + v) * ((q : ℝ) + w)) := by
    rw [hxeq, hyeq]; ring
  rw [hz1, hz2, hz0]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  by_cases hvw : v + w < 1
  · have hf0 : sqInterp (m + 1) (a * (((p : ℝ) + (q : ℝ)) + (v + w))) =
        a ^ 2 * (((p : ℝ) + (q : ℝ)) ^ 2 +
          (2 * ((p : ℝ) + (q : ℝ)) + 1) * (v + w)) := by
      have h := sqInterp_dyadic_formula (m + 1) (p + q) (v + w) (by linarith) hvw
      have hcast : (((p + q : ℤ) : ℝ)) = (p : ℝ) + (q : ℝ) := by push_cast; ring
      simpa [a, hcast] using h
    have hf1 : sqInterp (m + 1) (a * ((p : ℝ) + v)) =
        a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v) := by
      have h := sqInterp_dyadic_formula (m + 1) p v hv0 hv1
      simpa [a] using h
    have hf2 : sqInterp (m + 1) (a * ((q : ℝ) + w)) =
        a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w) := by
      have h := sqInterp_dyadic_formula (m + 1) q w hw0 hw1
      simpa [a] using h
    rw [hf0, hf1, hf2]
    have hval : 2 * (a ^ 2 * (((p : ℝ) + (q : ℝ)) ^ 2 +
            (2 * ((p : ℝ) + (q : ℝ)) + 1) * (v + w))) -
          2 * (a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v)) -
          2 * (a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w)) =
        4 * a ^ 2 * ((p : ℝ) * (q : ℝ) + (p : ℝ) * w + (q : ℝ) * v) := by ring
    rw [hval]
    have hbr : 0 ≤ (p : ℝ) * (q : ℝ) + (p : ℝ) * w + (q : ℝ) * v := by
      have := mul_nonneg hp0 hq0
      have := mul_nonneg hp0 hw0
      have := mul_nonneg hq0 hv0
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) ha2) hbr
  · have hvw1 : 1 ≤ v + w := le_of_not_gt hvw
    have hr0 : 0 ≤ v + w - 1 := by linarith
    have hr1 : v + w - 1 < 1 := by linarith
    have hf0 : sqInterp (m + 1) (a * (((p : ℝ) + (q : ℝ)) + (v + w))) =
        a ^ 2 * (((p : ℝ) + (q : ℝ) + 1) ^ 2 +
          (2 * ((p : ℝ) + (q : ℝ) + 1) + 1) * (v + w - 1)) := by
      have h := sqInterp_dyadic_formula (m + 1) (p + q + 1) (v + w - 1) hr0 hr1
      have hcast : (((p + q + 1 : ℤ) : ℝ)) = (p : ℝ) + (q : ℝ) + 1 := by push_cast; ring
      have harg : a * (((p : ℝ) + (q : ℝ)) + (v + w)) =
          dyadicA (m + 1) * ((((p + q + 1 : ℤ) : ℝ)) + (v + w - 1)) := by
        rw [hcast]
        simp only [a]
        ring
      rw [harg]
      simpa [a] using h
    have hf1 : sqInterp (m + 1) (a * ((p : ℝ) + v)) =
        a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v) := by
      have h := sqInterp_dyadic_formula (m + 1) p v hv0 hv1
      simpa [a] using h
    have hf2 : sqInterp (m + 1) (a * ((q : ℝ) + w)) =
        a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w) := by
      have h := sqInterp_dyadic_formula (m + 1) q w hw0 hw1
      simpa [a] using h
    rw [hf0, hf1, hf2]
    have hval : 2 * (a ^ 2 * (((p : ℝ) + (q : ℝ) + 1) ^ 2 +
            (2 * ((p : ℝ) + (q : ℝ) + 1) + 1) * (v + w - 1))) -
          2 * (a ^ 2 * ((p : ℝ) ^ 2 + (2 * (p : ℝ) + 1) * v)) -
          2 * (a ^ 2 * ((q : ℝ) ^ 2 + (2 * (q : ℝ) + 1) * w)) =
        4 * a ^ 2 * ((p : ℝ) * (q : ℝ) - 1 + ((q : ℝ) + 1) * v + ((p : ℝ) + 1) * w) := by ring
    rw [hval]
    have hbr : 0 ≤ (p : ℝ) * (q : ℝ) - 1 + ((q : ℝ) + 1) * v + ((p : ℝ) + 1) * w := by
      rcases le_total (p : ℝ) (q : ℝ) with hpq | hpq
      · have hcoef : 0 ≤ (q : ℝ) - (p : ℝ) := by linarith
        have hsplit : ((p : ℝ) * (q : ℝ) - 1 + ((q : ℝ) + 1) * v + ((p : ℝ) + 1) * w) =
            (p : ℝ) * (q : ℝ) + (p : ℝ) +
              (((p : ℝ) + 1) * (v + w - 1) + ((q : ℝ) - (p : ℝ)) * v) := by ring
        rw [hsplit]
        have h1 := mul_nonneg (by linarith : 0 ≤ (p : ℝ) + 1) (by linarith : 0 ≤ v + w - 1)
        have h2 := mul_nonneg hcoef hv0
        have h3 := mul_nonneg hp0 hq0
        linarith
      · have hcoef : 0 ≤ (p : ℝ) - (q : ℝ) := by linarith
        have hsplit : ((p : ℝ) * (q : ℝ) - 1 + ((q : ℝ) + 1) * v + ((p : ℝ) + 1) * w) =
            (p : ℝ) * (q : ℝ) + (q : ℝ) +
              (((q : ℝ) + 1) * (v + w - 1) + ((p : ℝ) - (q : ℝ)) * w) := by ring
        rw [hsplit]
        have h1 := mul_nonneg (by linarith : 0 ≤ (q : ℝ) + 1) (by linarith : 0 ≤ v + w - 1)
        have h2 := mul_nonneg hcoef hw0
        have h3 := mul_nonneg hp0 hq0
        linarith
    exact mul_nonneg (mul_nonneg (by norm_num) ha2) hbr


lemma binaryNet_le_one {D : ℕ} (hD : 1 ≤ D) (x : Fin 2 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hy0 : 0 ≤ x 1) (hy1 : x 1 ≤ 1) :
    Net.evalVec (binaryNet D) x 0 ≤ 1 := by
  have h := binaryNet_le_mul hD x hx0 hx1 hy0 hy1
  have hxy : x 0 * x 1 ≤ 1 := by nlinarith
  linarith

lemma binaryNet_mem_SSNN (D : ℕ) (hD : 1 ≤ D) :
    InSSNN 2 D 9 (3 * Real.sqrt (2 * Real.exp 1))
      (fun x : E 2 => Net.eval (binaryNet D) x) := by
  refine ⟨binaryNet D, depth_binaryNet hD, width_binaryNet, binaryNet_ssnpp_le D hD, ?_⟩
  intro x _
  rfl

lemma binaryNet_eval_cube {D : ℕ} (hD : 1 ≤ D) (x : E 2) (hx : x ∈ cube 2) :
    Net.eval (binaryNet D) x =
      2 * sqInterp D ((x.ofLp 0 + x.ofLp 1) / 2) -
      2 * sqInterp D (x.ofLp 0 / 2) - 2 * sqInterp D (x.ofLp 1 / 2) := by
  have hx0 : 0 ≤ x.ofLp 0 := (hx 0).1
  have hx1 : x.ofLp 0 ≤ 1 := (hx 0).2
  have hy0 : 0 ≤ x.ofLp 1 := (hx 1).1
  have hy1 : x.ofLp 1 ≤ 1 := (hx 1).2
  have h := binaryNet_eval hD (fun i : Fin 2 => x.ofLp i) hx0 hx1 hy0 hy1
  simpa [Net.eval] using h

lemma binaryNet_error_cube {D : ℕ} (hD : 1 ≤ D) (x : E 2) (hx : x ∈ cube 2) :
    |Net.eval (binaryNet D) x - x.ofLp 0 * x.ofLp 1| ≤
      6 * (1 / 2 : ℝ) ^ (2 * D) := by
  have hx0 : 0 ≤ x.ofLp 0 := (hx 0).1
  have hx1 : x.ofLp 0 ≤ 1 := (hx 0).2
  have hy0 : 0 ≤ x.ofLp 1 := (hx 1).1
  have hy1 : x.ofLp 1 ≤ 1 := (hx 1).2
  have h := binaryNet_error hD (fun i : Fin 2 => x.ofLp i) hx0 hx1 hy0 hy1
  simpa [Net.eval] using h

lemma binaryNet_range_cube {D : ℕ} (hD : 1 ≤ D) (x : E 2) (hx : x ∈ cube 2) :
    0 ≤ Net.eval (binaryNet D) x ∧ Net.eval (binaryNet D) x ≤ 1 := by
  have hx0 : 0 ≤ x.ofLp 0 := (hx 0).1
  have hx1 : x.ofLp 0 ≤ 1 := (hx 0).2
  have hy0 : 0 ≤ x.ofLp 1 := (hx 1).1
  have hy1 : x.ofLp 1 ≤ 1 := (hx 1).2
  have hnn := binaryNet_nonneg hD (fun i : Fin 2 => x.ofLp i) hx0 hx1 hy0 hy1
  have hle := binaryNet_le_one hD (fun i : Fin 2 => x.ofLp i) hx0 hx1 hy0 hy1
  simpa [Net.eval] using And.intro hnn hle

lemma binaryNet_zero_left_cube {D : ℕ} (hD : 1 ≤ D) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Net.eval (binaryNet D)
      (WithLp.toLp 2 (fun i : Fin 2 => if i.val = 0 then 0 else y)) = 0 := by
  simpa [Net.eval] using binaryNet_zero_left hD hy0 hy1

lemma binaryNet_zero_right_cube {D : ℕ} (hD : 1 ≤ D) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Net.eval (binaryNet D)
      (WithLp.toLp 2 (fun i : Fin 2 => if i.val = 1 then 0 else y)) = 0 := by
  simpa [Net.eval] using binaryNet_zero_right hD hy0 hy1

end LipschitzNN
