import Scale

open scoped BigOperators Matrix NNReal
open WithLp

namespace LipschitzApproximation

theorem spectral_energy_bound {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ) (x : Vec p) :
    (∑ i, (W *ᵥ x) i ^ 2) ≤ (spectral W : ℝ) ^ 2 * ∑ j, x j ^ 2 := by
  have h := (matrixCLM W).le_opNorm (toLp 2 x)
  rw [matrixCLM_apply] at h
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) h 2

def Affine.withPrefix {p q : ℕ} (A : Affine p q) (k : ℕ) : Affine (k + p) q :=
  ⟨fun i => Fin.append (fun _ => 0) (A.weight i), A.bias⟩

theorem Affine.withPrefix_eval {p q k : ℕ} (A : Affine p q) (v : Vec (k + p)) :
    (A.withPrefix k).eval v = A.eval (secondVec (p := k) (q := p) v) := by
  funext i
  simp [Affine.withPrefix, Affine.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_add, secondVec]

theorem Affine.withPrefix_admissible {p q k : ℕ} (A : Affine p q) (I : Finset (Fin q)) :
    (A.withPrefix k).admissible I ↔ A.admissible I := by
  constructor
  · intro h i hi j hj hne hOpp
    apply h i hi j hj hne
    constructor
    · intro v
      refine Fin.addCases (m := k) (n := p) ?_ ?_ v <;> intro u <;>
        simp [Affine.withPrefix, hOpp.1]
    · exact hOpp.2
  · intro h i hi j hj hne hOpp
    exact h i hi j hj hne
      ⟨fun v => by simpa [Affine.withPrefix] using hOpp.1 (Fin.natAdd k v), hOpp.2⟩

private def residualHead {d r : ℕ} (A : Affine d r) : Affine (1 + d) ((1 + d) + r) :=
  ⟨Fin.append (1 : Matrix _ _ ℝ) (A.withPrefix 1).weight, Fin.append 0 A.bias⟩

private theorem residualHead_eval {d r : ℕ} (A : Affine d r) (v : Vec (1 + d)) :
    (residualHead A).eval v = Fin.append v (A.eval (secondVec (p := 1) (q := d) v)) := by
  funext i
  refine Fin.addCases (m := 1 + d) (n := r) ?_ ?_ i <;> intro j
  · simp only [residualHead, Affine.eval, Pi.add_apply, Fin.append_left, Pi.zero_apply, add_zero]
    have h : (Fin.append (1 : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ)
        (A.withPrefix 1).weight *ᵥ v) (Fin.castAdd r j) = ((1 : Matrix _ _ ℝ) *ᵥ v) j := by
      simp only [Matrix.mulVec, Fin.append_left]
    rw [h, Matrix.one_mulVec]
  · simp [residualHead, Affine.eval, Matrix.mulVec, Affine.withPrefix,
      dotProduct, Fin.sum_univ_add, secondVec]

private theorem residualHead_selection {d r : ℕ} (A : Affine d r)
    (I : Finset (Fin ((1 + d) + r))) (hI : I ∈ (residualHead A).selections) :
    secondSelection I ∈ A.selections := by
  apply Affine.mem_selections.mpr
  apply (A.withPrefix_admissible (k := 1) _).mp
  intro i hi j hj hne hOpp
  have ha := Affine.mem_selections.mp hI
  apply ha _ (mem_secondSelection.mp hi) _ (mem_secondSelection.mp hj)
    (fun hp => hne ((Fin.natAddEmb (1 + d)).injective hp))
  exact ⟨fun v => by simpa [residualHead] using hOpp.1 v,
    by simpa [residualHead, Affine.withPrefix] using hOpp.2⟩

private theorem residualHead_factor {d r : ℕ} (A : Affine d r) {b : ℝ}
    (_hb : 0 ≤ b) (hA : (splitFactor A.weight A.selections (fullSelection d) : ℝ) ≤ b) :
    (splitFactor (residualHead A).weight (residualHead A).selections (fullSelection (1 + d)) : ℝ)
      ≤ Real.sqrt (1 + b ^ 2) := by
  apply splitFactor_le_of_sq _ _ _ (Real.sqrt_nonneg _)
  intro I hI J hJ v
  have hJu : J = Finset.univ := by simpa [fullSelection] using hJ
  subst J
  let x := secondVec (p := 1) (q := d) v
  let I₂ : Finset (Fin r) := secondSelection I
  have hwork :
      (∑ i, (masked A.weight I₂ Finset.univ *ᵥ x) i ^ 2) ≤ b ^ 2 * ∑ j, x j ^ 2 := by
    have hspec := (NNReal.coe_le_coe.mpr (spectral_masked_le_splitFactor
      (W := A.weight) (residualHead_selection A I hI)
      (inputs := fullSelection d) (J := Finset.univ) (by simp [fullSelection]))).trans hA
    exact (spectral_energy_bound _ _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hspec _) (Finset.sum_nonneg fun j _ => sq_nonneg (x j)))
  have hv : masked (residualHead A).weight I Finset.univ *ᵥ v =
      Fin.append (maskVec (firstSelection I) v) (masked A.weight I₂ Finset.univ *ᵥ x) := by
    rw [masked_mulVec]
    have huniv {n : ℕ} (w : Vec n) : maskVec Finset.univ w = w := by funext i; simp [maskVec]
    rw [huniv, masked_mulVec, huniv]
    funext i
    refine Fin.addCases (m := 1 + d) (n := r) ?_ ?_ i <;> intro j
    · simp [maskVec, residualHead, Matrix.mulVec]
      rw [show ((1 : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ) j ⬝ᵥ v) = v j from
        congrFun (Matrix.one_mulVec v) j]
    · have he : (residualHead A).weight (Fin.natAdd (1 + d) j) ⬝ᵥ v =
          A.weight j ⬝ᵥ x := by
        simp [residualHead, Affine.withPrefix, dotProduct, Fin.sum_univ_add, x, secondVec]
      simp [maskVec, Matrix.mulVec, I₂, he]
  rw [hv, Fin.sum_univ_add, Real.sq_sqrt (by positivity)]
  simp only [Fin.append_left, Fin.append_right]
  rw [add_mul, one_mul]
  refine add_le_add ?_ (hwork.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)))
  · apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ firstSelection I <;> simp [maskVec, hi, sq_nonneg]
  · rw [Fin.sum_univ_add]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)

private def residualRead {r : ℕ} (d : ℕ) (B : Affine r 1) :
    Affine ((1 + d) + r) (1 + d) :=
  ⟨fun i => Fin.append ((1 : Matrix (Fin (1+d)) (Fin (1+d)) ℝ) i)
      (Fin.append (fun _ : Fin 1 => B.weight 0) (fun _ => 0) i),
    Fin.append (fun _ : Fin 1 => B.bias 0) (fun _ => 0)⟩

private theorem residualRead_weight_eval {r : ℕ} (d : ℕ) (B : Affine r 1)
    (v : Vec ((1 + d) + r)) :
    (residualRead d B).weight *ᵥ v =
      Fin.append
        (fun i : Fin 1 => firstVec (p := 1+d) (q := r) v (Fin.castAdd d i) +
          (B.weight *ᵥ secondVec (p := 1+d) (q := r) v) 0)
        (fun j => firstVec (p := 1+d) (q := r) v (Fin.natAdd 1 j)) := by
  funext i
  refine Fin.addCases (m := 1) (n := d) ?_ ?_ i <;> intro k
  · simp [residualRead, Matrix.mulVec, dotProduct, Fin.sum_univ_add, firstVec, secondVec,
      Matrix.one_apply]
  · simp [residualRead, Matrix.mulVec, dotProduct, Fin.sum_univ_add, firstVec, secondVec,
      Matrix.one_apply]

private theorem residualRead_factor {d r : ℕ} (B : Affine r 1)
    (J : Finset (Finset (Fin ((1 + d) + r)))) (K : Finset (Finset (Fin r)))
    (hJ : ∀ j ∈ J, secondSelection j ∈ K)
    {b : ℝ} (hb : 0 ≤ b) (hB : (splitFactor B.weight (fullSelection 1) K : ℝ) ≤ b) :
    (splitFactor (residualRead d B).weight (fullSelection (1 + d)) J : ℝ) ≤
      Real.sqrt (1 + b ^ 2) := by
  apply splitFactor_le_of_sq _ _ _ (Real.sqrt_nonneg _)
  intro I hI j hj v
  have hIu : I = Finset.univ := by simpa [fullSelection] using hI
  subst I
  let w := maskVec j v
  let x := firstVec (p := 1+d) (q := r) w
  let z := secondVec (p := 1+d) (q := r) w
  have hspec := (NNReal.coe_le_coe.mpr (spectral_masked_le_splitFactor
    (W := B.weight) (outputs := fullSelection 1) (I := Finset.univ)
    (by simp [fullSelection]) (hJ j hj))).trans hB
  have hmul := (spectral_energy_bound (masked B.weight Finset.univ (secondSelection j))
    (secondVec (p := 1+d) (q := r) v)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hspec _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [Fin.sum_univ_one, masked_mulVec] at hmul
  simp only [maskVec, Finset.mem_univ, if_true] at hmul
  have hz : maskVec (secondSelection j) (secondVec (p := 1+d) (q := r) v) = z := by
    funext i
    simp [z, w, secondVec, maskVec]
  rw [hz] at hmul
  rw [masked_mulVec, residualRead_weight_eval, Real.sq_sqrt (by positivity)]
  let i₀ : Fin (1+d) := Fin.castAdd d (0 : Fin 1)
  have hpoint : (x i₀ + (B.weight *ᵥ z) 0) ^ 2 ≤
      (1 + b ^ 2) * (x i₀ ^ 2 + ∑ i, secondVec (p := 1+d) (q := r) v i ^ 2) := by
    let Z := Real.sqrt (∑ i, secondVec (p := 1+d) (q := r) v i ^ 2)
    have hZ : 0 ≤ Z := Real.sqrt_nonneg _
    have he : Z ^ 2 = ∑ i, secondVec (p := 1+d) (q := r) v i ^ 2 := by
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hzabs : |(B.weight *ᵥ z) 0| ≤ b * Z := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hb hZ)
      rw [sq_abs, mul_pow, he]
      exact hmul
    calc
      _ = |x i₀ + (B.weight *ᵥ z) 0| ^ 2 := (sq_abs _).symm
      _ ≤ (|x i₀| + b * Z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        ((abs_add_le (x i₀) ((B.weight *ᵥ z) 0)).trans (add_le_add le_rfl hzabs)) _
      _ ≤ (1 + b ^ 2) * (x i₀ ^ 2 + ∑ i, secondVec (p := 1+d) (q := r) v i ^ 2) := by
        rw [← he, ← sq_abs (x i₀)]
        nlinarith [sq_nonneg (b * |x i₀| - Z)]
  simp only [maskVec, Finset.mem_univ, if_true, Fin.sum_univ_add (a := 1) (b := d),
    Fin.sum_univ_one, Fin.append_left, Fin.append_right]
  change (x i₀ + (B.weight *ᵥ z) 0) ^ 2 + (∑ i : Fin d, x (Fin.natAdd 1 i) ^ 2) ≤ _
  have hnorm (i : Fin (1+d)) : x i ^ 2 ≤ firstVec (p := 1+d) (q := r) v i ^ 2 := by
    by_cases hh : Fin.castAdd r i ∈ j <;> simp [x, w, firstVec, maskVec, hh, sq_nonneg]
  rw [Fin.sum_univ_add (a := 1+d), Fin.sum_univ_add (a := 1) (b := d), Fin.sum_univ_one]
  have hrest : ∑ i : Fin d, x (Fin.natAdd 1 i) ^ 2 ≤
      (1+b^2) * ∑ i : Fin d, v (Fin.castAdd r (Fin.natAdd 1 i)) ^ 2 := by
    refine (Finset.sum_le_sum (fun i _ => hnorm (Fin.natAdd 1 i))).trans ?_
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hp' := hpoint.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hnorm i₀) le_rfl) (by positivity : 0 ≤ 1 + b ^ 2))
  simp only [firstVec, secondVec] at hp'
  linarith only [hp', hrest]

private def identityAffine (n : ℕ) : Affine n n := ⟨1, 0⟩

private def residualTail (d : ℕ) {p : ℕ} : Network p 1 → Network ((1+d)+p) (1+d)
  | .output B => .output (residualRead d B)
  | .hidden B tail => .hidden ((identityAffine (1+d)).diag B) (residualTail d tail)

private theorem residualTail_splitProductFrom (d : ℕ) {p : ℕ} (T : Network p 1)
    (J : Finset (Finset (Fin ((1+d)+p)))) (K : Finset (Finset (Fin p)))
    (hJ : ∀ j ∈ J, secondSelection j ∈ K) (b : ℝ≥0)
    (hT : List.Forall₂ (· ≤ ·) (T.factorsFrom K) (List.replicate T.depth 1 ++ [b])) :
    ((residualTail d T).splitProductFrom J : ℝ) ≤ Real.sqrt (1 + (b : ℝ) ^ 2) := by
  cases hshape : T with
  | output C =>
    simp only [hshape, Network.factorsFrom, Network.depth, List.replicate_zero, List.nil_append] at hT
    cases hT with
    | cons hC _ =>
      simp only [residualTail, Network.splitProductFrom]
      exact residualRead_factor C J K hJ b.coe_nonneg (NNReal.coe_le_coe.mpr hC)
  | hidden C Ts =>
    simp only [hshape, Network.factorsFrom, Network.depth, List.replicate_succ,
      List.cons_append] at hT
    cases hT with
    | cons hC hTs =>
      have hhead : splitFactor ((identityAffine (1+d)).diag C).weight
          ((identityAffine (1+d)).diag C).selections J ≤ 1 := by
        have h := splitFactor_diagWeight (identityAffine (1+d)).weight C.weight
          ((identityAffine (1+d)).diag C).selections J Finset.univ Finset.univ C.selections K
          (fun I hI => ⟨Finset.mem_univ _, ((identityAffine (1+d)).selections_diag_restrict C I hI).2⟩)
          (fun I hI => ⟨Finset.mem_univ _, hJ I hI⟩)
        exact h.trans (max_le ((splitFactor_le_spectral _ _ _).trans (spectral_one_le _)) hC)
      have ht := residualTail_splitProductFrom d Ts _ C.selections
        (fun I hI => ((identityAffine (1+d)).selections_diag_restrict C I hI).2) b hTs
      simp only [residualTail, Network.splitProductFrom, NNReal.coe_mul]
      exact (mul_le_mul (NNReal.coe_le_coe.mpr hhead) ht (by positivity) zero_le_one).trans
        (one_mul _).le
termination_by T.depth
decreasing_by rw [hshape]; exact Nat.lt_succ_self _

private def residualCore {d : ℕ} (A : Network d 1) : Network (1+d) (1+d) :=
  match A with
  | .output B => .output ((residualRead d (identityAffine 1)).comp (residualHead B))
  | .hidden B tail => .hidden (residualHead B) (residualTail d tail)

private theorem residualCore_ssnp_of_positive_depth {d : ℕ} (A : Network d 1)
    (a b : ℝ≥0) (hdepth : 0 < A.depth)
    (hA : List.Forall₂ (· ≤ ·) (A.factorsFrom (fullSelection d))
      (a :: (List.replicate (A.depth - 1) 1 ++ [b]))) :
    ((residualCore A).ssnp : ℝ) ≤
      Real.sqrt (1 + (a : ℝ) ^ 2) * Real.sqrt (1 + (b : ℝ) ^ 2) := by
  cases A with
  | output C => simp [Network.depth] at hdepth
  | hidden C Ts =>
    cases hA with
    | cons hC hTs =>
      simp only [residualCore, Network.ssnp, Network.splitProductFrom, NNReal.coe_mul]
      apply mul_le_mul
      · exact residualHead_factor C a.coe_nonneg (NNReal.coe_le_coe.mpr hC)
      · exact residualTail_splitProductFrom d Ts _ C.selections (residualHead_selection C) b hTs
      · positivity
      · exact Real.sqrt_nonneg _

def addAccumulator {d : ℕ} (v : Vec (1+d)) (inc : ℝ) : Vec (1+d) :=
  Fin.append ![v (Fin.castAdd d (0 : Fin 1)) + inc]
    (secondVec (p := 1) (q := d) v)

private theorem readResidual_eval {d r : ℕ} (B : Affine r 1)
    (v : Vec (1+d)) (z : Vec r) :
    (residualRead d B).eval (Fin.append v z) = addAccumulator v (B.eval z 0) := by
  have hv : firstVec (p := 1+d) (q := r) (Fin.append v z) = v := by
    funext i
    exact Fin.append_left _ _ i
  have hz : secondVec (p := 1+d) (q := r) (Fin.append v z) = z := by
    funext i
    exact Fin.append_right _ _ i
  unfold Affine.eval
  rw [residualRead_weight_eval, hv, hz]
  funext i
  refine Fin.addCases (m := 1) (n := d) ?_ ?_ i <;> intro j
  · fin_cases j
    simp [addAccumulator, residualRead, add_assoc]
  · simp [addAccumulator, residualRead, secondVec]

private theorem residualTail_eval (d : ℕ) {r : ℕ} (T : Network r 1)
    (v : Vec (1+d)) (hv : ∀ i, 0 ≤ v i) (z : Vec r) :
    (residualTail d T).eval (Fin.append v z) = addAccumulator v (T.scalar z) := by
  cases hshape : T with
  | output C => simpa only [residualTail, Network.eval, Network.scalar] using readResidual_eval C v z
  | hidden C Ts =>
    let z' := fun i => relu (C.eval z i)
    have he : (fun i => relu (((identityAffine (1+d)).diag C).eval (Fin.append v z) i)) =
        Fin.append v z' := by
      rw [Affine.eval_diag]
      have hv' : firstVec (p := 1+d) (q := _) (Fin.append v z) = v := by
        funext i
        exact Fin.append_left _ _ i
      have hz' : secondVec (p := 1+d) (q := _) (Fin.append v z) = z := by
        funext i
        exact Fin.append_right _ _ i
      rw [hv', hz', show (identityAffine (1+d)).eval v = v by simp [identityAffine, Affine.eval]]
      funext i
      refine Fin.addCases (m := 1+d) ?_ ?_ i <;> intro j
      · simp [relu_of_nonneg (hv j)]
      · rw [Fin.append_right, Fin.append_right]
    simp only [residualTail, Network.eval]
    rw [he]
    exact residualTail_eval d Ts v hv z'
termination_by T.depth
decreasing_by rw [hshape]; exact Nat.lt_succ_self _

private theorem residualTail_depth (d : ℕ) {p : ℕ} (T : Network p 1) :
    (residualTail d T).depth = T.depth := by
  cases hshape : T with
  | output C => simp [residualTail, Network.depth]
  | hidden C Ts => simp [residualTail, Network.depth, residualTail_depth d Ts]
termination_by T.depth
decreasing_by rw [hshape]; exact Nat.lt_succ_self _

private theorem residualTail_width (d : ℕ) {p : ℕ} (T : Network p 1) :
    (residualTail d T).width ≤ (1+d) + T.width := by
  cases hshape : T with
  | output C => simp [residualTail, Network.width]
  | hidden C Ts =>
    have ht := residualTail_width d Ts
    simp only [residualTail, Network.width]
    omega
termination_by T.depth
decreasing_by rw [hshape]; exact Nat.lt_succ_self _

private theorem residualCore_eval {d : ℕ} (A : Network d 1) (v : Vec (1+d))
    (hv : ∀ i, 0 ≤ v i) (hdepth : 0 < A.depth) :
    (residualCore A).eval v = addAccumulator v (A.scalar (secondVec (p := 1) (q := d) v)) := by
  cases A with
  | output C => simp [Network.depth] at hdepth
  | hidden C Ts =>
    let z := fun i => relu (C.eval (secondVec (p := 1) (q := d) v) i)
    have he : (fun i => relu ((residualHead C).eval v i)) = Fin.append v z := by
      rw [residualHead_eval]
      funext i
      refine Fin.addCases (m := 1+d) ?_ ?_ i <;> intro j
      · simp [relu_of_nonneg (hv j)]
      · rw [Fin.append_right, Fin.append_right]
    simp only [residualCore, Network.eval]
    rw [he]
    exact residualTail_eval d Ts v hv z

private theorem residualCore_depth {d : ℕ} (A : Network d 1) :
    (residualCore A).depth = A.depth := by
  cases A with
  | output C => rfl
  | hidden C Ts => simp [residualCore, Network.depth, residualTail_depth]

private theorem residualCore_width {d : ℕ} (A : Network d 1) :
    (residualCore A).width ≤ (1+d) + A.width := by
  cases A with
  | output C => simp [residualCore, Network.width]
  | hidden C Ts =>
    have ht := residualTail_width d Ts
    simp only [residualCore, Network.width]
    omega

theorem residualBlock {d : ℕ} (A : Network d 1) (hpos : 0 < A.ssnp)
    (hdepth : 0 < A.depth) :
    ∃ R : Network (1+d) (1+d), R.depth = A.depth + 1 ∧ R.width ≤ (1+d) + A.width ∧
      (R.ssnp : ℝ) ≤ 1 + (A.ssnp : ℝ) ∧
      ∀ v : Vec (1+d), (∀ i, 0 ≤ v i) →
        (∀ i, 0 ≤ addAccumulator v (A.scalar (secondVec (p := 1) (q := d) v)) i) →
        R.eval v = addAccumulator v (A.scalar (secondVec (p := 1) (q := d) v)) := by
  let c := NNReal.sqrt A.ssnp
  have hc : 0 < c := NNReal.sqrt_pos.mpr hpos
  let B := A.balanceFrom (fullSelection d) 1 c
  let B' := residualCore B
  let R := B'.appendLayer 0
  have hBdepth : 0 < B.depth := by simpa [B] using hdepth
  have hcdiv : A.ssnp / (1*c) = c := by
    rw [one_mul, div_eq_iff hc.ne', NNReal.mul_self_sqrt]
  have hfactors : B.factorsFrom (fullSelection d) =
      c :: (List.replicate (B.depth - 1) 1 ++ [c]) := by
    change (A.balanceFrom (fullSelection d) 1 c).factorsFrom _ = _
    rw [show B.depth = A.depth from Network.depth_balanceFrom _ _ _ _]
    exact (Network.factors_balanceFrom A (fullSelection d) 1 c zero_lt_one hc hpos hdepth).trans
      (by simp only [Network.ssnp] at hcdiv; rw [hcdiv])
  have hR := residualCore_ssnp_of_positive_depth B c c hBdepth
    (by rw [hfactors]; exact Network.listFactor_le_refl _)
  have hssnp : (B'.ssnp : ℝ) ≤ 1 + (A.ssnp : ℝ) := by
    have hc2 : (c : ℝ) ^ 2 = (A.ssnp : ℝ) := by exact_mod_cast NNReal.sq_sqrt A.ssnp
    rw [Real.mul_self_sqrt (by positivity), hc2] at hR
    exact hR
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · simp [R, B', B, residualCore_depth]
  · have hw := residualCore_width B
    simpa [R, B', B] using hw
  · exact (NNReal.coe_le_coe.mpr (B'.splitProductFrom_appendLayer_le 0 (fullSelection _))).trans hssnp
  · intro v hv hpos'
    have he : B.eval (secondVec (p := 1) (q := d) v) =
        A.eval (secondVec (p := 1) (q := d) v) := by
      simpa [B] using A.eval_balanceFrom (fullSelection d) 1 c zero_lt_one hc hpos
        (secondVec (p := 1) (q := d) v)
    have he' := residualCore_eval B v hv hBdepth
    simp only [Network.scalar, he] at he'
    have hva (i : Fin (1+d)) : 0 ≤ B'.eval v i + (0 : Vec (1+d)) i := by
      change 0 ≤ (residualCore B).eval v i + (0 : Vec (1+d)) i
      rw [he', Pi.zero_apply, add_zero]
      exact hpos' i
    exact (Network.eval_appendLayer B' v 0 hva).trans he'

end LipschitzApproximation
