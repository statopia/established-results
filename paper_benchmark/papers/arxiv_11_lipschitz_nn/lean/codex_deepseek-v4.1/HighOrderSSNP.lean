import HighOrderSupport

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma matrix_l2_opNorm_le_entry_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix β α ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    ‖A‖ ≤ M * (Fintype.card α : ℝ) * Real.sqrt (Fintype.card β : ℝ) := by
  classical
  let C : ℝ := M * (Fintype.card α : ℝ) * Real.sqrt (Fintype.card β : ℝ)
  have hcardα : 0 ≤ (Fintype.card α : ℝ) := by positivity
  have hcardβ : 0 ≤ (Fintype.card β : ℝ) := by positivity
  have hC : 0 ≤ C := by positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
  intro x
  change ‖Matrix.toEuclideanLin A x‖ ≤ C * ‖x‖
  let y := Matrix.toEuclideanLin A x
  have hxnorm : 0 ≤ ‖x‖ := norm_nonneg x
  have hxcoord : ∀ j : α, |x.ofLp j| ≤ ‖x‖ := by
    intro j
    exact PiLp.norm_apply_le (p := 2) x j
  have hycoord : ∀ i : β, |y.ofLp i| ≤ M * (Fintype.card α : ℝ) * ‖x‖ := by
    intro i
    have hy : y.ofLp i = ∑ j : α, A i j * x.ofLp j := by
      simp [y, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    rw [hy]
    calc
      |∑ j : α, A i j * x.ofLp j| ≤ ∑ j : α, |A i j * x.ofLp j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : α, |A i j| * |x.ofLp j| := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [abs_mul]
      _ ≤ ∑ j : α, M * ‖x‖ := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact mul_le_mul (hA i j) (hxcoord j) (abs_nonneg _) hM
      _ = (Fintype.card α : ℝ) * (M * ‖x‖) := by simp
      _ = M * (Fintype.card α : ℝ) * ‖x‖ := by ring
  have hysq : ‖y‖ ^ 2 ≤
      (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq y]
    calc
      (∑ i : β, ‖y.ofLp i‖ ^ 2) ≤
          ∑ i : β, (M * (Fintype.card α : ℝ) * ‖x‖) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [Real.norm_eq_abs]
        exact sq_le_sq'
          (by linarith [abs_nonneg (y.ofLp i),
            mul_nonneg hM (mul_nonneg hcardα hxnorm)]) (hycoord i)
      _ = (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) ^ 2 := by simp
  have hbound : ‖y‖ ≤
      Real.sqrt (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) := by
    have hright : 0 ≤
        Real.sqrt (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) := by
      positivity
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq hright]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt hcardβ]
    simpa [mul_assoc] using hysq
  calc
    ‖y‖ ≤ Real.sqrt (Fintype.card β : ℝ) *
        (M * (Fintype.card α : ℝ) * ‖x‖) := hbound
    _ = C * ‖x‖ := by dsimp [C]; ring

namespace Layer

/-- A crude but universal operator-norm bound from entrywise bounds. -/
lemma fullBound_of_entry_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hentry : ∀ i j, |A i j| ≤ C) :
    Layer.FullBound A (C * (n : ℝ) * Real.sqrt (m : ℝ)) := by
  classical
  refine ⟨by positivity, ?_⟩
  intro S T
  have hbound := matrix_l2_opNorm_le_entry_bound (colMask T (rowMask S A)) hC ?_
  · simpa using hbound
  · intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
    · simp [colMask, rowMask, hi, hj, hentry i j]
    · simp [colMask, rowMask, hi, hj, hC]
    · simp [colMask, rowMask, hi, hj, hC]
    · simp [colMask, rowMask, hi, hj, hC]

end Layer

namespace ActNet

lemma fineBound_start_of_fullBound {n m : ℕ} (L : Layer m n) {g : ℝ}
    (hfull : Layer.FullBound L.W g) :
    FineBound (ActNet.start L) ({Finset.univ} : Finset (Finset (Fin n))) g := by
  have hg : 0 ≤ g := hfull.1
  have hbound : Layer.BoundOn L.W L.b {Finset.univ} g :=
    Layer.boundOn_of_bound (Layer.fullBound_to_bound hfull L.b) _
  have hrest : FineBound (ActNet.id m) (admissibleSets L.W L.b) 1 :=
    FineBound.id m (admissibleSets L.W L.b)
  have hres := FineBound.relu L (ActNet.id m) {Finset.univ} g 1 hg (by norm_num) hbound hrest
  simpa [ActNet.start, mul_one] using hres

end ActNet

lemma highL1_entry_abs (d K : ℕ) (τ : GridNode d K) (r : Fin (d * 4)) (j : Fin d) :
    |(highL1 d K τ).W r j| ≤ (K : ℝ) := by
  classical
  let p := finProdFinEquiv.symm r
  have hp : finProdFinEquiv.symm r = p := rfl
  rcases p with ⟨i, k⟩
  unfold highL1
  dsimp only [Matrix.of_apply]
  rw [hp]
  by_cases hj : j = i
  · simp only [hj, if_true]
    fin_cases k <;> simp [abs_of_nonneg (show (0 : ℝ) ≤ K by positivity)]
  · simp [hj]

lemma highL1_fullBound (d K : ℕ) (τ : GridNode d K) :
    Layer.FullBound (highL1 d K τ).W
      ((K : ℝ) * (d : ℝ) * Real.sqrt (4 * (d : ℝ))) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h := Layer.fullBound_of_entry_bound (C := (K : ℝ)) (highL1 d K τ).W hK
    (fun r j => highL1_entry_abs d K τ r j)
  simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h

lemma highL2_entry_abs (d : ℕ) (r : Fin (d * 3)) (c : Fin (d * 4)) :
    |(highL2 d).W r c| ≤ 1 := by
  classical
  let p := finProdFinEquiv.symm r
  let q := finProdFinEquiv.symm c
  have hp : finProdFinEquiv.symm r = p := rfl
  have hq : finProdFinEquiv.symm c = q := rfl
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  unfold highL2
  dsimp only [Matrix.of_apply]
  rw [hp, hq]
  by_cases hij : j = i
  · simp only [hij, if_true]
    fin_cases k <;> fin_cases l <;> simp
  · simp [hij]

lemma highL2_fullBound (d : ℕ) :
    Layer.FullBound (highL2 d).W (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ))) := by
  have h := Layer.fullBound_of_entry_bound (C := (1 : ℝ)) (highL2 d).W
    (by norm_num) (fun r c => highL2_entry_abs d r c)
  simpa [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h

lemma highFeat_fineBound (d K : ℕ) (τ : GridNode d K) :
    ActNet.FineBound (highFeat d K τ) {Finset.univ}
      (((K : ℝ) * (d : ℝ) * Real.sqrt (4 * (d : ℝ))) *
        (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ)))) := by
  have h1 : ActNet.FineBound (ActNet.start (highL1 d K τ)) {Finset.univ}
      ((K : ℝ) * (d : ℝ) * Real.sqrt (4 * (d : ℝ))) :=
    ActNet.fineBound_start_of_fullBound (highL1 d K τ) (highL1_fullBound d K τ)
  have h2 : ActNet.FineBound (ActNet.start (highL2 d)) {Finset.univ}
      (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ))) :=
    ActNet.fineBound_start_of_fullBound (highL2 d) (highL2_fullBound d)
  simpa [highFeat] using
    ActNet.comp_fineBound (ActNet.start (highL1 d K τ)) (ActNet.start (highL2 d)) h1 h2

lemma highBranchLayer_entry_abs (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (r : Fin (highBranchCount α * 2 ^ Nat.clog 2 (d + u)))
    (c : Fin (d * 3)) :
    |(highBranchLayer d u K α τ).W r c| ≤ 1 := by
  classical
  unfold highBranchLayer
  dsimp only [Matrix.of_apply]
  let p := finProdFinEquiv.symm r
  cases hf : highFactorFeature d u α p.1 p.2 with
  | none => simp [hf]
  | some f =>
      by_cases hc : c = f <;> simp [hf, hc]

lemma highBranchLayer_fullBound (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) :
    Layer.FullBound (highBranchLayer d u K α τ).W
      ((3 * (d : ℝ)) *
        Real.sqrt ((highBranchCount α * highPadPower (d + u) : ℕ) : ℝ)) := by
  have h := Layer.fullBound_of_entry_bound (C := (1 : ℝ))
    (highBranchLayer d u K α τ).W (by norm_num)
    (fun r c => highBranchLayer_entry_abs d u K α τ r c)
  simpa [highPadPower, highPadBits, Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h

lemma highBranchLayer_fineBound (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) :
    ActNet.FineBound (ActNet.start (highBranchLayer d u K α τ)) {Finset.univ}
      ((3 * (d : ℝ)) *
        Real.sqrt ((highBranchCount α * highPadPower (d + u) : ℕ) : ℝ)) :=
  ActNet.fineBound_start_of_fullBound _
    (highBranchLayer_fullBound d u K α τ)

lemma highReadoutLayer_entry_abs (d K : ℕ) (α : MultiIndex d)
    (r : Fin 1) (g : Fin (highBranchCount α)) :
    |(highReadoutLayer d K α).W r g| ≤
      ((K : ℝ)⁻¹) ^ multiOrder α := by
  classical
  unfold highReadoutLayer
  dsimp only [Matrix.of_apply]
  rw [abs_mul, highSign_abs, one_mul]
  have hnn : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α :=
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) _
  exact le_of_eq (abs_of_nonneg hnn)

lemma highReadoutLayer_fullBound (d K : ℕ) (α : MultiIndex d) :
    Layer.FullBound (highReadoutLayer d K α).W
      (((K : ℝ)⁻¹) ^ multiOrder α * (highBranchCount α : ℝ)) := by
  have hC : 0 ≤ ((K : ℝ)⁻¹) ^ multiOrder α :=
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) _
  have h := Layer.fullBound_of_entry_bound (C := ((K : ℝ)⁻¹) ^ multiOrder α)
    (highReadoutLayer d K α).W hC
    (fun r g => highReadoutLayer_entry_abs d K α r g)
  simpa [Real.sqrt_one] using h

lemma highLocalAct_fineBound (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) :
    let m := highPadBits (d + u)
    let B := M + highPadLog (d + u)
    ActNet.FineBound (highLocalAct d u K α τ M) {Finset.univ}
      ((((K : ℝ) * (d : ℝ) * Real.sqrt (4 * (d : ℝ))) *
          (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ)))) *
        ((3 * (d : ℝ)) *
          Real.sqrt ((highBranchCount α * highPadPower (d + u) : ℕ) : ℝ)) *
        (binFactor B ^ m)) := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  let q := highBranchCount α
  have hB : 1 ≤ B := le_trans hM (Nat.le_add_right M _)
  have hfeat := highFeat_fineBound d K τ
  have hbranch := highBranchLayer_fineBound d u K α τ
  have hbranchBound : Layer.BoundOn (highBranchLayer d u K α τ).W
      (highBranchLayer d u K α τ).b
      (ActNet.tailPrev (highFeat d K τ) {Finset.univ})
      ((3 * (d : ℝ)) *
        Real.sqrt ((q * highPadPower (d + u) : ℕ) : ℝ)) :=
    Layer.boundOn_of_bound
      (Layer.fullBound_to_bound (highBranchLayer_fullBound d u K α τ) _) _
  have happend : ActNet.FineBound
      (ActNet.append (highFeat d K τ) (highBranchLayer d u K α τ)) {Finset.univ}
      ((((K : ℝ) * (d : ℝ) * Real.sqrt (4 * (d : ℝ))) *
          (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ)))) *
        ((3 * (d : ℝ)) *
          Real.sqrt ((q * highPadPower (d + u) : ℕ) : ℝ))) :=
    ActNet.fineBound_append (highFeat d K τ) (highBranchLayer d u K α τ)
      hfeat (by positivity) hbranchBound
  have hcore := fineBound_prodCore (B := B) hB m
  have hpar0 := ActNet.fineBound_par q (prodCore B m) hcore
    (singleton_univ_nonempty (2 ^ m))
  rw [parPrevFamily_univ q (2 ^ m)] at hpar0
  have hpar : ActNet.FineBound (ActNet.par q (prodCore B m)) {Finset.univ}
      (binFactor B ^ m) := by simpa [q] using hpar0
  have hprojBound : Layer.BoundOn (projScalarLayer q).W (projScalarLayer q).b
      (ActNet.tailPrev (ActNet.par q (prodCore B m)) {Finset.univ}) 1 :=
    projScalarLayer_boundOn q _
  have hprod : ActNet.FineBound
      (ActNet.append (ActNet.par q (prodCore B m)) (projScalarLayer q))
      {Finset.univ} (binFactor B ^ m) := by
    simpa using ActNet.fineBound_append (ActNet.par q (prodCore B m))
      (projScalarLayer q) hpar (by norm_num) hprojBound
  unfold highLocalAct
  simpa [m, B, q] using
    ActNet.comp_fineBound
      (ActNet.append (highFeat d K τ) (highBranchLayer d u K α τ))
      (ActNet.append (ActNet.par q (prodCore B m)) (projScalarLayer q))
      happend hprod

lemma highLocalBaseNet_ssnpp_le (d u K : ℕ) (α : MultiIndex d)
    (τ : GridNode d K) (M : ℕ) (hM : 1 ≤ M) :
    let m := highPadBits (d + u)
    let B := M + highPadLog (d + u)
    Net.ssnpp (highLocalBaseNet d u K α τ M) ≤
      ((((K : ℝ) * (d : ℝ) * Real.sqrt (4 * (d : ℝ))) *
          (4 * (d : ℝ) * Real.sqrt (3 * (d : ℝ)))) *
        ((3 * (d : ℝ)) *
          Real.sqrt ((highBranchCount α * highPadPower (d + u) : ℕ) : ℝ)) *
        (binFactor B ^ m)) *
      (((K : ℝ)⁻¹) ^ multiOrder α * (highBranchCount α : ℝ)) := by
  classical
  let m := highPadBits (d + u)
  let B := M + highPadLog (d + u)
  have hloc := highLocalAct_fineBound d u K α τ M hM
  have hreadFull := highReadoutLayer_fullBound d K α
  have hreadBound : Layer.BoundOn (highReadoutLayer d K α).W
      (highReadoutLayer d K α).b
      (ActNet.tailPrev (highLocalAct d u K α τ M) {Finset.univ})
      (((K : ℝ)⁻¹) ^ multiOrder α * (highBranchCount α : ℝ)) :=
    Layer.boundOn_of_bound
      (Layer.fullBound_to_bound hreadFull _) _
  have hss := ActNet.ssnppAux_finish_le_fineBound
    (highLocalAct d u K α τ M) (highReadoutLayer d K α) {Finset.univ}
    (singleton_univ_nonempty d) hloc hreadBound
  simpa [Net.ssnpp, highLocalBaseNet, m, B] using hss

end LipschitzNN
