import StochasticModel

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Euclidean operator norm and the transpose -/

lemma opNorm2_eq_matrixNorm {n p : ℕ} (X : Mat n p) :
    opNorm2 X = ‖X‖ := by
  rfl

lemma transpose_toEuclideanLin_norm {n p : ℕ} (X : Mat n p) :
    ‖(Matrix.toEuclideanLin X.transpose).toContinuousLinearMap‖ = opNorm2 X := by
  have hconj : X.conjTranspose = X.transpose := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hadjL : Matrix.toEuclideanLin X.transpose =
      LinearMap.adjoint (Matrix.toEuclideanLin X) := by
    rw [← hconj]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint X
  have hadj : (Matrix.toEuclideanLin X.transpose).toContinuousLinearMap =
      (Matrix.toEuclideanLin X).toContinuousLinearMap.adjoint := by
    rw [hadjL]
    exact LinearMap.adjoint_toContinuousLinearMap (Matrix.toEuclideanLin X)
  rw [hadj]
  exact ContinuousLinearMap.adjoint.norm_map _

lemma norm_matVec_transpose_le {n p : ℕ} (X : Mat n p) (u : Vec n) :
    ‖matVec X.transpose u‖ ≤ opNorm2 X * ‖u‖ := by
  have h1 := transpose_toEuclideanLin_norm X
  have h := (Matrix.toEuclideanLin X.transpose).toContinuousLinearMap.le_opNorm u
  calc
    ‖matVec X.transpose u‖
        ≤ ‖(Matrix.toEuclideanLin X.transpose).toContinuousLinearMap‖ * ‖u‖ := h
    _ = opNorm2 X * ‖u‖ := by rw [h1]

lemma norm_sq_eq_sum_sq {p : ℕ} (v : Vec p) :
    ‖v‖ ^ 2 = ∑ j : Fin p, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs, sq_abs]

lemma inner_matVec_transpose_eq_col {n p : ℕ} (X : Mat n p) (u : Vec n) (j : Fin p) :
    (matVec X.transpose u) j = inner ℝ (col X j) u := by
  simpa using matVec_transpose_apply X u j

/-! ### Deterministic bound behind Lemma B.1 -/

/-- The number of columns of `X` with inner product larger than `r/√n` against a unit vector
is bounded by `n * σ_max(X)^2 / r^2`. -/
lemma card_large_inner_le {n p : ℕ} (X : Mat n p) (u : Vec n) (hu : ‖u‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hnpos : 0 < n) :
    ((Finset.univ.filter (fun j : Fin p =>
        r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)).card : ℝ)
      * (r ^ 2 / (n : ℝ)) ≤ opNorm2 X ^ 2 := by
  classical
  let T : Finset (Fin p) := Finset.univ.filter (fun j : Fin p =>
    r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hsum_le : ((T.card : ℝ) * (r ^ 2 / (n : ℝ))) ≤
      ∑ j : Fin p, ((matVec X.transpose u) j) ^ 2 := by
    have hterm : ∀ j ∈ T, r ^ 2 / (n : ℝ) ≤ ((matVec X.transpose u) j) ^ 2 := by
      intro j hj
      have hlt : r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j| := by
        simpa [T] using hj
      have hnonneg : 0 ≤ r / Real.sqrt (n : ℝ) := by positivity
      have hsq : (r / Real.sqrt (n : ℝ)) ^ 2 < |(matVec X.transpose u) j| ^ 2 := by
        nlinarith [hlt, abs_nonneg ((matVec X.transpose u) j)]
      have hsq' : (r / Real.sqrt (n : ℝ)) ^ 2 = r ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [hsq', sq_abs] at hsq
      exact hsq.le
    calc
      ((T.card : ℝ) * (r ^ 2 / (n : ℝ)))
          = ∑ j ∈ T, (r ^ 2 / (n : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ T, ((matVec X.transpose u) j) ^ 2 :=
              Finset.sum_le_sum hterm
      _ ≤ ∑ j : Fin p, ((matVec X.transpose u) j) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
                (by intro j _ _; positivity)
  have hsum_eq : ∑ j : Fin p, ((matVec X.transpose u) j) ^ 2 =
      ‖matVec X.transpose u‖ ^ 2 := by
    rw [norm_sq_eq_sum_sq]
  have hnorm := norm_matVec_transpose_le X u
  have hnorm_sq : ‖matVec X.transpose u‖ ^ 2 ≤ opNorm2 X ^ 2 := by
    have h0 : 0 ≤ ‖matVec X.transpose u‖ := norm_nonneg _
    have hop : 0 ≤ opNorm2 X := norm_nonneg _
    have hle1 : ‖matVec X.transpose u‖ ≤ opNorm2 X := by
      calc
        ‖matVec X.transpose u‖ ≤ opNorm2 X * ‖u‖ := hnorm
        _ ≤ opNorm2 X * 1 := mul_le_mul_of_nonneg_left hu hop
        _ = opNorm2 X := mul_one _
    exact pow_le_pow_left₀ h0 hle1 2
  calc
    ((T.card : ℝ) * (r ^ 2 / (n : ℝ)))
        ≤ ∑ j : Fin p, ((matVec X.transpose u) j) ^ 2 := hsum_le
    _ = ‖matVec X.transpose u‖ ^ 2 := hsum_eq
    _ ≤ opNorm2 X ^ 2 := hnorm_sq

/-- Dividing the deterministic count bound by `r^2/n` yields the displayed form in B.1. -/
lemma card_large_inner_le_mul {n p : ℕ} (X : Mat n p) (u : Vec n) (hu : ‖u‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hnpos : 0 < n) :
    ((Finset.univ.filter (fun j : Fin p =>
        r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)).card : ℝ)
      ≤ (n : ℝ) * opNorm2 X ^ 2 / r ^ 2 := by
  have h := card_large_inner_le X u hu hr hnpos
  have hnposR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpos : 0 < r ^ 2 / (n : ℝ) := div_pos hr2 hnposR
  have := (le_div_iff₀ hpos).mpr h
  -- (count) ≤ opNorm^2 / (r^2/n) = n*opNorm^2/r^2
  calc
    ((Finset.univ.filter (fun j : Fin p =>
        r / Real.sqrt (n : ℝ) < |(matVec X.transpose u) j|)).card : ℝ)
        ≤ opNorm2 X ^ 2 / (r ^ 2 / (n : ℝ)) := this
    _ = (n : ℝ) * opNorm2 X ^ 2 / r ^ 2 := by
        field_simp [hnposR.ne', hr.ne']

/-! ### Lemma B.3: the deterministic top-coordinate inequality -/

/-- A subset of cardinality `s` containing `s` largest values of `a`. -/
lemma exists_top_finset {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℝ)
    (ha : ∀ i, 0 ≤ a i) {s : ℕ} (hs1 : 1 ≤ s) (hsp : s ≤ Fintype.card α) :
    ∃ T : Finset α, T.card = s ∧ ∀ i ∈ T, ∀ j, j ∉ T → a j ≤ a i := by
  classical
  let P : Finset (Finset α) := Finset.powersetCard s Finset.univ
  have hPnonempty : P.Nonempty := by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) hsp
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩
  obtain ⟨T, hTmem, hTmax⟩ :=
    Finset.exists_max_image P (fun T : Finset α => ∑ i ∈ T, (a i) ^ 2) hPnonempty
  have hTcard : T.card = s := (Finset.mem_powersetCard.mp hTmem).2
  refine ⟨T, hTcard, ?_⟩
  intro i hi j hj
  by_contra hnot
  have hlt : a i < a j := lt_of_not_ge hnot
  have hjeq : j ∉ T := hj
  let T' : Finset α := insert j (T.erase i)
  have hT'card : T'.card = s := by
    have hi' : i ∈ T := hi
    have hj_not_erase : j ∉ T.erase i := by
      simp [Finset.mem_erase, hjeq]
    have hcard_erase : (T.erase i).card = s - 1 := by
      rw [Finset.card_erase_of_mem hi', hTcard]
    rw [show T' = insert j (T.erase i) from rfl, Finset.card_insert_of_notMem hj_not_erase, hcard_erase]
    have hs0 : 0 < s := by omega
    omega
  have hT'mem : T' ∈ P := Finset.mem_powersetCard.mpr ⟨by simp [T'], hT'card⟩
  have hle := hTmax T' hT'mem
  have hsum_diff : ∑ x ∈ T', (a x) ^ 2 = (∑ x ∈ T, (a x) ^ 2) - (a i) ^ 2 + (a j) ^ 2 := by
    have hnot_i : i ∉ T.erase i := by simp
    have hnot_j : j ∉ T.erase i := by simp [Finset.mem_erase, hjeq]
    have hsum_erase : ∑ x ∈ T.erase i, (a x) ^ 2 = (∑ x ∈ T, (a x) ^ 2) - (a i) ^ 2 := by
      have := Finset.add_sum_erase (s := T) (f := fun x => (a x) ^ 2) (a := i) hi
      linarith
    simp only [T', Finset.sum_insert (show j ∉ T.erase i by simp [Finset.mem_erase, hjeq])]
    rw [hsum_erase]
    ring
  have hsq_lt : (a i) ^ 2 < (a j) ^ 2 := by
    have h0i : 0 ≤ a i := ha i
    have h0j : 0 ≤ a j := ha j
    exact pow_lt_pow_left₀ (by linarith : a i < a j) h0i (by norm_num : (2 : ℕ) ≠ 0)
  have : (∑ x ∈ T, (a x) ^ 2) < ∑ x ∈ T', (a x) ^ 2 := by
    rw [hsum_diff]
    linarith
  exact not_lt_of_ge hle this

/-- Finset form of Lemma B.3 on a top-`s` subset. -/
lemma B3_finset {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℝ)
    (ha : ∀ i, 0 ≤ a i) (T : Finset α) (hTmax : ∀ i ∈ T, ∀ j, j ∉ T → a j ≤ a i)
    {M : ℝ} (hM1 : 1 < M)
    (hM : (Fintype.card α : ℝ) * (∑ i : α, (a i) ^ 2) /
        (∑ i : α, a i) ^ 2 ≥ M)
    (hs1 : 1 ≤ T.card) :
    1 - (Fintype.card α : ℝ) ^ 3 / (M * (T.card : ℝ) ^ 3) ≤
      (∑ i ∈ T, (a i) ^ 2) / (∑ i : α, (a i) ^ 2) := by
  classical
  let p : ℕ := Fintype.card α
  let s : ℕ := T.card
  let Q : ℝ := ∑ i : α, (a i) ^ 2
  let A : ℝ := ∑ i : α, a i
  let QT : ℝ := ∑ i ∈ T, (a i) ^ 2
  let AT : ℝ := ∑ i ∈ T, a i
  let C : Finset α := Finset.univ \ T
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    dsimp [s]
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    dsimp [p]
    have hcard : 0 < Fintype.card α := lt_of_lt_of_le (by omega : 0 < T.card) (Finset.card_le_univ T)
    exact_mod_cast hcard
  have hs_le_p : s ≤ p := by
    dsimp [s, p]
    exact Finset.card_le_univ T
  have hs_le_p_R : (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs_le_p
  have hCcard : C.card = p - s := by
    simp only [C, p, s, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
  have hCcard_R : (C.card : ℝ) = (p : ℝ) - (s : ℝ) := by
    rw [hCcard]
    exact Nat.cast_sub hs_le_p
  have hC_nonneg_R : 0 ≤ ((p : ℝ) - (s : ℝ)) := by linarith
  have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => ha i
  have hQT_nonneg : 0 ≤ QT := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hAT_nonneg : 0 ≤ AT := Finset.sum_nonneg fun i _ => ha i
  have hQsplit : Q = QT + ∑ j ∈ C, (a j) ^ 2 := by
    have hsum := Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ)
      (f := fun i => (a i) ^ 2) (Finset.subset_univ T)
    dsimp [Q, QT, C] at *
    linarith
  have hAsplit : A = AT + ∑ j ∈ C, a j := by
    have hsum := Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ)
      (f := a) (Finset.subset_univ T)
    dsimp [A, AT, C] at *
    linarith
  have htailQ_nonneg : 0 ≤ ∑ j ∈ C, (a j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  have htailA_nonneg : 0 ≤ ∑ j ∈ C, a j := Finset.sum_nonneg fun j _ => ha j
  have hQT_le_Q : QT ≤ Q := by linarith
  have hAT_le_A : AT ≤ A := by linarith
  have hQ_pos : 0 < Q := by
    by_contra hnot
    have hQ0 : Q = 0 := le_antisymm (le_of_not_gt hnot) hQ_nonneg
    have hleft : (p : ℝ) * Q / A ^ 2 = 0 := by simp [hQ0]
    rw [hleft] at hM
    linarith
  have hA_pos : 0 < A := by
    by_contra hnot
    have hA0 : A = 0 := le_antisymm (le_of_not_gt hnot) hA_nonneg
    have hall : ∀ i, a i = 0 := by
      intro i
      have hle : a i ≤ A := by
        simpa using Finset.single_le_sum (s := Finset.univ) (f := a)
          (fun j _ => ha j) (Finset.mem_univ i)
      have h0 := ha i
      linarith
    have hQ0 : Q = 0 := by simp [Q, hall]
    have hleft : (p : ℝ) * Q / A ^ 2 = 0 := by simp [hQ0]
    rw [hleft] at hM
    linarith
  have hAT_pos : 0 < AT := by
    by_contra hnot
    have hAT0 : AT = 0 := le_antisymm (le_of_not_gt hnot) hAT_nonneg
    have hTnonempty : T.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hs1)
    have hzeroT : ∀ i ∈ T, a i = 0 := by
      intro i hi
      have hle : a i ≤ AT := by
        simpa using Finset.single_le_sum (s := T) (f := a)
          (fun j _ => ha j) hi
      have h0 := ha i
      linarith
    have hzeroAll : ∀ i, a i = 0 := by
      intro i
      by_cases hi : i ∈ T
      · exact hzeroT i hi
      · obtain ⟨i0, hi0⟩ := hTnonempty
        have hle := hTmax i0 hi0 i hi
        have hi0z := hzeroT i0 hi0
        have h0 := ha i
        linarith
    have hA0 : A = 0 := by simp [A, hzeroAll]
    linarith
  -- Top-average inequality: each coordinate outside `T` is no larger than each inside `T`.
  have hQT_prev : ∀ j ∈ C, (s : ℝ) * (a j) ^ 2 ≤ QT := by
    intro j hj
    have hsum_le : ∑ i ∈ T, (a j) ^ 2 ≤ ∑ i ∈ T, (a i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hji : a j ≤ a i := hTmax i hi j (by simpa [C] using hj)
      exact pow_le_pow_left₀ (ha j) hji 2
    have hconst : ∑ i ∈ T, (a j) ^ 2 = (s : ℝ) * (a j) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum_le
    exact hsum_le
  have htop_avg : (s : ℝ) * Q ≤ (p : ℝ) * QT := by
    have hC_bound : ∑ j ∈ C, (a j) ^ 2 ≤ (C.card : ℝ) * (QT / (s : ℝ)) := by
      calc
        ∑ j ∈ C, (a j) ^ 2 ≤ ∑ j ∈ C, (QT / (s : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact (le_div_iff₀ hs_pos).mpr (by simpa [mul_comm] using hQT_prev j hj)
        _ = (C.card : ℝ) * (QT / (s : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hC_bound' : ∑ j ∈ C, (a j) ^ 2 ≤ ((p : ℝ) - (s : ℝ)) * (QT / (s : ℝ)) := by
      rw [hCcard_R] at hC_bound
      exact hC_bound
    have hQ_le : Q ≤ QT + ((p : ℝ) - (s : ℝ)) * (QT / (s : ℝ)) := by
      rw [hQsplit]
      linarith [hC_bound']
    have heq : QT + ((p : ℝ) - (s : ℝ)) * (QT / (s : ℝ)) = (p : ℝ) / (s : ℝ) * QT := by
      field_simp [hs_pos.ne']
      ring
    rw [heq] at hQ_le
    calc
      (s : ℝ) * Q ≤ (s : ℝ) * ((p : ℝ) / (s : ℝ) * QT) :=
        mul_le_mul_of_nonneg_left hQ_le hs_pos.le
      _ = (p : ℝ) * QT := by field_simp [hs_pos.ne']
  -- Tail linear bound.
  have htail_lin : ∀ j ∈ C, (s : ℝ) * a j ≤ AT := by
    intro j hj
    have hsum_le : ∑ i ∈ T, a j ≤ ∑ i ∈ T, a i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hTmax i hi j (by simpa [C] using hj)
    have hconst : ∑ i ∈ T, a j = (s : ℝ) * a j := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum_le
    exact hsum_le
  have htail_bound : ∑ j ∈ C, (a j) ^ 2 ≤
      ((p : ℝ) - (s : ℝ)) * (AT / (s : ℝ)) ^ 2 := by
    have hCsum_le : ∑ j ∈ C, a j ≤ ((p : ℝ) - (s : ℝ)) * (AT / (s : ℝ)) := by
      calc
        ∑ j ∈ C, a j ≤ ∑ j ∈ C, (AT / (s : ℝ)) := by
          apply Finset.sum_le_sum
          intro j hj
          exact (le_div_iff₀ hs_pos).mpr (by simpa [mul_comm] using htail_lin j hj)
        _ = (C.card : ℝ) * (AT / (s : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p : ℝ) - (s : ℝ)) * (AT / (s : ℝ)) := by rw [hCcard_R]
    have hsq_bound : ∀ j ∈ C, (a j) ^ 2 ≤ (AT / (s : ℝ)) * a j := by
      intro j hj
      have hle : a j ≤ AT / (s : ℝ) :=
        (le_div_iff₀ hs_pos).mpr (by simpa [mul_comm] using htail_lin j hj)
      have h0 := ha j
      calc
        (a j) ^ 2 = (a j) * (a j) := by ring
        _ ≤ (a j) * (AT / (s : ℝ)) := mul_le_mul_of_nonneg_left hle h0
        _ = (AT / (s : ℝ)) * a j := by ring
    calc
      ∑ j ∈ C, (a j) ^ 2 ≤ ∑ j ∈ C, (AT / (s : ℝ)) * a j :=
        Finset.sum_le_sum hsq_bound
      _ = (AT / (s : ℝ)) * ∑ j ∈ C, a j := by rw [Finset.mul_sum]
      _ ≤ (AT / (s : ℝ)) * (((p : ℝ) - (s : ℝ)) * (AT / (s : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hCsum_le (by positivity)
      _ = ((p : ℝ) - (s : ℝ)) * (AT / (s : ℝ)) ^ 2 := by ring
  -- Paper's (B.11), rewritten as `s * M / p ≤ p * Q / AT^2`.
  have hB11 : (s : ℝ) * M / (p : ℝ) ≤ (p : ℝ) * Q / AT ^ 2 := by
    have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA_pos
    have hAT2_pos : 0 < AT ^ 2 := sq_pos_of_pos hAT_pos
    have step1 : (s : ℝ) * Q / A ^ 2 ≤ (p : ℝ) * QT / A ^ 2 :=
      div_le_div_of_nonneg_right htop_avg (sq_nonneg A)
    have hATleA : AT ^ 2 ≤ A ^ 2 := by
      exact pow_le_pow_left₀ hAT_nonneg (by linarith) 2
    have step2 : (p : ℝ) * QT / A ^ 2 ≤ (p : ℝ) * QT / AT ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hp_pos.le hQT_nonneg) hAT2_pos hATleA
    have step2b : (p : ℝ) * QT / AT ^ 2 ≤ (p : ℝ) * Q / AT ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQT_le_Q hp_pos.le) (sq_nonneg AT)
    have hM' : M ≤ (p : ℝ) * Q / A ^ 2 := hM
    have hmul : (s : ℝ) * M ≤ (p : ℝ) * ((s : ℝ) * Q / A ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hM' hs_pos.le
      have h2 : (s : ℝ) * ((p : ℝ) * Q / A ^ 2) = (p : ℝ) * ((s : ℝ) * Q / A ^ 2) := by ring
      linarith
    have step0 : (s : ℝ) * M / (p : ℝ) ≤ (s : ℝ) * Q / A ^ 2 := by
      rw [div_le_iff₀ hp_pos]
      simpa [mul_comm] using hmul
    exact step0.trans (step1.trans (step2.trans step2b))
  have hAT_sq : AT ^ 2 ≤ (p : ℝ) ^ 2 * Q / ((s : ℝ) * M) := by
    have hM_pos : 0 < M := by linarith
    have hAT2_pos : 0 < AT ^ 2 := sq_pos_of_pos hAT_pos
    have hden : 0 < (s : ℝ) * M := mul_pos hs_pos hM_pos
    have hmul := (le_div_iff₀ hAT2_pos).mp hB11
    have hmul' := mul_le_mul_of_nonneg_right hmul hp_pos.le
    have hmul'' : (s : ℝ) * M * AT ^ 2 ≤ (p : ℝ) * ((p : ℝ) * Q) := by
      have hleft : ((s : ℝ) * M / (p : ℝ) * AT ^ 2) * (p : ℝ) = (s : ℝ) * M * AT ^ 2 := by
        field_simp [hp_pos.ne']
      have hright : ((p : ℝ) * Q) * (p : ℝ) = (p : ℝ) * ((p : ℝ) * Q) := by ring
      rw [hleft, hright] at hmul'
      exact hmul'
    rw [le_div_iff₀ hden]
    nlinarith
  have htail_final : ∑ j ∈ C, (a j) ^ 2 ≤
      (p : ℝ) ^ 3 * Q / (M * (s : ℝ) ^ 3) := by
    have hM_pos : 0 < M := by linarith
    have h1 : (AT / (s : ℝ)) ^ 2 ≤ ((p : ℝ) ^ 2 * Q / ((s : ℝ) * M)) / (s : ℝ) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right hAT_sq (sq_nonneg (s : ℝ))
    calc
      ∑ j ∈ C, (a j) ^ 2
          ≤ ((p : ℝ) - (s : ℝ)) * (AT / (s : ℝ)) ^ 2 := htail_bound
      _ ≤ ((p : ℝ) - (s : ℝ)) * (((p : ℝ) ^ 2 * Q / ((s : ℝ) * M)) / (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hC_nonneg_R
      _ ≤ (p : ℝ) * (((p : ℝ) ^ 2 * Q / ((s : ℝ) * M)) / (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p : ℝ) ^ 3 * Q / (M * (s : ℝ) ^ 3) := by
            field_simp [hs_pos.ne', hM_pos.ne']
  have hgoal : 1 - (p : ℝ) ^ 3 / (M * (s : ℝ) ^ 3) ≤ QT / Q := by
    have hM_pos : 0 < M := by linarith
    have hMs3_pos : 0 < M * (s : ℝ) ^ 3 := mul_pos hM_pos (by positivity)
    have hQ_lower : Q - (p : ℝ) ^ 3 * Q / (M * (s : ℝ) ^ 3) ≤ QT := by
      have htail := htail_final
      linarith
    have hmul := div_le_div_of_nonneg_right hQ_lower hQ_pos.le
    have hleft : (Q - (p : ℝ) ^ 3 * Q / (M * (s : ℝ) ^ 3)) / Q =
        1 - (p : ℝ) ^ 3 / (M * (s : ℝ) ^ 3) := by
      field_simp [hQ_pos.ne', hMs3_pos.ne']
    rw [hleft] at hmul
    exact hmul
  simpa [p, s, Q, QT] using hgoal

end
end LassoFDR
