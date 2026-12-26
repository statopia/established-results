import RidgeFinite
import probe_psd

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace RidgeRMT

lemma gram_posSemidef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * X).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma sqNorm_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i, v i ^ 2) = v ⬝ᵥ v := by
  simp [dotProduct, sq]

lemma sqNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ ∑ i, v i ^ 2 := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

lemma cauchy_schwarz_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) := by
  simpa [sqNorm_eq_dotProduct] using
    (Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) u v)

lemma dotProduct_mulVec_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) (w : m → ℝ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  calc
    (M *ᵥ v) ⬝ᵥ w = w ⬝ᵥ (M *ᵥ v) := dotProduct_comm _ _
    _ = (w ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec w M v
    _ = (Mᵀ *ᵥ w) ⬝ᵥ v := by
          rw [← Matrix.mulVec_transpose M w]
    _ = v ⬝ᵥ (Mᵀ *ᵥ w) := dotProduct_comm _ _

lemma vecMul_eq_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : m → ℝ) :
    v ᵥ* M = Mᵀ *ᵥ v := by
  simpa using (Matrix.vecMul_transpose Mᵀ v)

lemma ridgeResolvent_posSemidef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    (ridgeResolvent X lam).PosSemidef := by
  unfold ridgeResolvent ridgeDenom
  exact (ridgeDenom_posDef X hlam hn).inv.posSemidef

lemma ridgeResolvent_shift_le {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    (((lam * (n : ℝ))⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ) -
      ridgeResolvent X lam).PosSemidef := by
  have hS := gram_posSemidef X
  have hc : 0 < lam * (n : ℝ) := mul_pos hlam (Nat.cast_pos.mpr hn)
  have h := inv_shift_le (n := Fin p) hS hc
  simpa [ridgeResolvent, ridgeDenom, mul_assoc] using h

lemma ridgeResolvent_sub_smul_sq_posSemidef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    (ridgeResolvent X lam - (lam * (n : ℝ)) • (ridgeResolvent X lam * ridgeResolvent X lam)).PosSemidef := by
  have hS := gram_posSemidef X
  have hc : 0 < lam * (n : ℝ) := mul_pos hlam (Nat.cast_pos.mpr hn)
  have h := inv_sq_le (n := Fin p) hS hc
  -- h : c⁻¹ • R - R * R is PSD
  have hsm := h.smul hc.le
  -- c • (c⁻¹ • R - R*R) = R - c • (R*R)
  have heq : (lam * (n : ℝ)) • (((lam * (n : ℝ))⁻¹) •
      ridgeResolvent X lam - ridgeResolvent X lam * ridgeResolvent X lam) =
      ridgeResolvent X lam - (lam * (n : ℝ)) • (ridgeResolvent X lam * ridgeResolvent X lam) := by
    have hcne : (lam * (n : ℝ)) ≠ 0 := hc.ne'
    ext i j
    simp [Matrix.smul_apply, smul_eq_mul]
    field_simp [hcne]
  rw [← heq]
  simpa [ridgeResolvent, ridgeDenom, sampleResolvent] using hsm

lemma quadratic_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : (B - A).PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  have hnonneg : 0 ≤ v ⬝ᵥ ((B - A) *ᵥ v) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 v
  have hsub : v ⬝ᵥ ((B - A) *ᵥ v) = v ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [hsub] at hnonneg
  simpa using sub_nonneg.mp hnonneg

lemma quadratic_le_sqNorm_of_posSemidef_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ)
    (hle : ((1 : Matrix ι ι ℝ) - P).PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ (P *ᵥ v) ≤ ∑ i, v i ^ 2 := by
  have h := quadratic_le_of_le (A := P) (B := (1 : Matrix ι ι ℝ)) hle v
  simpa [Matrix.one_mulVec, dotProduct, sq] using h

lemma sqNorm_mulVec_le_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ)
    (hPsymm : Pᵀ = P)
    (hle : ((1 : Matrix ι ι ℝ) - P).PosSemidef)
    (hP2le : (P - P * P).PosSemidef) (v : ι → ℝ) :
    ∑ i, (P *ᵥ v) i ^ 2 ≤ ∑ i, v i ^ 2 := by
  have hsym : P * P = Pᵀ * P := by rw [hPsymm]
  have heq : (∑ i, (P *ᵥ v) i ^ 2) = v ⬝ᵥ ((P * P) *ᵥ v) := by
    calc
      (∑ i, (P *ᵥ v) i ^ 2) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by simp [dotProduct, sq]
      _ = v ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ v)) := dotProduct_mulVec_transpose_eq P v (P *ᵥ v)
      _ = v ⬝ᵥ ((Pᵀ * P) *ᵥ v) := by rw [← Matrix.mulVec_mulVec v Pᵀ P]
      _ = v ⬝ᵥ ((P * P) *ᵥ v) := by rw [← hsym]
  rw [heq]
  calc
    v ⬝ᵥ ((P * P) *ᵥ v) ≤ v ⬝ᵥ (P *ᵥ v) := by
      apply quadratic_le_of_le (A := P * P) (B := P)
      simpa using hP2le
    _ ≤ ∑ i, v i ^ 2 := quadratic_le_sqNorm_of_posSemidef_le_one P hle v

lemma ridgeA_eq_neg_smul_smul_resolvent {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    ridgeA X lam = -((lam * (n : ℝ)) • ridgeResolvent X lam) := by
  unfold ridgeA
  simp

lemma ridgeResolvent_scaled_shift_le {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ((1 : Matrix (Fin p) (Fin p) ℝ) -
      (lam * (n : ℝ)) • ridgeResolvent X lam).PosSemidef := by
  have hc : 0 < lam * (n : ℝ) := mul_pos hlam (Nat.cast_pos.mpr hn)
  have h := ridgeResolvent_shift_le X hlam hn
  have hsm := h.smul hc.le
  convert hsm using 1
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul]
  field_simp [hc.ne']

lemma ridgeResolvent_scaled_sub_sq_posSemidef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (hn : 0 < n) :
    (((lam * (n : ℝ)) • ridgeResolvent X lam) -
      ((lam * (n : ℝ)) • ridgeResolvent X lam) *
        ((lam * (n : ℝ)) • ridgeResolvent X lam)).PosSemidef := by
  have hc : 0 < lam * (n : ℝ) := mul_pos hlam (Nat.cast_pos.mpr hn)
  have h := ridgeResolvent_sub_smul_sq_posSemidef X hlam hn
  have hsm := h.smul hc.le
  convert hsm using 1
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul]
  ring

lemma ridgeA_transpose {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    (ridgeA X lam)ᵀ = ridgeA X lam := by
  rw [ridgeA_eq_neg_smul_smul_resolvent]
  simp [Matrix.transpose_neg, Matrix.transpose_smul, ridgeResolvent_symm X hlam hn]

lemma ridgeB_transpose {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    (ridgeB X lam)ᵀ = X * ridgeResolvent X lam := by
  simp [ridgeB, Matrix.transpose_mul, ridgeResolvent_symm X hlam hn]

lemma sqNorm_ridgeA_mulVec_le {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (w : Fin p → ℝ) :
    ∑ i, (ridgeA X lam *ᵥ w) i ^ 2 ≤ ∑ i, w i ^ 2 := by
  let c : ℝ := lam * (n : ℝ)
  let P : Matrix (Fin p) (Fin p) ℝ := c • ridgeResolvent X lam
  have hP : ridgeA X lam = -P := by
    simp [P, c, ridgeA_eq_neg_smul_smul_resolvent]
  have hAvec : ridgeA X lam *ᵥ w = -(P *ᵥ w) := by
    rw [hP]
    exact Matrix.neg_mulVec w P
  have hsq : ∑ i, (ridgeA X lam *ᵥ w) i ^ 2 = ∑ i, (P *ᵥ w) i ^ 2 := by
    rw [hAvec]
    simp [sq]
  rw [hsq]
  refine sqNorm_mulVec_le_of_contraction P ?_ ?_ ?_ w
  · simp [P, Matrix.transpose_smul, ridgeResolvent_symm X hlam hn]
  · simpa [P, c] using ridgeResolvent_scaled_shift_le X hlam hn
  · simpa [P, c] using ridgeResolvent_scaled_sub_sq_posSemidef X hlam hn

lemma ridgeResolvent_qform_le {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (v : Fin p → ℝ) :
    v ⬝ᵥ (ridgeResolvent X lam *ᵥ v) ≤
      (lam * (n : ℝ))⁻¹ * ∑ i, v i ^ 2 := by
  have hc : 0 < lam * (n : ℝ) := mul_pos hlam (Nat.cast_pos.mpr hn)
  have h := quadratic_le_of_le (A := ridgeResolvent X lam)
    (B := ((lam * (n : ℝ))⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ))
    (ridgeResolvent_shift_le X hlam hn) v
  have hrhs : v ⬝ᵥ ((((lam * (n : ℝ))⁻¹) • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v) =
      (lam * (n : ℝ))⁻¹ * ∑ i, v i ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, sq]
  rw [hrhs] at h
  exact h

lemma resolvent_mul_gram_mul_resolvent {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ridgeResolvent X lam * (Xᵀ * X) * ridgeResolvent X lam =
      ridgeResolvent X lam -
        (lam * (n : ℝ)) • (ridgeResolvent X lam * ridgeResolvent X lam) := by
  let R := ridgeResolvent X lam
  let Q := ridgeDenom X lam
  let c : ℝ := lam * (n : ℝ)
  have hRQ : R * Q = 1 := ridgeResolvent_mul_denom X hlam hn
  have hQ : Xᵀ * X = Q - c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    ext i j
    simp [Q, c, ridgeDenom, Matrix.add_apply]
  rw [hQ]
  calc
    R * (Q - c • (1 : Matrix (Fin p) (Fin p) ℝ)) * R
        = (R * Q) * R - (c • R) * R := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = R - c • (R * R) := by
          rw [hRQ]
          simp

lemma sqNorm_gram_mul_resolvent_mulVec_le {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (hn : 0 < n) (x : Fin p → ℝ) :
    ∑ i, (X *ᵥ (ridgeResolvent X lam *ᵥ x)) i ^ 2 ≤
      (lam * (n : ℝ))⁻¹ * ∑ i, x i ^ 2 := by
  let R := ridgeResolvent X lam
  let c : ℝ := lam * (n : ℝ)
  have hc : 0 < c := mul_pos hlam (Nat.cast_pos.mpr hn)
  have hRsymm : Rᵀ = R := ridgeResolvent_symm X hlam hn
  have htrans : (X * R)ᵀ = R * Xᵀ := by
    simp [Matrix.transpose_mul, hRsymm]
  have hgram : (X * R)ᵀ * (X * R) = R * (Xᵀ * X) * R := by
    rw [htrans]
    simp [Matrix.mul_assoc]
  have hvec : X *ᵥ (R *ᵥ x) = (X * R) *ᵥ x := by
    rw [Matrix.mulVec_mulVec]
  have hsq : ∑ i, (X *ᵥ (R *ᵥ x)) i ^ 2 = x ⬝ᵥ ((R * (Xᵀ * X) * R) *ᵥ x) := by
    rw [hvec]
    calc
      (∑ i, ((X * R) *ᵥ x) i ^ 2) = ((X * R) *ᵥ x) ⬝ᵥ ((X * R) *ᵥ x) := by
        simp [dotProduct, sq]
      _ = x ⬝ᵥ (((X * R)ᵀ * (X * R)) *ᵥ x) := by
        simpa [Matrix.mulVec_mulVec] using
          (dotProduct_mulVec_transpose_eq (X * R) x ((X * R) *ᵥ x))
      _ = x ⬝ᵥ ((R * (Xᵀ * X) * R) *ᵥ x) := by rw [hgram]
  rw [hsq]
  have hRid := resolvent_mul_gram_mul_resolvent X hlam hn
  rw [hRid]
  calc
    x ⬝ᵥ ((R - c • (R * R)) *ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
      apply quadratic_le_of_le (A := R - c • (R * R)) (B := R)
      have hRpos : R.PosSemidef := ridgeResolvent_posSemidef X hlam hn
      have hR2 : (R * R).PosSemidef := by
        simpa [pow_two] using hRpos.pow 2
      have h := hR2.smul hc.le
      convert h using 1
      ext i j
      simp [Matrix.smul_apply, smul_eq_mul]
    _ ≤ c⁻¹ * ∑ i, x i ^ 2 := by
      simpa [R, c] using ridgeResolvent_qform_le X hlam hn x

lemma dotProduct_ridgeA_eq_other {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (x w : Fin p → ℝ) :
    x ⬝ᵥ (ridgeA X lam *ᵥ w) = (ridgeA X lam *ᵥ x) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, vecMul_eq_mulVec_transpose]
  rw [ridgeA_transpose X hlam hn]

lemma dotProduct_ridgeB_eq_other {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (x : Fin p → ℝ) (eps : Fin n → ℝ) :
    x ⬝ᵥ (ridgeB X lam *ᵥ eps) =
      (X *ᵥ (ridgeResolvent X lam *ᵥ x)) ⬝ᵥ eps := by
  rw [Matrix.dotProduct_mulVec, vecMul_eq_mulVec_transpose]
  rw [ridgeB_transpose X hlam hn]
  rw [Matrix.mulVec_mulVec]

lemma ridgeStack_quadratic_bound {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (x : Fin p → ℝ) (w : Fin p → ℝ) (eps : Fin n → ℝ) :
    (x ⬝ᵥ ((ridgeA X lam *ᵥ w) + (ridgeB X lam *ᵥ eps))) ^ 2 ≤
      2 * (∑ i, x i ^ 2) * (∑ i, w i ^ 2) +
        2 * (lam * (n : ℝ))⁻¹ * (∑ i, x i ^ 2) * (∑ j, eps j ^ 2) := by
  let sx := ∑ i, x i ^ 2
  let sw := ∑ i, w i ^ 2
  let se := ∑ j, eps j ^ 2
  let c : ℝ := lam * (n : ℝ)
  have hc : 0 < c := mul_pos hlam (Nat.cast_pos.mpr hn)
  have hAeq := dotProduct_ridgeA_eq_other X hlam hn x w
  have hBeq := dotProduct_ridgeB_eq_other X hlam hn x eps
  have hA2 : (x ⬝ᵥ (ridgeA X lam *ᵥ w)) ^ 2 ≤ sx * sw := by
    rw [hAeq]
    calc
      ((ridgeA X lam *ᵥ x) ⬝ᵥ w) ^ 2
          ≤ (∑ i, (ridgeA X lam *ᵥ x) i ^ 2) * (∑ i, w i ^ 2) :=
            cauchy_schwarz_sq (ridgeA X lam *ᵥ x) w
      _ ≤ sx * sw := by
            exact mul_le_mul_of_nonneg_right (sqNorm_ridgeA_mulVec_le X hlam hn x)
              (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
  have hB2 : (x ⬝ᵥ (ridgeB X lam *ᵥ eps)) ^ 2 ≤ c⁻¹ * sx * se := by
    rw [hBeq]
    calc
      ((X *ᵥ (ridgeResolvent X lam *ᵥ x)) ⬝ᵥ eps) ^ 2
          ≤ (∑ i, (X *ᵥ (ridgeResolvent X lam *ᵥ x)) i ^ 2) * (∑ j, eps j ^ 2) :=
            cauchy_schwarz_sq (X *ᵥ (ridgeResolvent X lam *ᵥ x)) eps
      _ ≤ (c⁻¹ * sx) * se := by
            exact mul_le_mul_of_nonneg_right
              (sqNorm_gram_mul_resolvent_mulVec_le X hlam hn x)
              (Finset.sum_nonneg (fun j _ => sq_nonneg (eps j)))
  have hxy : (x ⬝ᵥ ((ridgeA X lam *ᵥ w) + (ridgeB X lam *ᵥ eps))) =
      x ⬝ᵥ (ridgeA X lam *ᵥ w) + x ⬝ᵥ (ridgeB X lam *ᵥ eps) := by
    rw [dotProduct_add]
  rw [hxy]
  have hsq_nonnegA : 0 ≤ (x ⬝ᵥ (ridgeA X lam *ᵥ w)) ^ 2 := sq_nonneg _
  have hsq_nonnegB : 0 ≤ (x ⬝ᵥ (ridgeB X lam *ᵥ eps)) ^ 2 := sq_nonneg _
  have hcross : ((x ⬝ᵥ (ridgeA X lam *ᵥ w)) + (x ⬝ᵥ (ridgeB X lam *ᵥ eps))) ^ 2 ≤
      2 * (x ⬝ᵥ (ridgeA X lam *ᵥ w)) ^ 2 + 2 * (x ⬝ᵥ (ridgeB X lam *ᵥ eps)) ^ 2 := by
    nlinarith [sq_nonneg ((x ⬝ᵥ (ridgeA X lam *ᵥ w)) -
      (x ⬝ᵥ (ridgeB X lam *ᵥ eps)))]
  calc
    ((x ⬝ᵥ (ridgeA X lam *ᵥ w)) + (x ⬝ᵥ (ridgeB X lam *ᵥ eps))) ^ 2
        ≤ 2 * (x ⬝ᵥ (ridgeA X lam *ᵥ w)) ^ 2 +
            2 * (x ⬝ᵥ (ridgeB X lam *ᵥ eps)) ^ 2 := hcross
    _ ≤ 2 * (sx * sw) + 2 * (c⁻¹ * sx * se) := by
          nlinarith [hA2, hB2]
    _ = 2 * sx * sw + 2 * c⁻¹ * sx * se := by ring

end RidgeRMT
