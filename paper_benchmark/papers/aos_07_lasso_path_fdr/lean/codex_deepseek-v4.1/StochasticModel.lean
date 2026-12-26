import AppendixC4

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal

namespace LassoFDR
noncomputable section

/-! ### Finite-dimensional vectors, matrices, and the Lasso -/

abbrev Vec (p : ℕ) := EuclideanSpace ℝ (Fin p)
abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ

def matVec {n p : ℕ} (X : Mat n p) (v : Vec p) : Vec n :=
  Matrix.toEuclideanLin X v

def col {n p : ℕ} (X : Mat n p) (j : Fin p) : Vec n :=
  WithLp.toLp 2 (fun i => X i j)

def basisVec (p : ℕ) (j : Fin p) : Vec p :=
  WithLp.toLp 2 (fun k => if k = j then (1 : ℝ) else 0)

def l1Norm {p : ℕ} (v : Vec p) : ℝ := ∑ j, |v j|

noncomputable def support {p : ℕ} (v : Vec p) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun j => v j ≠ 0)

def l0Norm {p : ℕ} (v : Vec p) : ℕ := (support v).card

def opNorm2 {n p : ℕ} (X : Mat n p) : ℝ :=
  ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖

lemma matVec_add {n p : ℕ} (X : Mat n p) (v w : Vec p) :
    matVec X (v + w) = matVec X v + matVec X w :=
  map_add (Matrix.toEuclideanLin X) v w

lemma matVec_sub {n p : ℕ} (X : Mat n p) (v w : Vec p) :
    matVec X (v - w) = matVec X v - matVec X w :=
  map_sub (Matrix.toEuclideanLin X) v w

lemma matVec_smul {n p : ℕ} (X : Mat n p) (c : ℝ) (v : Vec p) :
    matVec X (c • v) = c • matVec X v :=
  map_smul (Matrix.toEuclideanLin X) c v

lemma matVec_zero {n p : ℕ} (X : Mat n p) :
    matVec X (0 : Vec p) = 0 :=
  map_zero (Matrix.toEuclideanLin X)

lemma matVec_basisVec {n p : ℕ} (X : Mat n p) (j : Fin p) :
    matVec X (basisVec p j) = col X j := by
  apply WithLp.ofLp_injective
  ext i
  simp only [matVec, col, basisVec, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    simp at hj

lemma matVec_transpose_apply {n p : ℕ} (X : Mat n p) (r : Vec n) (j : Fin p) :
    (matVec X.transpose r) j = inner ℝ (col X j) r := by
  rw [PiLp.inner_apply]
  simp [matVec, col, Matrix.toEuclideanLin_apply, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct, mul_comm]

lemma l1Norm_nonneg {p : ℕ} (v : Vec p) : 0 ≤ l1Norm v := by
  unfold l1Norm
  exact Finset.sum_nonneg fun j _ => abs_nonneg _

lemma l1Norm_zero {p : ℕ} : l1Norm (0 : Vec p) = 0 := by
  simp [l1Norm]

lemma l1Norm_smul_of_nonneg {p : ℕ} (v : Vec p) {c : ℝ} (hc : 0 ≤ c) :
    l1Norm (c • v) = c * l1Norm v := by
  unfold l1Norm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [abs_mul, abs_of_nonneg hc]

lemma l1Norm_le_norm {p : ℕ} (v : Vec p) :
    ‖v‖ ≤ l1Norm v := by
  have hsq : ‖v‖ ^ 2 ≤ (l1Norm v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i, ‖v i‖ ^ 2 ≤ |v i| * l1Norm v := by
      intro i
      have hi : |v i| ≤ l1Norm v := by
        unfold l1Norm
        exact Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
      have h1 : ‖v i‖ ^ 2 = |v i| * |v i| := by
        rw [Real.norm_eq_abs, sq]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    calc
      ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, |v i| * l1Norm v :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i, |v i|) * l1Norm v := by rw [Finset.sum_mul]
      _ = (l1Norm v) * l1Norm v := by rw [l1Norm]
      _ = (l1Norm v) ^ 2 := by ring
  have h0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hS : 0 ≤ l1Norm v := l1Norm_nonneg v
  exact (sq_le_sq₀ h0 hS).mp hsq

lemma l1Norm_add_basisVec {p : ℕ} (b : Vec p) (j : Fin p) (t : ℝ) :
    l1Norm (b + t • basisVec p j) = l1Norm b - |b j| + |b j + t| := by
  unfold l1Norm
  have hsum1 := (Finset.add_sum_erase (s := Finset.univ)
    (f := fun k : Fin p => |(b + t • basisVec p j) k|) (a := j) (Finset.mem_univ j)).symm
  have hsum0 := (Finset.add_sum_erase (s := Finset.univ)
    (f := fun k : Fin p => |b k|) (a := j) (Finset.mem_univ j)).symm
  rw [hsum1, hsum0]
  have hrest : ∑ k ∈ Finset.univ.erase j, |(b + t • basisVec p j) k| =
      ∑ k ∈ Finset.univ.erase j, |b k| := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [basisVec, hkj]
  rw [hrest]
  have hjj : (b + t • basisVec p j) j = b j + t := by simp [basisVec]
  rw [hjj]
  ring

lemma norm_sub_smul_col_sq {n : ℕ} (r c : Vec n) (t : ℝ) :
    ‖r - t • c‖ ^ 2 = ‖r‖ ^ 2 - 2 * t * inner ℝ r c + t ^ 2 * ‖c‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

def lassoObj {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) (b : Vec p) : ℝ :=
  (1 / 2) * ‖y - matVec X b‖ ^ 2 + lam * l1Norm b

lemma continuous_l1Norm {p : ℕ} : Continuous (l1Norm : Vec p → ℝ) := by
  unfold l1Norm
  apply continuous_finset_sum
  intro j _
  exact continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) j)

lemma continuous_lassoObj {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) :
    Continuous (lassoObj X y lam) := by
  unfold lassoObj
  have hX : Continuous (fun b : Vec p => matVec X b) :=
    (Matrix.toEuclideanLin X).toContinuousLinearMap.continuous
  have hres : Continuous (fun b : Vec p => y - matVec X b) := continuous_const.sub hX
  have hsq : Continuous (fun b : Vec p => ‖y - matVec X b‖ ^ 2) :=
    (continuous_norm.comp hres).pow 2
  exact (continuous_const.mul hsq).add (continuous_const.mul continuous_l1Norm)

lemma lassoObj_zero {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) :
    lassoObj X y lam 0 = (1 / 2) * ‖y‖ ^ 2 := by
  simp [lassoObj, matVec_zero, l1Norm_zero]

lemma lassoObj_ge_lam_norm {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ} (hlam : 0 ≤ lam)
    (b : Vec p) : lam * ‖b‖ ≤ lassoObj X y lam b := by
  have h1 : 0 ≤ (1 / 2) * ‖y - matVec X b‖ ^ 2 := by positivity
  have h2 : lam * ‖b‖ ≤ lam * l1Norm b := mul_le_mul_of_nonneg_left (l1Norm_le_norm b) hlam
  unfold lassoObj
  linarith

lemma exists_lasso_minimizer {n p : ℕ} (X : Mat n p) (y : Vec n)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ b : Vec p, ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c := by
  let R : ℝ := ((1 / 2) * ‖y‖ ^ 2 + 1) / lam
  have hRpos : 0 < R := div_pos (by positivity) hlam
  have hne : (Metric.closedBall (0 : Vec p) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hRpos.le⟩
  have hcomp : IsCompact (Metric.closedBall (0 : Vec p) R) :=
    isCompact_closedBall (0 : Vec p) R
  have hconf : Continuous (lassoObj X y lam) := continuous_lassoObj X y lam
  obtain ⟨b, _hb_mem, hb_min⟩ :=
    hcomp.exists_isMinOn hne hconf.continuousOn
  refine ⟨b, ?_⟩
  intro c
  by_cases hc : c ∈ Metric.closedBall (0 : Vec p) R
  · exact hb_min hc
  · have houtside : R < ‖c‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero, not_le] using hc
    have h0mem : (0 : Vec p) ∈ Metric.closedBall (0 : Vec p) R :=
      Metric.mem_closedBall_self hRpos.le
    have hb_le0 : lassoObj X y lam b ≤ lassoObj X y lam 0 := hb_min h0mem
    have h0val : lassoObj X y lam 0 = (1 / 2) * ‖y‖ ^ 2 := lassoObj_zero X y lam
    have h_lam : lam * R = (1 / 2) * ‖y‖ ^ 2 + 1 := by
      dsimp [R]
      field_simp [hlam.ne']
    have h_lam_norm : lam * R < lam * ‖c‖ := mul_lt_mul_of_pos_left houtside hlam
    have hc_ge : lam * ‖c‖ ≤ lassoObj X y lam c :=
      lassoObj_ge_lam_norm X y hlam.le c
    linarith

noncomputable def lassoBeta {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) : Vec p :=
  if hlam : 0 < lam then Classical.choose (exists_lasso_minimizer X y hlam) else 0

lemma lassoBeta_isMin {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ} (hlam : 0 < lam) :
    ∀ c : Vec p, lassoObj X y lam (lassoBeta X y lam) ≤ lassoObj X y lam c := by
  unfold lassoBeta
  rw [dif_pos hlam]
  exact Classical.choose_spec (exists_lasso_minimizer X y hlam)

lemma abs_add_sub_abs_of_abs_lt {s t : ℝ} (ht : |t| < |s|) :
    |s + t| - |s| = t * (if 0 < s then (1 : ℝ) else -1) := by
  have hsne : s ≠ 0 := by
    intro hs
    rw [hs, abs_zero] at ht
    linarith [abs_nonneg t]
  rcases lt_or_gt_of_ne hsne with hs | hs
  · have hst : s + t < 0 := by
      have h1 : |s| = -s := abs_of_neg hs
      have h2 : |t| < -s := by simpa [h1] using ht
      linarith [le_abs_self t]
    rw [abs_of_neg hst, abs_of_neg hs]
    have hsnon : ¬ (0 < s) := not_lt.mpr hs.le
    rw [if_neg hsnon]
    ring
  · have hst : 0 < s + t := by
      have h1 : |s| = s := abs_of_pos hs
      have h2 : |t| < s := by simpa [h1] using ht
      linarith [neg_abs_le t]
    rw [abs_of_pos hst, abs_of_pos hs]
    rw [if_pos hs]
    ring

lemma lassoObj_add_basisVec_diff {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ)
    (b : Vec p) (j : Fin p) (t : ℝ) :
    lassoObj X y lam (b + t • basisVec p j) - lassoObj X y lam b =
      - t * inner ℝ (y - matVec X b) (matVec X (basisVec p j)) +
        (t ^ 2 / 2) * ‖matVec X (basisVec p j)‖ ^ 2 +
        lam * (|b j + t| - |b j|) := by
  let r : Vec n := y - matVec X b
  let c : Vec n := matVec X (basisVec p j)
  have hmat : y - matVec X (b + t • basisVec p j) = r - t • c := by
    calc
      y - matVec X (b + t • basisVec p j)
          = y - (matVec X b + t • c) := by
              rw [matVec_add, matVec_smul]
      _ = (y - matVec X b) - t • c := by abel
      _ = r - t • c := rfl
  unfold lassoObj
  rw [hmat, l1Norm_add_basisVec]
  have hsq := norm_sub_smul_col_sq r c t
  rw [hsq]
  ring

lemma kkt_zero_upper {q lam c2 : ℝ} (hlam : 0 < lam) (hc2 : 0 ≤ c2)
    (h : ∀ t : ℝ, 0 ≤ -t * q + (t ^ 2 / 2) * c2 + lam * |t|) : q ≤ lam := by
  by_contra hnot
  push_neg at hnot
  let eta : ℝ := q - lam
  have heta : 0 < eta := sub_pos.mpr hnot
  let t : ℝ := min 1 (eta / (c2 + 1))
  have hden : 0 < c2 + 1 := by linarith
  have htpos : 0 < t := lt_min (by norm_num) (div_pos heta hden)
  have htle : t ≤ eta / (c2 + 1) := min_le_right _ _
  have ht1 : t ≤ 1 := min_le_left _ _
  have hquad : (t / 2) * c2 < eta := by
    have hmul : t * c2 ≤ (eta / (c2 + 1)) * (c2 + 1) := by
      have hc2le : c2 ≤ c2 + 1 := by linarith
      have := mul_le_mul htle hc2le hc2 (by positivity : 0 ≤ eta / (c2 + 1))
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hcancel : (eta / (c2 + 1)) * (c2 + 1) = eta := by field_simp [hden.ne']
    have htc : t * c2 ≤ eta := by linarith
    nlinarith
  have hineq := h t
  rw [abs_of_pos htpos] at hineq
  have hre : -t * q + (t ^ 2 / 2) * c2 + lam * t = t * (-eta + (t / 2) * c2) := by
    dsimp [eta]
    ring
  rw [hre] at hineq
  have hneg : t * (-eta + (t / 2) * c2) < 0 := by
    have : -eta + (t / 2) * c2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg htpos this
  linarith

lemma kkt_zero_lower {q lam c2 : ℝ} (hlam : 0 < lam) (hc2 : 0 ≤ c2)
    (h : ∀ t : ℝ, 0 ≤ -t * q + (t ^ 2 / 2) * c2 + lam * |t|) : -lam ≤ q := by
  by_contra hnot
  push_neg at hnot
  let eta : ℝ := -lam - q
  have heta : 0 < eta := sub_pos.mpr hnot
  let u : ℝ := min 1 (eta / (c2 + 1))
  have hden : 0 < c2 + 1 := by linarith
  have hupos : 0 < u := lt_min (by norm_num) (div_pos heta hden)
  have hule : u ≤ eta / (c2 + 1) := min_le_right _ _
  have hquad : (u / 2) * c2 < eta := by
    have hc2le : c2 ≤ c2 + 1 := by linarith
    have hmul : u * c2 ≤ eta := by
      have := mul_le_mul hule hc2le hc2 (by positivity : 0 ≤ eta / (c2 + 1))
      have hcancel : (eta / (c2 + 1)) * (c2 + 1) = eta := by field_simp [hden.ne']
      simp [mul_comm] at this
      linarith
    nlinarith
  have hineq := h (-u)
  have habs : |(-u : ℝ)| = u := by rw [abs_neg, abs_of_pos hupos]
  rw [habs] at hineq
  have hre : -(-u) * q + ((-u) ^ 2 / 2) * c2 + lam * u = u * (-eta + (u / 2) * c2) := by
    dsimp [eta]
    ring
  rw [hre] at hineq
  have hneg : u * (-eta + (u / 2) * c2) < 0 := by
    have : -eta + (u / 2) * c2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hupos this
  linarith

lemma kkt_zero_abs {q lam c2 : ℝ} (hlam : 0 < lam) (hc2 : 0 ≤ c2)
    (h : ∀ t : ℝ, 0 ≤ -t * q + (t ^ 2 / 2) * c2 + lam * |t|) : |q| ≤ lam :=
  abs_le.mpr ⟨kkt_zero_lower hlam hc2 h, kkt_zero_upper hlam hc2 h⟩

lemma kkt_nonzero_upper {s q lam c2 : ℝ} (hs : s ≠ 0) (hlam : 0 < lam) (hc2 : 0 ≤ c2)
    (h : ∀ t : ℝ, |t| < |s| →
      0 ≤ -t * q + (t ^ 2 / 2) * c2 + lam * (|s + t| - |s|)) :
    q ≤ lam * (if 0 < s then (1 : ℝ) else -1) := by
  let sgn : ℝ := if 0 < s then (1 : ℝ) else -1
  by_contra hnot
  push_neg at hnot
  let eta : ℝ := q - lam * sgn
  have heta : 0 < eta := sub_pos.mpr hnot
  have hsabs : 0 < |s| := abs_pos.mpr hs
  let t : ℝ := min (|s| / 2) (eta / (c2 + 1))
  have hden : 0 < c2 + 1 := by linarith
  have htpos : 0 < t := lt_min (by positivity) (div_pos heta hden)
  have htle : t ≤ eta / (c2 + 1) := min_le_right _ _
  have htles : t ≤ |s| / 2 := min_le_left _ _
  have htlt : |t| < |s| := by
    have : |t| = t := abs_of_pos htpos
    rw [this]
    linarith
  have hquad : (t / 2) * c2 < eta := by
    have hc2le : c2 ≤ c2 + 1 := by linarith
    have hmul : t * c2 ≤ eta := by
      have := mul_le_mul htle hc2le hc2 (by positivity : 0 ≤ eta / (c2 + 1))
      have hcancel : (eta / (c2 + 1)) * (c2 + 1) = eta := by field_simp [hden.ne']
      simp [mul_comm] at this
      linarith
    nlinarith
  have habs := abs_add_sub_abs_of_abs_lt (s := s) (t := t) htlt
  have hineq := h t htlt
  rw [habs] at hineq
  have hre : -t * q + (t ^ 2 / 2) * c2 + lam * (t * sgn) =
      t * (-eta + (t / 2) * c2) := by
    dsimp [eta]
    ring
  rw [hre] at hineq
  have hneg : t * (-eta + (t / 2) * c2) < 0 :=
    mul_neg_of_pos_of_neg htpos (by linarith)
  linarith

lemma kkt_nonzero_lower {s q lam c2 : ℝ} (hs : s ≠ 0) (hlam : 0 < lam) (hc2 : 0 ≤ c2)
    (h : ∀ t : ℝ, |t| < |s| →
      0 ≤ -t * q + (t ^ 2 / 2) * c2 + lam * (|s + t| - |s|)) :
    lam * (if 0 < s then (1 : ℝ) else -1) ≤ q := by
  let sgn : ℝ := if 0 < s then (1 : ℝ) else -1
  by_contra hnot
  push_neg at hnot
  let eta : ℝ := lam * sgn - q
  have heta : 0 < eta := sub_pos.mpr hnot
  have hsabs : 0 < |s| := abs_pos.mpr hs
  let u : ℝ := min (|s| / 2) (eta / (c2 + 1))
  have hden : 0 < c2 + 1 := by linarith
  have hupos : 0 < u := lt_min (by positivity) (div_pos heta hden)
  have hule : u ≤ eta / (c2 + 1) := min_le_right _ _
  have hules : u ≤ |s| / 2 := min_le_left _ _
  have hult : |(-u : ℝ)| < |s| := by
    rw [abs_neg, abs_of_pos hupos]
    linarith
  have hquad : (u / 2) * c2 < eta := by
    have hc2le : c2 ≤ c2 + 1 := by linarith
    have hmul : u * c2 ≤ eta := by
      have := mul_le_mul hule hc2le hc2 (by positivity : 0 ≤ eta / (c2 + 1))
      have hcancel : (eta / (c2 + 1)) * (c2 + 1) = eta := by field_simp [hden.ne']
      simp [mul_comm] at this
      linarith
    nlinarith
  have habs := abs_add_sub_abs_of_abs_lt (s := s) (t := -u) hult
  have hineq := h (-u) hult
  rw [habs] at hineq
  have hre : -(-u) * q + ((-u) ^ 2 / 2) * c2 + lam * (-u * sgn) =
      u * (-eta + (u / 2) * c2) := by
    dsimp [eta]
    ring
  rw [hre] at hineq
  have hneg : u * (-eta + (u / 2) * c2) < 0 :=
    mul_neg_of_pos_of_neg hupos (by linarith)
  linarith

/-- KKT optimality conditions for an arbitrary minimizer of the Lasso objective. -/
lemma lasso_minimizer_kkt {n p : ℕ} (X : Mat n p) (y : Vec n) {b : Vec p} {lam : ℝ}
    (hlam : 0 < lam)
    (hminobj : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c) :
    ∃ g : Vec p,
      (∀ j, |g j| ≤ 1) ∧
      (∀ j, b j ≠ 0 → g j = if 0 < b j then (1 : ℝ) else -1) ∧
      matVec X.transpose (y - matVec X b) = lam • g := by
  let r : Vec n := y - matVec X b
  let q : Fin p → ℝ := fun j => inner ℝ r (matVec X (basisVec p j))
  have hmin : ∀ (j : Fin p) (t : ℝ),
      0 ≤ - t * q j + (t ^ 2 / 2) * ‖matVec X (basisVec p j)‖ ^ 2 +
        lam * (|b j + t| - |b j|) := by
    intro j t
    have hle := hminobj (b + t • basisVec p j)
    have hdiff := lassoObj_add_basisVec_diff X y lam b j t
    have hq : q j = inner ℝ (y - matVec X b) (matVec X (basisVec p j)) := rfl
    rw [hq]
    linarith
  have hcoord : ∀ j : Fin p,
      (if b j = 0 then |q j| ≤ lam else q j = lam * (if 0 < b j then (1 : ℝ) else -1)) := by
    intro j
    by_cases hbj : b j = 0
    · rw [if_pos hbj]
      have hz : ∀ t : ℝ, 0 ≤ -t * q j + (t ^ 2 / 2) * ‖matVec X (basisVec p j)‖ ^ 2 + lam * |t| := by
        intro t
        simpa [hbj] using hmin j t
      have hc2 : 0 ≤ ‖matVec X (basisVec p j)‖ ^ 2 := sq_nonneg _
      exact kkt_zero_abs hlam hc2 hz
    · rw [if_neg hbj]
      have hnz : ∀ t : ℝ, |t| < |b j| →
          0 ≤ -t * q j + (t ^ 2 / 2) * ‖matVec X (basisVec p j)‖ ^ 2 +
            lam * (|b j + t| - |b j|) := fun t _ => hmin j t
      have hc2 : 0 ≤ ‖matVec X (basisVec p j)‖ ^ 2 := sq_nonneg _
      exact le_antisymm (kkt_nonzero_upper hbj hlam hc2 hnz)
        (kkt_nonzero_lower hbj hlam hc2 hnz)
  let g : Vec p :=
    WithLp.toLp 2 (fun j => if b j = 0 then q j / lam else if 0 < b j then (1 : ℝ) else -1)
  refine ⟨g, ?_, ?_, ?_⟩
  · change ∀ j, |g j| ≤ 1
    intro j
    by_cases hbj : b j = 0
    · have h := hcoord j
      rw [if_pos hbj] at h
      simp only [g, hbj, ↓reduceIte]
      rw [abs_div, abs_of_pos hlam, div_le_one hlam]
      exact h
    · simp only [g, hbj, ↓reduceIte]
      split_ifs <;> norm_num
  · change ∀ j, b j ≠ 0 → g j = if 0 < b j then (1 : ℝ) else -1
    intro j hbj
    change b j ≠ 0 at hbj
    simp [g, hbj]
  · change matVec X.transpose r = lam • g
    ext j
    have hqj : (matVec X.transpose r) j = q j := by
      change (matVec X.transpose r) j = inner ℝ r (matVec X (basisVec p j))
      rw [matVec_transpose_apply, ← matVec_basisVec X j, real_inner_comm]
    rw [hqj]
    simp only [PiLp.smul_apply, smul_eq_mul, g, WithLp.ofLp_toLp]
    by_cases hbj : b j = 0
    · simp only [hbj, ↓reduceIte]
      field_simp [hlam.ne']
    · have h := hcoord j
      rw [if_neg hbj] at h
      simp only [hbj, ↓reduceIte]
      by_cases hpos : 0 < b j
      · simp only [hpos, ↓reduceIte]
        rw [mul_comm]
        simpa [hpos] using h
      · simp only [hpos, ↓reduceIte]
        rw [mul_comm]
        simpa [hpos] using h

lemma lassoBeta_kkt {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ} (hlam : 0 < lam) :
    ∃ g : Vec p,
      (∀ j, |g j| ≤ 1) ∧
      (∀ j, lassoBeta X y lam j ≠ 0 →
        g j = if 0 < lassoBeta X y lam j then (1 : ℝ) else -1) ∧
      matVec X.transpose (y - matVec X (lassoBeta X y lam)) = lam • g :=
  lasso_minimizer_kkt X y hlam (lassoBeta_isMin X y hlam)

end
end LassoFDR
