import Mathlib

open scoped BigOperators RealInnerProductSpace Topology ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace LassoPath

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Design (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ

def l1 {p : ℕ} (b : E p) : ℝ := ∑ j, |b j|

def objective {n p : ℕ} (X : Design n p) (y : E n) (lam : ℝ) (b : E p) : ℝ :=
  ‖y - X.toEuclideanLin b‖ ^ 2 / 2 + lam * l1 b

def correlation {n p : ℕ} (X : Design n p) (r : E n) : E p :=
  X.toEuclideanLin.adjoint r

def residual {n p : ℕ} (X : Design n p) (y : E n) (b : E p) : E n :=
  y - X.toEuclideanLin b

def score {n p : ℕ} (X : Design n p) (y : E n) (lam : ℝ) (b : E p) : E p :=
  lam⁻¹ • correlation X (residual X y b)

def KKT {n p : ℕ} (X : Design n p) (y : E n) (lam : ℝ) (b : E p) : Prop :=
  ∀ j, |score X y lam b j| ≤ 1 ∧
    (b j ≠ 0 → score X y lam b j * b j = |b j|)

def support {p : ℕ} (b : E p) : Finset (Fin p) :=
  Finset.univ.filter fun j => b j ≠ 0

def near {p : ℕ} (g : E p) (a : ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun j => 1 - a ≤ |g j|

def large {p : ℕ} (g : E p) (a : ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun j => a ≤ |g j|

@[simp] theorem mem_support {p : ℕ} (b : E p) (j : Fin p) :
    j ∈ support b ↔ b j ≠ 0 := by simp [support]

@[simp] theorem mem_near {p : ℕ} (g : E p) (a : ℝ) (j : Fin p) :
    j ∈ near g a ↔ 1 - a ≤ |g j| := by simp [near]

@[simp] theorem mem_large {p : ℕ} (g : E p) (a : ℝ) (j : Fin p) :
    j ∈ large g a ↔ a ≤ |g j| := by simp [large]

theorem sq_norm_eq {p : ℕ} (v : E p) : ‖v‖ ^ 2 = ∑ j, (v j)^2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq v

theorem inner_eq {p : ℕ} (v w : E p) : (inner ℝ v w) = ∑ j, v j * w j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem card_large_mul_sq_le {p : ℕ} (v : E p) {a : ℝ} (ha : 0 ≤ a) :
    ((large v a).card : ℝ) * a^2 ≤ ‖v‖^2 := by
  rw [sq_norm_eq]
  calc
    ((large v a).card : ℝ) * a^2 = (∑ _j ∈ large v a, a^2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ large v a, (v j)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← sq_abs (v j)]
      exact pow_le_pow_left₀ ha ((mem_large v a j).mp hj) _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro j _ _
      positivity)

theorem score_abs_eq_one {n p : ℕ} {X : Design n p} {y : E n} {lam : ℝ} {b : E p}
    (hb : KKT X y lam b) {j : Fin p} (hj : j ∈ support b) :
    |score X y lam b j| = 1 := by
  have hj' := (mem_support b j).mp hj
  have h := congrArg abs ((hb j).2 hj')
  rw [abs_mul, abs_abs] at h
  exact (mul_left_inj' (abs_ne_zero.mpr hj')).mp (by simpa using h)

theorem support_subset_near {n p : ℕ} {X : Design n p} {y : E n} {lam : ℝ} {b : E p}
    (hb : KKT X y lam b) {a : ℝ} (ha : 0 ≤ a) :
    support b ⊆ near (score X y lam b) a := by
  intro j hj
  rw [mem_near, score_abs_eq_one hb hj]
  linarith

theorem score_identity {n p : ℕ} (X : Design n p) (y : E n) {lam : ℝ}
    (hlam : lam ≠ 0) (b : E p) :
    lam • score X y lam b = correlation X (residual X y b) := by
  rw [score, smul_smul, mul_inv_cancel₀ hlam, one_smul]

theorem kkt_minimizes {n p : ℕ} {X : Design n p} {y : E n} {lam : ℝ}
    (hlam : 0 < lam) {b : E p} (hb : KKT X y lam b) (c : E p) :
    objective X y lam b ≤ objective X y lam c := by
  let g := score X y lam b
  have hsupport : ∀ j, g j * b j = |b j| := by
    intro j
    by_cases hj : b j = 0
    · simp [hj]
    · exact (hb j).2 hj
  have hsub : (inner ℝ g (c - b)) ≤ l1 c - l1 b := by
    rw [inner_eq, l1, l1, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro j _
    change g j * (c j - b j) ≤ |c j| - |b j|
    rw [mul_sub, hsupport]
    apply sub_le_sub_right
    calc
      g j * c j ≤ |g j * c j| := le_abs_self _
      _ = |g j| * |c j| := abs_mul _ _
      _ ≤ 1 * |c j| := mul_le_mul_of_nonneg_right (hb j).1 (abs_nonneg _)
      _ = _ := one_mul _
  have hin : (inner ℝ (residual X y b) (X.toEuclideanLin (c - b))) =
      lam * (inner ℝ g (c - b)) := by
    rw [← LinearMap.adjoint_inner_left]
    change (inner ℝ (correlation X (residual X y b)) (c - b)) = _
    rw [← score_identity X y hlam.ne' b, real_inner_smul_left]
  have hr : y - X.toEuclideanLin c = residual X y b - X.toEuclideanLin (c - b) := by
    simp only [residual, map_sub]
    abel
  unfold objective
  rw [hr, norm_sub_sq_real (residual X y b), hin]
  change ‖residual X y b‖ ^ 2 / 2 + lam * l1 b ≤ _
  have hp := mul_le_mul_of_nonneg_left hsub hlam.le
  nlinarith [sq_nonneg ‖X.toEuclideanLin (c - b)‖]

def falseCount {p : ℕ} (β b : E p) : ℕ := (support b \ support β).card

def trueCount {p : ℕ} (β b : E p) : ℕ := (support b ∩ support β).card

def fdp {p : ℕ} (β b : E p) : ℝ := falseCount β b / (max (support b).card 1 : ℕ)

def tpp {p : ℕ} (β b : E p) : ℝ := trueCount β b / (max (support β).card 1 : ℕ)

theorem counts_add {p : ℕ} (β b : E p) :
    falseCount β b + trueCount β b = (support b).card := by
  unfold falseCount trueCount
  rw [add_comm]
  exact Finset.card_inter_add_card_sdiff _ _

theorem fdp_nonneg {p : ℕ} (β b : E p) : 0 ≤ fdp β b := by
  unfold fdp
  positivity

theorem tpp_mem {p : ℕ} (β b : E p) : tpp β b ∈ Icc (0 : ℝ) 1 := by
  unfold tpp
  have hd : (0 : ℝ) < ((max (support β).card 1 : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨by positivity, (div_le_one hd).2 ?_⟩
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (le_max_left _ _)

/-- A change of either discovery count is bounded by the symmetric support difference. -/
theorem count_change {ι : Type*} [DecidableEq ι] (A B H : Finset ι) :
    |((A ∩ H).card : ℝ) - (B ∩ H).card| ≤ (A \ B).card + (B \ A).card := by
  have aux (C D : Finset ι) :
      ((C ∩ H).card : ℝ) - (D ∩ H).card ≤ (C \ D).card := by
    have h₁ : (C ∩ H) \ (D ∩ H) ⊆ C \ D := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hj ⊢
      exact ⟨hj.1.1, fun h => hj.2 ⟨h, hj.1.2⟩⟩
    have h₂ : (C ∩ H) ∩ (D ∩ H) ⊆ D ∩ H := Finset.inter_subset_right
    have hc := Finset.card_inter_add_card_sdiff (C ∩ H) (D ∩ H)
    have h := Nat.add_le_add (Finset.card_le_card h₂) (Finset.card_le_card h₁)
    rw [hc] at h
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (by simpa [Nat.add_comm] using h : _ ≤ _))
  rw [abs_le]
  constructor
  · linarith [aux B A, show (0 : ℝ) ≤ (A \ B).card by positivity]
  · linarith [aux A B, show (0 : ℝ) ≤ (B \ A).card by positivity]

/-- Appendix B.1: the deterministic inequality underlying the uniform correlation count. -/
theorem B1_correlation_count {n p : ℕ} (X : Design n p) (M : ℝ)
    (hM : ∀ u, ‖correlation X u‖ ≤ M * ‖u‖) (u : E n) {r : ℝ} (hr : 0 ≤ r) :
    ((large (correlation X u) r).card : ℝ) * r^2 ≤ (M * ‖u‖)^2 :=
  (card_large_mul_sq_le _ hr).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hM u) _)

/-- Appendix D.1: the KKT energy estimate holds simultaneously for all positive penalties. -/
theorem D1_support_energy {n p : ℕ} {X : Design n p} {y : E n} {M : ℝ}
    (hM : 0 ≤ M) (hop : ∀ u, ‖correlation X u‖ ≤ M * ‖u‖)
    {lam : ℝ} (hlam : 0 < lam) {b : E p} (hb : KKT X y lam b) :
    ((support b).card : ℝ) * lam^2 ≤ (M * ‖y‖)^2 := by
  let r := residual X y b
  have hr₀ := kkt_minimizes hlam hb 0
  have h₁ : 0 ≤ l1 b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr₂ : ‖r‖^2 ≤ ‖y‖^2 := by
    simp [objective, l1] at hr₀
    dsimp [r, residual]
    have h₂ : 0 ≤ ∑ j, |b j| := h₁
    nlinarith [mul_nonneg hlam.le h₂]
  have hr : ‖r‖ ≤ ‖y‖ := by
    nlinarith [norm_nonneg y, norm_nonneg r]
  have hsubset : support b ⊆ large (correlation X r) lam := by
    intro j hj
    rw [mem_large, ← score_identity X y hlam.ne' b]
    change lam ≤ |lam * score X y lam b j|
    rw [abs_mul, abs_of_pos hlam, score_abs_eq_one hb hj, mul_one]
  calc
    _ ≤ ((large (correlation X r) lam).card : ℝ) * lam^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubset) (sq_nonneg _)
    _ ≤ (M * ‖r‖)^2 := B1_correlation_count X M hop r hlam.le
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hr hM) _


/-- Coordinate form of the KKT comparison in Appendix B, equations (B.5)–(B.7),
and Appendix D, equations (D.6)–(D.7). -/
theorem support_change_enter {n p : ℕ} {X : Design n p} {y₀ y₁ : E n}
    {b₀ b₁ : E p} {lam₀ lam₁ a : ℝ}
    (hlam₀ : 0 < lam₀) (hlam : lam₀ ≤ lam₁)
    (hb₁ : KKT X y₁ lam₁ b₁) :
    support b₁ ⊆
      near (score X y₀ lam₀ b₀) a ∪
      large (correlation X (residual X y₁ b₁ - residual X y₀ b₀)) (a * lam₀) := by
  intro j hj
  rw [Finset.mem_union, mem_near, mem_large]
  by_cases hj₀ : 1 - a ≤ |score X y₀ lam₀ b₀ j|
  · exact Or.inl hj₀
  right
  have hlam₁ := lt_of_lt_of_le hlam₀ hlam
  have heq :
      (correlation X (residual X y₁ b₁ - residual X y₀ b₀)) j =
        lam₁ * score X y₁ lam₁ b₁ j - lam₀ * score X y₀ lam₀ b₀ j := by
    unfold correlation
    rw [map_sub]
    change (correlation X (residual X y₁ b₁)) j -
       (correlation X (residual X y₀ b₀)) j = _
    rw [← score_identity X y₁ hlam₁.ne' b₁, ← score_identity X y₀ hlam₀.ne' b₀]
    rfl
  rw [heq]
  have h := abs_sub_abs_le_abs_sub
    (lam₁ * score X y₁ lam₁ b₁ j) (lam₀ * score X y₀ lam₀ b₀ j)
  rw [abs_mul, abs_mul, abs_of_pos hlam₀, abs_of_pos hlam₁,
    score_abs_eq_one hb₁ hj, mul_one] at h
  have h' := mul_le_mul_of_nonneg_left (le_of_not_ge hj₀) hlam₀.le
  nlinarith

def smallNonzero {p : ℕ} (b : E p) (v : ℝ) : Finset (Fin p) :=
  (support b).filter fun j => |b j| < v

/-- Removal of a previously large coefficient spends squared displacement. -/
theorem support_change_leave {p : ℕ} (b₀ b₁ : E p) (v : ℝ) :
    support b₀ \ support b₁ ⊆ smallNonzero b₀ v ∪ large (b₀ - b₁) v := by
  intro j hj
  simp only [Finset.mem_sdiff, mem_support] at hj
  simp only [Finset.mem_union, smallNonzero, Finset.mem_filter, mem_support, mem_large]
  have hz : b₁ j = 0 := not_ne_iff.mp hj.2
  change (b₀ j ≠ 0 ∧ |b₀ j| < v) ∨ v ≤ |b₀ j - b₁ j|
  rw [hz, sub_zero]
  exact (lt_or_ge |b₀ j| v).imp (fun h => ⟨hj.1, h⟩) id

theorem count_leave {p : ℕ} (b₀ b₁ : E p) {v : ℝ} (hv : 0 < v) :
    (((support b₀ \ support b₁).card : ℕ) : ℝ) ≤
      (smallNonzero b₀ v).card + ‖b₀ - b₁‖^2 / v^2 := by
  have hc := Finset.card_le_card (support_change_leave b₀ b₁ v)
  have h := hc.trans (Finset.card_union_le _ _)
  have h₂ : ((large (b₀ - b₁) v).card : ℝ) ≤ ‖b₀ - b₁‖^2 / v^2 :=
    (le_div_iff₀ (sq_pos_of_pos hv)).2 (card_large_mul_sq_le _ hv.le)
  have h₃ : (((support b₀ \ support b₁).card : ℕ) : ℝ) ≤
    (smallNonzero b₀ v).card + (large (b₀ - b₁) v).card := by exact_mod_cast h
  linarith

def inactiveNear {p : ℕ} (b g : E p) (a : ℝ) : Finset (Fin p) :=
  near g a \ support b

/-- Entering indices are controlled by the inactive KKT band and the correlation count. -/
theorem count_enter {n p : ℕ} {X : Design n p} {y₀ y₁ : E n}
    {b₀ b₁ : E p} {lam₀ lam₁ a M : ℝ}
    (hlam₀ : 0 < lam₀) (hlam : lam₀ ≤ lam₁) (ha : 0 < a)
    (hb₁ : KKT X y₁ lam₁ b₁) (hop : ∀ u, ‖correlation X u‖ ≤ M * ‖u‖) :
    ((support b₁ \ support b₀).card : ℝ) ≤
      (inactiveNear b₀ (score X y₀ lam₀ b₀) a).card +
        (M * ‖residual X y₁ b₁ - residual X y₀ b₀‖)^2 / (a * lam₀)^2 := by
  let r := residual X y₁ b₁ - residual X y₀ b₀
  have hs : support b₁ \ support b₀ ⊆
      inactiveNear b₀ (score X y₀ lam₀ b₀) a ∪ large (correlation X r) (a * lam₀) := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hj₁, hj₀⟩
    rcases Finset.mem_union.mp (support_change_enter hlam₀ hlam hb₁ hj₁) with ih | ih
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ih, hj₀⟩)
    · exact Finset.mem_union_right _ ih
  have h := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have h₂ : ((large (correlation X r) (a * lam₀)).card : ℝ) ≤
    (M * ‖r‖)^2 / (a * lam₀)^2 :=
      (le_div_iff₀ (sq_pos_of_pos (mul_pos ha hlam₀))).2
        (B1_correlation_count X M hop r (mul_nonneg ha.le hlam₀.le))
  have h₃ : ((support b₁ \ support b₀).card : ℝ) ≤
      (inactiveNear b₀ (score X y₀ lam₀ b₀) a).card +
        (large (correlation X r) (a * lam₀)).card := by exact_mod_cast h
  linarith

/-- The variational inequality for the residual projection, here obtained directly from KKT. -/
theorem residual_variational {n p : ℕ} {X : Design n p} {y r : E n} {b : E p}
    {lam : ℝ} (hlam : 0 < lam) (hb : KKT X y lam b)
    (hr : ∀ j, |correlation X r j| ≤ lam) :
    inner ℝ (X.toEuclideanLin b) (r - residual X y b) ≤ 0 := by
  rw [real_inner_comm, ← LinearMap.adjoint_inner_left]
  change inner ℝ (X.toEuclideanLin.adjoint (r - residual X y b)) b ≤ 0
  rw [map_sub, inner_eq]
  apply Finset.sum_nonpos
  intro j _
  change (correlation X r j - correlation X (residual X y b) j) * b j ≤ 0
  rw [← score_identity X y hlam.ne' b]
  change (correlation X r j - lam * score X y lam b j) * b j ≤ 0
  by_cases hj : b j = 0
  · simp [hj]
  rw [sub_mul, mul_assoc, (hb j).2 hj]
  exact sub_nonpos.mpr ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hr j) (abs_nonneg _)))

theorem score_feasible {n p : ℕ} {X : Design n p} {y : E n} {b : E p}
    {lam : ℝ} (hlam : 0 < lam) (hb : KKT X y lam b) (j : Fin p) :
    |correlation X (residual X y b) j| ≤ lam := by
  rw [← score_identity X y hlam.ne' b]
  change |lam * score X y lam b j| ≤ lam
  rw [abs_mul, abs_of_pos hlam]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb j).1 hlam.le

/-- Both the residual and fitted-value maps are nonexpansive (Appendix D, (D.4)). -/
theorem residual_fit_nonexpansive {n p : ℕ} {X : Design n p} {y₀ y₁ : E n} {b₀ b₁ : E p}
    {lam : ℝ} (hlam : 0 < lam) (h₀ : KKT X y₀ lam b₀) (h₁ : KKT X y₁ lam b₁) :
    ‖residual X y₁ b₁ - residual X y₀ b₀‖ ≤ ‖y₁ - y₀‖ ∧
    ‖X.toEuclideanLin (b₁ - b₀)‖ ≤ ‖y₁ - y₀‖ := by
  let r := residual X y₁ b₁ - residual X y₀ b₀
  let f := X.toEuclideanLin (b₁ - b₀)
  have h := residual_variational hlam h₀ (score_feasible hlam h₁)
  have h' := residual_variational hlam h₁ (score_feasible hlam h₀)
  have horth : 0 ≤ inner ℝ f r := by
    dsimp [f, r]
    rw [show residual X y₀ b₀ - residual X y₁ b₁ =
      -(residual X y₁ b₁ - residual X y₀ b₀) from (neg_sub _ _).symm, inner_neg_right] at h'
    rw [map_sub, inner_sub_left]
    linarith
  have hy : y₁ - y₀ = f + r := by
    dsimp [f, r, residual]
    rw [map_sub]
    abel
  rw [hy]
  have hs := norm_add_sq_real f r
  constructor <;> nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖r‖, norm_nonneg (f + r),
    norm_nonneg f, norm_nonneg r]


/-- Canonical finite product experiment for Section 2.1. The design has Gaussian
entries of variance 1/n, the coefficients have common marginal prior, and the
noise has independent N(0, σ²) coordinates. -/
local instance designMeasurableSpace (n p : ℕ) : MeasurableSpace (Design n p) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin p → ℝ))

abbrev Sample (n p : ℕ) := Design n p × ((Fin p → ℝ) × (Fin n → ℝ))

def sampleLaw (n p : ℕ) (prior : Measure ℝ) (σ : ℝ) : Measure (Sample n p) :=
  (Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin p => gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)).prod
    ((Measure.pi fun _ : Fin p => prior).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 (⟨σ^2, sq_nonneg _⟩ : ℝ≥0)))

def coefficients {n p : ℕ} (s : Sample n p) : E p := WithLp.toLp 2 s.2.1

def response {n p : ℕ} (s : Sample n p) : E n :=
  s.1.toEuclideanLin (coefficients s) + WithLp.toLp 2 s.2.2

/-- Convergence to one in outer probability, using the measure of the failure set.
This form permits simultaneous quantification over real penalties. -/
def HighProb {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    (P : ∀ i, Ω i → Prop) : Prop :=
  Tendsto (fun i => μ i {ω | ¬ P i ω}) atTop (𝓝 0)

theorem highProb_mono {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {P Q : ∀ i, Ω i → Prop}
    (h : HighProb μ P) (hPQ : ∀ᶠ i in atTop, ∀ ω, P i ω → Q i ω) :
    HighProb μ Q := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => zero_le _
  filter_upwards [hPQ] with i hi
  exact measure_mono fun ω hω hp => hω (hi ω hp)

theorem highProb_and {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {P Q : ∀ i, Ω i → Prop}
    (h : HighProb μ P) (h' : HighProb μ Q) :
    HighProb μ (fun i ω => P i ω ∧ Q i ω) := by
  have hsum : Tendsto (fun i => μ i {ω | ¬ P i ω} + μ i {ω | ¬ Q i ω}) atTop (𝓝 0) := by
    simpa using h.add h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Eventually.of_forall fun _ => zero_le _
  apply Eventually.of_forall
  intro i
  have heq : {ω | ¬ (P i ω ∧ Q i ω)} = {ω | ¬ P i ω} ∪ {ω | ¬ Q i ω} := by
    ext ω
    classical
    change ¬ (P i ω ∧ Q i ω) ↔ ¬ P i ω ∨ ¬ Q i ω
    tauto
  rw [heq]
  exact measure_union_le _ _

theorem highProb_all_finite {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {ι : Type*} (S : Finset ι) (P : ι → ∀ i, Ω i → Prop)
    (h : ∀ j ∈ S, HighProb μ (P j)) :
    HighProb μ (fun i ω => ∀ j ∈ S, P j i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [HighProb]
  | insert j S hj ih =>
    have hj' := h j (Finset.mem_insert_self _ _)
    have hS := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    apply highProb_mono (highProb_and hj' hS)
    refine Eventually.of_forall fun i ω ⟨h₁, h₂⟩ k hk => ?_
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact h₁
    · exact h₂ _ hk

/-- The large-penalty step of Appendix D following the KKT estimate of D.1. -/
theorem D1 {n p : ℕ → ℕ} {prior : Measure ℝ} {σ : ℝ}
    {M Y : ℝ} (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hp : ∀ᶠ i in atTop, 0 < p i)
    (h : HighProb (fun i => sampleLaw (n i) (p i) prior σ) (fun i s =>
      (∀ u, ‖correlation s.1 u‖ ≤ M * ‖u‖) ∧ ‖response s‖ ≤ Y * Real.sqrt (p i))) :
    ∀ c : ℝ, 0 < c → ∃ L : ℝ, 0 < L ∧
    HighProb (fun i => sampleLaw (n i) (p i) prior σ) (fun i s =>
      ∀ lam > L, ∀ b, KKT s.1 (response s) lam b → ((support b).card : ℝ) / p i ≤ c) := by
  intro c hc
  let L := M * Y / Real.sqrt c + 1
  have hL : 0 < L := by
    dsimp [L]
    positivity
  refine ⟨L, hL, highProb_mono h ?_⟩
  filter_upwards [hp] with i hi s ⟨hop, hy⟩ lam hlam b hb
  have hlam' := hL.trans hlam
  have hpi : (0 : ℝ) < p i := by exact_mod_cast hi
  have hc' := Real.sqrt_pos.2 hc
  have himp : M * Y ≤ lam * Real.sqrt c := by
    have hle : M * Y / Real.sqrt c ≤ lam := by
      have h := hlam.le
      dsimp [L] at h
      linarith
    exact (div_le_iff₀ hc').mp hle
  have he := D1_support_energy hM hop hlam' hb
  have hy' := pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg (response s)))
    (mul_le_mul_of_nonneg_left hy hM) 2
  have h₁ := pow_le_pow_left₀ (mul_nonneg hM hY) himp 2
  have h₂ := mul_le_mul_of_nonneg_right h₁ hpi.le
  rw [show M * (Y * Real.sqrt (p i)) = (M * Y) * Real.sqrt (p i) by ring] at hy'
  rw [mul_pow (M * Y), Real.sq_sqrt hpi.le] at hy'
  rw [mul_pow lam, Real.sq_sqrt hc.le] at h₂
  apply (div_le_iff₀ hpi).2
  apply (le_of_mul_le_mul_right · (show 0 < lam^2 by positivity))
  nlinarith only [he, hy', h₂]


def gaussian : Measure ℝ := gaussianReal 0 1

def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

def Phi (x : ℝ) : ℝ := ∫ t in Iic x, phi t

def nullTail (a : ℝ) : ℝ := 2 * Phi (-a)

def nullRisk (a : ℝ) : ℝ := (1 + a^2) * nullTail a - 2 * a * phi a

def upperRisk (a : ℝ) : ℝ := 1 + a^2

/-- State evolution selection probability for a standardized signal of size t. -/
def selectProb (a t : ℝ) : ℝ := Phi (t - a) + Phi (-t - a)

/-- Scalar risk for a standardized signal in the AMP channel. The Gaussian
tail terms come from integration over the two active half-lines. -/
def scalarRisk (a t : ℝ) : ℝ :=
  t^2 * (1 - selectProb a t) + (1 + a^2) * selectProb a t -
    (t + a) * phi (t - a) + (t - a) * phi (-t - a)

def Soft (a x : ℝ) : ℝ := max 0 (x - a) - max 0 (-x - a)

def selected (prior : Measure ℝ) (a τ : ℝ) : ℝ :=
  ∫ x, selectProb a (x / τ) ∂prior

def ampRisk (prior : Measure ℝ) (a τ : ℝ) : ℝ :=
  ∫ x, scalarRisk a (x / τ) ∂prior

def State (prior : Measure ℝ) (δ σ lam a τ : ℝ) : Prop :=
  0 < a ∧ 0 < τ ∧ τ^2 = σ^2 + τ^2 / δ * ampRisk prior a τ ∧
    lam = (1 - selected prior a τ / δ) * a * τ

def nonzeroPower (prior : Measure ℝ) (ε a τ : ℝ) : ℝ :=
  (∫ x in ({0} : Set ℝ)ᶜ, selectProb a (x / τ) ∂prior) / ε

def priorMoment (prior : Measure ℝ) : Prop := Integrable (fun x => x^2) prior

def WorkingDimensions (n p : ℕ → ℕ) (δ : ℝ) : Prop :=
  (∀ i, 0 < n i ∧ 0 < p i) ∧ Tendsto p atTop atTop ∧ Tendsto n atTop atTop ∧
    Tendsto (fun i => (n i : ℝ) / (p i : ℝ)) atTop (𝓝 δ)

def Eq24 (δ ε u a : ℝ) : Prop :=
  ((1 - ε) * nullRisk a + ε * upperRisk a - δ) /
    (ε * (upperRisk a - nullRisk a)) = (1 - u) / (1 - nullTail a)

def largestRoot (δ ε u a : ℝ) : Prop :=
  (0 < a ∧ Eq24 δ ε u a) ∧ ∀ t, 0 < t → Eq24 δ ε u t → t ≤ a

def qStar (δ ε u : ℝ) : ℝ := by
  classical
  exact if u = 0 then 0 else
    if h : ∃ a, largestRoot δ ε u a then
      (1 - ε) * nullTail h.choose / ((1 - ε) * nullTail h.choose + ε * u)
    else 0

theorem qStar_zero (δ ε : ℝ) : qStar δ ε 0 = 0 := by simp [qStar]

theorem qStar_eq {δ ε u a : ℝ} (hu : u ≠ 0) (h : largestRoot δ ε u a) :
    qStar δ ε u = (1 - ε) * nullTail a / ((1 - ε) * nullTail a + ε * u) := by
  classical
  unfold qStar
  rw [if_neg hu, dif_pos (show ∃ a, largestRoot δ ε u a from ⟨a, h⟩)]
  have h' := (show ∃ a, largestRoot δ ε u a from ⟨a, h⟩).choose_spec
  have heq := le_antisymm (h.2 _ h'.1.1 h'.1.2) (h'.2 _ h.1.1 h.1.2)
  simp only [heq]

theorem phi_def (x : ℝ) :
    phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2 / 2) := by
  simp [phi, gaussianPDFReal]

theorem phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem phi_even (x : ℝ) : phi (-x) = phi x := by simp [phi_def]

theorem integrable_phi : Integrable phi := integrable_gaussianPDFReal 0 1

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert h using 1
  · funext t
    rw [phi_def]
    rfl
  · rw [phi_def]
    dsimp
    ring

theorem cont_phi : Continuous phi := continuous_iff_continuousAt.2 fun x =>
  (hasDerivAt_phi x).continuousAt


theorem Phi_sub (a b : ℝ) :
    Phi b - Phi a = ∫ t in a..b, phi t :=
  intervalIntegral.integral_Iic_sub_Iic integrable_phi.integrableOn integrable_phi.integrableOn

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h := (intervalIntegral.integral_hasDerivAt_right
      (a := 0) (b := x) integrable_phi.intervalIntegrable
      cont_phi.stronglyMeasurable.stronglyMeasurableAtFilter cont_phi.continuousAt).add_const (Phi 0)
  convert h using 1
  funext t
  rw [← Phi_sub]
  ring

theorem cont_Phi : Continuous Phi := continuous_iff_continuousAt.2 fun x =>
  (hasDerivAt_Phi x).continuousAt

theorem mono_Phi : StrictMono Phi := by
  apply strictMono_of_deriv_pos fun x => ?_
  rw [(hasDerivAt_Phi x).deriv]
  exact phi_pos x

theorem Phi_symm (a : ℝ) : Phi a + Phi (-a) = 1 := by
  have h := integral_add_compl (s := Iic a) measurableSet_Iic integrable_phi
  rw [show (Iic a)ᶜ = Ioi a by simp] at h
  have ht : (∫ x in Ioi a, phi x) = Phi (-a) := by
    rw [Phi, ← integral_comp_neg_Ioi (f := phi) a]
    simp only [phi_even]
  rw [ht, show ∫ x, phi x = 1 from integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  exact h

theorem Phi_pos (x : ℝ) : 0 < Phi x := by
  have h : 0 ≤ Phi (x - 1) := integral_nonneg fun x => (phi_pos x).le
  exact h.trans_lt (mono_Phi (by linarith : x - 1 < x))

theorem nullTail_pos (a : ℝ) : 0 < nullTail a := by
  exact mul_pos (by norm_num) (Phi_pos _)

theorem nullTail_lt_one {a : ℝ} (ha : 0 < a) : nullTail a < 1 := by
  have h := Phi_symm 0
  have h' := mono_Phi (show -a < 0 by linarith)
  simp only [neg_zero] at h
  unfold nullTail
  linarith

theorem nullTail_anti : StrictAnti nullTail := by
  intro a b h
  unfold nullTail
  have hr := mono_Phi (neg_lt_neg h)
  linarith

theorem cont_nullTail : Continuous nullTail := continuous_const.mul (cont_Phi.comp continuous_neg)

theorem hasDerivAt_selectProb (a t : ℝ) :
    HasDerivAt (selectProb a) (phi (t - a) - phi (-t - a)) t := by
  have h₁ := (hasDerivAt_Phi (t - a)).comp t ((hasDerivAt_id t).sub_const a)
  have h₂ := (hasDerivAt_Phi (-t - a)).comp t ((hasDerivAt_id t).neg.sub_const a)
  simpa [selectProb, Function.comp_def, sub_eq_add_neg] using h₁.add h₂

theorem selectProb_even (a t : ℝ) : selectProb a (-t) = selectProb a t := by
  simp [selectProb, add_comm]

theorem selectProb_zero (a : ℝ) : selectProb a 0 = nullTail a := by
  simp [selectProb, nullTail, two_mul]

theorem selectProb_lt_one {a : ℝ} (ha : 0 < a) (t : ℝ) : selectProb a t < 1 := by
  have h := Phi_symm (t - a)
  have h' := mono_Phi (show -t - a < -(t - a) by linarith)
  unfold selectProb
  linarith

theorem selectProb_deriv_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    0 < phi (t - a) - phi (-t - a) := by
  rw [sub_pos, phi_def, phi_def]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply Real.exp_lt_exp.mpr
  nlinarith [mul_pos ha ht]

theorem selectProb_strictMonoOn {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (selectProb a) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (continuous_iff_continuousAt.2 fun t => (hasDerivAt_selectProb a t).continuousAt).continuousOn
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_selectProb a t).deriv]
  exact selectProb_deriv_pos ha ht

theorem nullTail_le_selectProb {a : ℝ} (ha : 0 < a) (t : ℝ) :
    nullTail a ≤ selectProb a t := by
  rw [← selectProb_zero]
  have hm := (selectProb_strictMonoOn ha).monotoneOn
  by_cases ht : 0 ≤ t
  · exact hm (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  · rw [← selectProb_even a t]
    have hnt : 0 ≤ -t := by linarith only [lt_of_not_ge ht]
    exact hm (show (0 : ℝ) ∈ Ici 0 by simp) hnt hnt

theorem scalarRisk_even (a t : ℝ) : scalarRisk a (-t) = scalarRisk a t := by
  simp only [scalarRisk, selectProb_even, neg_sq, neg_neg]
  ring

theorem scalarRisk_zero (a : ℝ) : scalarRisk a 0 = nullRisk a := by
  simp [scalarRisk, selectProb_zero, nullRisk, phi_even]
  ring

theorem hasDerivAt_scalarRisk (a t : ℝ) :
    HasDerivAt (scalarRisk a) (2 * t * (1 - selectProb a t)) t := by
  have ht := hasDerivAt_id t
  have hs := hasDerivAt_selectProb a t
  have h₁ := (ht.pow 2).mul ((hasDerivAt_const t 1).sub hs)
  have h₂ := hs.const_mul (1 + a^2)
  have h₃ := (ht.add_const a).mul
    ((hasDerivAt_phi (t - a)).comp t (ht.sub_const a))
  have h₄ := (ht.sub_const a).mul
    ((hasDerivAt_phi (-t - a)).comp t (ht.neg.sub_const a))
  convert ((h₁.add h₂).sub h₃).add h₄ using 1
  dsimp
  ring


theorem hasDerivAt_nullTail (a : ℝ) : HasDerivAt nullTail (-2 * phi a) a := by
  have h := ((hasDerivAt_Phi (-a)).comp a (hasDerivAt_neg a)).const_mul 2
  convert h using 1
  rw [phi_even]
  ring

theorem cont_nullRisk : Continuous nullRisk := by
  unfold nullRisk
  exact
    ((continuous_const.add (continuous_id.pow 2)).mul cont_nullTail).sub
      ((continuous_const.mul continuous_id).mul cont_phi)

theorem hasDerivAt_nullRisk (a : ℝ) :
    HasDerivAt nullRisk (2 * a * nullTail a - 4 * phi a) a := by
  have ha := hasDerivAt_id a
  have hp := hasDerivAt_phi a
  have ht := hasDerivAt_nullTail a
  convert (((ha.pow 2).const_add 1).mul ht).sub ((ha.const_mul 2).mul hp) using 1
  dsimp
  ring

theorem hasDerivAt_nullRisk' (a : ℝ) :
    HasDerivAt (fun t => 2 * t * nullTail t - 4 * phi t) (2 * nullTail a) a := by
  convert (((hasDerivAt_id a).const_mul 2).mul (hasDerivAt_nullTail a)).sub
    ((hasDerivAt_phi a).const_mul 4) using 1
  dsimp
  ring

theorem cont_upperRisk : Continuous upperRisk := by
  unfold upperRisk
  fun_prop

theorem mixed_risk_strictConvex {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictConvexOn ℝ univ (fun a => (1 - s) * nullRisk a + s * upperRisk a) := by
  have hd (a : ℝ) : HasDerivAt (fun a => (1 - s) * nullRisk a + s * upperRisk a)
      ((1 - s) * (2 * a * nullTail a - 4 * phi a) + s * (2 * a)) a := by
    have h := ((hasDerivAt_nullRisk a).const_mul (1 - s)).add
      ((((hasDerivAt_id a).pow 2).const_add 1).const_mul s)
    convert h using 1
    simp
  apply strictConvexOn_of_deriv2_pos convex_univ
  · exact ((continuous_const.mul cont_nullRisk).add (continuous_const.mul cont_upperRisk)).continuousOn
  intro a _
  have he (t : ℝ) : deriv (fun a => (1 - s) * nullRisk a + s * upperRisk a) t =
      (1 - s) * (2 * t * nullTail t - 4 * phi t) + s * (2 * t) := (hd t).deriv
  change 0 < deriv (deriv (fun a => (1 - s) * nullRisk a + s * upperRisk a)) a
  rw [funext he]
  rw [show deriv (fun t => (1 - s) * (2 * t * nullTail t - 4 * phi t) + s * (2 * t)) a =
      (1 - s) * (2 * nullTail a) + s * 2 by
    simpa using (((hasDerivAt_nullRisk' a).const_mul (1 - s)).add
      ((hasDerivAt_id a).const_mul 2 |>.const_mul s)).deriv]
  rcases lt_or_eq_of_le hs.2 with hlt | heq
  · have hpos := mul_pos (sub_pos.mpr hlt) (mul_pos (by norm_num : (0 : ℝ) < 2) (nullTail_pos a))
    linarith [mul_nonneg hs.1 (by norm_num : (0 : ℝ) ≤ 2)]
  · simp [heq]

theorem Eq24_iff_risk {δ ε u a : ℝ} (he : 0 < ε) (ha : 0 < a) :
    Eq24 δ ε u a ↔ nullRisk a +
      (ε * (u - nullTail a) / (1 - nullTail a)) * (upperRisk a - nullRisk a) = δ := by
  have hA : 0 < 1 - nullTail a := sub_pos.mpr (nullTail_lt_one ha)
  have hD : 0 < upperRisk a - nullRisk a := by
    unfold upperRisk nullRisk
    have h := mul_pos (show 0 < 1 + a^2 by positivity) hA
    nlinarith [mul_pos ha (phi_pos a)]
  unfold Eq24
  rw [div_eq_div_iff (mul_ne_zero he.ne' hD.ne') hA.ne']
  constructor <;> intro h
  ·
    field_simp [hA.ne']
    nlinarith
  · field_simp [hA.ne'] at h
    nlinarith


def mixRisk (s a : ℝ) : ℝ := (1 - s) * nullRisk a + s * upperRisk a

def mixSelection (s a : ℝ) : ℝ := (1 - s) * nullTail a + s

theorem mixRisk_deriv (s a : ℝ) :
    HasDerivAt (mixRisk s) ((1 - s) * (2 * a * nullTail a - 4 * phi a) + s * (2 * a)) a := by
  simpa [mixRisk, upperRisk, show 2 - 1 = (1 : ℕ) by decide] using
    (((hasDerivAt_nullRisk a).const_mul (1 - s)).add
      ((((hasDerivAt_id a).pow 2).const_add 1).const_mul s))

/-- The tangency identity connecting the phase-transition risk and selection equations. -/
theorem mixRisk_sub_selection (s a : ℝ) :
    mixRisk s a - mixSelection s a = a * deriv (mixRisk s) a / 2 := by
  rw [(mixRisk_deriv s a).deriv]
  unfold mixRisk mixSelection nullRisk upperRisk
  ring

theorem frac_mono {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    x / (x + c) ≤ y / (y + c) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_le_mul_of_nonneg_right hxy hc.le]

theorem frac_strictMono {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x < y) :
    x / (x + c) < y / (y + c) := by
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_lt_mul_of_pos_right hxy hc]

/-- The algebra in (C.3) and (C.4).  The coefficient ζ is the weight of
the infinitely strong component of the conditional signal distribution. -/
def weakStrongPower (ζ a : ℝ) : ℝ := (1 - ζ) * nullTail a + ζ

theorem weakStrongPower_range {ζ a : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    weakStrongPower ζ a ∈ Ioo (nullTail a) 1 := by
  unfold weakStrongPower
  have hp := nullTail_lt_one ha
  constructor
  · nlinarith [mul_pos hζ.1 (sub_pos.mpr hp)]
  · nlinarith [mul_pos (sub_pos.mpr hζ.2) (sub_pos.mpr hp)]

theorem weakStrong_selection (ε ζ a : ℝ) :
    (1 - ε) * nullTail a + ε * weakStrongPower ζ a = mixSelection (ε * ζ) a := by
  unfold weakStrongPower mixSelection
  ring

/-- Upper power bound in the above-transition case of Lemma C.2,
from the calibration constraint and the maximum feasible strong mass. -/
theorem C2_power_bound {δ ε εstar ζ a : ℝ}
    (hδ : δ < 1) (hε : 0 < ε) (hε' : ε < 1)
    (_hstar : 0 ≤ εstar) (hstare : εstar < ε)
    (_hζ : 0 ≤ ζ) (hζ' : ε * ζ ≤ εstar)
    (hsel : mixSelection (ε * ζ) a < δ) :
    weakStrongPower ζ a < 1 - (1 - δ) * (ε - εstar) / (ε * (1 - εstar)) := by
  have hsz : ε * ζ < ε := hζ'.trans_lt hstare
  have hz : ζ < 1 := by
    by_contra! hz
    nlinarith [mul_le_mul_of_nonneg_left hz hε.le]
  have hden : 0 < 1 - ε * ζ := by linarith
  have hdstar : 0 < 1 - εstar := by linarith
  have hsel' : nullTail a < (δ - ε * ζ) / (1 - ε * ζ) := by
    apply (lt_div_iff₀ hden).2
    unfold mixSelection at hsel
    linarith
  have hb := mul_lt_mul_of_pos_left hsel' (sub_pos.mpr hz)
  have hu : weakStrongPower ζ a <
      1 - (1 - δ) * (1 - ζ) / (1 - ε * ζ) := by
    unfold weakStrongPower
    have heq : (1 - ζ) * ((δ - ε * ζ) / (1 - ε * ζ)) + ζ =
        1 - (1 - δ) * (1 - ζ) / (1 - ε * ζ) := by
      field_simp [(show 1 - ζ * ε ≠ 0 by simpa [mul_comm] using hden.ne')]
      ring
    rw [← heq]
    linarith
  apply hu.trans_le
  rw [sub_le_sub_iff_left]
  apply (div_le_div_iff₀ (mul_pos hε hdstar) hden).2
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hζ')
    (sub_nonneg.mpr hε'.le)) (sub_nonneg.mpr hδ.le)]

/-- Fixed-power comparison in Lemma C.3, using the largest root specified in
(2.4). This implication uses the sign of the residual past that root. -/
theorem C3_fixed_power {δ ε u a t : ℝ} (he : ε ∈ Ioo (0 : ℝ) 1)
    (hu : 0 < u) (ha : 0 < a) (ht : largestRoot δ ε u t)
    (hpos : ∀ z > t, δ <
      nullRisk z + (ε * (u - nullTail z) / (1 - nullTail z)) * (upperRisk z - nullRisk z))
    (hrisk : nullRisk a + (ε * (u - nullTail a) / (1 - nullTail a)) *
      (upperRisk a - nullRisk a) < δ) :
    qStar δ ε u < (1 - ε) * nullTail a / ((1 - ε) * nullTail a + ε * u) := by
  have hat : a < t := by
    rcases lt_trichotomy a t with h | rfl | h
    · exact h
    · exact False.elim ((lt_irrefl δ) ((Eq24_iff_risk he.1 ha).mp ht.1.2 ▸ hrisk))
    · exact False.elim ((lt_irrefl δ) ((hpos a h).trans hrisk))
  rw [qStar_eq hu.ne' ht]
  apply frac_strictMono (mul_pos he.1 hu)
  · exact mul_nonneg (sub_nonneg.mpr he.2.le) (nullTail_pos t).le
  · exact mul_lt_mul_of_pos_left (nullTail_anti hat) (sub_pos.mpr he.2)

open Real

def bell (u : ℝ) : ℝ := exp (-u^2 / 2)
def hyper (t u : ℝ) : ℝ := cosh (t * u)

theorem continuous_bell : Continuous bell := by unfold bell; fun_prop

theorem continuous_hyper (t : ℝ) : Continuous (hyper t) := by unfold hyper; fun_prop

theorem bell_strictAnti : StrictAntiOn bell (Ici 0) := by
  intro u hu v hv huv
  unfold bell
  apply exp_lt_exp.mpr
  have hu' : 0 ≤ u := hu
  nlinarith [mul_pos (show 0 < v + u by linarith) (sub_pos.mpr huv)]

theorem hyper_ratio_strictMono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    StrictMonoOn (fun u => hyper t u / hyper s u) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact ((continuous_hyper t).div (continuous_hyper s) fun u => (cosh_pos _).ne').continuousOn
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  have hd (k : ℝ) : HasDerivAt (hyper k) (sinh (k * u) * k) u := by
    simpa [hyper, Function.comp_def] using
      (hasDerivAt_cosh (k * u)).comp u ((hasDerivAt_id u).const_mul k)
  change 0 < deriv (hyper t / hyper s) u
  rw [((hd t).div (hd s) (cosh_pos (s * u)).ne').deriv]
  apply div_pos _ (sq_pos_of_pos (cosh_pos (s * u)))
  unfold hyper
  have h := mul_pos (mul_pos (sub_pos.mpr hst) (sinh_pos_iff.mpr (mul_pos (hs.trans_lt hst) hu)))
    (cosh_pos (s * u))
  have h' := mul_nonneg hs (sinh_nonneg_iff.mpr (by nlinarith [mul_pos (sub_pos.mpr hst) hu] :
    0 ≤ t * u - s * u))
  rw [sinh_sub] at h'
  nlinarith only [h, h']

theorem C1_cosh_product {s t u v : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hu : 0 ≤ u) (huv : u < v) :
    hyper t u * hyper s v < hyper t v * hyper s u :=
  (div_lt_div_iff₀ (cosh_pos _) (cosh_pos _)).mp
    (hyper_ratio_strictMono hs hst (by exact hu) (by exact hu.trans huv.le) huv)

def coshAverage (a t : ℝ) : ℝ :=
  (∫ u in 0..a, bell u * hyper t u) / (∫ u in 0..a, hyper t u)

theorem coshIntegral_pos {a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 < ∫ u in 0..a, hyper t u := by
  apply intervalIntegral.integral_pos ha (continuous_hyper t).continuousOn
  · intro u _
    exact (cosh_pos _).le
  · exact ⟨0, ⟨le_rfl, ha.le⟩, cosh_pos _⟩

/-- Symmetrization of the numerator in the cosh-weighted average in C.1. -/
theorem C1_cosh_average {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hst : s < t) :
    coshAverage a t < coshAverage a s := by
  let I := Icc (0 : ℝ) a
  let μ : Measure ℝ := volume.restrict I
  have hIc : IsCompact I := isCompact_Icc
  let W := fun k u => bell u * hyper k u
  have hW (k : ℝ) : Integrable (W k) μ :=
    (continuous_bell.mul (continuous_hyper k)).continuousOn.integrableOn_compact hIc
  have hK (k : ℝ) : Integrable (hyper k) μ :=
    (continuous_hyper k).continuousOn.integrableOn_compact hIc
  let F := fun z : ℝ × ℝ => W s z.1 * hyper t z.2 - W t z.1 * hyper s z.2
  let G := fun z : ℝ × ℝ => F z + F z.swap
  have hF : Integrable F (μ.prod μ) :=
    ((hW s).mul_prod (hK t)).sub ((hW t).mul_prod (hK s))
  have hG : Integrable G (μ.prod μ) := hF.add hF.swap
  have hfactor (u v : ℝ) : G (u, v) =
      (bell u - bell v) * (hyper s u * hyper t v - hyper t u * hyper s v) := by
    dsimp [G, F, W]
    ring
  have hpos (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) :
      0 < G (u, v) := by
    rw [hfactor]
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact mul_pos (sub_pos.mpr (bell_strictAnti hu.1 hv.1 huv))
        (sub_pos.mpr (by simpa [mul_comm] using C1_cosh_product hs hst hu.1 huv))
    · apply mul_pos_of_neg_of_neg
      · exact sub_neg.mpr (bell_strictAnti hv.1 hu.1 hvu)
      · exact sub_neg.mpr (by simpa [mul_comm] using C1_cosh_product hs hst hv.1 hvu)
  have hnonneg : 0 ≤ᵐ[μ.prod μ] G := by
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
      (Eventually.of_forall fun z hz => ?_)
    rcases z with ⟨u, v⟩
    by_cases he : u = v
    · subst v
      simp [hfactor]
    · exact (hpos _ _ hz.1 hz.2 he).le
  have hrect : Ioo 0 (a / 2) ×ˢ Ioo (a / 2) a ⊆ Function.support G := by
    intro z hz
    have h₀ : z.1 ∈ I := ⟨hz.1.1.le, by linarith [hz.1.2]⟩
    have h₁ : z.2 ∈ I := ⟨by linarith [hz.2.1], hz.2.2.le⟩
    exact (hpos _ _ h₀ h₁ (hz.1.2.trans hz.2.1).ne).ne'
  have hm (b c : ℝ) (hb : 0 ≤ b) (hc : c ≤ a) (hbc : b < c) :
      μ (Ioo b c) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr]
    · simpa [Real.volume_Ioo] using hbc
    · intro x hx
      exact ⟨hb.trans hx.1.le, hx.2.le.trans hc⟩
  have hstrict : 0 < ∫ z, G z ∂μ.prod μ := by
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg hG).2
    refine lt_of_lt_of_le ?_ (measure_mono hrect)
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.2 (mul_ne_zero (hm _ _ le_rfl (by linarith) (by linarith))
      (hm _ _ (by linarith) le_rfl (by linarith)))
  have heq : (∫ z, G z ∂μ.prod μ) = 2 * ∫ z, F z ∂μ.prod μ := by
    change (∫ z, F z + (F ∘ Prod.swap) z ∂μ.prod μ) = _
    rw [integral_add hF hF.swap]
    rw [show (∫ z, (F ∘ Prod.swap) z ∂μ.prod μ) = (∫ z, F z ∂μ.prod μ) from
      integral_prod_swap F]
    ring
  rw [heq, show (∫ z, F z ∂μ.prod μ) =
      (∫ u, W s u ∂μ) * (∫ u, hyper t u ∂μ) -
        (∫ u, W t u ∂μ) * (∫ u, hyper s u ∂μ) by
    unfold F
    rw [integral_sub ((hW s).mul_prod (hK t)) ((hW t).mul_prod (hK s)),
      integral_prod_mul, integral_prod_mul]] at hstrict
  unfold coshAverage
  apply (div_lt_div_iff₀ (coshIntegral_pos ha t) (coshIntegral_pos ha s)).2
  simp only [intervalIntegral.integral_of_le ha.le]
  simp only [μ, I, integral_Icc_eq_integral_Ioc] at hstrict
  linarith

theorem C1_cosh_slope {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (2 * t * (1 - selectProb a t)) / (phi (t - a) - phi (-t - a)) =
      2 * exp (a^2 / 2) * coshAverage a t := by
  have hbase : 1 - selectProb a t = ∫ u in -a..a, phi (u - t) := by
    rw [intervalIntegral.integral_comp_sub_right, ← Phi_sub]
    unfold selectProb
    have h := Phi_symm (t - a)
    rw [show a - t = -(t - a) by ring, show -a - t = -t - a by ring]
    linarith
  have hsplit : (∫ u in -a..a, phi (u - t)) =
      ∫ u in 0..a, phi (u - t) + phi (-u - t) := by
    have hc : Continuous fun u => phi (u - t) := cont_phi.comp (by fun_prop)
    have hc' : Continuous fun u => phi (-u - t) := cont_phi.comp (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),
      intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := a) (fun u => phi (u - t))
    rw [neg_zero] at h
    rw [h, add_comm]
  let C := (sqrt (2 * π))⁻¹
  have hkernel (u : ℝ) : phi (u - t) + phi (-u - t) =
      (2 * C * exp (-t^2 / 2)) * (bell u * hyper t u) := by
    have he₁ : -(u - t)^2 / 2 = -t^2 / 2 + -u^2 / 2 + t*u := by ring
    have he₂ : -(-u - t)^2 / 2 = -t^2 / 2 + -u^2 / 2 + -(t*u) := by ring
    simp only [phi_def, he₁, he₂, exp_add, bell, hyper, cosh_eq, C]
    ring
  have hden : phi (t - a) - phi (-t - a) =
      (2 * C * exp (-t^2 / 2) * exp (-a^2 / 2)) * sinh (t*a) := by
    have he₁ : -(t - a)^2 / 2 = -t^2 / 2 + -a^2 / 2 + t*a := by ring
    have he₂ : -(-t - a)^2 / 2 = -t^2 / 2 + -a^2 / 2 + -(t*a) := by ring
    simp only [phi_def, he₁, he₂, exp_add, sinh_eq, C]
    ring
  have hi : (∫ u in 0..a, hyper t u) = sinh (t*a) / t := by
    have h (x : ℝ) : HasDerivAt (fun u => sinh (t*u) / t) (hyper t x) x := by
      convert (((hasDerivAt_sinh (t*x)).comp x ((hasDerivAt_id x).const_mul t)).div_const t) using 1
      simp [hyper, ht.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      ((continuous_hyper t).intervalIntegrable _ _)]
    simp
  rw [hbase, hsplit]
  simp_rw [hkernel, intervalIntegral.integral_const_mul]
  rw [hden, coshAverage, hi]
  have hsp : 0 < sinh (t*a) := sinh_pos_iff.mpr (mul_pos ht ha)
  have hC : 0 < C := by dsimp [C]; positivity
  field_simp [ht.ne', hsp.ne', hC.ne', (exp_pos _).ne']
  rw [mul_assoc, ← exp_add]
  simp

/-- Strictly decreasing secant slopes of the parametric risk-selection graph
of Lemma C.1. -/
theorem C1_secants {a x y z : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) :
    (scalarRisk a z - scalarRisk a y) / (selectProb a z - selectProb a y) <
      (scalarRisk a y - scalarRisk a x) / (selectProb a y - selectProb a x) := by
  let dx := fun t => phi (t-a) - phi (-t-a)
  let dy := fun t => 2 * t * (1 - selectProb a t)
  have hc₁ : Continuous (scalarRisk a) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_scalarRisk a t).continuousAt
  have hc₂ : Continuous (selectProb a) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_selectProb a t).continuousAt
  have hh (l r : ℝ) (hl : 0 ≤ l) (hlr : l < r) : ∃ c ∈ Ioo l r,
      (scalarRisk a r - scalarRisk a l) / (selectProb a r - selectProb a l) =
        2 * exp (a^2 / 2) * coshAverage a c := by
    rcases exists_ratio_hasDerivAt_eq_ratio_slope (scalarRisk a) dy hlr hc₁.continuousOn
      (fun t _ => hasDerivAt_scalarRisk a t) (selectProb a) dx hc₂.continuousOn
      (fun t _ => hasDerivAt_selectProb a t) with ⟨c, hc, heq⟩
    have hcp : 0 < c := hl.trans_lt hc.1
    have hs : 0 < selectProb a r - selectProb a l := sub_pos.2
      (selectProb_strictMonoOn ha (by exact hl) (by exact hl.trans hlr.le) hlr)
    refine ⟨c, hc, ?_⟩
    rw [← C1_cosh_slope ha hcp]
    exact (div_eq_div_iff hs.ne' (selectProb_deriv_pos ha hcp).ne').2 (by linarith)
  obtain ⟨u, hu, hu'⟩ := hh x y hx hxy
  obtain ⟨v, hv, hv'⟩ := hh y z (hx.trans hxy.le) hyz
  rw [hu', hv']
  exact mul_lt_mul_of_pos_left (C1_cosh_average ha (hx.trans hu.1.le) (hu.2.trans hv.1))
    (by positivity)

theorem phi_poly_tendsto (k : ℕ) :
    Tendsto (fun t => t^k * phi t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (by norm_num : 0 < (1 / 2 : ℝ)) (k : ℝ)).mono_left
    (atTop_le_cocompact : (atTop : Filter ℝ) ≤ cocompact ℝ)
  have hc := h.const_mul (sqrt (2 * π))⁻¹
  rw [mul_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [phi_def, abs_of_nonneg ht, Real.rpow_natCast, show -(1 / 2 : ℝ) * t^2 = -t^2 / 2 by ring]
  ring

theorem phi_tendsto : Tendsto phi atTop (𝓝 0) := by
  simpa using phi_poly_tendsto 0

theorem integral_t_phi (a : ℝ) : (∫ t in Ioi a, t * phi t) = phi a := by
  have h : Integrable (fun t => t * phi t) := by
    convert (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).const_mul
      (sqrt (2 * π))⁻¹ using 1
    funext t
    rw [phi_def, show -(1 / 2 : ℝ) * t^2 = -t^2 / 2 by ring]
    ring
  have h' := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (m := (0 : ℝ))
    (f := fun t => -phi t) (fun t _ => by simpa using (hasDerivAt_phi t).neg)
    h.integrableOn (by simpa using phi_tendsto.neg)
  have h0 : (0 : ℝ) - (fun t => -phi t) a = phi a := by dsimp; ring
  exact h'.trans h0

theorem Phi_neg_tail_integral (a : ℝ) : Phi (-a) = ∫ t in Ioi a, phi t := by
  rw [Phi, ← integral_comp_neg_Ioi (f := phi) a]
  simp only [phi_even]

theorem mills_upper {a : ℝ} (ha : 0 < a) : Phi (-a) ≤ phi a / a := by
  apply (le_div_iff₀ ha).2
  rw [Phi_neg_tail_integral, mul_comm, ← integral_const_mul, ← integral_t_phi a]
  apply setIntegral_mono_on
  · exact integrable_phi.integrableOn.const_mul _
  · rw [show (fun x => x * phi x) = fun x =>
        (sqrt (2 * π))⁻¹ * (x * exp (-(1 / 2 : ℝ) * x^2)) by
      ext x; rw [phi_def]; ring_nf]
    exact ((integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).const_mul
      (sqrt (2 * π))⁻¹).integrableOn
  · exact measurableSet_Ioi
  · intro x hx
    exact mul_le_mul_of_nonneg_right hx.le (phi_pos x).le

theorem nullTail_poly_tendsto (k : ℕ) :
    Tendsto (fun a => a^k * nullTail a) atTop (𝓝 0) := by
  have h := (phi_poly_tendsto k).const_mul 2
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact mul_nonneg (pow_nonneg ha _) (nullTail_pos a).le
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  have ha' : 0 < a := by linarith
  have hh := mills_upper ha'
  have he : phi a / a ≤ phi a := (div_le_iff₀ ha').2 (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (phi_pos a).le)
  unfold nullTail
  nlinarith [mul_le_mul_of_nonneg_left (hh.trans he) (pow_nonneg ha'.le k)]

theorem nullTail_tendsto : Tendsto nullTail atTop (𝓝 0) := by
  simpa using nullTail_poly_tendsto 0

theorem nullRisk_tendsto : Tendsto nullRisk atTop (𝓝 0) := by
  have h := (nullTail_tendsto.add (nullTail_poly_tendsto 2)).sub
    ((phi_poly_tendsto 1).const_mul 2)
  convert h using 1
  · funext a
    unfold nullRisk
    ring
  · norm_num

theorem Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (nullTail_tendsto.div_const 2)
  simp only [zero_div, sub_zero] at h
  apply h.congr
  intro a
  have he := Phi_symm a
  unfold nullTail
  linarith

theorem Phi_neg_atTop : Tendsto (fun a => Phi (-a)) atTop (𝓝 0) := by
  simpa [nullTail] using nullTail_tendsto.div_const 2

theorem selectProb_tendsto (a : ℝ) : Tendsto (selectProb a) atTop (𝓝 1) := by
  have h := (Phi_atTop.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).add
    (Phi_neg_atTop.comp (tendsto_atTop_add_const_right atTop a tendsto_id))
  rw [add_zero] at h
  apply h.congr
  intro t
  unfold selectProb
  change Phi (t + -a) + Phi (-(t + a)) = _
  rw [← sub_eq_add_neg, neg_add_rev, add_comm (-a), ← sub_eq_add_neg]

theorem scalarRisk_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (scalarRisk a) atTop (𝓝 (upperRisk a)) := by
  have hshift : ∀ k : ℕ, ∀ c : ℝ, Tendsto (fun t => (t+c)^k * phi (t+c)) atTop (𝓝 0) :=
    fun k c => (phi_poly_tendsto k).comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have htail : Tendsto (fun t => t^2 * (1 - selectProb a t)) atTop (𝓝 0) := by
    have h := (hshift 1 (-a)).const_mul 4
    rw [mul_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (selectProb_lt_one ha t).le)
    filter_upwards [eventually_ge_atTop (max 1 (2*a))] with t ht
    have ht' : a ≤ t / 2 := by linarith [le_trans (le_max_right 1 (2*a)) ht]
    have hta : 0 < t - a := by linarith [le_trans (le_max_left 1 (2*a)) ht]
    have hsel : 1 - selectProb a t ≤ Phi (-(t-a)) := by
      have he := Phi_symm (t-a)
      unfold selectProb
      linarith [Phi_pos (-t-a)]
    have hm := hsel.trans (mills_upper hta)
    have hmul := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
    have hsq : t^2 ≤ 4*(t-a)*(t-a) := by
      nlinarith [mul_nonneg (show 0 ≤ 2*(t-a)+t by linarith) (show 0 ≤ 2*(t-a)-t by linarith)]
    have hle : t^2 * (phi (t-a) / (t-a)) ≤ 4 * ((t-a) * phi (t-a)) := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hta).2
      nlinarith only [mul_le_mul_of_nonneg_right hsq (phi_pos (t-a)).le]
    exact hmul.trans (by simpa [sub_eq_add_neg] using hle)
  have hs₁ : Tendsto (fun t => (t+a) * phi (t-a)) atTop (𝓝 0) := by
    have h := (hshift 1 (-a)).add ((hshift 0 (-a)).const_mul (2*a))
    simp only [pow_zero, pow_one, one_mul, mul_zero, add_zero] at h
    apply h.congr
    intro t
    rw [sub_eq_add_neg]
    ring
  have hs₂ : Tendsto (fun t => (t-a) * phi (-t-a)) atTop (𝓝 0) := by
    have h := (hshift 1 a).sub ((hshift 0 a).const_mul (2*a))
    simp only [pow_zero, pow_one, one_mul, mul_zero, sub_zero] at h
    apply h.congr
    intro t
    rw [show -t - a = -(t + a) by ring, phi_even]
    ring
  simpa [scalarRisk, upperRisk] using
    ((htail.add ((selectProb_tendsto a).const_mul (1+a^2))).sub hs₁).add hs₂

/-- The strict endpoint chord bound obtained from C.1 and the zero and
infinite-signal limits. -/
theorem C1_chord {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) :
    nullRisk a + ((selectProb a t - nullTail a) / (1 - nullTail a)) *
      (upperRisk a - nullRisk a) < scalarRisk a t := by
  wlog htp : 0 < t generalizing t
  · have h := this (neg_ne_zero.mpr ht) (by
      rcases lt_or_gt_of_ne ht with h | h
      · exact neg_pos.mpr h
      · exact False.elim (htp h))
    simpa [selectProb_even, scalarRisk_even] using h
  let S := fun z => (scalarRisk a z - scalarRisk a t) / (selectProb a z - selectProb a t)
  let R := fun _ : ℝ => (scalarRisk a t - scalarRisk a 0) / (selectProb a t - selectProb a 0)
  have hlim : Tendsto S atTop (𝓝 ((upperRisk a - scalarRisk a t) / (1 - selectProb a t))) :=
    ((scalarRisk_limit a ha).sub_const _).div ((selectProb_tendsto a).sub_const _)
      ((sub_pos.mpr (selectProb_lt_one ha t)).ne')
  have hlt : S (t+1) < R (t+1) := C1_secants ha le_rfl htp (by linarith)
  have hle : (upperRisk a - scalarRisk a t) / (1 - selectProb a t) ≤ S (t+1) := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (t+1)] with z hz
    have h₁ : 0 < selectProb a (t+1) - selectProb a t := sub_pos.2
      (selectProb_strictMonoOn ha (by exact htp.le) (by show 0 ≤ t+1; linarith) (by linarith))
    have h₂ : 0 < selectProb a z - selectProb a (t+1) := sub_pos.2
      (selectProb_strictMonoOn ha (by show 0 ≤ t+1; linarith) (by show 0 ≤ z; linarith) hz)
    have h₃ := (div_lt_div_iff₀ h₂ h₁).mp (C1_secants ha htp.le (show t < t+1 by linarith) hz)
    unfold S
    apply (div_le_div_iff₀ (by linarith) h₁).2
    nlinarith only [h₃]
  have h := hle.trans_lt hlt
  dsimp [R] at h
  rw [scalarRisk_zero, selectProb_zero] at h
  have h₁ : 0 < selectProb a t - nullTail a := sub_pos.mpr (by
    rw [← selectProb_zero]
    exact selectProb_strictMonoOn ha (by simp) (by exact htp.le) htp)
  have hx := (div_lt_div_iff₀ (sub_pos.mpr (selectProb_lt_one ha t)) h₁).mp h
  have hA := sub_pos.mpr (nullTail_lt_one ha)
  have hp : (selectProb a t - nullTail a) * (upperRisk a - nullRisk a) <
      (scalarRisk a t - nullRisk a) * (1 - nullTail a) := by nlinarith only [hx]
  have hdiv := (div_lt_iff₀ hA).mpr hp
  have heq : ((selectProb a t - nullTail a) * (upperRisk a - nullRisk a)) /
      (1 - nullTail a) = (selectProb a t - nullTail a) / (1 - nullTail a) *
      (upperRisk a - nullRisk a) := by ring
  rw [heq] at hdiv
  linarith only [hdiv]

theorem nullRisk_zero : nullRisk 0 = 1 := by
  have h := Phi_symm 0
  unfold nullRisk nullTail
  simp only [neg_zero] at *
  linarith

theorem nullRisk_antitone : AntitoneOn nullRisk (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) cont_nullRisk.continuousOn (fun t _ =>
    (hasDerivAt_nullRisk t).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  rw [(hasDerivAt_nullRisk t).deriv]
  have h := (le_div_iff₀ ht).mp (mills_upper ht)
  unfold nullTail
  nlinarith only [h]

theorem riskGap_pos {a : ℝ} (ha : 0 < a) : 0 < upperRisk a - nullRisk a := by
  have h := mul_pos (show 0 < 1 + a^2 by positivity) (sub_pos.mpr (nullTail_lt_one ha))
  unfold upperRisk nullRisk
  nlinarith [mul_pos ha (phi_pos a)]

def branchMass (δ a : ℝ) : ℝ := (δ - nullRisk a) / (upperRisk a - nullRisk a)

def branchPower (δ ε a : ℝ) : ℝ := weakStrongPower (branchMass δ a / ε) a

theorem branchMass_eq {δ a : ℝ} (ha : 0 < a) :
    mixRisk (branchMass δ a) a = δ := by
  unfold mixRisk branchMass
  field_simp [(riskGap_pos ha).ne']
  ring

theorem branchMass_le_iff {δ a s : ℝ} (ha : 0 < a) :
    branchMass δ a ≤ s ↔ δ ≤ mixRisk s a := by
  unfold branchMass mixRisk
  rw [div_le_iff₀ (riskGap_pos ha)]
  constructor <;> intro h <;> nlinarith only [h]

theorem branchMass_lt_iff {δ a s : ℝ} (ha : 0 < a) :
    branchMass δ a < s ↔ δ < mixRisk s a := by
  unfold branchMass mixRisk
  rw [div_lt_iff₀ (riskGap_pos ha)]
  constructor <;> intro h <;> nlinarith only [h]

theorem branchMass_atTop (δ : ℝ) : Tendsto (branchMass δ) atTop (𝓝 0) := by
  have hu : Tendsto upperRisk atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (max 1 (|b| + 1))] with a ha
    unfold upperRisk
    have h₁ := (le_max_left (1 : ℝ) (|b| + 1)).trans ha
    have h₂ := (le_max_right (1 : ℝ) (|b| + 1)).trans ha
    nlinarith [le_abs_self b, mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a-1 by linarith)]
  have hg : Tendsto (fun a => upperRisk a - nullRisk a) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_atTop.1 hu) (b+1), nullRisk_tendsto.eventually_lt_const zero_lt_one]
      with a ha ha'
    linarith
  exact (tendsto_const_nhds.sub nullRisk_tendsto).div_atTop hg

theorem branchPower_atTop (δ ε : ℝ) : Tendsto (branchPower δ ε) atTop (𝓝 0) := by
  let h := (branchMass_atTop δ).div_const ε
  have h' : Tendsto (fun a => branchMass δ a / ε) atTop (𝓝 0) := by simpa using h
  simpa [branchPower, weakStrongPower] using ((tendsto_const_nhds.sub h').mul nullTail_tendsto).add h'

theorem continuousOn_branchMass (δ : ℝ) : ContinuousOn (branchMass δ) (Ioi 0) := by
  apply (continuous_const.sub cont_nullRisk).continuousOn.div
    (cont_upperRisk.sub cont_nullRisk).continuousOn
  exact fun _ ha => (riskGap_pos ha).ne'

theorem continuousOn_branchPower (δ ε : ℝ) : ContinuousOn (branchPower δ ε) (Ioi 0) := by
  unfold branchPower weakStrongPower
  have h := (continuousOn_branchMass δ).div_const ε
  exact ((continuousOn_const.sub h).mul cont_nullTail.continuousOn).add h

theorem mixRisk_atTop {s : ℝ} (hs : 0 < s) : Tendsto (mixRisk s) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 1 ((|b| + |1-s| + 2) / s)),
      (Metric.tendsto_nhds.mp nullRisk_tendsto) 1 zero_lt_one] with a ha hr
  rw [Real.dist_eq, sub_zero, abs_lt] at hr
  have h₁ := (le_max_left (1 : ℝ) ((|b| + |1-s| + 2) / s)).trans ha
  have h₂ := (div_le_iff₀ hs).mp ((le_max_right (1 : ℝ) ((|b| + |1-s| + 2) / s)).trans ha)
  have h₃ := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a - 1 by linarith)
  have h₄ := (le_abs_self (-( (1-s) * nullRisk a))).trans_eq (abs_neg _)
  rw [abs_mul] at h₄
  have h₅ := mul_le_mul_of_nonneg_left ((abs_lt.mpr hr).le) (abs_nonneg (1-s))
  unfold mixRisk upperRisk
  nlinarith [mul_nonneg hs.le h₃, le_abs_self b]

/-- Certificate of the upper root branch. In the truncated regime its
first point is the tangency in (C.5). -/
structure Boundary (δ ε : ℝ) where
  first : ℝ
  mass : ℝ
  first_pos : 0 < first
  mass_pos : 0 < mass
  mass_le : mass ≤ ε
  risk_eq : mixRisk mass first = δ
  right : ∀ a > first, δ < mixRisk mass a
  phase : mass = ε ∨
    (δ < 1 ∧ (∀ a > 0, δ ≤ mixRisk mass a) ∧ mixSelection mass first = δ)

theorem mixRisk_zero (s : ℝ) : mixRisk s 0 = 1 := by
  simp [mixRisk, upperRisk, nullRisk_zero]

theorem mixRisk_cont (s : ℝ) : Continuous (mixRisk s) :=
  (continuous_const.mul cont_nullRisk).add (continuous_const.mul cont_upperRisk)

/-- Existence of the branch on the subcritical side, including the critical case. -/
theorem boundary_of_feasible {δ ε x : ℝ} (he : 0 < ε) (hx : 0 < x)
    (hfeas : mixRisk ε x ≤ δ) : Nonempty (Boundary δ ε) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_atTop.1 (mixRisk_atTop he)) (δ+1))
  let K := Icc x (max x M + 1) ∩ {a | mixRisk ε a ≤ δ}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_Iic.preimage (mixRisk_cont ε))
  have hK : K.Nonempty := ⟨x, ⟨le_rfl, by linarith [le_max_left x M]⟩, hfeas⟩
  obtain ⟨l, hl, hmax⟩ := hc.exists_isMaxOn hK continuousOn_id
  have hright : ∀ a > l, δ < mixRisk ε a := by
    intro a ha
    by_contra! hn
    have hma : a < M := by by_contra! h; linarith [hM a h]
    exact (not_le_of_gt ha) (hmax (show a ∈ K from
      ⟨⟨hl.1.1.trans ha.le, by linarith [le_max_right x M]⟩, hn⟩))
  have heq : mixRisk ε l = δ := by
    apply le_antisymm hl.2
    have hv : ∀ᶠ z in 𝓝[>] l, δ ≤ mixRisk ε z := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi l) (a := l)] with z hz
      exact (hright _ hz).le
    exact ge_of_tendsto ((mixRisk_cont ε).continuousAt.continuousWithinAt.tendsto) hv
  exact ⟨⟨l, ε, hx.trans_le hl.1.1, he, le_rfl, heq, hright, Or.inl rfl⟩⟩


theorem feasible_of_delta_ge_one {δ ε : ℝ} (hd : 1 ≤ δ) (he : ε < 1) :
    ∃ a > 0, mixRisk ε a ≤ δ := by
  let m := (1 - ε) * (2 * 0 * nullTail 0 - 4 * phi 0) + ε * (2 * 0)
  have hm : m < 0 := by
    dsimp [m]
    nlinarith [mul_pos (sub_pos.mpr he) (phi_pos 0)]
  have hh := ((mixRisk_deriv ε 0).tendsto_slope_zero_right).eventually_lt_const hm
  have h : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ (mixRisk ε x - mixRisk ε 0) / x < 0 := by
    filter_upwards [hh, self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with x hx hx'
    exact ⟨hx', by simpa only [zero_add, div_eq_inv_mul, smul_eq_mul] using hx⟩
  obtain ⟨x, hx, hxs⟩ := h.exists
  have h' : mixRisk ε x - mixRisk ε 0 < 0 := by
    have hp := (div_lt_iff₀ hx).mp hxs
    linarith
  rw [mixRisk_zero] at h'
  exact ⟨x, hx, by linarith⟩

/-- The upper phase-transition branch is obtained by maximizing the feasible
mass of diverging signals in (C.9). -/
theorem boundary_exists {δ ε : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) :
    Nonempty (Boundary δ ε) := by
  by_cases hf : ∃ a > 0, mixRisk ε a ≤ δ
  · obtain ⟨a, ha, hfa⟩ := hf
    exact boundary_of_feasible he.1 ha hfa
  have hd' : δ < 1 := by
    by_contra! hn
    exact hf (feasible_of_delta_ge_one hn he.2)
  have hxev := nullRisk_tendsto.eventually_lt_const hd
  obtain ⟨x, hx, hxr⟩ : ∃ x, 0 < x ∧ nullRisk x < δ := by
    have hh : ∀ᶠ x : ℝ in atTop, 0 < x ∧ nullRisk x < δ :=
      (eventually_gt_atTop 0).and hxev
    simpa only [exists_prop] using hh.exists
  have hmx : 0 < branchMass δ x :=
    div_pos (sub_pos.mpr hxr) (riskGap_pos hx)
  have hneg : ∀ᶠ a in 𝓝 0, δ < nullRisk a := by
    have ht := (cont_nullRisk.continuousAt (x := 0)).tendsto
    rw [nullRisk_zero] at ht
    exact ht.eventually_const_lt hd'
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hneg
  let lo := min (r/2) x
  have hlo : 0 < lo := lt_min (by positivity) hx
  obtain ⟨hi, hhi⟩ := eventually_atTop.1
    ((branchMass_atTop δ).eventually_lt_const hmx)
  let hi' := max hi x
  have hK : (Icc lo hi').Nonempty := ⟨x, min_le_right _ _, le_max_right _ _⟩
  have hsub : Icc lo hi' ⊆ Ioi (0 : ℝ) := fun a ha => hlo.trans_le ha.1
  obtain ⟨a, ha, hm⟩ := isCompact_Icc.exists_isMaxOn hK
    ((continuousOn_branchMass δ).mono hsub)
  have hax : branchMass δ x ≤ branchMass δ a := hm (show x ∈ Icc lo hi' from
    ⟨min_le_right _ _, le_max_right _ _⟩)
  let s := branchMass δ a
  have hs : 0 < s := hmx.trans_le hax
  have hap := hsub ha
  have hsa : s < ε := (branchMass_lt_iff hap).2 (lt_of_not_ge (fun h => hf ⟨a, hap, h⟩))
  have hbound : ∀ b > 0, branchMass δ b ≤ s := by
    intro b hb
    by_cases h₁ : b < lo
    · have hbr : dist b 0 < r := by
        have hh := h₁.trans_le (min_le_left _ _)
        simpa [Real.dist_eq, abs_of_pos hb] using (hh.trans (show r/2 < r by linarith))
      exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr' hbr).le)
        (riskGap_pos hb).le).trans hs.le
    · by_cases h₂ : hi' < b
      · exact (hhi b ((le_max_left _ _).trans h₂.le)).le.trans hax
      · exact hm (show b ∈ Icc lo hi' from ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩)
  have heq : mixRisk s a = δ := branchMass_eq hap
  have hmin : ∀ b > 0, δ ≤ mixRisk s b := fun b hb => (branchMass_le_iff hb).mp (hbound b hb)
  have hlocal : IsLocalMin (mixRisk s) a := by
    have hev : ∀ᶠ b in 𝓝 a, b ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds hap
    apply hev.mono
    intro b hb
    rw [heq]
    exact hmin b hb
  have hd0 : deriv (mixRisk s) a = 0 := hlocal.deriv_eq_zero
  have hsel : mixSelection s a = δ := by
    have h := mixRisk_sub_selection s a
    rw [heq, hd0] at h
    linarith
  have hright : ∀ b > a, δ < mixRisk s b := by
    intro b hb
    have hbp := hap.trans hb
    rcases lt_or_eq_of_le (hmin b hbp) with h | h
    · exact h
    have hcv := mixed_risk_strictConvex (show s ∈ Icc (0 : ℝ) 1 from ⟨hs.le, hsa.le.trans he.2.le⟩)
    have hmid := hcv.2 (mem_univ a) (mem_univ b) hb.ne
      (show 0 < (1/2 : ℝ) by norm_num) (show 0 < (1/2 : ℝ) by norm_num)
      (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
    change mixRisk s ((1/2 : ℝ) * a + (1/2 : ℝ) * b) <
      (1/2 : ℝ) * mixRisk s a + (1/2 : ℝ) * mixRisk s b at hmid
    rw [heq, ← h] at hmid
    linarith [hmin _ (show 0 < (1/2 : ℝ) * a + (1/2 : ℝ) * b by linarith [show 0 < a from hap])]
  exact ⟨⟨a, s, hap, hs, hsa.le, heq, hright, Or.inr ⟨hd', hmin, hsel⟩⟩⟩

theorem Boundary.mass_first {δ ε : ℝ} (B : Boundary δ ε) : branchMass δ B.first = B.mass := by
  unfold branchMass
  apply (div_eq_iff (riskGap_pos B.first_pos).ne').2
  have h := B.risk_eq
  unfold mixRisk at h
  nlinarith only [h]

theorem Boundary.mass_pos_right {δ ε : ℝ} (B : Boundary δ ε) {a : ℝ} (ha : B.first ≤ a) :
    0 < branchMass δ a := by
  have h := nullRisk_antitone (show B.first ∈ Ici (0 : ℝ) from B.first_pos.le)
    (show a ∈ Ici (0 : ℝ) from B.first_pos.le.trans ha) ha
  have hm : 0 < δ - nullRisk B.first := by
    have h' := B.risk_eq
    unfold mixRisk at h'
    nlinarith only [h', mul_pos B.mass_pos (riskGap_pos B.first_pos)]
  exact div_pos (by linarith) (riskGap_pos (B.first_pos.trans_le ha))

theorem Boundary.mass_right {δ ε : ℝ} (B : Boundary δ ε) {a : ℝ} (ha : B.first ≤ a) :
    branchMass δ a ≤ B.mass := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [B.mass_first]
  · exact ((branchMass_lt_iff (B.first_pos.trans ha')).mpr (B.right _ ha')).le

theorem Boundary.mass_antitone {δ ε : ℝ} (B : Boundary δ ε) (he : ε < 1) :
    StrictAntiOn (branchMass δ) (Ici B.first) := by
  intro a ha b hb hab
  by_cases hfirst : a = B.first
  · subst a
    exact B.mass_first ▸ (branchMass_lt_iff (B.first_pos.trans hab)).2 (B.right _ hab)
  let s := branchMass δ a
  have has : B.first < a := lt_of_le_of_ne ha (Ne.symm hfirst)
  have hcv := mixed_risk_strictConvex
    (show s ∈ Icc (0 : ℝ) 1 from ⟨(B.mass_pos_right ha).le, (B.mass_right ha).trans (B.mass_le.trans he.le)⟩)
  have hc := hcv.slope_strict_mono_adjacent (mem_univ B.first) (mem_univ b) has hab
  have heq := branchMass_eq (B.first_pos.trans has) (δ := δ)
  have h₁ : mixRisk s B.first ≤ δ := by
    have he := B.risk_eq
    unfold mixRisk at he ⊢
    have h := mul_le_mul_of_nonneg_right (B.mass_right ha) (riskGap_pos B.first_pos).le
    nlinarith only [h, he]
  have h₂ : δ < mixRisk s b := by
    have h : 0 ≤ (mixRisk s a - mixRisk s B.first) / (a - B.first) :=
      div_nonneg (by change 0 ≤ mixRisk s a - _; linarith) (sub_pos.mpr has).le
    have hc' : (mixRisk s a - mixRisk s B.first) / (a - B.first) <
        (mixRisk s b - mixRisk s a) / (b - a) := by simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using hc
    have hpos := h.trans_lt hc'
    have hsub := (lt_div_iff₀ (sub_pos.mpr hab)).mp hpos
    change mixRisk s a = δ at heq
    linarith
  exact (branchMass_lt_iff (B.first_pos.trans_le hb)).2 h₂

def Boundary.powerCap {δ ε : ℝ} (B : Boundary δ ε) : ℝ := branchPower δ ε B.first

theorem Boundary.powerAntitone {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (branchPower δ ε) (Ici B.first) := by
  intro a ha b hb hab
  have hm := B.mass_antitone he.2 ha hb hab
  have hA := nullTail_anti hab
  have hB := nullTail_lt_one (B.first_pos.trans_le hb)
  have hmA : branchMass δ a / ε ≤ 1 := (div_le_one he.1).2 ((B.mass_right ha).trans B.mass_le)
  have hmB : branchMass δ b / ε < branchMass δ a / ε := div_lt_div_of_pos_right hm he.1
  unfold branchPower weakStrongPower
  nlinarith only [mul_nonneg (sub_nonneg.mpr hmA) (sub_nonneg.mpr hA.le),
    mul_pos (sub_pos.mpr hmB) (sub_pos.mpr hB)]

theorem Boundary.power_range {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : B.first ≤ a) : branchPower δ ε a ∈ Ioc (0 : ℝ) 1 := by
  have hm : 0 < branchMass δ a / ε := div_pos (B.mass_pos_right ha) he.1
  have hm' : branchMass δ a / ε ≤ 1 := (div_le_one he.1).2 ((B.mass_right ha).trans B.mass_le)
  unfold branchPower weakStrongPower
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hm') (nullTail_pos a).le]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr
      (nullTail_lt_one (B.first_pos.trans_le ha)).le)]

theorem branchPower_root {δ ε a : ℝ} (he : 0 < ε) (ha : 0 < a) :
    Eq24 δ ε (branchPower δ ε a) a := by
  apply (Eq24_iff_risk he ha).2
  have hA := (sub_pos.mpr (nullTail_lt_one ha)).ne'
  have hs : ε * (branchPower δ ε a - nullTail a) / (1 - nullTail a) = branchMass δ a := by
    unfold branchPower weakStrongPower
    field_simp [he.ne', hA]
    ring
  rw [hs]
  have hr := branchMass_eq ha (δ := δ)
  unfold mixRisk at hr
  nlinarith only [hr]

theorem root_branchPower {δ ε a u : ℝ} (he : 0 < ε) (ha : 0 < a)
    (h : Eq24 δ ε u a) : branchPower δ ε a = u := by
  have hD := (riskGap_pos ha).ne'
  have hA := (sub_pos.mpr (nullTail_lt_one ha)).ne'
  have h₁ := (Eq24_iff_risk he ha).mp h
  have h₂ := (Eq24_iff_risk he ha).mp (branchPower_root he ha (δ := δ))
  have heq : ε * (branchPower δ ε a - nullTail a) / (1 - nullTail a) =
      ε * (u - nullTail a) / (1 - nullTail a) :=
    mul_right_cancel₀ hD (by linarith)
  have hh := (div_eq_div_iff hA hA).mp heq
  exact sub_left_inj.mp (mul_left_cancel₀ he.ne' (mul_right_cancel₀ hA hh))

/-- Lemma C.4 with the largest-root convention from Section 2.3. -/
theorem Boundary.largest_root {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Ioc 0 B.powerCap) :
    ∃ a ≥ B.first, largestRoot δ ε u a := by
  have hev := (branchPower_atTop δ ε).eventually_lt_const hu.1
  obtain ⟨r, hr, hru⟩ : ∃ r, B.first ≤ r ∧ branchPower δ ε r < u :=
    ((eventually_ge_atTop B.first).and hev).exists
  have hcont := (continuousOn_branchPower δ ε).mono
    (show Icc B.first r ⊆ Ioi 0 from fun x hx => B.first_pos.trans_le hx.1)
  have hrange := intermediate_value_Icc' hr hcont (show u ∈ Icc (branchPower δ ε r)
    (branchPower δ ε B.first) from ⟨hru.le, hu.2⟩)
  obtain ⟨a, ha, hau⟩ := hrange
  refine ⟨a, ha.1, ⟨B.first_pos.trans_le ha.1, hau ▸ branchPower_root he.1 (B.first_pos.trans_le ha.1)⟩, ?_⟩
  intro t ht hte
  by_contra! h
  have hh := B.powerAntitone he (show a ∈ Ici B.first from ha.1)
    (show t ∈ Ici B.first from ha.1.trans h.le) h
  rw [hau, root_branchPower he.1 ht hte] at hh
  exact lt_irrefl _ hh

theorem Boundary.powerCap_eq {δ ε : ℝ} (B : Boundary δ ε) (he : 0 < ε) :
    B.powerCap = if B.mass = ε then 1 else
      1 - (1 - δ) * (ε - B.mass) / (ε * (1 - B.mass)) := by
  have hem : ε ≠ 0 := he.ne'
  unfold Boundary.powerCap branchPower
  rw [B.mass_first]
  split_ifs with h
  · simp [weakStrongPower, h, hem]
  · have hphase := B.phase.resolve_left h
    have hm : B.mass ≠ 1 := by
      intro hh
      have hm' := B.mass_le
      rw [hh] at hm'
      have hsel := hphase.2.2
      rw [hh] at hsel
      simp [mixSelection] at hsel
      linarith [hphase.1]
    have heq := hphase.2.2
    unfold mixSelection at heq
    unfold weakStrongPower
    field_simp [hem, sub_ne_zero.mpr (Ne.symm hm)]
    nlinarith only [heq, congrArg (· * ε) heq, congrArg (· * B.mass) heq]

theorem BoundC3 {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    {a ζ : ℝ} (ha : 0 < a) (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hRisk : mixRisk (ε * ζ) a < δ) (hSel : mixSelection (ε * ζ) a < δ) :
    weakStrongPower ζ a ∈ Ioo (0 : ℝ) B.powerCap ∧
      qStar δ ε (weakStrongPower ζ a) <
        (1 - ε) * nullTail a / ((1 - ε) * nullTail a + ε * weakStrongPower ζ a) := by
  let u := weakStrongPower ζ a
  have hu : 0 < u := (nullTail_pos a).trans (weakStrongPower_range hζ ha).1
  have hcap : u < B.powerCap := by
    rw [B.powerCap_eq he.1]
    split_ifs with h
    · exact (weakStrongPower_range hζ ha).2
    · have hp := B.phase.resolve_left h
      have hs : ε * ζ ≤ B.mass := by
        have x := hRisk.trans_le (hp.2.1 a ha)
        have hh : (ε * ζ) * (upperRisk a - nullRisk a) < B.mass * (upperRisk a - nullRisk a) := by
          unfold mixRisk at x
          nlinarith only [x]
        exact le_of_lt (lt_of_mul_lt_mul_right hh (riskGap_pos ha).le)
      exact C2_power_bound hp.1 he.1 he.2 B.mass_pos.le
        (lt_of_le_of_ne B.mass_le h) hζ.1.le hs hSel
  obtain ⟨t, ht, hroot⟩ := B.largest_root he (show u ∈ Ioc 0 B.powerCap from ⟨hu, hcap.le⟩)
  refine ⟨⟨hu, hcap⟩, C3_fixed_power he hu ha hroot ?_ ?_⟩
  · intro z hz
    have htz := B.powerAntitone he (show t ∈ Ici B.first from ht)
      (show z ∈ Ici B.first from ht.trans hz.le) hz
    rw [root_branchPower he.1 hroot.1.1 hroot.1.2] at htz
    have hzp := hroot.1.1.trans hz
    have hd := (riskGap_pos hzp).ne'
    have hA := sub_pos.mpr (nullTail_lt_one hzp)
    have hmass :
        ε * (branchPower δ ε z - nullTail z) / (1 - nullTail z) = branchMass δ z := by
      unfold branchPower weakStrongPower
      field_simp [he.1.ne', hA.ne']
      ring
    have hm : ε * (branchPower δ ε z - nullTail z) / (1 - nullTail z) <
        ε * (u - nullTail z) / (1 - nullTail z) := by
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (sub_lt_sub_right htz _) he.1) hA
    rw [hmass] at hm
    have hg := mul_lt_mul_of_pos_right hm (riskGap_pos hzp)
    have hh := branchMass_eq hzp (δ := δ)
    unfold mixRisk at hh
    nlinarith only [hh, hg]
  · have heq : ε * (u - nullTail a) / (1 - nullTail a) = ε * ζ := by
      rw [div_eq_iff (sub_pos.mpr (nullTail_lt_one ha)).ne']
      unfold u weakStrongPower
      ring
    rw [heq]
    unfold mixRisk at hRisk
    nlinarith only [hRisk]

theorem scalarRisk_cont (a : ℝ) : Continuous (scalarRisk a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_scalarRisk a t).continuousAt

theorem selectProb_cont (a : ℝ) : Continuous (selectProb a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_selectProb a t).continuousAt

theorem nullRisk_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ nullRisk a := by
  apply le_of_tendsto nullRisk_tendsto
  filter_upwards [eventually_ge_atTop a] with t ht
  exact nullRisk_antitone ha (ha.trans ht) ht

theorem scalarRisk_range {a : ℝ} (ha : 0 < a) (t : ℝ) :
    scalarRisk a t ∈ Icc (0 : ℝ) (upperRisk a) := by
  have hm : MonotoneOn (scalarRisk a) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (scalarRisk_cont a).continuousOn
    · intro x _
      exact (hasDerivAt_scalarRisk a x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hasDerivAt_scalarRisk a x).deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (selectProb_lt_one ha x).le)
  have he : scalarRisk a t = scalarRisk a |t| := by
    by_cases ht : 0 ≤ t
    · simp [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht), scalarRisk_even]
  rw [he]
  constructor
  · have hh : scalarRisk a 0 ≤ scalarRisk a |t| := hm (by simp)
      (show |t| ∈ Ici (0 : ℝ) by exact abs_nonneg t) (abs_nonneg _)
    rw [scalarRisk_zero] at hh
    exact (nullRisk_nonneg ha.le).trans hh
  · apply ge_of_tendsto (scalarRisk_limit a ha)
    filter_upwards [eventually_ge_atTop |t|] with x hx
    exact hm (show |t| ∈ Ici (0 : ℝ) by exact abs_nonneg t)
      (show x ∈ Ici (0 : ℝ) by exact (abs_nonneg t).trans hx) hx

theorem select_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    Integrable (fun x => selectProb a (x / τ)) μ := by
  refine Integrable.of_bound ((selectProb_cont a).comp (continuous_id.div_const _)).aestronglyMeasurable
    1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ((nullTail_pos a).le.trans (nullTail_le_selectProb ha _))]
  exact (selectProb_lt_one ha _).le

theorem risk_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    Integrable (fun x => scalarRisk a (x / τ)) μ := by
  refine Integrable.of_bound ((scalarRisk_cont a).comp (continuous_id.div_const _)).aestronglyMeasurable
    (upperRisk a) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (scalarRisk_range ha _).1]
  exact (scalarRisk_range ha _).2

theorem selected_split {μ : Measure ℝ} [IsProbabilityMeasure μ] {a ε : ℝ} (ha : 0 < a)
    (hε : 0 < ε) (hatom : μ.real {0} = 1 - ε) (τ : ℝ) :
    selected μ a τ = (1 - ε) * nullTail a + ε * nonzeroPower μ ε a τ := by
  have h := integral_add_compl (μ := μ) (s := ({0} : Set ℝ)) (measurableSet_singleton 0)
    (select_integrable ha τ)
  simp only [integral_singleton, zero_div, selectProb_zero, hatom, smul_eq_mul] at h
  unfold selected nonzeroPower
  rw [← h]
  field_simp [hε.ne']

theorem ampRisk_split {μ : Measure ℝ} [IsProbabilityMeasure μ] {a ε : ℝ} (ha : 0 < a)
    (hatom : μ.real {0} = 1 - ε) (τ : ℝ) :
    ampRisk μ a τ = (1 - ε) * nullRisk a +
      ∫ x in ({0} : Set ℝ)ᶜ, scalarRisk a (x / τ) ∂μ := by
  have h := integral_add_compl (μ := μ) (s := ({0} : Set ℝ)) (measurableSet_singleton 0)
    (risk_integrable ha τ)
  simpa only [integral_singleton, zero_div, scalarRisk_zero, hatom, smul_eq_mul, ampRisk] using h.symm

/-- A vector is supported in a set of design columns. -/
def SupportedIn {p : ℕ} (w : E p) (S : Finset (Fin p)) : Prop := support w ⊆ S

def restrictedLower {n p : ℕ} (X : Design n p) (S : Finset (Fin p)) (κ : ℝ) : Prop :=
  ∀ w : E p, SupportedIn w S → κ * ‖w‖ ≤ ‖X.toEuclideanLin w‖

def restrictVec {p : ℕ} (S : Finset (Fin p)) (w : E p) : E p :=
  WithLp.toLp 2 fun j => if j ∈ S then w j else 0

theorem restrictVec_apply {p : ℕ} (S : Finset (Fin p)) (w : E p) (j : Fin p) :
    restrictVec S w j = if j ∈ S then w j else 0 := rfl

theorem supported_restrictVec {p : ℕ} (S : Finset (Fin p)) (w : E p) :
    SupportedIn (restrictVec S w) S := by
  intro j hj
  by_contra h
  exact (mem_support _ _).mp hj (by simp [restrictVec_apply, h])

theorem l1_nonneg {p : ℕ} (w : E p) : 0 ≤ l1 w :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_sub_le {p : ℕ} (v w : E p) : l1 (v - w) ≤ l1 v + l1 w := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact (abs_sub _ _)

theorem objective_bounds {p n : ℕ} {X : Design n p} {y : E n} {lam : ℝ}
    (hlam : 0 < lam) {b : E p} (hb : KKT X y lam b) :
    ‖residual X y b‖ ≤ ‖y‖ ∧ lam * l1 b ≤ ‖y‖^2 / 2 := by
  have h := kkt_minimizes hlam hb 0
  have hh : ‖residual X y b‖^2 / 2 + lam * l1 b ≤ ‖y‖^2 / 2 := by
    simpa [objective, l1, residual] using h
  exact ⟨by nlinarith [mul_nonneg hlam.le (l1_nonneg b), norm_nonneg (residual X y b), norm_nonneg y],
    by nlinarith [sq_nonneg ‖residual X y b‖]⟩

theorem lasso_cost_displacement {p n : ℕ} {X : Design n p} {y : E n} {lam : ℝ}
    {b : E p} (hlam : 0 < lam) (hb : KKT X y lam b) (c : E p) {a : ℝ}
    (ha : 0 ≤ a) :
    ‖X.toEuclideanLin (c-b)‖^2 / 2 +
      lam * a * l1 (restrictVec (Finset.univ \ near (score X y lam b) a) (c-b)) ≤
        objective X y lam c - objective X y lam b := by
  let g := score X y lam b
  let r := c-b
  let T := near g a
  have h₁ (j : Fin p) : g j * b j = |b j| := by
    by_cases h : b j = 0
    · simp [h]
    · exact (hb j).2 h
  have hpoint (j : Fin p) :
      a * |restrictVec (Finset.univ \ T) r j| ≤ |c j| - |b j| - g j * r j := by
    have hc : g j * c j ≤ |c j| := calc
      _ ≤ |g j * c j| := le_abs_self _
      _ = |g j| * |c j| := abs_mul _ _
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb j).1 (abs_nonneg _)
    rw [restrictVec_apply]
    change _ ≤ |c j| - |b j| - g j * (c j - b j)
    by_cases hj : j ∈ T
    · rw [if_neg (by simp [hj]), abs_zero, mul_zero, mul_sub, h₁ j]
      linarith
    · rw [if_pos (by simp [hj])]
      have hbzero : b j = 0 := not_ne_iff.mp (fun h =>
        hj (support_subset_near hb ha ((mem_support b j).mpr h)))
      change a * |c j - b j| ≤ _
      rw [hbzero, sub_zero, abs_zero, sub_zero]
      have hj' : |g j| ≤ 1 - a := le_of_not_ge fun h => hj (mem_near _ _ _ |>.mpr h)
      have h : g j * c j ≤ (1 - a) * |c j| := (le_abs_self (g j * c j)).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hj' (abs_nonneg _))
      linarith
  have hs : a * l1 (restrictVec (Finset.univ \ T) r) ≤
      l1 c - l1 b - inner ℝ g r := by
    unfold l1
    rw [Finset.mul_sum, inner_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hpoint j
  have hin : inner ℝ (residual X y b) (X.toEuclideanLin r) = lam * inner ℝ g r := by
    rw [← LinearMap.adjoint_inner_left]
    change inner ℝ (correlation X (residual X y b)) r = _
    rw [← score_identity X y hlam.ne' b, real_inner_smul_left]
  have hr : y - X.toEuclideanLin c = residual X y b - X.toEuclideanLin r := by
    simp only [residual, r, map_sub]
    abel
  unfold objective
  rw [hr, norm_sub_sq_real (residual X y b), hin]
  change ‖X.toEuclideanLin r‖^2 / 2 + lam * a * l1 (restrictVec (Finset.univ \ T) r) ≤
    (‖residual X y b‖^2 - 2 * (lam * inner ℝ g r) +
      ‖X.toEuclideanLin r‖^2) / 2 + lam * l1 c -
      (‖residual X y b‖^2 / 2 + lam * l1 b)
  nlinarith only [mul_le_mul_of_nonneg_left hs hlam.le]

theorem B2_fit_off_near {p n : ℕ} {X : Design n p} {y : E n}
    {lam₀ lam₁ a C : ℝ} {b₀ b₁ : E p}
    (hlam : 0 < lam₀) (hlam' : 0 < lam₁) (ha : 0 ≤ a)
    (hb₀ : KKT X y lam₀ b₀) (hb₁ : KKT X y lam₁ b₁)
    (hC₀ : l1 b₀ ≤ C * p) (hC₁ : l1 b₁ ≤ C * p) :
    ‖X.toEuclideanLin (b₁-b₀)‖^2 / 2 +
      lam₀ * a * l1 (restrictVec (Finset.univ \ near (score X y lam₀ b₀) a) (b₁-b₀)) ≤
        |lam₁ - lam₀| * C * p := by
  have h := lasso_cost_displacement hlam hb₀ b₁ ha
  have h₁ := kkt_minimizes hlam' hb₁ b₀
  have h₂ : |l1 b₀ - l1 b₁| ≤ C * p := by
    rw [abs_le]
    constructor <;> linarith [l1_nonneg b₀, l1_nonneg b₁]
  have h₃ : objective X y lam₀ b₁ - objective X y lam₀ b₀ ≤
      (lam₁ - lam₀) * (l1 b₀ - l1 b₁) := by
    unfold objective at *
    linarith
  have h₄ : (lam₁ - lam₀) * (l1 b₀ - l1 b₁) ≤ |lam₁ - lam₀| * (C * p) :=
    (le_abs_self ((lam₁ - lam₀) * (l1 b₀ - l1 b₁))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
  exact h.trans (h₃.trans (by simpa [mul_assoc] using h₄))

/-- Both (D.10) and (D.11) can be carried out on the symmetric difference,
so each of the two discovery counts is stable. -/
theorem D12_support_perturbation {n p : ℕ} {X : Design n p} {y z : E n}
    {b bσ : E p} {lam a c κ M : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hb : KKT X y lam b) (hbσ : KKT X (y+z) lam bσ)
    (hop : ∀ r, ‖correlation X r‖ ≤ M * ‖r‖)
    (hbudget : (M * ‖z‖)^2 ≤ c * p * (a * lam)^2)
    (hrest : ∀ J : Finset (Fin p), (J.card : ℝ) ≤ c * p →
      restrictedLower X (near (score X (y+z) lam bσ) a ∪ J) κ) :
    ‖b-bσ‖ ≤ ‖z‖ / κ ∧
      ((support b \ support bσ).card : ℝ) ≤
        (inactiveNear bσ (score X (y+z) lam bσ) a).card + c * p := by
  let r := residual X y b - residual X (y+z) bσ
  let J := large (correlation X r) (a * lam)
  have hnon := residual_fit_nonexpansive hlam hbσ hb
  have hy : y - (y+z) = -z := by abel
  rw [hy, norm_neg] at hnon
  have hcard : (J.card : ℝ) ≤ c * p := by
    apply (le_of_mul_le_mul_right · (show 0 < (a * lam)^2 by positivity))
    calc
      _ ≤ (M * ‖r‖)^2 := B1_correlation_count X M hop r (mul_pos ha hlam).le
      _ ≤ (M * ‖z‖)^2 :=
        pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hnon.1 hM) _
      _ ≤ _ := hbudget
  have hs : SupportedIn (b-bσ) (near (score X (y+z) lam bσ) a ∪ J) := by
    intro j hj
    have hsum : j ∈ support b ∨ j ∈ support bσ := by
      by_contra! h
      have h₀ : b j = 0 := by simpa using h.1
      have h₁ : bσ j = 0 := by simpa using h.2
      exact ((mem_support _ _).mp hj) (show b j - bσ j = 0 by simp [h₀, h₁])
    rcases hsum with h | h
    · exact support_change_enter hlam le_rfl hb h
    · exact Finset.mem_union_left _ (support_subset_near hbσ ha.le h)
  have hcoeff := (hrest J hcard _ hs).trans hnon.2
  refine ⟨(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hcoeff), ?_⟩
  have he := count_enter (y₀ := y+z) (b₀ := bσ) hlam le_rfl ha hb hop
  have hb' : (M * ‖r‖)^2 / (a*lam)^2 ≤ c * p := by
    apply (div_le_iff₀ (show 0 < (a*lam)^2 by positivity)).mpr
    exact (pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hnon.1 hM) _).trans hbudget
  exact he.trans (add_le_add_right hb' _)

theorem strict_set_integral {μ : Measure ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hμ : 0 < μ s) {f g : ℝ → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (h : ∀ x ∈ s, f x < g x) :
    (∫ x in s, f x ∂μ) < ∫ x in s, g x ∂μ := by
  have hpos : 0 < ∫ x in s, g x - f x ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.mono (ae_restrict_mem hs) fun x hx => sub_nonneg.mpr (h x hx).le)
      (hg.sub hf)).mpr
    exact hμ.trans_le (measure_mono fun x hx => ⟨(sub_pos.mpr (h x hx)).ne', hx⟩)
  rw [integral_sub hg hf] at hpos
  linarith

theorem nonzero_mass {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε : ℝ}
    (hatom : μ.real {0} = 1 - ε) :
    μ.real ({0} : Set ℝ)ᶜ = ε := by
  rw [measureReal_compl (measurableSet_singleton 0), probReal_univ, hatom]
  ring

theorem nonzeroPower_range {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a τ ε : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hε : 0 < ε) (hatom : μ.real {0} = 1 - ε) :
    nonzeroPower μ ε a τ ∈ Ioo (nullTail a) 1 := by
  let H : Set ℝ := ({0} : Set ℝ)ᶜ
  have hH : MeasurableSet H := (measurableSet_singleton _).compl
  have hm : μ.real H = ε := nonzero_mass hatom
  have hμ : 0 < μ H := by
    by_contra! hn
    change (μ H).toReal = ε at hm
    rw [le_antisymm hn (zero_le _), ENNReal.toReal_zero] at hm
    linarith
  have hi : IntegrableOn (fun x => selectProb a (x / τ)) H μ :=
    (select_integrable ha τ).integrableOn
  have haff : ∀ x ∈ H, nullTail a < selectProb a (x / τ) := by
    intro x hx
    have hx' : x ≠ 0 := hx
    have hn : 0 < |x/τ| := abs_pos.mpr (div_ne_zero hx' hτ.ne')
    have hh := selectProb_strictMonoOn ha (show (0 : ℝ) ∈ Ici 0 by simp)
      (show |x/τ| ∈ Ici (0 : ℝ) from hn.le) hn
    rw [selectProb_zero] at hh
    rwa [show selectProb a |x/τ| = selectProb a (x/τ) by
      by_cases hp : 0 ≤ x/τ
      · simp [abs_of_nonneg hp]
      · simp [abs_of_neg (lt_of_not_ge hp), selectProb_even]] at hh
  have hlo := strict_set_integral hH hμ (integrable_const (nullTail a)).integrableOn hi haff
  have hhi := strict_set_integral hH hμ hi (integrable_const (1 : ℝ)).integrableOn
    (fun x _ => selectProb_lt_one ha (x/τ))
  rw [setIntegral_const, hm, smul_eq_mul] at hlo hhi
  unfold nonzeroPower
  change nullTail a < (∫ x in H, selectProb a (x / τ) ∂μ) / ε ∧
    (∫ x in H, selectProb a (x / τ) ∂μ) / ε < 1
  exact ⟨(lt_div_iff₀ hε).2 (by simpa [mul_comm] using hlo),
    (div_lt_iff₀ hε).2 (by simpa using hhi)⟩

/-- The scalar reduction (C.2)–(C.4) obtained by integrating the strict chord
inequality on the nonzero part of the signal distribution. -/
theorem state_feasible {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hatom : μ.real {0} = 1 - ε) (hlam : 0 < lam)
    (h : State μ δ σ lam a τ) :
    ∃ ζ ∈ Ioo (0 : ℝ) 1, nonzeroPower μ ε a τ = weakStrongPower ζ a ∧
      mixRisk (ε * ζ) a < δ ∧ mixSelection (ε * ζ) a < δ := by
  obtain ⟨ha, hτ, hstate, hcal⟩ := h
  let H : Set ℝ := ({0} : Set ℝ)ᶜ
  have hH : MeasurableSet H := (measurableSet_singleton _).compl
  have hm : μ.real H = ε := nonzero_mass hatom
  have hμ : 0 < μ H := by
    by_contra! hn
    change (μ H).toReal = ε at hm
    rw [le_antisymm hn (zero_le _), ENNReal.toReal_zero] at hm
    exact he.1.ne' hm.symm
  let u := nonzeroPower μ ε a τ
  have hu := nonzeroPower_range ha hτ he.1 hatom
  have hA := sub_pos.mpr (nullTail_lt_one ha)
  let ζ := (u - nullTail a) / (1 - nullTail a)
  have hζ : ζ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr hu.1) hA,
    (div_lt_one hA).2 (by change u - _ < _; linarith [hu.2])⟩
  have huz : u = weakStrongPower ζ a := by
    unfold weakStrongPower ζ
    field_simp [hA.ne']
    ring
  refine ⟨ζ, hζ, huz, ?_, ?_⟩
  · let L := (upperRisk a - nullRisk a) / (1 - nullTail a)
    let f := fun x => nullRisk a + L * (selectProb a (x/τ) - nullTail a)
    have hf : Integrable f μ :=
      (integrable_const _).add (((select_integrable ha τ).sub (integrable_const _)).const_mul _)
    have hlt : ∀ x ∈ H, f x < scalarRisk a (x/τ) := by
      intro x hx
      have hx' : x ≠ 0 := hx
      have hc := C1_chord ha (div_ne_zero hx' hτ.ne')
      dsimp [f, L]
      rw [div_mul_eq_mul_div, mul_comm (upperRisk a - nullRisk a), ← div_mul_eq_mul_div]
      exact hc
    have hs := strict_set_integral hH hμ hf.integrableOn (risk_integrable ha τ).integrableOn hlt
    have hfint : (∫ x in H, f x ∂μ) = ε * nullRisk a + L * (ε*u - ε * nullTail a) := by
      unfold f
      rw [integral_add (integrable_const _).integrableOn,
        integral_const_mul, integral_sub (select_integrable ha τ).integrableOn
          (integrable_const _).integrableOn, setIntegral_const, setIntegral_const, hm, smul_eq_mul, smul_eq_mul]
      have hi : (∫ x in H, selectProb a (x/τ) ∂μ) = ε * u := by
        dsimp [u, nonzeroPower, H]
        field_simp [he.1.ne']
      rw [hi]
      exact (((select_integrable ha τ).sub (integrable_const _)).const_mul _).integrableOn
    rw [hfint] at hs
    have hr := ampRisk_split ha hatom τ
    have hlt' : mixRisk (ε * ζ) a < ampRisk μ a τ := by
      rw [hr]
      unfold mixRisk
      have hmes : L * (ε*u - ε * nullTail a) = ε * ζ * (upperRisk a - nullRisk a) := by
        unfold L ζ
        field_simp [hA.ne']
      rw [hmes] at hs
      nlinarith only [hs]
    have hle : ampRisk μ a τ ≤ δ := by
      have ht : 0 < τ^2 / δ := div_pos (sq_pos_of_pos hτ) hd
      apply (le_of_mul_le_mul_left · ht)
      have heq : τ^2 / δ * δ = τ^2 := by field_simp [hd.ne']
      rw [heq]
      linarith only [hstate, sq_nonneg σ]
    exact hlt'.trans_le hle
  · have hs := selected_split ha he.1 hatom τ
    have hmix : selected μ a τ = mixSelection (ε * ζ) a := by
      rw [hs]
      change (1 - ε) * nullTail a + ε * u = _
      rw [huz, weakStrong_selection]
    have hpos : 0 < 1 - selected μ a τ / δ := by
      by_contra! hneg
      linarith only [hcal, hlam,
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg ha.le) hτ.le]
    rw [← hmix]
    have h' := (div_lt_one hd).mp (sub_pos.mp hpos)
    exact h'

theorem state_tradeoff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hatom : μ.real {0} = 1 - ε) (hlam : 0 < lam)
    (h : State μ δ σ lam a τ) :
    nonzeroPower μ ε a τ ∈ Ioo (0 : ℝ) B.powerCap ∧
      qStar δ ε (nonzeroPower μ ε a τ) <
        (1 - ε) * nullTail a / ((1 - ε) * nullTail a + ε * nonzeroPower μ ε a τ) := by
  obtain ⟨ζ, hζ, hz, hr, hs⟩ := state_feasible hd he hatom hlam h
  rw [hz]
  exact BoundC3 B he h.1 hζ hr hs

theorem Boundary.toPower {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∀ a ∈ Ici B.first, branchPower δ ε a ∈ Ioc (0 : ℝ) B.powerCap := by
  intro a ha
  have hm := (B.powerAntitone he).antitoneOn (show B.first ∈ Ici B.first by simp) ha ha
  exact ⟨(B.power_range he ha).1, hm⟩

def Boundary.powerIso {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) :
    Ici B.first ≃o (Ioc (0 : ℝ) B.powerCap)ᵒᵈ :=
  StrictMono.orderIsoOfSurjective
    (fun a => OrderDual.toDual (⟨branchPower δ ε a, B.toPower he a a.2⟩ : Ioc 0 B.powerCap))
    (fun a b hab => B.powerAntitone he a.2 b.2 hab)
    (by
      intro v
      obtain ⟨a, ha, hr⟩ := B.largest_root he (OrderDual.ofDual v).2
      exact ⟨⟨a, ha⟩, Subtype.ext (root_branchPower he.1 hr.1.1 hr.1.2)⟩)

def Boundary.rootAt {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    (u : Ioc (0 : ℝ) B.powerCap) : ℝ :=
  ((B.powerIso he).symm (OrderDual.toDual u)).val

theorem Boundary.rootAt_spec {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    (u : Ioc (0 : ℝ) B.powerCap) : largestRoot δ ε (u : ℝ) (B.rootAt he u) := by
  obtain ⟨a, ha, heq⟩ := B.largest_root he u.2
  have h := (B.powerIso he).symm_apply_apply ⟨a, ha⟩
  have hu : (B.powerIso he) ⟨a, ha⟩ = OrderDual.toDual u :=
    Subtype.ext (root_branchPower he.1 heq.1.1 heq.1.2)
  rw [hu] at h
  have hr : B.rootAt he u = a := congrArg Subtype.val h
  rwa [hr]

theorem Boundary.rootAt_cont {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) :
    Continuous (B.rootAt he) := by
  exact continuous_subtype_val.comp ((B.powerIso he).symm.continuous.comp continuous_id)

theorem Boundary.q_cont_positive {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (qStar δ ε) (Ioc 0 B.powerCap) := by
  rw [continuousOn_iff_continuous_restrict]
  have hx := (continuous_const (y := (1 - ε))).mul (cont_nullTail.comp (B.rootAt_cont he))
  have hy := (continuous_const (y := ε)).mul
    (continuous_subtype_val : Continuous (fun u : Ioc 0 B.powerCap => (u : ℝ)))
  change Continuous (fun u : Ioc 0 B.powerCap => qStar δ ε u)
  simp_rw [fun u : Ioc 0 B.powerCap => qStar_eq u.2.1.ne' (B.rootAt_spec he u)]
  exact hx.div (hx.add hy) fun u => (add_pos
    (mul_pos (sub_pos.mpr he.2) (nullTail_pos _)) (mul_pos he.1 u.2.1)).ne'

theorem q_along_branch {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : B.first ≤ a) :
    qStar δ ε (branchPower δ ε a) =
      (1 - ε) * nullTail a * (upperRisk a - nullRisk a) /
        (nullTail a * (upperRisk a - nullRisk a) + (1 - nullTail a) * (δ - nullRisk a)) := by
  have hP := B.toPower he a ha
  have hap := B.first_pos.trans_le ha
  have hR : largestRoot δ ε (branchPower δ ε a) a := by
    refine ⟨⟨hap, branchPower_root he.1 hap⟩, ?_⟩
    intro t ht heq
    by_contra! h
    have hh := B.powerAntitone he (show a ∈ Ici B.first from ha)
      (show t ∈ Ici B.first from ha.trans h.le) h
    rw [root_branchPower he.1 ht heq] at hh
    exact lt_irrefl _ hh
  rw [qStar_eq hP.1.ne' hR]
  have hD := (riskGap_pos hap).ne'
  have hμ : 0 < δ - nullRisk a := by
    have h := B.mass_pos_right ha
    unfold branchMass at h
    exact (lt_div_iff₀ (riskGap_pos hap)).mp h |>.trans_le' (by simp)
  have hden : 0 < nullTail a * (upperRisk a - nullRisk a) +
      (1 - nullTail a) * (δ - nullRisk a) :=
    add_pos (mul_pos (nullTail_pos _) (riskGap_pos hap))
      (mul_pos (sub_pos.mpr (nullTail_lt_one hap)) hμ)
  have hden' : 0 < (1 - ε) * nullTail a + ε * branchPower δ ε a :=
    add_pos (mul_pos (sub_pos.mpr he.2) (nullTail_pos _)) (mul_pos he.1 hP.1)
  apply (div_eq_div_iff hden'.ne' hden.ne').2
  unfold branchPower weakStrongPower branchMass
  field_simp [hD, he.1.ne']
  ring

/-- Positive denominator in the ratio form used in Appendix C.2. -/
def branchDenominator (a : ℝ) : ℝ :=
  nullTail a * ((upperRisk a - nullRisk a) / (1 - nullTail a))

theorem branchDenominator_pos {a : ℝ} (ha : 0 < a) : 0 < branchDenominator a :=
  mul_pos (nullTail_pos a) (div_pos (riskGap_pos ha) (sub_pos.mpr (nullTail_lt_one ha)))

/-- The denominator decreases strictly. Multiplying the interior Gaussian
moment inequality by the tail probability avoids separating the two terms
of the ratio in the supplement's proof of C.5. -/
theorem branchDenominator_antitone : StrictAntiOn branchDenominator (Ioi 0) := by
  let F := fun a => 1 - nullTail a
  let H := fun a => 2*phi a / F a
  let D := fun a => 1 + a^2 + a*H a
  have hF (a : ℝ) : HasDerivAt F (2*phi a) a := by
    simpa only [F, neg_mul, sub_neg_eq_add, zero_add] using
      (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_nullTail a)
  have hFp {a : ℝ} (ha : 0 < a) : 0 < F a := sub_pos.mpr (nullTail_lt_one ha)
  have hHp {a : ℝ} (ha : 0 < a) : 0 < H a :=
    div_pos (mul_pos two_pos (phi_pos a)) (hFp ha)
  have hH {a : ℝ} (ha : 0 < a) : HasDerivAt H (-a*H a - H a^2) a := by
    convert ((hasDerivAt_phi a).const_mul 2).div (hF a) (hFp ha).ne' using 1
    dsimp [H]
    field_simp [(hFp ha).ne']
  have hD {a : ℝ} (ha : 0 < a) :
      HasDerivAt D (2*a + (H a + a*(-a*H a - H a^2))) a := by
    have h := ((((hasDerivAt_id a).pow 2).const_add 1).add
      ((hasDerivAt_id a).mul (hH ha)))
    convert h using 1
    dsimp
    ring
  let G := fun a => a^2*F a - F a + 2*a*phi a
  have hG (a : ℝ) : HasDerivAt G (2*a*F a) a := by
    convert ((((hasDerivAt_id a).pow 2).mul (hF a)).sub (hF a)).add
      (((hasDerivAt_id a).const_mul 2).mul (hasDerivAt_phi a)) using 1
    dsimp
    ring
  have hGmono : StrictMonoOn G (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (fun a _ => (hG a).continuousAt.continuousWithinAt)
    · intro a ha
      rw [interior_Ici] at ha
      rw [(hG a).deriv]
      exact mul_pos (mul_pos two_pos ha) (hFp ha)
  have hGzero : G 0 = 0 := by
    have h := Phi_symm 0
    rw [neg_zero] at h
    have ht : nullTail 0 = 1 := by rw [nullTail, neg_zero]; linarith
    simp [G,F,ht]
  have hDlt {a : ℝ} (ha : 0 < a) : 2 < D a := by
    have hg := hGmono (show (0 : ℝ) ∈ Ici 0 by simp) (show a ∈ Ici 0 from ha.le) ha
    rw [hGzero] at hg
    have hv : F a * D a = F a + (a^2 * F a + 2*a*phi a) := by
      dsimp only [D,H]
      field_simp [(hFp ha).ne']
      ring
    apply (lt_of_mul_lt_mul_left · (hFp ha).le)
    rw [hv]
    change 0 < a^2*F a - F a + 2*a*phi a at hg
    linarith only [hg]
  have hden : EqOn branchDenominator (fun a => nullTail a * D a) (Ioi 0) := by
    intro a ha
    unfold branchDenominator upperRisk nullRisk
    dsimp only [D,H,F]
    have h : 1 - nullTail a ≠ 0 := (hFp ha).ne'
    field_simp [h]
    ring
  apply StrictAntiOn.congr _ hden.symm
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun a ha => ((hasDerivAt_nullTail a).mul (hD ha)).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioi] at ha
    change deriv (nullTail * D) a < 0
    rw [((hasDerivAt_nullTail a).mul (hD ha)).deriv]
    have hsmall : H a + a*(-a*H a - H a^2) ≤ 0 := by
      have hlarge := hDlt ha
      dsimp only [D] at hlarge
      have hge : 0 ≤ a^2 + a * H a - 1 := by linarith only [hlarge]
      nlinarith only [mul_nonneg (hHp ha).le hge]
    have hfirst := mul_lt_mul_of_neg_left (hDlt ha) (show -2*phi a < 0 by linarith [phi_pos a])
    have hmills := (le_div_iff₀ ha).mp (mills_upper ha)
    have hsecond := mul_nonpos_of_nonneg_of_nonpos (nullTail_pos a).le hsmall
    unfold nullTail at hsecond ⊢
    nlinarith only [hfirst,hmills,hsecond]

theorem q_branch_ratio {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    {a : ℝ} (ha : B.first ≤ a) :
    qStar δ ε (branchPower δ ε a) =
      (1-ε) / (1 + (δ-nullRisk a) / branchDenominator a) := by
  have hap := B.first_pos.trans_le ha
  have hμ : 0 < δ - nullRisk a := by
    have h := (lt_div_iff₀ (riskGap_pos hap)).mp (B.mass_pos_right ha)
    simpa using h
  have hpos := branchDenominator_pos hap
  have hF := sub_pos.mpr (nullTail_lt_one hap)
  rw [q_along_branch B he ha]
  apply (div_eq_div_iff (add_pos (mul_pos (nullTail_pos a) (riskGap_pos hap)) (mul_pos hF hμ)).ne'
    (add_pos one_pos (div_pos hμ hpos)).ne').2
  unfold branchDenominator
  field_simp [hF.ne', (nullTail_pos a).ne', (riskGap_pos hap).ne']

theorem q_branch_antitone {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun a => qStar δ ε (branchPower δ ε a)) (Ici B.first) := by
  intro a ha b hb hab
  have hap := B.first_pos.trans_le ha
  have hbp := hap.trans hab
  have hμ : 0 < δ - nullRisk a := by
    have h := (lt_div_iff₀ (riskGap_pos hap)).mp (B.mass_pos_right ha)
    simpa using h
  have hr := nullRisk_antitone hap.le hbp.le hab.le
  have hd := branchDenominator_antitone hap hbp hab
  have hp := branchDenominator_pos hbp
  have h := (div_lt_div_of_pos_left hμ hp hd).trans_le
    (div_le_div_of_nonneg_right (sub_le_sub_left hr δ) hp.le)
  change qStar δ ε (branchPower δ ε b) < qStar δ ε (branchPower δ ε a)
  rw [q_branch_ratio B he ha, q_branch_ratio B he hb]
  apply div_lt_div_of_pos_left (sub_pos.mpr he.2)
  · have := div_pos hμ (branchDenominator_pos hap)
    positivity
  · linarith only [h]

/-- Lemma C.5, extended to the endpoints of the threshold's power domain. -/
theorem C5_q_strictMono {δ ε : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) :
    StrictMonoOn (qStar δ ε) (Icc 0 B.powerCap) := by
  intro u hu v hv huv
  have hvp := hu.1.trans_lt huv
  obtain ⟨b, hb, hbr⟩ := B.largest_root he ⟨hvp,hv.2⟩
  have hbb := root_branchPower he.1 hbr.1.1 hbr.1.2
  rcases hu.1.eq_or_lt with h | hup
  · rw [← h, qStar_zero, ← hbb, q_branch_ratio B he hb]
    have hμ : 0 < δ - nullRisk b := by
      have h := (lt_div_iff₀ (riskGap_pos hbr.1.1)).mp (B.mass_pos_right hb)
      simpa using h
    exact div_pos (sub_pos.mpr he.2)
      (add_pos one_pos (div_pos hμ (branchDenominator_pos hbr.1.1)))
  · obtain ⟨a, ha, har⟩ := B.largest_root he ⟨hup,hu.2⟩
    have haa := root_branchPower he.1 har.1.1 har.1.2
    have hba : b < a := by
      by_contra! hab
      have h := (B.powerAntitone he).antitoneOn ha hb hab
      rw [haa,hbb] at h
      exact (not_le_of_gt huv) h
    rw [← haa, ← hbb]
    exact q_branch_antitone B he hb ha hba

theorem C3_power_at_least {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ u : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hatom : μ.real {0} = 1 - ε) (hlam : 0 < lam) (h : State μ δ σ lam a τ)
    (hu₀ : 0 ≤ u) (hu : u ≤ nonzeroPower μ ε a τ) :
    qStar δ ε u <
        (1 - ε) * nullTail a / ((1 - ε) * nullTail a + ε * nonzeroPower μ ε a τ) := by
  obtain ⟨hdom, hfd⟩ := state_tradeoff B hd he hatom hlam h
  exact ((C5_q_strictMono B he).monotoneOn ⟨hu₀,hu.trans hdom.2.le⟩
    ⟨hdom.1.le,hdom.2.le⟩ hu).trans_lt hfd

theorem q_branch_tendsto {δ ε : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun a => qStar δ ε (branchPower δ ε a)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun a => nullTail a * (upperRisk a - nullRisk a)) atTop (𝓝 0) := by
    have ht := (nullTail_tendsto.add (nullTail_poly_tendsto 2)).sub
      (nullTail_tendsto.mul nullRisk_tendsto)
    simp only [add_zero, mul_zero, sub_zero] at ht
    apply ht.congr
    intro a
    unfold upperRisk
    ring
  have hden := hnum.add (((tendsto_const_nhds (x := (1 : ℝ))).sub nullTail_tendsto).mul
    ((tendsto_const_nhds (x := δ)).sub nullRisk_tendsto))
  simp only [sub_zero, one_mul, zero_add] at hden
  have hr := (hnum.const_mul (1-ε)).div hden hd.ne'
  simp only [mul_zero, zero_div] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop B.first] with a ha
  rw [q_along_branch B he ha]
  change (1 - ε) * (nullTail a * (upperRisk a - nullRisk a)) / _ = _
  ring

theorem Boundary.q_cont {δ ε : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (qStar δ ε) (Icc 0 B.powerCap) := by
  intro u hu
  by_cases hzero : u = 0
  · subst u
    rw [ContinuousWithinAt, qStar_zero]
    apply Metric.tendsto_nhds.2
    intro e he'
    obtain ⟨x, hx⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (q_branch_tendsto B hd he) e he')
    let X := max x B.first
    have hX : X ∈ Ici B.first := by exact le_max_right x B.first
    have hpos := (B.toPower he X hX).1
    have hevent : ∀ᶠ u in 𝓝[Icc 0 B.powerCap] (0 : ℝ), u < branchPower δ ε X :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const hpos
    filter_upwards [hevent, self_mem_nhdsWithin (s := Icc 0 B.powerCap) (a := (0 : ℝ))] with v hv hvc
    by_cases hz : v = 0
    · simp [hz, qStar_zero, he']
    obtain ⟨a, ha, hr⟩ := B.largest_root he (show v ∈ Ioc 0 B.powerCap from
      ⟨lt_of_le_of_ne hvc.1 (Ne.symm hz), hvc.2⟩)
    have h := root_branchPower he.1 hr.1.1 hr.1.2
    rw [← h] at hv ⊢
    have hXa : X ≤ a := by
      by_contra! hlt
      exact (not_lt_of_gt ((B.powerAntitone he) (show a ∈ Ici B.first from ha) hX hlt)) hv
    exact hx a ((le_max_left _ _).trans hXa)
  · have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hzero)
    have h := B.q_cont_positive he (x := u) ⟨hpos, hu.2⟩
    have hle : 𝓝[Icc 0 B.powerCap] u ≤ 𝓝[Ioc 0 B.powerCap] u := by
      rw [nhdsWithin_le_iff]
      filter_upwards [self_mem_nhdsWithin (s := Icc 0 B.powerCap) (a := u),
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_const_lt hpos] with v hv hv'
      exact ⟨hv', hv.2⟩
    exact h.mono_left hle

abbrev experiment (n p : ℕ → ℕ) (prior : Measure ℝ) (σ : ℝ) (i : ℕ) :=
  sampleLaw (n i) (p i) prior σ

def countFalseNorm {n p : ℕ} (s : Sample n p) (b : E p) : ℝ :=
  (falseCount (coefficients s) b : ℝ) / p

def countTrueNorm {n p : ℕ} (s : Sample n p) (b : E p) : ℝ :=
  (trueCount (coefficients s) b : ℝ) / p

def countSignalNorm {n p : ℕ} (s : Sample n p) : ℝ :=
  ((support (coefficients s)).card : ℝ) / p

def vLimit (ε a : ℝ) : ℝ := (1 - ε) * nullTail a

def tLimit (prior : Measure ℝ) (ε a τ : ℝ) : ℝ := ε * nonzeroPower prior ε a τ

def predictedFDP (prior : Measure ℝ) (ε a τ : ℝ) : ℝ :=
  vLimit ε a / (vLimit ε a + tLimit prior ε a τ)

def UniformCounts (n p : ℕ → ℕ) (prior : Measure ℝ) (σ lo hi : ℝ) (fd td : ℝ → ℝ) : Prop :=
  ∀ e > 0, HighProb (experiment n p prior σ) (fun _ s =>
    ∀ t ∈ Icc lo hi, ∀ b, KKT s.1 (response s) t b →
      |countFalseNorm s b - fd t| ≤ e ∧ |countTrueNorm s b - td t| ≤ e)

theorem fdp_normalized {n p : ℕ} (hp : 0 < p) (s : Sample n p) (b : E p) :
    fdp (coefficients s) b = countFalseNorm s b /
      max (countFalseNorm s b + countTrueNorm s b) (1 / (p : ℝ)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  unfold fdp countFalseNorm countTrueNorm
  rw [← add_div, ← Nat.cast_add, counts_add,
    max_div_div_right hp'.le _ _, Nat.cast_max, Nat.cast_one]
  rw [div_div_div_cancel_right₀ hp'.ne']

theorem tpp_normalized {n p : ℕ} (hp : 0 < p) (s : Sample n p) (b : E p) :
    tpp (coefficients s) b = countTrueNorm s b /
      max (countSignalNorm s) (1 / (p : ℝ)) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  unfold tpp countTrueNorm countSignalNorm
  rw [max_div_div_right hp'.le _ _, Nat.cast_max, Nat.cast_one]
  rw [div_div_div_cancel_right₀ hp'.ne']

theorem ratio_error {x y X Y m e : ℝ}
    (hm : 0 < m) (hy : m ≤ y) (hY : m ≤ Y) (hX : |X| ≤ 1)
    (hx : |x-X| ≤ e) (he : |y-Y| ≤ e) :
    |x/y - X/Y| ≤ e / m + e / m^2 := by
  have hy' := hm.trans_le hy
  have hY' := hm.trans_le hY
  have he' : 0 ≤ e := (abs_nonneg _).trans he
  have heq : x/y - X/Y = (x-X)/y + X*(Y-y)/(y*Y) := by
    field_simp [hy'.ne', hY'.ne']
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div, abs_of_pos hy']
    exact div_le_div_of_nonneg_right hx hy'.le |>.trans (div_le_div_of_nonneg_left he' hm hy)
  · rw [abs_div, abs_mul, abs_sub_comm Y y, abs_of_pos (mul_pos hy' hY')]
    have hprod : m^2 ≤ y*Y := by
      rw [sq]
      exact mul_le_mul hy hY hm.le hy'.le
    have hn : |X| * |y - Y| ≤ e := by
      calc
        _ ≤ 1 * |y-Y| := mul_le_mul_of_nonneg_right hX (abs_nonneg _)
        _ ≤ _ := by simpa using he
    exact (div_le_div_of_nonneg_right hn (mul_nonneg hy'.le hY'.le)).trans
      (div_le_div_of_nonneg_left he' (sq_pos_of_pos hm) hprod)

theorem tpp_le_support {p : ℕ} (β b : E p) :
    tpp β b ≤ ((support b).card : ℝ) / (max (support β).card 1 : ℕ) := by
  unfold tpp trueCount
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₁ := support b) (s₂ := support β))

theorem highProb_two_ranges {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {P : ∀ i, Ω i → ℝ → Prop} {lo hi : ℝ}
    (hC : HighProb μ (fun i ω => ∀ t ∈ Icc lo hi, P i ω t))
    (hT : HighProb μ (fun i ω => ∀ t > hi, P i ω t)) :
    HighProb μ (fun i ω => ∀ t ≥ lo, P i ω t) :=
  highProb_mono (highProb_and hC hT) (Eventually.of_forall fun _ _ ⟨h, h'⟩ t ht =>
    if hc : t ≤ hi then h t ⟨ht, hc⟩ else h' t (lt_of_not_ge hc))

def TradeoffEvent {n p : ℕ} (δ ε cap η : ℝ) (s : Sample n p) (lam : ℝ) : Prop :=
  ∀ b, KKT s.1 (response s) lam b →
    tpp (coefficients s) b ∈ Icc 0 cap ∧
      qStar δ ε (tpp (coefficients s) b) - η ≤ fdp (coefficients s) b

theorem penalty_tail {n p : ℕ → ℕ} {μ : Measure ℝ} {δ ε σ η : ℝ}
    (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1) (hd : 0 < δ) (hη : 0 < η)
    (hp : ∀ᶠ i in atTop, 0 < p i)
    (hcnt : HighProb (experiment n p μ σ) (fun _ s => ε/2 ≤ countSignalNorm s))
    (hTail : ∀ c > 0, ∃ L : ℝ, 0 < L ∧
      HighProb (experiment n p μ σ) (fun i s =>
        ∀ lam > L, ∀ b, KKT s.1 (response s) lam b → ((support b).card : ℝ) / p i ≤ c)) :
    ∃ L : ℝ, 0 < L ∧ HighProb (experiment n p μ σ) (fun _ s =>
      ∀ lam > L, TradeoffEvent δ ε B.powerCap η s lam) := by
  have hcap : 0 < B.powerCap := (B.power_range he (le_refl B.first)).1
  have h : ContinuousWithinAt (qStar δ ε) (Icc 0 B.powerCap) 0 :=
    B.q_cont hd he (x := 0) ⟨le_refl _, hcap.le⟩
  rw [ContinuousWithinAt, qStar_zero] at h
  have hd₀ := Metric.tendsto_nhds.1 h η hη
  obtain ⟨bnd, hbnd, hbnd'⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 hd₀)
  let c := (ε / 2) * (min bnd B.powerCap) / 2
  have hc : 0 < c := div_pos (mul_pos (div_pos he.1 two_pos) (lt_min hbnd hcap)) two_pos
  obtain ⟨L, hL, h⟩ := hTail c hc
  refine ⟨L, hL, highProb_mono (highProb_and hcnt h) ?_⟩
  filter_upwards [hp] with i hi s ⟨hemp, hcard⟩ lam hlam b hb
  let u := tpp (coefficients s) b
  have hu : 0 ≤ u := (tpp_mem _ _).1
  have hcc := hcard lam hlam b hb
  have he' : 0 < ε / 2 := div_pos he.1 two_pos
  have hup : u ≤ c / (ε / 2) := by
    dsimp [u]
    rw [tpp_normalized hi]
    have hsub : countTrueNorm s b ≤ ((support b).card : ℝ) / p i :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
        (by positivity)
    exact (div_le_div_of_nonneg_right (hsub.trans hcc) (by positivity)).trans
      (div_le_div_of_nonneg_left hc.le he' (hemp.trans (le_max_left _ _)))
  have hup' : u ≤ min bnd B.powerCap / 2 := by
    convert hup using 1
    dsimp [c]
    field_simp [he.1.ne']
  let u₀ := min bnd B.powerCap / 2
  have hu₀ : 0 ≤ u₀ := div_nonneg (le_min hbnd.le hcap.le) two_pos.le
  have hcap₀ : u₀ ≤ B.powerCap := by dsimp [u₀]; linarith [min_le_right bnd B.powerCap]
  have hmem : u ∈ Icc 0 B.powerCap := ⟨hu, hup'.trans hcap₀⟩
  have hmem₀ : u₀ ∈ Icc 0 B.powerCap := ⟨hu₀,hcap₀⟩
  have hdist : dist u₀ 0 < bnd := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu₀]
    dsimp [u₀]
    linarith [min_le_left bnd B.powerCap]
  have hh := hbnd' hdist hmem₀
  rw [Real.dist_eq, sub_zero] at hh
  have hq := (C5_q_strictMono B he).monotoneOn hmem hmem₀ hup'
  refine ⟨hmem, ?_⟩
  linarith only [hq, hh, le_abs_self (qStar δ ε u₀), fdp_nonneg (coefficients s) b]

/-- Part (c) is a direct specialization of the event that is simultaneous in
the penalty, allowing data-dependent choices of λ. -/
theorem adaptive_penalty {n p : ℕ → ℕ} {μ : Measure ℝ} {δ ε σ cap η lo : ℝ}
    (h : HighProb (experiment n p μ σ) (fun _ s =>
      ∀ t ≥ lo, TradeoffEvent δ ε cap η s t))
    (choosePenalty : ∀ i, Design (n i) (p i) → E (n i) → ℝ)
    (hb : ∀ i X y, lo ≤ choosePenalty i X y) :
    HighProb (experiment n p μ σ) (fun i s =>
      TradeoffEvent δ ε cap η s (choosePenalty i s.1 (response s))) :=
  highProb_mono h (Eventually.of_forall fun i s hs => hs _ (hb i s.1 (response s)))

theorem average_iid_finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hf : Measurable f) (hfi : Integrable f μ) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) :
    ∀ e > 0, HighProb (fun i => Measure.pi fun _ : Fin (d i) => μ) (fun i v =>
      |(∑ j : Fin (d i), f (v j)) / (d i : ℝ) - ∫ x, f x ∂μ| ≤ e) := by
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => f (ω i)
  have hMP (i : ℕ) : MeasurePreserving (Function.eval i) ν μ :=
    measurePreserving_eval_infinitePi _ i
  have hm (i : ℕ) : Measurable (X i) := hf.comp (hMP i).measurable
  have hIn : iIndepFun X ν := iIndepFun_infinitePi (fun _ : ℕ => hf)
  have hX : Integrable (X 0) ν := (hMP 0).integrable_comp_of_integrable hfi
  have hLaw : ∀ i, IdentDistrib (X i) (X 0) ν ν := by
    intro i
    refine ⟨(hm i).aemeasurable, (hm 0).aemeasurable, ?_⟩
    change ν.map (f ∘ Function.eval i) = ν.map (f ∘ Function.eval 0)
    rw [← Measure.map_map hf (hMP i).measurable, (hMP i).map_eq,
      ← Measure.map_map hf (hMP 0).measurable, (hMP 0).map_eq]
  have ha := strong_law_ae_real X hX (fun _ _ h => hIn.indepFun h) hLaw
  have hmean : (∫ ω, X 0 ω ∂ν) = ∫ x, f x ∂μ := by
    have hm' : AEStronglyMeasurable f (ν.map (Function.eval 0)) := by
      rw [(hMP 0).map_eq]
      exact hfi.aestronglyMeasurable
    rw [← (hMP 0).map_eq]
    exact (integral_map (hMP 0).measurable.aemeasurable hm').symm
  rw [hmean] at ha
  have hprob := tendstoInMeasure_of_tendsto_ae (μ := ν)
    (fun k => (Measurable.div_const (Finset.measurable_fun_sum _ fun j _ => hm j) (k : ℝ)).aestronglyMeasurable)
    ha
  intro e he
  have ht := (tendstoInMeasure_iff_norm.1 hprob e he).comp hd
  have hshift : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ => fun j : Fin k => ω j) ν
      (Measure.pi fun _ : Fin k => μ) := by
    intro k
    let E : Fin k ≃ Finset.range k :=
      ⟨fun j => ⟨j.val, Finset.mem_range.2 j.isLt⟩,
        fun j => ⟨j.val, Finset.mem_range.1 j.2⟩, fun _ => rfl, fun _ => rfl⟩
    have hRes : MeasurePreserving (Finset.range k).restrict ν
        (Measure.pi fun _ : Finset.range k => μ) :=
      ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
    exact (measurePreserving_piCongrLeft (fun _ : Fin k => μ) E.symm).comp hRes
  unfold HighProb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => zero_le _
  apply Eventually.of_forall
  intro i
  dsimp only
  rw [← (hshift (d i)).map_eq, Measure.map_apply (hshift (d i)).measurable]
  · apply measure_mono
    intro ω hω
    have hh : e < |(∑ j : Fin (d i), f (ω j)) / (d i : ℝ) - ∫ x, f x ∂μ| :=
      lt_of_not_ge hω
    rw [Fin.sum_univ_eq_sum_range (f := fun j => f (ω j))] at hh
    simpa [Real.norm_eq_abs, X, Function.comp_def] using hh.le
  · apply MeasurableSet.compl
    exact measurableSet_le (f := fun v : Fin (d i) → ℝ => |(∑ j, f (v j)) / (d i : ℝ) - ∫ x, f x ∂μ|) (by fun_prop) measurable_const

theorem sample_coefficients_push {n p : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) :
    MeasurePreserving (fun s : Sample n p => s.2.1) (sampleLaw n p μ σ)
      (Measure.pi fun _ : Fin p => μ) := by
  unfold sampleLaw
  letI : IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin p => gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)) :=
    ⟨by rw [Measure.pi_univ]; simp [measure_univ]⟩
  exact measurePreserving_fst.comp measurePreserving_snd

theorem sample_noise_push {n p : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) :
    MeasurePreserving (fun s : Sample n p => s.2.2) (sampleLaw n p μ σ)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (⟨σ^2, sq_nonneg _⟩ : ℝ≥0)) := by
  unfold sampleLaw
  letI : IsProbabilityMeasure (Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin p => gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)) :=
    ⟨by rw [Measure.pi_univ]; simp [measure_univ]⟩
  exact measurePreserving_snd.comp measurePreserving_snd

theorem signal_fraction_lln {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ : ℝ} (hDim : WorkingDimensions n p δ) (hatom : μ.real {0} = 1 - ε) :
    ∀ e > 0, HighProb (experiment n p μ σ) (fun _ s => |countSignalNorm s - ε| ≤ e) := by
  let H : Set ℝ := ({0} : Set ℝ)ᶜ
  let f : ℝ → ℝ := H.indicator (fun _ => 1)
  have hs : MeasurableSet H := (measurableSet_singleton _).compl
  have hf : Measurable f := measurable_const.indicator hs
  have him : (∫ x, f x ∂μ) = ε := by
    rw [integral_indicator hs, setIntegral_const, nonzero_mass hatom, smul_eq_mul, mul_one]
  intro e he
  have ht := average_iid_finite μ f hf ((integrable_const _).indicator hs) p hDim.2.1 e he
  rw [him] at ht
  unfold HighProb at *
  apply ht.congr
  intro i
  dsimp only
  rw [← (sample_coefficients_push μ σ (n := n i) (p := p i)).map_eq, Measure.map_apply (by fun_prop)]
  · congr 1
    ext s
    have hsum : ((support (coefficients s)).card : ℝ) = ∑ j, f (s.2.1 j) := by
      calc
        _ = ∑ _j ∈ support (coefficients s), (1 : ℝ) := by simp [Finset.sum_const]
        _ = _ := by
          rw [support, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          simp [f, H, Set.indicator, coefficients, ite_not]
    simp [countSignalNorm, hsum]
  · apply MeasurableSet.compl
    exact measurableSet_le (f := fun v : Fin (p i) → ℝ => |(∑ j, f (v j)) / (p i : ℝ) - ε|) (by fun_prop) measurable_const

theorem minimizes_kkt {n p : ℕ} {X : Design n p} {y : E n}
    {lam : ℝ} (hlam : 0 < lam) {b : E p}
    (hmin : ∀ w, objective X y lam b ≤ objective X y lam w) :
    KKT X y lam b := by
  intro j
  let e : E p := EuclideanSpace.single j 1
  let c := correlation X (residual X y b) j
  let k := ‖X.toEuclideanLin e‖^2
  have hk : 0 ≤ k := sq_nonneg _
  have h1 (x : ℝ) : l1 (b+x•e) - l1 b = |b j+x| - |b j| := by
    let S := (Finset.univ : Finset (Fin p)).erase j
    have hsum : (∑ i ∈ S, |(b+x•e) i|) = ∑ i ∈ S, |b i| := by
      apply Finset.sum_congr rfl
      intro i hi
      have hj : i ≠ j := (Finset.mem_erase.mp hi).1
      change |b i + x * e i| = |b i|
      simp [e, EuclideanSpace.single_apply, hj]
    have hcut (w : E p) : l1 w = (∑ i ∈ S, |w i|) + |w j| :=
      (Finset.sum_erase_add (Finset.univ : Finset (Fin p)) (fun i => |w i|)
        (Finset.mem_univ j)).symm
    rw [hcut (b+x•e), hcut b, hsum]
    change _ + |b j + x*e j| - _ = _
    simp [e, EuclideanSpace.single_apply]
  have hc : inner ℝ (residual X y b) (X.toEuclideanLin e) = c := by
    rw [← LinearMap.adjoint_inner_left]
    change inner ℝ (correlation X (residual X y b)) (EuclideanSpace.single j 1) = _
    simp [EuclideanSpace.inner_single_right, c]
  have hDiff (x : ℝ) :
      0 ≤ k*x^2/2-c*x+lam*(|b j+x|-|b j|) := by
    have h := hmin (b+x•e)
    have hh : y-X.toEuclideanLin (b+x•e) = residual X y b - x•(X.toEuclideanLin e) := by
      rw [map_add, map_smul]
      unfold residual
      abel
    unfold objective at h
    rw [hh, norm_sub_sq_real (residual X y b), real_inner_smul_right, hc,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    change ‖residual X y b‖^2/2 + lam*l1 b ≤ _ at h
    have hh' := h1 x
    dsimp [k]
    nlinarith only [h, congrArg (lam*·) hh']
  have hBound (x : ℝ) : 0 ≤ k*x^2/2-c*x+lam*|x| := by
    linarith only [hDiff x, mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (abs_add_le (b j) x)) hlam.le]
  have hupper : c ≤ lam := by
    by_contra! h
    let x := (c-lam)/(k+1)
    have hx : 0 < x := div_pos (sub_pos.mpr h) (by positivity)
    have hEq : x*(k+1) = c-lam := (div_mul_cancel₀ _ (by positivity : k+1 ≠ 0))
    have hpt := hBound x
    rw [abs_of_pos hx] at hpt
    nlinarith only [hpt, congrArg (·*x) hEq, mul_nonneg hk (sq_nonneg x), sq_pos_of_pos hx]
  have hlower : -lam ≤ c := by
    by_contra! h
    let x := (c+lam)/(k+1)
    have hx : x < 0 := by
      apply (div_lt_iff₀ (show 0 < k+1 by positivity)).2
      linarith
    have hEq : x*(k+1) = c+lam := (div_mul_cancel₀ _ (by positivity : k+1 ≠ 0))
    have hpt := hBound x
    rw [abs_of_neg hx] at hpt
    nlinarith only [hpt, congrArg (·*x) hEq, mul_nonneg hk (sq_nonneg x), sq_pos_of_ne_zero hx.ne]
  have hsg : lam * score X y lam b j = c := congrArg (fun v : E p => v j) (score_identity X y hlam.ne' b)
  have hsg' : score X y lam b j = c/lam := (eq_div_iff hlam.ne').2 (by linarith only [hsg])
  refine ⟨?_, ?_⟩
  · rw [hsg', abs_div, abs_of_pos hlam, div_le_one hlam]
    exact abs_le.mpr ⟨hlower,hupper⟩
  · intro _hj
    let f := fun t : ℝ => k*(t*b j)^2/2 - c*(t*b j) + lam*t*|b j|
    have hlocal : IsLocalMin f 0 := by
      have hev : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioi (-1 : ℝ) := isOpen_Ioi.mem_nhds (by norm_num : 0 ∈ Ioi (-1 : ℝ))
      apply hev.mono
      intro t ht
      have hb' : |b j+t*b j| = (1+t)*|b j| := by
        rw [show b j+t*b j = (1+t)*b j by ring, abs_mul, abs_of_pos (by linarith [show -1 < t from ht])]
      have hh := hDiff (t*b j)
      rw [hb'] at hh
      change f 0 ≤ f t
      dsimp [f]
      linarith only [hh]
    have hDeriv : HasDerivAt f (-(c*b j)+lam*|b j|) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul_const (b j)
      convert (((h.pow 2).const_mul k).div_const 2).sub (h.const_mul c) |>.add
        (((hasDerivAt_id (0 : ℝ)).const_mul lam).mul_const |b j|) using 1
      norm_num
    have hh := hlocal.hasDerivAt_eq_zero hDeriv
    rw [hsg']
    apply (mul_right_cancel₀ hlam.ne')
    field_simp [hlam.ne']
    linarith only [hh]

theorem kkt_iff_objective_minimum {n p : ℕ} {X : Design n p} {y : E n}
    {lam : ℝ} (hlam : 0 < lam) {b : E p} :
    KKT X y lam b ↔ ∀ w, objective X y lam b ≤ objective X y lam w :=
  ⟨kkt_minimizes hlam, minimizes_kkt hlam⟩

/-- A positive penalty makes the continuous finite-dimensional objective
coercive, so the KKT solution sets used below are nonempty. -/
theorem lasso_kkt_exists {n p : ℕ} (X : Design n p) (y : E n) {lam : ℝ}
    (hlam : 0 < lam) : ∃ b, KKT X y lam b := by
  have hnorm (b : E p) : ‖b‖ ≤ l1 b := by
    apply le_of_sq_le_sq _ (l1_nonneg b)
    rw [sq_norm_eq]
    calc
      _ ≤ ∑ j, l1 b * |b j| := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (b j), pow_two]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun k _ => abs_nonneg (b k)) (Finset.mem_univ j)) (abs_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← l1, pow_two]
  have hobj : Continuous (objective X y lam) := by
    unfold objective l1
    have hx : Continuous (X.toEuclideanLin : E p → E n) :=
      X.toEuclideanLin.continuous_of_finiteDimensional
    have hsum : Continuous (fun b : E p => ∑ j, |b j|) :=
      continuous_finset_sum _ fun j _ => (PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) j).abs
    exact (((continuous_const.sub hx).norm.pow 2).div_const _).add (continuous_const.mul hsum)
  let R := objective X y lam 0 / lam
  have hlarge : ∀ᶠ b : E p in cocompact (E p), objective X y lam 0 ≤ objective X y lam b := by
    filter_upwards [(isCompact_closedBall (0 : E p) R).compl_mem_cocompact] with b hb
    have hn : R ≤ ‖b‖ := by
      exact (lt_of_not_ge (by simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right] using hb)).le
    have hcost := (div_le_iff₀ hlam).mp (hn.trans (hnorm b))
    change objective X y lam 0 ≤ ‖y - X.toEuclideanLin b‖ ^ 2 / 2 + lam * l1 b
    nlinarith only [hcost, sq_nonneg ‖y - X.toEuclideanLin b‖]
  obtain ⟨b,hb⟩ := hobj.exists_forall_le' 0 hlarge
  exact ⟨b,minimizes_kkt hlam hb⟩

namespace External

/-- Bayati and Montanari [3], Proposition 1.3 and Corollary 1.7, including
the continuous dependence on positive λ of τ(α(λ)) from Appendix A.2. -/
axiom bayatiMontanari_state {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) :
    ∃ a τ : ℝ → ℝ, ContinuousOn a (Ioi 0) ∧ ContinuousOn τ (Ioi 0) ∧
      ∀ lam > 0, State μ δ σ lam (a lam) (τ lam) ∧
        ∀ a' τ', State μ δ σ lam a' τ' → a' = a lam ∧ τ' = τ lam

/-- Bogdan, van den Berg, Su and Candès [6], Theorem 1, specifically the
normalized-count limits (5), (9), (10) in its proof, with general σ>0
obtained by scaling. This is the external result used in Lemma A.1. -/
axiom bogdan_fixed_counts {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ : ℝ} (hDim : WorkingDimensions n p δ)
    (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) (hState : State μ δ σ lam a τ) :
    ∀ e > 0, HighProb (experiment n p μ σ) (fun _ s =>
      ∀ b, KKT s.1 (response s) lam b →
        |countFalseNorm s b - vLimit ε a| ≤ e ∧ |countTrueNorm s b - tLimit μ ε a τ| ≤ e)

/-- Vershynin [36], Bai–Yin law (Theorem 5.31) / Gaussian extreme singular
value bound (Corollary 5.35), in the normalization Var(X_ij)=1/n. -/
axiom vershynin_op_bound {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ σ : ℝ} (hd : 0 < δ) (hDim : WorkingDimensions n p δ) :
    ∃ M > 0, HighProb (experiment n p μ σ) (fun _ s =>
      (∀ u, ‖correlation s.1 u‖ ≤ M * ‖u‖) ∧
      (∀ v, ‖s.1.toEuclideanLin v‖ ≤ M * ‖v‖))

end External

theorem card_large_mul_le_l1 {p : ℕ} (v : E p) (a : ℝ) :
    ((large v a).card : ℝ) * a ≤ l1 v := by
  calc
    _ = ∑ _j ∈ large v a, a := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ large v a, |v j| := Finset.sum_le_sum fun j hj => (mem_large _ _ _).mp hj
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)

/-- In the approximate-minimum argument of Bayati–Montanari Lemma 3.1, take
the near-equicorrelation set and add the large remaining coordinates.
The rest of the displacement has norm controlled by its ℓ1 penalty. -/
theorem B2_displacement {n p : ℕ} {X : Design n p} {y : E n}
    {b₀ b₁ : E p} {lam₀ lam₁ a C M κ ρ m : ℝ}
    (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (ha : 0 < a)
    (hb₀ : KKT X y lam₀ b₀) (hb₁ : KKT X y lam₁ b₁)
    (hM : 0 ≤ M) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hl₀ : l1 b₀ ≤ C*p) (hl₁ : l1 b₁ ≤ C*p)
    (hop : ∀ v, ‖X.toEuclideanLin v‖ ≤ M * ‖v‖)
    (hrest : ∀ J : Finset (Fin p), (J.card : ℝ) ≤ ρ*p →
      restrictedLower X (near (score X y lam₀ b₀) a ∪ J) κ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hρ : m*C / (lam₀*a) ≤ ρ)
    (hlam : |lam₁-lam₀| ≤ m^2) :
    ‖b₁-b₀‖ ≤
      ((sqrt (2*C) + M*sqrt (C/(lam₀*a))) / κ + sqrt (C/(lam₀*a))) *
        (m * sqrt p) := by
  let r := b₁-b₀
  let T := near (score X y lam₀ b₀) a
  let o := restrictVec (Finset.univ \ T) r
  let J := large o m
  let w := restrictVec (T ∪ J) r
  let v := r-w
  let A := C/(lam₀*a)
  have hA : 0 ≤ A := div_nonneg hC (mul_nonneg hlam₀.le ha.le)
  have he := B2_fit_off_near hlam₀ hlam₁ ha.le hb₀ hb₁ hl₀ hl₁
  have he' : ‖X.toEuclideanLin r‖^2 / 2 + lam₀*a*l1 o ≤ m^2*C*p :=
    he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam hC) (by positivity))
  have hfit : ‖X.toEuclideanLin r‖ ≤ sqrt (2*C) * (m * sqrt p) := by
    have hs : ‖X.toEuclideanLin r‖^2 ≤ 2*C*(m^2*p) := by
      nlinarith only [he', mul_nonneg (mul_nonneg hlam₀.le ha.le) (l1_nonneg o)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow m, sq_sqrt (by positivity : (0 : ℝ) ≤ 2*C), sq_sqrt (by positivity : (0 : ℝ) ≤ p)]
    exact hs
  have hoff : l1 o ≤ A*m^2*p := by
    apply (le_of_mul_le_mul_left · (mul_pos hlam₀ ha))
    have h : lam₀*a*A = C := by dsimp [A]; field_simp [hlam₀.ne', ha.ne']
    nlinarith only [he', sq_nonneg ‖X.toEuclideanLin r‖, congrArg (· * (m^2*p)) h]
  have hJ : (J.card : ℝ) ≤ ρ*p := by
    apply (le_of_mul_le_mul_right · hm)
    have hh := mul_le_mul_of_nonneg_right hρ (show 0 ≤ m*p by positivity)
    have heq : m*C/(lam₀*a) = m*A := by simp [A, mul_div_assoc]
    rw [heq] at hh
    nlinarith only [card_large_mul_le_l1 o m, hoff, hh]
  have htail : ‖v‖^2 ≤ m*l1 o := by
    rw [sq_norm_eq, l1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ T ∪ J
    · change (r j - w j)^2 ≤ _
      rw [show w j = r j by simp [w, restrictVec_apply, hj], sub_self]
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using mul_nonneg hm.le (abs_nonneg (o j))
    · have ht : j ∉ T := fun h => hj (Finset.mem_union_left _ h)
      have hJ' : j ∉ J := fun h => hj (Finset.mem_union_right _ h)
      have hv : v j = o j := by
        change r j - w j = o j
        simp [w, o, restrictVec_apply, ht, hj]
      rw [hv, ← sq_abs (o j), pow_two]
      have h : |o j| ≤ m := le_of_not_ge fun hh => hJ' ((mem_large _ _ _).mpr hh)
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have hvn : ‖v‖ ≤ sqrt A * (m*sqrt p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow m, sq_sqrt hA, sq_sqrt (by positivity : (0 : ℝ) ≤ p)]
    exact htail.trans ((mul_le_mul_of_nonneg_left hoff hm.le).trans (by
      have h := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ A*m^2*p by positivity)
      nlinarith only [h]))
  have hs := hrest J hJ w (supported_restrictVec _ _)
  have hl := norm_sub_le (X.toEuclideanLin r) (X.toEuclideanLin v)
  have hmSub : X.toEuclideanLin w = X.toEuclideanLin r - X.toEuclideanLin v := by
    rw [← map_sub]
    congr 1
    dsimp [v]
    abel
  rw [← hmSub] at hl
  have hwn : ‖w‖ ≤ ((sqrt (2*C) + M*sqrt A)/κ) * (m*sqrt p) := by
    apply (le_of_mul_le_mul_left · hκ)
    have heq : κ*((sqrt (2*C) + M*sqrt A)/κ) = sqrt (2*C) + M*sqrt A := by field_simp [hκ.ne']
    rw [← mul_assoc, heq]
    nlinarith only [hs, hl, hfit, (hop v).trans (mul_le_mul_of_nonneg_left hvn hM)]
  have hr : r = w+v := by dsimp [v]; abel
  change ‖r‖ ≤ _
  rw [hr]
  exact (norm_add_le _ _).trans (by nlinarith only [hwn, hvn])

theorem count_enter_two_sided {n p : ℕ} {X : Design n p} {y : E n}
    {b₀ b₁ : E p} {lam₀ lam₁ a M : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (ha : 0 < a) (hgap : |lam₁ - lam₀| ≤ a * lam₀ / 2)
    (hb₁ : KKT X y lam₁ b₁) (hop : ∀ u, ‖correlation X u‖ ≤ M * ‖u‖) :
    ((support b₁ \ support b₀).card : ℝ) ≤
      (inactiveNear b₀ (score X y lam₀ b₀) a).card +
        (M * ‖X.toEuclideanLin (b₀-b₁)‖)^2 / (a * lam₀ / 2)^2 := by
  let r := residual X y b₁ - residual X y b₀
  have hr : r = X.toEuclideanLin (b₀-b₁) := by dsimp [r,residual]; rw [map_sub]; abel
  let J := large (correlation X r) (a*lam₀/2)
  have hSS : support b₁ \ support b₀ ⊆ inactiveNear b₀ (score X y lam₀ b₀) a ∪ J := by
    intro j hj
    obtain ⟨h₁, h₀⟩ := Finset.mem_sdiff.mp hj
    rw [Finset.mem_union]
    by_cases hg : j ∈ near (score X y lam₀ b₀) a
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hg, h₀⟩)
    right
    rw [show j ∈ J ↔ a*lam₀/2 ≤ |correlation X r j| from mem_large _ _ _]
    have hG : correlation X r j = lam₁ * score X y lam₁ b₁ j -
        lam₀ * score X y lam₀ b₀ j := by
      dsimp [r]
      simp only [correlation, map_sub]
      change correlation X (residual X y b₁) j - correlation X (residual X y b₀) j = _
      rw [← score_identity X y hlam₁.ne' b₁, ← score_identity X y hlam₀.ne' b₀]
      rfl
    rw [hG]
    have hh := abs_sub_abs_le_abs_sub (lam₁ * score X y lam₁ b₁ j)
      (lam₀ * score X y lam₀ b₀ j)
    rw [abs_mul, abs_mul, abs_of_pos hlam₀, abs_of_pos hlam₁,
      score_abs_eq_one hb₁ h₁, mul_one] at hh
    have hneg : |score X y lam₀ b₀ j| ≤ 1-a :=
      le_of_not_ge fun h => hg ((mem_near _ _ _).mpr h)
    have hg' := (abs_le.mp hgap).1
    linarith only [hh, hg', mul_le_mul_of_nonneg_left hneg hlam₀.le]
  have hc := (Finset.card_le_card hSS).trans (Finset.card_union_le _ _)
  have hh : (J.card : ℝ) ≤ (M*‖r‖)^2/(a*lam₀/2)^2 :=
    (le_div_iff₀ (show 0 < (a*lam₀/2)^2 by positivity)).mpr
      (B1_correlation_count X M hop r (by positivity))
  rw [hr] at hh
  exact (show ((support b₁ \ support b₀).card : ℝ) ≤
    (inactiveNear b₀ (score X y lam₀ b₀) a).card + J.card by exact_mod_cast hc).trans
      (add_le_add_right hh _)

theorem continuousOn_nonzeroPower {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {K : Set ℝ} {ε : ℝ} {a τ : ℝ → ℝ}
    (ha : ContinuousOn a K) (hτ : ContinuousOn τ K)
    (hp : ∀ t ∈ K, 0 < a t ∧ 0 < τ t) :
    ContinuousOn (fun t => nonzeroPower μ ε (a t) (τ t)) K := by
  unfold nonzeroPower
  apply ContinuousOn.div_const
  apply continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
  · intro t ht
    exact (select_integrable (hp t ht).1 (τ t)).integrableOn.aestronglyMeasurable
  · intro t ht
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (selectProb_lt_one (hp t ht).1 _).le
    · exact (nullTail_pos _).le.trans (nullTail_le_selectProb (hp t ht).1 _)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro x
    have hx := (continuousOn_const (c := x)).div hτ (fun t ht => (hp t ht).2.ne')
    unfold selectProb
    exact (cont_Phi.comp_continuousOn (hx.sub ha)).add
      (cont_Phi.comp_continuousOn (hx.neg.sub ha))

theorem uniform_counts_to_tradeoff {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lo hi η : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hDim : WorkingDimensions n p δ) (hatom : μ.real {0} = 1 - ε)
    (hη : 0 < η) (hlo : 0 < lo) (hhi : lo ≤ hi)
    {a τ : ℝ → ℝ} (ha : ContinuousOn a (Icc lo hi)) (hτ : ContinuousOn τ (Icc lo hi))
    (hs : ∀ t ∈ Icc lo hi, State μ δ σ t (a t) (τ t))
    (hcounts : UniformCounts n p μ σ lo hi (fun t => vLimit ε (a t))
      (fun t => tLimit μ ε (a t) (τ t))) :
    HighProb (experiment n p μ σ) (fun _ s =>
      ∀ t ∈ Icc lo hi, TradeoffEvent δ ε B.powerCap η s t) := by
  let P := fun t => nonzeroPower μ ε (a t) (τ t)
  let F := fun t => vLimit ε (a t)
  have hP := continuousOn_nonzeroPower (μ := μ) (ε := ε) ha hτ
    (fun t ht => ⟨(hs t ht).1, (hs t ht).2.1⟩)
  have hF : ContinuousOn F (Icc lo hi) := continuousOn_const.mul (cont_nullTail.comp_continuousOn ha)
  have hpos (t : ℝ) (ht : t ∈ Icc lo hi) := state_tradeoff B hd he hatom (hlo.trans_le ht.1) (hs t ht)
  obtain ⟨tM, htM, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hhi) hP
  obtain ⟨tm, htm, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hhi) hF
  have hΔ : 0 < B.powerCap - P tM := sub_pos.mpr (hpos _ htM).1.2
  have hminF : 0 < F tm := mul_pos (sub_pos.mpr he.2) (nullTail_pos _)
  have hucont := isCompact_Icc.uniformContinuousOn_of_continuous (B.q_cont hd he)
  obtain ⟨e, hep, huni⟩ := Metric.uniformContinuousOn_iff.1 hucont (η/2) (by positivity)
  let m := min (F tm / 4) (ε / 4)
  have hmp : 0 < m := lt_min (by positivity) (by exact div_pos he.1 (by norm_num))
  let bound := min e (min (η/2) (B.powerCap - P tM))
  have hbound : 0 < bound := lt_min hep (lt_min (by positivity) hΔ)
  let d := min m (bound / (4 * (1 / m + 1 / m^2)))
  have hdpos : 0 < d := lt_min hmp (by positivity)
  have hdle : d ≤ m := min_le_left _ _
  have hdp : 2*d / m + 2*d/m^2 < bound := by
    have hA : 0 < 1 / m + 1 / m^2 := by positivity
    have h₀ := (le_div_iff₀ (show 0 < 4 * (1/m + 1/m^2) by positivity)).1
      (min_le_right m (bound / (4*(1/m+1/m^2))))
    change d * (4 * (1 / m + 1 / m^2)) ≤ bound at h₀
    calc
      _ = (d * (4 * (1/m + 1/m^2))) / 2 := by ring
      _ ≤ bound / 2 := div_le_div_of_nonneg_right h₀ two_pos.le
      _ < bound := by linarith
  have hp : ∀ᶠ i in atTop, 1/(p i : ℝ) ≤ m := by
    have hev := (tendsto_atTop.1 hDim.2.1) (⌈1/m⌉₊ + 1)
    filter_upwards [hev] with i hi
    have hp : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
    apply (div_le_iff₀ hp).2
    have h' : 1/m ≤ (p i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hi))
    have h'' := (div_le_iff₀ hmp).1 h'
    nlinarith only [h'']
  refine highProb_mono (highProb_and (hcounts d hdpos) (signal_fraction_lln hDim hatom d hdpos)) ?_
  filter_upwards [hp] with i hp' s ⟨hCT, hk⟩ t ht b hb
  obtain ⟨hv, hT⟩ := hCT t ht b hb
  have hpi := (hDim.1 i).2
  have hu := hpos t ht
  have hn : 0 ≤ P t := hu.1.1.le
  have hPm : P t ≤ P tM := hM ht
  have hF' : F tm ≤ F t := hm ht
  have hF1 : |F t| ≤ 1 := by
    have h := nullTail_lt_one (hs t ht).1
    have h' := nullTail_pos (a t)
    unfold F vLimit
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr he.2.le) h'.le)]
    nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr he.2.le), he.1]
  have hFemp : m ≤ countFalseNorm s b := by
    have hh := (abs_le.mp hv).1
    linarith [min_le_left (F tm/4) (ε/4)]
  have hTempty : 0 ≤ countTrueNorm s b := by unfold countTrueNorm; positivity
  have hsum : m ≤ countFalseNorm s b + countTrueNorm s b := by linarith
  have hKemp : m ≤ countSignalNorm s := by
    linarith [(abs_le.mp hk).1, min_le_right (F tm/4) (ε/4), he.1]
  have hTf : tpp (coefficients s) b = countTrueNorm s b / countSignalNorm s := by
    rw [tpp_normalized hpi, max_eq_left (hp'.trans hKemp)]
  have hFf : fdp (coefficients s) b = countFalseNorm s b /
      (countFalseNorm s b + countTrueNorm s b) := by
    rw [fdp_normalized hpi, max_eq_left (hp'.trans hsum)]
  have hT' : tLimit μ ε (a t) (τ t) / ε = P t := by
    unfold tLimit P
    field_simp [he.1.ne']
  have hTa : |tLimit μ ε (a t) (τ t)| ≤ 1 := by
    unfold tLimit
    change |ε * P t| ≤ 1
    rw [abs_of_nonneg (mul_nonneg he.1.le hn)]
    have hpp : P t ≤ 1 := hu.1.2.le.trans (B.power_range he (le_refl B.first)).2
    nlinarith [mul_le_mul_of_nonneg_left hpp he.1.le, he.2]
  have hvfd := ratio_error (X := F t) (Y := F t + tLimit μ ε (a t) (τ t)) (e := 2*d) hmp hsum (by
      unfold tLimit
      change m ≤ F t + ε * P t
      linarith [min_le_left (F tm/4) (ε/4), mul_nonneg he.1.le hn])
    hF1 (hv.trans (by linarith : d ≤ 2*d))
    (by
      have h := abs_add_le (countFalseNorm s b-F t)
        (countTrueNorm s b-tLimit μ ε (a t) (τ t))
      have hE : countFalseNorm s b + countTrueNorm s b -
          (F t + tLimit μ ε (a t) (τ t)) =
        (countFalseNorm s b-F t) + (countTrueNorm s b-tLimit μ ε (a t) (τ t)) := by ring
      rw [hE]
      linarith)
  have huT := ratio_error hmp hKemp (by linarith [min_le_right (F tm/4) (ε/4), he.1])
    hTa (hT.trans (by linarith : d ≤ 2*d)) (hk.trans (by linarith : d ≤ 2*d))
  rw [← hTf, hT'] at huT
  rw [← hFf] at hvfd
  have hdist := huT.trans_lt hdp
  have hPmem : P t ∈ Icc 0 B.powerCap := ⟨hn, hu.1.2.le⟩
  have hUmem : tpp (coefficients s) b ∈ Icc 0 B.powerCap := by
    refine ⟨(tpp_mem _ _).1, ?_⟩
    have h := (lt_of_le_of_lt (le_abs_self _) hdist).le
    linarith [le_trans (min_le_right e (min (η/2) (B.powerCap - P tM)))
      (min_le_right (η/2) (B.powerCap - P tM))]
  refine ⟨hUmem, ?_⟩
  have hq := huni _ hUmem _ hPmem (by
    simpa [Real.dist_eq] using hdist.trans_le (min_le_left e (min (η/2) (B.powerCap - P tM))))
  rw [Real.dist_eq] at hq
  have hFd := (neg_le_abs _).trans_lt (hvfd.trans_lt hdp)
  have hbnd : bound ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hineq := hu.2
  change qStar δ ε (P t) < F t / (F t + tLimit μ ε (a t) (τ t)) at hineq
  linarith only [(le_abs_self _).trans_lt hq, hineq, hFd, hbnd]

namespace External

/-- Bayati–Montanari [3], (3.21)–(3.23), Lemma 3.3 with (5.3), and Theorem 1.8: fixed-penalty
near-equicorrelation frequencies, transferred from the AMP subgradient.
The cutoff is strictly below one, so the limiting clipping atoms are
outside its boundary. -/
axiom bayatiMontanari_score_count {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ : ℝ} (hDim : WorkingDimensions n p δ)
    (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) (hState : State μ δ σ lam a τ)
    {slope : ℝ} (hcut : slope ∈ Ioo (0 : ℝ) 1) :
    ∀ e > 0, HighProb (experiment n p μ σ) (fun i s =>
      ∀ b, KKT s.1 (response s) lam b →
        |((near (score s.1 (response s) lam b) slope).card : ℝ) / p i -
          selected μ ((1-slope)*a) τ| ≤ e)

/-- Bayati–Montanari [3], Theorem 1.5, applied off the atom at zero to obtain
the tail of the nonzero fitted coordinates at a positive coefficient threshold. -/
axiom bayatiMontanari_coefficient_tail {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ : ℝ} (hDim : WorkingDimensions n p δ)
    (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) (hState : State μ δ σ lam a τ)
    {threshold : ℝ} (hcut : 0 < threshold) :
    ∀ e > 0, HighProb (experiment n p μ σ) (fun i s =>
      ∀ b, KKT s.1 (response s) lam b →
        |((large b threshold).card : ℝ) / p i -
          selected μ (a + threshold/τ) τ| ≤ e)


end External

theorem selected_cont_a {μ : Measure ℝ} [IsProbabilityMeasure μ] (τ : ℝ) :
    ContinuousOn (fun a => selected μ a τ) (Ioi 0) := by
  unfold selected
  refine continuousOn_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · intro a ha
    exact (select_integrable ha τ).aestronglyMeasurable
  · intro a ha
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ((nullTail_pos a).le.trans (nullTail_le_selectProb ha _))]
    exact (selectProb_lt_one ha _).le
  · refine Eventually.of_forall fun x => ?_
    unfold selectProb
    exact ((cont_Phi.comp (continuous_const.sub continuous_id)).add
      (cont_Phi.comp (continuous_const.sub continuous_id))).continuousOn

def designLaw (n p : ℕ) : Measure (Design n p) :=
  Measure.pi fun _ : Fin n =>
    Measure.pi fun _ : Fin p => gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)

theorem sample_design_push {n p : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) :
    MeasurePreserving (Prod.fst : Sample n p → Design n p) (sampleLaw n p μ σ)
      (designLaw n p) := by
  exact measurePreserving_fst

namespace External

/-- Vershynin [36], Lemma 5.2, covering numbers of the Euclidean unit sphere,
applied to the coordinate subspace with indices S. -/
axiom vershynin_coordinate_net {p : ℕ} (S : Finset (Fin p)) (r : ℝ) (hr : 0 < r) :
    ∃ N : Finset (E p), (N.card : ℝ) ≤ (1 + 2/r)^S.card ∧
      (∀ w ∈ N, ‖w‖ = 1 ∧ SupportedIn w S) ∧
      ∀ w : E p, ‖w‖ = 1 → SupportedIn w S → ∃ v ∈ N, ‖w-v‖ ≤ r

/-- Rotational invariance of independent Gaussian rows, as in the Gaussian
matrix discussion in Vershynin [36], Section 5.2 and Section 5.3. -/
axiom gaussian_unit_projection {n p : ℕ} (w : E p) (hw : ‖w‖ = 1) :
    MeasurePreserving (fun X : Design n p => (X.toEuclideanLin w).ofLp) (designLaw n p)
      (Measure.pi fun _ : Fin n => gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0))

end External

theorem gaussian_exp_sq_integral {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (∫ x, exp (-(n : ℝ)/(2*r^2) * x^2)
      ∂gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)) ≤ r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let v : ℝ≥0 := ⟨(n : ℝ)⁻¹, by positivity⟩
  have hv : 0 < (v : ℝ) := inv_pos.mpr hn'
  let C := (sqrt (2*π*(v : ℝ)))⁻¹
  let b := (n : ℝ)/(2*r^2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hh : (∫ x, exp (-b*x^2) ∂gaussianReal 0 v) ≤ C * sqrt (π/b) := by
    rw [integral_gaussianReal_eq_integral_smul (show v ≠ 0 by exact_mod_cast hv.ne')]
    rw [← integral_gaussian, ← integral_const_mul]
    apply integral_mono
    · have h := ((((integrable_exp_neg_mul_sq (show 0 < b + (2*(v:ℝ))⁻¹ by positivity)).const_mul C)) :
          Integrable (fun x => C * exp (-(b + (2*(v:ℝ))⁻¹)*x^2)))
      convert h using 1
      funext x
      simp only [gaussianPDFReal, smul_eq_mul, sub_zero, C]
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    · exact (integrable_exp_neg_mul_sq hb).const_mul _
    · intro x
      change gaussianPDFReal 0 v x * exp (-b*x^2) ≤ C * exp (-b*x^2)
      simp only [gaussianPDFReal, sub_zero]
      change C * exp (-x^2/(2*(v:ℝ))) * exp (-b*x^2) ≤ C * exp (-b*x^2)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity [hv, pi_pos])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        (exp_pos _).le
  simp only [neg_div]
  change (∫ x, exp (-b*x^2) ∂gaussianReal 0 v) ≤ r
  apply hh.trans
  have hC : 0 < sqrt (2*π*(v:ℝ)) := sqrt_pos.2 (by positivity)
  unfold C
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hC).2
  apply le_of_sq_le_sq _ (mul_nonneg hr.le (sqrt_nonneg _))
  rw [mul_pow, sq_sqrt (by positivity : 0 ≤ π/b), sq_sqrt (by positivity : 0 ≤ 2*π*(v:ℝ))]
  dsimp [b,v]
  field_simp [hr.ne', hn'.ne', pi_ne_zero]
  ring_nf
  norm_num

theorem gaussian_small_ball {n p : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (σ : ℝ)
    {w : E p} (hw : ‖w‖ = 1) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    sampleLaw n p μ σ {s | ‖s.1.toEuclideanLin w‖ ≤ r} ≤
      ENNReal.ofReal ((exp (1/2)*r)^n) := by
  let G : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n => gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)
  have hmp := (External.gaussian_unit_projection (n := n) w hw).comp
    (sample_design_push (n := n) (p := p) μ σ)
  let S := {v : Fin n → ℝ | ∑ j, (v j)^2 ≤ r^2}
  have hs : MeasurableSet S := measurableSet_le
    (f := fun v : Fin n → ℝ => ∑ j, (v j)^2) (by fun_prop) measurable_const
  have hpre : {s : Sample n p | ‖s.1.toEuclideanLin w‖ ≤ r} =
      (fun s : Sample n p => (s.1.toEuclideanLin w).ofLp) ⁻¹' S := by
    ext s
    change ‖s.1.toEuclideanLin w‖ ≤ r ↔ (∑ j, ((s.1.toEuclideanLin w) j)^2) ≤ r^2
    rw [← sq_norm_eq]
    exact ⟨fun h => pow_le_pow_left₀ (norm_nonneg _) h _, fun h => le_of_sq_le_sq h hr.le⟩
  rw [hpre]
  change sampleLaw n p μ σ (((fun X : Design n p => (X.toEuclideanLin w).ofLp) ∘
    (Prod.fst : Sample n p → Design n p)) ⁻¹' S) ≤ _
  rw [← Measure.map_apply hmp.measurable hs, hmp.map_eq]
  change G S ≤ _
  let b := (n : ℝ)/(2*r^2)
  let F := fun v : Fin n → ℝ => exp (-b * ∑ j, (v j)^2)
  have hf : Measurable F := by unfold F; fun_prop
  have hb : 0 < b := by dsimp [b]; positivity
  have hfi : Integrable F G := Integrable.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hsum : (∫ v, F v ∂G) ≤ r^n := by
    have hF : (∫ v, F v ∂G) =
        (∫ x, exp (-b*x^2) ∂gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0))^n := by
      simp_rw [F, Finset.mul_sum, exp_sum]
      simpa [G] using (integral_fintype_prod_eq_pow (ι := Fin n)
        (μ := gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)) (fun x : ℝ => exp (-(b*x^2))))
    rw [hF]
    have H : (∫ x, exp (-b*x^2) ∂gaussianReal 0 (⟨(n : ℝ)⁻¹, by positivity⟩ : ℝ≥0)) ≤ r := by
      simpa [b, neg_div] using gaussian_exp_sq_integral hn hr
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) H _
  have hin : S ⊆ {v | ENNReal.ofReal (exp (-(n : ℝ)/2)) ≤ ENNReal.ofReal (F v)} := by
    intro v hv
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    have hV : (∑ j, (v j)^2) ≤ r^2 := hv
    have hrb : -b*r^2 = -(n : ℝ)/2 := by dsimp [b]; field_simp [hr.ne']
    rw [← hrb]
    exact mul_le_mul_of_nonpos_left hV (neg_nonpos.mpr hb.le)
  have hm := meas_ge_le_lintegral_div (μ := G) (ε := ENNReal.ofReal (exp (-(n : ℝ)/2)))
    hf.ennreal_ofReal.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr (exp_pos _)) ENNReal.ofReal_ne_top
  have hE : ∫⁻ v, ENNReal.ofReal (F v) ∂G ≤ ENNReal.ofReal (r^n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun v => (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hsum
  refine ((measure_mono hin).trans (hm.trans (ENNReal.div_le_div_right hE _))).trans ?_
  have he : (r^n) / exp (-(n : ℝ)/2) = (exp (1/2)*r)^n := by
    rw [div_eq_mul_inv, ← exp_neg, mul_pow, ← exp_nat_mul]
    rw [show -(-(n : ℝ)/2) = (n : ℝ)*(1/2) by ring, mul_comm]
  rw [← ENNReal.ofReal_div_of_pos (exp_pos _), he]

theorem finite_union_measure {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Finset ι) (E : ι → Set Ω) (c : ℝ≥0∞) (h : ∀ i ∈ T, μ (E i) ≤ c) :
    μ (⋃ i ∈ T, E i) ≤ (T.card : ℝ≥0∞)*c := by
  calc
    _ ≤ ∑ i ∈ T, μ (E i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ T, c := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

theorem restricted_all_tall {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ q σ M : ℝ} (hDim : WorkingDimensions n p δ) (_hδ : 0 < δ) (_hq : 0 ≤ q) (hqd : q < δ)
    (hM : 0 < M)
    (hop : HighProb (experiment n p μ σ) (fun _ s => ∀ v, ‖s.1.toEuclideanLin v‖ ≤ M*‖v‖)) :
    ∃ κ > 0, HighProb (experiment n p μ σ) (fun i s =>
      ∀ S : Finset (Fin (p i)), (S.card : ℝ) ≤ q*p i → restrictedLower s.1 S κ) := by
  classical
  let q' := (q+δ)/2
  have hq' : q < q' := by dsimp [q']; linarith
  have hqδ : q' < δ := by dsimp [q']; linarith
  have hev := hDim.2.2.2.eventually_const_lt hqδ
  let C := exp (1/2)
  have hC : 0 < C := exp_pos _
  let D := 1+4*M
  have hD : 0 < D := by dsimp [D]; positivity
  let E := 2 * D^q * C^q'
  have hE : 0 < E := by dsimp [E]; positivity
  let r := min (min 1 (1/(2*C))) ((1/(2*E))^(1/(q'-q)))
  have hr : 0 < r := lt_min (lt_min one_pos (by positivity)) (by positivity [sub_pos.mpr hq'])
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂ : C*r ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 2*C by positivity)).mp ((show r ≤ 1/(2*C) from (min_le_left _ _).trans (min_le_right _ _)))
    nlinarith only [h]
  have hr₃ : E * r^(q'-q) ≤ 1/2 := by
    have h := Real.rpow_le_rpow hr.le (min_le_right (min 1 (1/(2*C))) _) (sub_nonneg.mpr hq'.le)
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1/(2*E)),
      one_div_mul_cancel (sub_pos.mpr hq').ne', Real.rpow_one] at h
    have hs := (le_div_iff₀ (show 0 < 2*E by positivity)).mp h
    nlinarith only [hs]
  let mesh := r/(2*M)
  have hmesh : 0 < mesh := by dsimp [mesh]; positivity
  choose net hnetcard hnetmem hnetcovers using
    fun i (S : Finset (Fin (p i))) => External.vershynin_coordinate_net S mesh hmesh
  let bad := fun i (s : Sample (n i) (p i)) =>
    ∃ S : Finset (Fin (p i)), (S.card : ℝ) ≤ q*p i ∧
      ∃ w ∈ net i S, ‖s.1.toEuclideanLin w‖ ≤ r
  have hbad : HighProb (experiment n p μ σ) (fun i s => ¬ bad i s) := by
    unfold HighProb
    have hlim : Tendsto (fun i => ENNReal.ofReal ((1/2 : ℝ)^p i)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (show (1/2:ℝ) < 1 by norm_num)).comp hDim.2.1
      have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
      rw [ENNReal.ofReal_zero] at ht
      exact ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ => zero_le _
    filter_upwards [hev] with i hi
    have hpi : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
    have hn : q'*p i < n i := (lt_div_iff₀ hpi).mp hi
    let T : Finset (Finset (Fin (p i))) := (Finset.univ.powerset).filter
      (fun S => (S.card : ℝ) ≤ q * p i)
    let event := fun S : Finset (Fin (p i)) => ⋃ w ∈ net i S,
      {s : Sample (n i) (p i) | ‖s.1.toEuclideanLin w‖ ≤ r}
    have hT : T.card ≤ 2^(p i) := by
      have hh := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (p i))).powerset)
        (fun S => (S.card : ℝ) ≤ q*p i)
      simpa [T, Finset.card_powerset] using hh
    have hcover : {s | ¬ ¬ bad i s} ⊆ ⋃ S ∈ T, event S := by
      intro s hs
      obtain ⟨S, hS, w, hw, he⟩ := not_not.mp hs
      exact mem_iUnion.mpr ⟨S, mem_iUnion.mpr
        ⟨by simp [T, hS], mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hw, he⟩⟩⟩⟩
    have hSingle (S : Finset (Fin (p i))) (hS : S ∈ T) :
        experiment n p μ σ i (event S) ≤ ENNReal.ofReal ((D/r)^(q*p i)*(C*r)^n i) := by
      have hCard : ((net i S).card : ℝ) ≤ (D/r)^(q*p i) := by
        have hmesh' : 1+2/mesh ≤ D/r := by
          unfold mesh D
          apply (le_div_iff₀ hr).2
          field_simp [hr.ne', hM.ne']
          nlinarith only [hr₁, mul_le_mul_of_nonneg_right hr₁ hr.le]
        have hD' : 1 ≤ D/r := (le_div_iff₀ hr).2 (by dsimp [D]; linarith)
        have hrp : ((1+2/mesh)^S.card : ℝ) ≤ (D/r)^S.card :=
          pow_le_pow_left₀ (by positivity) hmesh' _
        exact (hnetcard i S).trans (hrp.trans (by
          rw [← Real.rpow_natCast (D/r)]
          exact Real.rpow_le_rpow_of_exponent_le hD' (Finset.mem_filter.mp hS).2))
      have he := finite_union_measure (experiment n p μ σ i) (net i S)
        (fun w => {s | ‖s.1.toEuclideanLin w‖ ≤ r})
        (ENNReal.ofReal ((C*r)^n i))
        (fun w hw => gaussian_small_ball σ (hnetmem i S w hw).1 (hDim.1 i).1 hr)
      apply he.trans
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCard) _
    have hh := (measure_mono hcover).trans
      (finite_union_measure (experiment n p μ σ i) T event _ hSingle)
    apply hh.trans
    have hCast : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ)^p i) := by
      rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
      exact_mod_cast hT
    refine (mul_le_mul_left hCast _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn' : (C*r)^n i ≤ (C*r)^(q'*p i) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (mul_pos hC hr) (hr₂.trans (by norm_num)) hn.le
    have heq : (2:ℝ)^p i * ((D/r)^(q*p i)*(C*r)^(q'*p i)) =
      (E*r^(q'-q))^(p i) := by
      rw [Real.rpow_mul (by positivity : 0 ≤ D/r), Real.rpow_mul (by positivity : 0 ≤ C*r),
        Real.rpow_natCast, Real.rpow_natCast, ← mul_pow, ← mul_pow]
      congr 1
      rw [Real.div_rpow hD.le hr.le, Real.mul_rpow hC.le hr.le, Real.rpow_sub hr]
      unfold E
      ring
    calc
      _ ≤ (2:ℝ)^p i * ((D/r)^(q*p i)*(C*r)^(q'*p i)) := by
        gcongr
      _ = _ := heq
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hr₃ _
  refine ⟨r/2, by positivity, highProb_mono (highProb_and hop hbad) ?_⟩
  refine Eventually.of_forall fun i s ⟨ho, hn⟩ S hS w hw => ?_
  by_cases hz : w = 0
  · simp [hz]
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hz
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw), inv_mul_cancel₀ hnw.ne']
  have hvs : SupportedIn v S := by
    intro j hj
    apply hw
    apply (mem_support _ _).mpr
    intro hzero
    exact (mem_support _ _).mp hj (by change ‖w‖⁻¹ * w j = 0; simp [hzero])
  obtain ⟨z, hzN, hzNear⟩ := hnetcovers i S v hv hvs
  have hzLarge : r < ‖s.1.toEuclideanLin z‖ := by
    by_contra! h
    exact hn ⟨S, hS, z, hzN, h⟩
  have hfit := (ho (v-z)).trans (mul_le_mul_of_nonneg_left hzNear hM.le)
  rw [map_sub] at hfit
  have hle : r/2 ≤ ‖s.1.toEuclideanLin v‖ := by
    have heq : M*mesh = r/2 := by dsimp [mesh]; field_simp [hM.ne']
    rw [heq] at hfit
    have hh := norm_sub_le (s.1.toEuclideanLin v) (s.1.toEuclideanLin v - s.1.toEuclideanLin z)
    rw [sub_sub_cancel] at hh
    linarith only [hfit, hh, hzLarge]
  unfold v at hle
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw),
    ← div_eq_inv_mul] at hle
  exact (le_div_iff₀ hnw).mp hle

/-- Fixed-penalty nondegeneracy of the near-equicorrelation set and small
enlargements. The Gaussian lower bound is uniform over all column sets whose
cardinality stays strictly below n. -/
theorem bayatiMontanari_restricted {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ : ℝ} (hDim : WorkingDimensions n p δ)
    (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) (hState : State μ δ σ lam a τ)
    (hd : 0 < δ) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ κ > 0,
      HighProb (experiment n p μ σ) (fun i s =>
        ∀ b, KKT s.1 (response s) lam b →
          ∀ J : Finset (Fin (p i)), (J.card : ℝ) ≤ ρ*p i →
            restrictedLower s.1 (near (score s.1 (response s) lam b) c ∪ J) κ) := by
  have hsel₀ : 0 ≤ selected μ a τ :=
    integral_nonneg (fun x => (nullTail_pos a).le.trans (nullTail_le_selectProb hState.1 (x/τ)))
  have hsel : selected μ a τ < δ := by
    apply (div_lt_one hd).mp
    apply sub_pos.mp
    by_contra! hh
    have hm := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hh hState.1.le) hState.2.1.le
    exact (not_lt_of_ge hm) (hState.2.2.2 ▸ hlam)
  let ρ := (δ - selected μ a τ)/8
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hsel) (by norm_num)
  let q := δ - ρ
  have hq : 0 ≤ q := by dsimp [q,ρ]; linarith only [hd,hsel₀]
  have hqδ : q < δ := by dsimp [q]; linarith only [hρ]
  obtain ⟨M, hM, hO⟩ := External.vershynin_op_bound hd hDim (μ := μ) (σ := σ)
  have hO' := highProb_mono hO (Eventually.of_forall fun _ _ h => h.2)
  obtain ⟨κ, hκ, hRest⟩ := restricted_all_tall hDim hd hq hqδ hM hO'
  have hcont := (selected_cont_a (μ := μ) τ a hState.1).continuousAt
    (isOpen_Ioi.mem_nhds hState.1)
  obtain ⟨d, hd', hD⟩ := Metric.continuousAt_iff.1 hcont ρ hρ
  let c := min (1/2) (d/(2*a))
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by positivity [hState.1]),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have hnear : selected μ ((1-c)*a) τ ≤ selected μ a τ + ρ := by
    have heq := hD (x := (1-c)*a) (by
      rw [Real.dist_eq, show (1-c)*a-a = -(c*a) by ring, abs_neg,
        abs_of_pos (mul_pos hc.1 hState.1)]
      have hh := (le_div_iff₀ (show 0 < 2*a by positivity [hState.1])).mp
        (min_le_right (1/2) (d/(2*a)))
      linarith only [hh,hd'])
    rw [Real.dist_eq] at heq
    linarith only [(le_abs_self _).trans_lt heq]
  have hnearCount := External.bayatiMontanari_score_count hDim he hσ hlam hatom hMom hState hc ρ hρ
  refine ⟨c,hc,ρ,hρ,κ,hκ,highProb_mono (highProb_and hnearCount hRest) ?_⟩
  refine Eventually.of_forall fun i s ⟨hcnt, hrest⟩ b hb J hJ => ?_
  apply hrest _
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
  have hh : ((near (score s.1 (response s) lam b) c).card : ℝ) ≤
      (selected μ a τ+2*ρ)*p i := (div_le_iff₀ hpi).1
        (by linarith only [(abs_le.mp (hcnt b hb)).2, hnear])
  have heq : selected μ a τ+3*ρ ≤ q := by dsimp [q,ρ]; linarith
  have ht : ((near (score s.1 (response s) lam b) c ∪ J).card : ℝ) ≤
      (near (score s.1 (response s) lam b) c).card + J.card := by
    exact_mod_cast Finset.card_union_le (near (score s.1 (response s) lam b) c) J
  nlinarith only [hh,hJ,ht,mul_le_mul_of_nonneg_right heq hpi.le]

theorem fixed_bands {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ : ℝ} (hDim : WorkingDimensions n p δ)
    (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) (hState : State μ δ σ lam a τ)
    {budget : ℝ} (hbudget : 0 < budget) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∃ v > 0, ∃ ρ > 0, ∃ κ > 0,
      HighProb (experiment n p μ σ) (fun i s =>
        ∀ b, KKT s.1 (response s) lam b →
          ((inactiveNear b (score s.1 (response s) lam b) c).card : ℝ) ≤ budget * p i ∧
          ((smallNonzero b v).card : ℝ) ≤ budget * p i ∧
          ∀ J : Finset (Fin (p i)), (J.card : ℝ) ≤ ρ*p i →
            restrictedLower s.1 (near (score s.1 (response s) lam b) c ∪ J) κ) := by
  obtain ⟨c₀, hc₀, ρ, hρ, κ, hκ, hR⟩ :=
    bayatiMontanari_restricted hDim he hσ hlam hatom hMom hState hd
  have hcont := (selected_cont_a (μ := μ) τ) a (show a ∈ Ioi (0 : ℝ) from hState.1)
  have hcont' : ContinuousAt (fun z => selected μ z τ) a :=
    hcont.continuousAt (isOpen_Ioi.mem_nhds hState.1)
  obtain ⟨d, hd, hdist⟩ := Metric.continuousAt_iff.1 hcont' (budget/4) (by positivity)
  let c := min c₀ (d/(2*a))
  have hcp : 0 < c := lt_min hc₀.1 (by positivity [hState.1])
  have hc₁ : c < 1 := (min_le_left _ _).trans_lt hc₀.2
  let v := τ*d/2
  have hvp : 0 < v := by dsimp [v]; positivity [hState.2.1]
  have hnear : |selected μ ((1-c)*a) τ - selected μ a τ| < budget/4 := by
    have h : c*a ≤ d/2 := by
      have hh := (le_div_iff₀ (show 0 < 2*a by positivity [hState.1])).1 (min_le_right c₀ (d/(2*a)))
      linarith only [hh]
    have hh := hdist (x := (1-c)*a) (by
      rw [Real.dist_eq, show (1-c)*a-a = -(c*a) by ring, abs_neg,
        abs_of_pos (mul_pos hcp hState.1)]
      linarith)
    simpa [Real.dist_eq] using hh
  have hsmall : |selected μ (a+v/τ) τ - selected μ a τ| < budget/4 := by
    have h : v/τ = d/2 := by dsimp [v]; field_simp [hState.2.1.ne']
    have hh := hdist (x := a+v/τ) (by rw [Real.dist_eq, h, add_sub_cancel_left, abs_of_pos (div_pos hd two_pos)]; linarith)
    simpa [Real.dist_eq] using hh
  have hfix := External.bogdan_fixed_counts hDim he hσ hlam hatom hMom hState (budget/8) (by positivity)
  have hscore := External.bayatiMontanari_score_count hDim he hσ hlam hatom hMom hState
    ⟨hcp, hc₁⟩ (budget/4) (by positivity)
  have htail := External.bayatiMontanari_coefficient_tail hDim he hσ hlam hatom hMom hState
    hvp (budget/4) (by positivity)
  refine ⟨c, ⟨hcp, hc₁⟩, v, hvp, ρ, hρ, κ, hκ, ?_⟩
  apply highProb_mono (highProb_and hR (highProb_and hfix (highProb_and hscore htail)))
  refine Eventually.of_forall fun i s ⟨hR', hfix', hscore', htail'⟩ b hb => ?_
  obtain ⟨hV, hT⟩ := hfix' b hb
  have hsup : |((support b).card : ℝ) / p i - selected μ a τ| ≤ budget / 4 := by
    rw [selected_split hState.1 he.1 hatom]
    have h := abs_add_le (countFalseNorm s b-vLimit ε a) (countTrueNorm s b-tLimit μ ε a τ)
    have heq : ((support b).card : ℝ) / p i - ((1-ε)*nullTail a + ε*nonzeroPower μ ε a τ) =
        (countFalseNorm s b-vLimit ε a) + (countTrueNorm s b-tLimit μ ε a τ) := by
      rw [← counts_add (coefficients s) b, Nat.cast_add, add_div]
      unfold countFalseNorm countTrueNorm vLimit tLimit
      ring
    rw [heq]
    linarith only [h, hV, hT]
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
  have hnearCard : (inactiveNear b (score s.1 (response s) lam b) c).card + (support b).card =
      (near (score s.1 (response s) lam b) c).card := by
    have h := Finset.card_inter_add_card_sdiff (near (score s.1 (response s) lam b) c) (support b)
    rw [Finset.inter_eq_right.mpr (support_subset_near hb hcp.le)] at h
    simpa [inactiveNear, add_comm] using h
  have htailSub : large b v ⊆ support b := by
    intro j hj
    rw [mem_support]
    intro hz
    simp [mem_large, hz, hvp.not_ge] at hj
  have htailCard : (smallNonzero b v).card + (large b v).card = (support b).card := by
    have h := Finset.card_inter_add_card_sdiff (support b) (large b v)
    rw [Finset.inter_eq_right.mpr htailSub] at h
    have hfil : smallNonzero b v = support b \ large b v := by
      ext j
      simp [smallNonzero, not_le]
    simpa [hfil, add_comm] using h
  refine ⟨?_, ?_, ?_⟩
  · apply (div_le_iff₀ hpi).mp
    have hh : ((inactiveNear b (score s.1 (response s) lam b) c).card : ℝ) / p i =
        ((near (score s.1 (response s) lam b) c).card : ℝ) / p i -
          ((support b).card : ℝ) / p i := by
      have hc : ((inactiveNear b (score s.1 (response s) lam b) c).card : ℝ) +
        (support b).card = (near (score s.1 (response s) lam b) c).card := by exact_mod_cast hnearCard
      rw [← hc, add_div]; ring
    rw [hh]
    linarith [(abs_le.mp (hscore' b hb)).2, (abs_le.mp hsup).1, (abs_lt.mp hnear).2]
  · apply (div_le_iff₀ hpi).mp
    have hh : ((smallNonzero b v).card : ℝ) / p i = ((support b).card : ℝ) / p i -
        ((large b v).card : ℝ) / p i := by
      have hc : ((smallNonzero b v).card : ℝ) + (large b v).card = (support b).card := by
        exact_mod_cast htailCard
      rw [← hc, add_div]; ring
    rw [hh]
    linarith [(abs_le.mp (htail' b hb)).1, (abs_le.mp hsup).2, (abs_lt.mp hsmall).1]
  · intro J hJ w hw
    apply hR' b hb J hJ w
    exact hw.trans (by
      intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · exact Finset.mem_union_left _ ((mem_near _ _ _).mpr
          ((sub_le_sub_left (min_le_left c₀ (d/(2*a))) 1).trans ((mem_near _ _ _).mp h)))
      · exact Finset.mem_union_right _ h)

theorem l1_le_sqrt_dim_mul_norm {p : ℕ} (b : E p) : l1 b ≤ sqrt p * ‖b‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin p))
    (fun _ => 1) (fun j => |b j|)
  simpa [l1, sq_abs, ← sq_norm_eq, sqrt_sq (norm_nonneg b)] using h

/-- Lemma B.5. The coefficient bound is uniform over penalties bounded away
from zero. The large-coordinate/remaining-coordinate norm argument of
(B.14)–(B.17) works for every aspect ratio using `restricted_all_tall`. -/
theorem B5_uniform_coefficients {δ σ lo M Y : ℝ}
    {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hDim : WorkingDimensions n p δ) (hd : 0 < δ) (hlo : 0 < lo)
    (hM : 0 < M) (hY : 0 < Y)
    (hOp : HighProb (experiment n p μ σ) (fun i s =>
      (∀ v, ‖s.1.toEuclideanLin v‖ ≤ M * ‖v‖) ∧ ‖response s‖ ≤ Y * sqrt (p i))) :
    ∃ K > 0, HighProb (experiment n p μ σ) (fun i s =>
      ∀ t ≥ lo, ∀ b, KKT s.1 (response s) t b → ‖b‖ ≤ K * sqrt (p i)) := by
  let q := δ / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hqδ : q < δ := by dsimp [q]; linarith
  have hop := highProb_mono hOp (Eventually.of_forall fun _ _ h => h.1)
  obtain ⟨κ, hκ, hR⟩ := restricted_all_tall hDim hd hq.le hqδ hM hop
  let C := Y^2 / (2*lo)
  let m := C / q
  let U := sqrt (m*C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hm : 0 < m := div_pos hC hq
  have hU : 0 ≤ U := sqrt_nonneg _
  let K := (2*Y + M*U)/κ + U
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,highProb_mono (highProb_and hOp hR) ?_⟩
  refine Eventually.of_forall fun i s ⟨⟨hop',hy⟩,hrest⟩ t ht b hb => ?_
  let T := large b m
  let w := restrictVec T b
  let v := b-w
  have hpi : 0 ≤ (p i : ℝ) := by positivity
  obtain ⟨hr,hl⟩ := objective_bounds (hlo.trans_le ht) hb
  have hl' : l1 b ≤ C*p i := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [mul_pow, sq_sqrt hpi] at h₂
    have h₃ : lo*C = Y^2/2 := by unfold C; field_simp [hlo.ne']
    apply (le_of_mul_le_mul_left · hlo)
    nlinarith only [hl, h₂, mul_le_mul_of_nonneg_right ht (l1_nonneg b),
      congrArg (· * (p i : ℝ)) h₃]
  have hT : (T.card : ℝ) ≤ q * p i := by
    have hmq : q*m = C := by dsimp [m]; field_simp [hq.ne']
    apply (le_of_mul_le_mul_right · hm)
    nlinarith only [(card_large_mul_le_l1 b m).trans hl', congrArg (· * (p i : ℝ)) hmq]
  have hv : ‖v‖ ≤ U * sqrt (p i) := by
    have hv' : ‖v‖^2 ≤ m*l1 b := by
      rw [sq_norm_eq, l1, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ∈ T
      · change (b j - w j)^2 ≤ m * |b j|
        rw [show w j = b j by simp [w, restrictVec_apply, hj], sub_self]
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using mul_nonneg hm.le (abs_nonneg (b j))
      · change (b j - w j)^2 ≤ m * |b j|
        rw [show w j = 0 by simp [w, restrictVec_apply, hj], sub_zero, ← sq_abs (b j), pow_two]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge fun h => hj ((mem_large _ _ _).mpr h))
          (abs_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hpi, show U^2 = m*C from sq_sqrt (mul_nonneg hm.le hC.le)]
    exact hv'.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hl' hm.le)
  have hfit : ‖s.1.toEuclideanLin b‖ ≤ 2*Y*sqrt (p i) := by
    have heq : s.1.toEuclideanLin b = response s - residual s.1 (response s) b := by
      unfold residual
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith only [hr,hy])
  have hw : ‖w‖ ≤ ((2*Y + M*U)/κ) * sqrt (p i) := by
    have h := hrest T hT w (supported_restrictVec _ _)
    have heq : s.1.toEuclideanLin w = s.1.toEuclideanLin b - s.1.toEuclideanLin v := by
      rw [← map_sub]
      congr 1
      dsimp [v]
      abel
    rw [heq] at h
    apply (le_of_mul_le_mul_left · hκ)
    rw [← mul_assoc, show κ*((2*Y + M*U)/κ) = 2*Y + M*U by field_simp [hκ.ne']]
    nlinarith only [h, norm_sub_le (s.1.toEuclideanLin b) (s.1.toEuclideanLin v),
      hfit, (hop' v).trans (mul_le_mul_of_nonneg_left hv hM.le)]
  have heq : b = w+v := by dsimp [v]; abel
  calc
    ‖b‖ = ‖w+v‖ := congrArg norm heq
    _ ≤ ‖w‖ + ‖v‖ := norm_add_le _ _
    _ ≤ K * sqrt (p i) := by dsimp [K]; linarith only [hw,hv]

theorem local_path_oscillation {δ ε lam a τ σ M Y lo : ℝ}
    {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hDim : WorkingDimensions n p δ) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 < σ) (hlo : 0 < lo) (hlam : lo ≤ lam)
    (hM : 0 < M) (hY : 0 < Y)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) (hState : State μ δ σ lam a τ)
    (hOp : HighProb (experiment n p μ σ) (fun i s =>
      (∀ u, ‖correlation s.1 u‖ ≤ M * ‖u‖) ∧
      (∀ v, ‖s.1.toEuclideanLin v‖ ≤ M * ‖v‖) ∧ ‖response s‖ ≤ Y * sqrt (p i)))
    {e : ℝ} (he' : 0 < e) :
    ∃ d > 0, HighProb (experiment n p μ σ) (fun _ s =>
      ∀ t ≥ lo, |t-lam| < d →
        ∀ b₀ b, KKT s.1 (response s) lam b₀ → KKT s.1 (response s) t b →
          |countFalseNorm s b - countFalseNorm s b₀| ≤ e ∧
          |countTrueNorm s b - countTrueNorm s b₀| ≤ e) := by
  let w := e/4
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨a₀, ha₀, v, hv, ρ, hρ, κ, hκ, hB⟩ :=
    fixed_bands hDim hd he hσ (hlo.trans_le hlam) hatom hMom hState hw
  have hOp' := highProb_mono hOp (Eventually.of_forall fun _ _ h => h.2)
  obtain ⟨C, hC, hCoeffBound⟩ := B5_uniform_coefficients hDim hd hlo hM hY hOp'
  let A := C/(lam*a₀)
  let K := (sqrt (2*C) + M*sqrt A)/κ + sqrt A
  have hlam' := hlo.trans_le hlam
  have ha := ha₀.1
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let m := min 1 (min (ρ*lam*a₀/C) (min (sqrt (a₀*lam/2))
    (min (sqrt w * (a₀*lam/2) / (M^2*K)) (sqrt w * v / K))))
  have hm : 0 < m := by
    dsimp [m]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hm₁ : m ≤ 1 := min_le_left _ _
  have hm₂ : m*C/(lam*a₀) ≤ ρ := by
    apply (div_le_iff₀ (mul_pos hlam' ha)).2
    have ht : m ≤ ρ*lam*a₀/C := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith only [(le_div_iff₀ hC).mp ht]
  have hm₃ : m^2 ≤ a₀*lam/2 := by
    have ht : m ≤ sqrt (a₀*lam/2) := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have hh := pow_le_pow_left₀ hm.le ht 2
    rwa [sq_sqrt (by positivity)] at hh
  have hm₄ : M^2*K*m ≤ sqrt w * (a₀*lam/2) := by
    have ht : m ≤ sqrt w * (a₀*lam/2) / (M^2*K) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [(le_div_iff₀ (show 0 < M^2*K by positivity)).mp ht]
  have hm₅ : K*m ≤ sqrt w * v := by
    have ht : m ≤ sqrt w * v / K := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [(le_div_iff₀ hK).mp ht]
  refine ⟨m^2, sq_pos_of_pos hm, highProb_mono (highProb_and hOp (highProb_and hB hCoeffBound)) ?_⟩
  refine Eventually.of_forall fun i s ⟨⟨hop, hop', _⟩, hB', hBound⟩ t ht hdt b₀ b hb₀ hb => ?_
  obtain ⟨hiN, hsN, hR⟩ := hB' b₀ hb₀
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
  have hL (z : E (p i)) {t' : ℝ} (ht' : lo ≤ t') (hz : KKT s.1 (response s) t' z) :
      l1 z ≤ C*p i := calc
    _ ≤ sqrt (p i) * ‖z‖ := l1_le_sqrt_dim_mul_norm z
    _ ≤ sqrt (p i) * (C * sqrt (p i)) := mul_le_mul_of_nonneg_left (hBound t' ht' z hz) (sqrt_nonneg _)
    _ = C * p i := by rw [mul_left_comm, ← sq, sq_sqrt hpi.le]
  have hnorm : ‖b-b₀‖ ≤ K*(m*sqrt (p i)) :=
    B2_displacement hlam' (hlo.trans_le ht) ha hb₀ hb hM.le hκ hC.le
      (hL b₀ hlam hb₀) (hL b ht hb) hop' hR hm hm₁ hm₂ hdt.le
  have henter := count_enter_two_sided hlam' (hlo.trans_le ht) ha
    (hdt.le.trans hm₃) (b₀ := b₀) hb hop
  have hleave := count_leave b₀ b hv
  have hCorr : M * ‖s.1.toEuclideanLin (b₀-b)‖ ≤ sqrt w * (a₀*lam/2) * sqrt (p i) := by
    rw [← neg_sub b b₀, map_neg, norm_neg]
    have h₁ := mul_le_mul_of_nonneg_left (hop' (b-b₀)) hM.le
    have h₂ := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ M*M by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hm₄ (sqrt_nonneg (p i))
    nlinarith only [h₁, h₂, h₃]
  have hCoeff : ‖b₀-b‖ ≤ sqrt w * v * sqrt (p i) := by
    rw [← neg_sub b b₀, norm_neg]
    have h := mul_le_mul_of_nonneg_right hm₅ (sqrt_nonneg (p i))
    nlinarith only [h, hnorm]
  have hC' : (M * ‖s.1.toEuclideanLin (b₀-b)‖)^2/(a₀*lam/2)^2 ≤ w * p i := by
    apply (div_le_iff₀ (show 0 < (a₀*lam/2)^2 by positivity)).2
    have hh := pow_le_pow_left₀ (mul_nonneg hM.le (norm_nonneg _)) hCorr 2
    rw [mul_pow (_ * _) (sqrt (p i : ℝ)), mul_pow (sqrt w), sq_sqrt hw.le, sq_sqrt hpi.le] at hh
    nlinarith only [hh]
  have hL' : ‖b₀-b‖^2/v^2 ≤ w * p i := by
    apply (div_le_iff₀ (sq_pos_of_pos hv)).2
    have hh := pow_le_pow_left₀ (norm_nonneg _) hCoeff 2
    rw [mul_pow (_ * _) (sqrt (p i : ℝ)), mul_pow (sqrt w), sq_sqrt hw.le, sq_sqrt hpi.le] at hh
    nlinarith only [hh]
  have hsum : ((support b \ support b₀).card : ℝ) + (support b₀ \ support b).card ≤ e*p i := by
    dsimp [w] at hC' hL' hiN hsN
    linarith only [henter, hleave, hC', hL', hiN, hsN]
  have hfEq (z : E (p i)) : falseCount (coefficients s) z =
      (support z ∩ (Finset.univ \ support (coefficients s))).card := by
    unfold falseCount
    congr 1
    ext j
    simp
  constructor
  · unfold countFalseNorm
    rw [← sub_div, abs_div, abs_of_pos hpi]
    apply (div_le_iff₀ hpi).2
    simp_rw [hfEq]
    exact (count_change _ _ _).trans hsum
  · unfold countTrueNorm
    rw [← sub_div, abs_div, abs_of_pos hpi]
    exact (div_le_iff₀ hpi).2 ((count_change _ _ _).trans hsum)

theorem A2_of_local {n p : ℕ → ℕ} {μ : Measure ℝ} {σ lo hi : ℝ}
    {F T : ℝ → ℝ} (hlo : 0 < lo)
    (hF : ContinuousOn F (Icc lo hi)) (hT : ContinuousOn T (Icc lo hi))
    (hPoint : ∀ t ∈ Icc lo hi, ∀ e > 0,
      HighProb (experiment n p μ σ) (fun _ s =>
        ∀ b, KKT s.1 (response s) t b →
          |countFalseNorm s b - F t| ≤ e ∧ |countTrueNorm s b - T t| ≤ e))
    (hLocal : ∀ t ∈ Icc lo hi, ∀ e > 0, ∃ d > 0,
      HighProb (experiment n p μ σ) (fun _ s =>
        ∀ x ≥ lo, |x-t| < d → ∀ b₀ b,
          KKT s.1 (response s) t b₀ → KKT s.1 (response s) x b →
            |countFalseNorm s b - countFalseNorm s b₀| ≤ e ∧
            |countTrueNorm s b - countTrueNorm s b₀| ≤ e)) :
    UniformCounts n p μ σ lo hi F T := by
  classical
  intro e he
  let w := e/3
  have hw : 0 < w := by dsimp [w]; positivity
  have hrow (t : Icc lo hi) : ∃ d > 0,
      (∀ x ∈ Icc lo hi, dist x t < d → |F x - F t| ≤ w ∧ |T x - T t| ≤ w) ∧
      HighProb (experiment n p μ σ) (fun _ s =>
        ∀ x ≥ lo, |x-t| < d → ∀ b₀ b,
          KKT s.1 (response s) t b₀ → KKT s.1 (response s) x b →
            |countFalseNorm s b - countFalseNorm s b₀| ≤ w ∧
            |countTrueNorm s b - countTrueNorm s b₀| ≤ w) := by
    obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousWithinAt_iff.1 (hF (t : ℝ) t.2) w hw
    obtain ⟨d₂, hd₂, h₂⟩ := Metric.continuousWithinAt_iff.1 (hT (t : ℝ) t.2) w hw
    obtain ⟨d₃, hd₃, h₃⟩ := hLocal t t.2 w hw
    refine ⟨min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), ?_, ?_⟩
    · intro x hx hh
      have hf := h₁ hx (hh.trans_le (min_le_left _ _))
      have ht := h₂ hx (hh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      simpa [Real.dist_eq] using And.intro hf.le ht.le
    · exact highProb_mono h₃ (Eventually.of_forall fun i s hs x hx h b₀ b hb₀ hb =>
        hs x hx (h.trans_le ((min_le_right _ _).trans (min_le_right _ _))) b₀ b hb₀ hb)
  choose d hd hcont hloc using hrow
  let U := fun t : Icc lo hi => Metric.ball (t : ℝ) (d t)
  have hcov : Icc lo hi ⊆ ⋃ t, U t := fun x hx => mem_iUnion.2
    ⟨⟨x, hx⟩, Metric.mem_ball_self (hd ⟨x, hx⟩)⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  have hfinite := highProb_all_finite (μ := experiment n p μ σ) S (fun t i s =>
    (∀ b, KKT s.1 (response s) t b →
      |countFalseNorm s b - F t| ≤ w ∧ |countTrueNorm s b - T t| ≤ w) ∧
    (∀ x ≥ lo, |x-t| < d t → ∀ b₀ b,
          KKT s.1 (response s) t b₀ → KKT s.1 (response s) x b →
            |countFalseNorm s b - countFalseNorm s b₀| ≤ w ∧
            |countTrueNorm s b - countTrueNorm s b₀| ≤ w))
    (fun t _ => highProb_and (hPoint t t.2 w hw) (hloc t))
  apply highProb_mono hfinite
  refine Eventually.of_forall fun i s hs x hx b hb => ?_
  obtain ⟨t, ht⟩ := mem_iUnion.1 (hS hx)
  obtain ⟨htS, hball⟩ := mem_iUnion.1 ht
  have hdist : dist x (t : ℝ) < d t := hball
  obtain ⟨b₀, hb₀⟩ := lasso_kkt_exists s.1 (response s) (hlo.trans_le t.2.1)
  obtain ⟨hv, hT⟩ := (hs t htS).1 b₀ hb₀
  obtain ⟨hv', hT'⟩ := (hs t htS).2 x hx.1 (by simpa [Real.dist_eq] using hdist) b₀ b hb₀ hb
  obtain ⟨hv'', hT''⟩ := hcont t x hx hdist
  constructor
  · have h := abs_add_le (countFalseNorm s b - countFalseNorm s b₀)
      ((countFalseNorm s b₀ - F t) - (F x - F t))
    have h' := abs_sub (countFalseNorm s b₀ - F t) (F x - F t)
    rw [show countFalseNorm s b - countFalseNorm s b₀ +
      ((countFalseNorm s b₀ - F t) - (F x - F t)) = countFalseNorm s b - F x by ring] at h
    dsimp [w] at *
    linarith only [h, h', hv, hv', hv'']
  · have h := abs_add_le (countTrueNorm s b - countTrueNorm s b₀)
      ((countTrueNorm s b₀ - T t) - (T x - T t))
    have h' := abs_sub (countTrueNorm s b₀ - T t) (T x - T t)
    rw [show countTrueNorm s b - countTrueNorm s b₀ +
      ((countTrueNorm s b₀ - T t) - (T x - T t)) = countTrueNorm s b - T x by ring] at h
    dsimp [w] at *
    linarith only [h, h', hT, hT', hT'']

theorem gaussian_second_integrable (v : ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (n := 2)
  simp [integrableExpSet_fun_id_gaussianReal]

theorem gaussian_second_integral (v : ℝ≥0) : (∫ x, x^2 ∂gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at h
  simpa using h

theorem highProb_pullback {Ω Ω' : ℕ → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Ω' i)]
    {μ : ∀ i, Measure (Ω i)} {ν : ∀ i, Measure (Ω' i)} {f : ∀ i, Ω i → Ω' i}
    (hf : ∀ i, MeasurePreserving (f i) (μ i) (ν i))
    {P : ∀ i, Ω' i → Prop} (hm : ∀ i, MeasurableSet {x | ¬ P i x})
    (h : HighProb ν P) : HighProb μ (fun i ω => P i (f i ω)) := by
  unfold HighProb at *
  apply h.congr
  intro i
  rw [← (hf i).map_eq]
  exact Measure.map_apply (hf i).measurable (hm i)

theorem response_energy {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ σ : ℝ} (hd : 0 < δ) (hDim : WorkingDimensions n p δ)
    (hMom : priorMoment μ) :
    ∃ M > 0, ∃ Y > 0, HighProb (experiment n p μ σ) (fun i s =>
      (∀ u, ‖correlation s.1 u‖ ≤ M * ‖u‖) ∧ (∀ v, ‖s.1.toEuclideanLin v‖ ≤ M * ‖v‖) ∧
      ‖response s‖ ≤ Y * sqrt (p i)) := by
  obtain ⟨M, hM, hO⟩ := External.vershynin_op_bound hd hDim (μ := μ) (σ := σ)
  let B := (∫ x, x^2 ∂μ) + 1
  have hB : 0 < B := by dsimp [B]; linarith [integral_nonneg (μ := μ) (f := fun x : ℝ => x^2) (fun x => sq_nonneg x)]
  let v : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩
  have hβ := average_iid_finite μ (fun x => x^2) (by fun_prop) hMom p hDim.2.1 1 one_pos
  have hZ := average_iid_finite (gaussianReal 0 v) (fun x => x^2) (by fun_prop)
    (gaussian_second_integrable v) n hDim.2.2.1 1 one_pos
  rw [gaussian_second_integral] at hZ
  have hβ' := highProb_pullback (fun i => sample_coefficients_push (n := n i) (p := p i) μ σ)
    (fun i => (measurableSet_le (f := fun u : Fin (p i) → ℝ =>
      |(∑ j, (u j)^2) / (p i : ℝ) - ∫ x, x^2 ∂μ|) (by fun_prop) measurable_const).compl) hβ
  have hZ' := highProb_pullback (fun i => sample_noise_push (n := n i) (p := p i) μ σ)
    (fun i => (measurableSet_le (f := fun u : Fin (n i) → ℝ =>
      |(∑ j, (u j)^2) / (n i : ℝ) - (v : ℝ)|) (by fun_prop) measurable_const).compl) hZ
  let Y := M * sqrt B + sqrt ((σ^2+1)*(δ+1))
  have hY : 0 < Y := by dsimp [Y]; positivity
  refine ⟨M, hM, Y, hY, highProb_mono (highProb_and hO (highProb_and hβ' hZ')) ?_⟩
  have hrat := hDim.2.2.2.eventually_lt_const (lt_add_one δ)
  filter_upwards [hrat] with i hi s ⟨⟨hop, hop'⟩, hβ'', hZ''⟩
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
  have hni : 0 < (n i : ℝ) := by exact_mod_cast (hDim.1 i).1
  refine ⟨hop, hop', ?_⟩
  have hvβ : ‖coefficients s‖ ≤ sqrt B * sqrt (p i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hB.le, sq_sqrt hpi.le, sq_norm_eq]
    apply (div_le_iff₀ hpi).mp
    · change |(∑ j : Fin (p i), (s.2.1 j)^2) / (p i : ℝ) - ∫ x, x^2 ∂μ| ≤ 1 at hβ''
      dsimp [B, coefficients]
      linarith [(abs_le.mp hβ'').2]
  have hN : ‖(WithLp.toLp 2 s.2.2 : E (n i))‖ ≤ sqrt ((σ^2+1)*(δ+1)) * sqrt (p i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity : 0 ≤ (σ^2+1)*(δ+1)), sq_sqrt hpi.le, sq_norm_eq]
    change |(∑ j : Fin (n i), (s.2.2 j)^2) / (n i : ℝ) - σ^2| ≤ 1 at hZ''
    have h : (∑ j : Fin (n i), (s.2.2 j)^2) ≤ (σ^2+1) * (n i : ℝ) :=
      (div_le_iff₀ hni).1 (by linarith [(abs_le.mp hZ'').2])
    have h' := (div_lt_iff₀ hpi).mp hi
    exact h.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left h'.le (show 0 ≤ σ^2+1 by positivity)])
  unfold response
  apply (norm_add_le _ _).trans
  nlinarith only [(hop' (coefficients s)).trans (mul_le_mul_of_nonneg_left hvβ hM.le), hN]

theorem theorem2_1b_with_domain {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lo η : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 < σ) (hDim : WorkingDimensions n p δ) (hMom : priorMoment μ)
    (hatom : μ.real {0} = 1 - ε) (hlo : 0 < lo) (hη : 0 < η) :
    HighProb (experiment n p μ σ) (fun _ s =>
      ∀ t ≥ lo, TradeoffEvent δ ε B.powerCap η s t) := by
  obtain ⟨M, hM, Y, hY, hE⟩ := response_energy hd hDim hMom (σ := σ)
  have hTail := D1 hM.le hY.le (Eventually.of_forall fun i => (hDim.1 i).2)
    (highProb_mono hE (Eventually.of_forall fun _ _ h => ⟨h.1, h.2.2⟩))
  have hcnt := signal_fraction_lln hDim hatom (σ := σ) (ε/2) (div_pos he.1 two_pos)
  have hcnt' : HighProb (experiment n p μ σ) (fun _ s => ε/2 ≤ countSignalNorm s) :=
    highProb_mono hcnt (Eventually.of_forall fun _ _ h => by linarith [(abs_le.mp h).1])
  obtain ⟨L, hL, hT⟩ := penalty_tail B he hd hη
    (Eventually.of_forall fun i => (hDim.1 i).2) hcnt' hTail
  let hi := max lo L
  have hT' : HighProb (experiment n p μ σ) (fun _ s =>
      ∀ lam > hi, TradeoffEvent δ ε B.powerCap η s lam) :=
    highProb_mono hT (Eventually.of_forall fun _ _ h lam hl => h _ ((le_max_right lo L).trans_lt hl))
  obtain ⟨a, τ, ha, hτ, hSt⟩ := External.bayatiMontanari_state hd he hσ hatom hMom
  have hsub : Icc lo hi ⊆ Ioi 0 := fun t ht => hlo.trans_le ht.1
  have hS : ∀ t ∈ Icc lo hi, State μ δ σ t (a t) (τ t) :=
    fun t ht => (hSt t (hsub ht)).1
  have hF : ContinuousOn (fun t => vLimit ε (a t)) (Icc lo hi) :=
    continuousOn_const.mul (cont_nullTail.comp_continuousOn (ha.mono hsub))
  have hTL : ContinuousOn (fun t => tLimit μ ε (a t) (τ t)) (Icc lo hi) :=
    continuousOn_const.mul (continuousOn_nonzeroPower (ha.mono hsub) (hτ.mono hsub)
      (fun t ht => ⟨(hS t ht).1, (hS t ht).2.1⟩))
  have hUC := A2_of_local hlo hF hTL
    (fun t ht => External.bogdan_fixed_counts hDim he hσ (hsub ht) hatom hMom (hS t ht))
    (fun t ht e he' => local_path_oscillation hDim hd he hσ hlo ht.1 hM hY hatom hMom (hS t ht) hE he')
  have hC := uniform_counts_to_tradeoff B hd he hDim hatom hη hlo (le_max_left lo L)
    (ha.mono hsub) (hτ.mono hsub) hS hUC
  exact highProb_two_ranges hC hT'

def boundary (δ ε : ℝ) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) : Boundary δ ε :=
  Classical.choice (boundary_exists hd he)

theorem theorem2_1b {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lo η : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 < σ) (hDim : WorkingDimensions n p δ) (hMom : priorMoment μ)
    (hatom : μ.real {0} = 1 - ε) (hlo : 0 < lo) (hη : 0 < η) :
    HighProb (experiment n p μ σ) (fun _ s =>
      ∀ t ≥ lo, TradeoffEvent δ ε (boundary δ ε hd he).powerCap η s t) :=
  theorem2_1b_with_domain _ hd he hσ hDim hMom hatom hlo hη

theorem Boundary.root_selection_lt {δ ε u a : ℝ} (B : Boundary δ ε) (he : ε ∈ Ioo (0 : ℝ) 1)
    (ha : B.first ≤ a) (hr : largestRoot δ ε u a) (hu : u < B.powerCap) :
    mixSelection (branchMass δ a) a < δ := by
  have ha' : B.first < a := by
    rcases ha.eq_or_lt with h | h
    · have h' := root_branchPower he.1 hr.1.1 hr.1.2
      rw [← h] at h'
      exact False.elim (hu.not_ge h'.le)
    · exact h
  let s := branchMass δ a
  have hs : s ∈ Ioo (0 : ℝ) ε :=
    ⟨B.mass_pos_right ha, ((branchMass_lt_iff (B.first_pos.trans ha')).2
      (B.right _ ha')).trans_le B.mass_le⟩
  have hcv : StrictConvexOn ℝ univ (mixRisk s) :=
    mixed_risk_strictConvex ⟨hs.1.le, hs.2.le.trans he.2.le⟩
  have hfd := hcv.slope_lt_deriv (mem_univ B.first) (mem_univ a) ha'
    (mixRisk_deriv s a).differentiableAt
  have h0 : mixRisk s B.first ≤ δ := by
    have h := B.risk_eq
    have hle := mul_le_mul_of_nonneg_right (B.mass_right ha) (riskGap_pos B.first_pos).le
    unfold mixRisk at *
    nlinarith only [h, hle]
  have hrisk : mixRisk s a = δ := branchMass_eq hr.1.1
  have hsec : 0 ≤ slope (mixRisk s) B.first a := by
    rw [slope_def_field, hrisk]
    exact div_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr ha)
  have hin := mixRisk_sub_selection s a
  rw [hrisk] at hin
  nlinarith only [hin, mul_pos hr.1.1 (hsec.trans_lt hfd)]

/-- The three-point prior in the sharpness construction. The two nonzero
locations correspond to the weak and strong signals of Section 2.5. -/
def threeAtom (ε z x y : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-ε) • Measure.dirac 0 +
    ENNReal.ofReal (ε*(1-z)) • Measure.dirac x +
    ENNReal.ofReal (ε*z) • Measure.dirac y

theorem threeAtom_prob {ε z : ℝ} (he : ε ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (x y : ℝ) : IsProbabilityMeasure (threeAtom ε z x y) := by
  constructor
  have h₀ := sub_nonneg.2 he.2.le
  have h₁ := mul_nonneg he.1.le (sub_nonneg.2 hz.2)
  have h₂ := mul_nonneg he.1.le hz.1
  simp only [threeAtom, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
    mem_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h₀ h₁, ← ENNReal.ofReal_add (add_nonneg h₀ h₁) h₂]
  convert ENNReal.ofReal_one using 1
  ring

theorem threeAtom_zero {ε z x y : ℝ} (he : ε ∈ Ioo (0 : ℝ) 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    (threeAtom ε z x y).real {0} = 1-ε := by
  simp [MeasureTheory.measureReal_def, threeAtom, Measure.dirac_apply', hx, hy,
    ENNReal.toReal_ofReal, sub_nonneg.mpr he.2.le]

theorem threeAtom_int {ε z x y : ℝ} (he : ε ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (f : ℝ → ℝ) : (∫ w, f w ∂threeAtom ε z x y) =
      (1-ε)* f 0 + ε*(1-z)* f x + ε*z*f y := by
  have h₀ : Integrable f (ENNReal.ofReal (1-ε) • Measure.dirac 0) :=
    (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  have h₁ : Integrable f (ENNReal.ofReal (ε*(1-z)) • Measure.dirac x) :=
    (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  have h₂ : Integrable f (ENNReal.ofReal (ε*z) • Measure.dirac y) :=
    (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  rw [threeAtom, integral_add_measure (h₀.add_measure h₁) h₂, integral_add_measure h₀ h₁]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal,
    sub_nonneg.mpr he.2.le, mul_nonneg he.1.le (sub_nonneg.mpr hz.2), mul_nonneg he.1.le hz.1]

theorem threeAtom_finiteMoment (ε z x y : ℝ) : priorMoment (threeAtom ε z x y) := by
  unfold priorMoment threeAtom
  apply Integrable.add_measure (Integrable.add_measure _ _) _
  all_goals
    apply Integrable.smul_measure (integrable_dirac (by exact enorm_lt_top))
    exact ENNReal.ofReal_ne_top

/-- Every interior point of the boundary is approached by state-evolution
instances with priors of finite support, for any prescribed noise level and
any positive lower bound on the penalty. -/
theorem sharpness_states {δ ε σ lo : ℝ} (B : Boundary δ ε) (hd : 0 < δ)
    (he : ε ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) B.powerCap)
    {e : ℝ} (he' : 0 < e) :
    ∃ (μ : Measure ℝ), ∃ (_ : IsProbabilityMeasure μ),
      priorMoment μ ∧ μ.real {0} = 1-ε ∧ ∃ lam a τ : ℝ,
      lo ≤ lam ∧ 0 < lam ∧ State μ δ σ lam a τ ∧
      |nonzeroPower μ ε a τ - u| < e ∧ |predictedFDP μ ε a τ - qStar δ ε u| < e := by
  obtain ⟨a, ha, hr⟩ := B.largest_root he (show u ∈ Ioc 0 B.powerCap from ⟨hu.1, hu.2.le⟩)
  have hap := hr.1.1
  let s := branchMass δ a
  let z := s/ε
  have hm : 0 < s := B.mass_pos_right ha
  have hafirst : B.first < a := by
    rcases ha.eq_or_lt with h | h
    · have h' := root_branchPower he.1 hap hr.1.2
      rw [← h] at h'
      exact False.elim (hu.2.not_ge h'.le)
    · exact h
  have hmε : s < ε := ((branchMass_lt_iff hap).2 (B.right _ hafirst)).trans_le B.mass_le
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hm he.1, (div_lt_one he.1).mpr hmε⟩
  have hrisk : mixRisk s a = δ := branchMass_eq hap
  have hsel : mixSelection s a < δ := B.root_selection_lt he ha hr hu.2
  let L := fun x => (1-ε)*nullRisk a + ε * scalarRisk a (1/x)
  let H := fun x => (1-ε)*nullRisk a + ε * scalarRisk a x
  let R := fun x => δ - δ * σ^2 / x^2
  let Z := fun x => (R x - L x)/(H x - L x)
  have htInv : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hL : Tendsto L atTop (𝓝 (nullRisk a)) := by
    have ht := (((scalarRisk_cont a).continuousAt (x := 0)).tendsto.comp htInv).const_mul ε
    rw [scalarRisk_zero] at ht
    have ht' := ht.const_add ((1-ε)*nullRisk a)
    convert ht' using 1
    ring
  have hH : Tendsto H atTop (𝓝 (mixRisk ε a)) :=
    ((scalarRisk_limit a hap).const_mul ε).const_add _
  have hR : Tendsto R atTop (𝓝 δ) := by
    have h := (htInv.pow 2).const_mul (δ*σ^2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    have h' := (tendsto_const_nhds (x := δ)).sub h
    rw [sub_zero] at h'
    apply h'.congr
    intro x
    unfold R
    ring
  have hHlt : δ < mixRisk ε a := by
    have hh := mul_lt_mul_of_pos_right hmε (riskGap_pos hap)
    unfold mixRisk at *
    nlinarith only [hh, hrisk]
  have hLlt : nullRisk a < δ := by
    unfold mixRisk at hrisk
    nlinarith only [hrisk, mul_pos hm (riskGap_pos hap)]
  have hZ : Tendsto Z atTop (𝓝 z) := by
    have hD : 0 < mixRisk ε a - nullRisk a := sub_pos.mpr (hLlt.trans hHlt)
    have h := (hR.sub hL).div (hH.sub hL) hD.ne'
    convert h using 1
    unfold z s branchMass mixRisk
    field_simp [he.1.ne', (riskGap_pos hap).ne', hD.ne']
    ring
  let W := fun x => (1-Z x)*selectProb a (1/x) + Z x*selectProb a x
  have hW : Tendsto W atTop (𝓝 u) := by
    have h₁ := ((selectProb_cont a).continuousAt (x := 0)).tendsto.comp htInv
    have h₂ := selectProb_tendsto a
    have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub hZ).mul h₁).add (hZ.mul h₂)
    rw [selectProb_zero, mul_one] at hh
    change Tendsto W atTop (𝓝 (branchPower δ ε a)) at hh
    rwa [root_branchPower he.1 hap hr.1.2] at hh
  let Q := fun x => vLimit ε a / (vLimit ε a + ε * W x)
  have hv : 0 < vLimit ε a := mul_pos (sub_pos.mpr he.2) (nullTail_pos _)
  have hQ : Tendsto Q atTop (𝓝 (qStar δ ε u)) := by
    rw [qStar_eq hu.1.ne' hr]
    exact tendsto_const_nhds.div ((hW.const_mul ε).const_add _) (add_pos hv (mul_pos he.1 hu.1)).ne'
  let g := fun x => (1 - (vLimit ε a + ε * W x) / δ) * a
  have hgu : 0 < (1 - (vLimit ε a + ε*u)/δ)*a := by
    have h : vLimit ε a + ε*u = mixSelection s a := by
      rw [← root_branchPower he.1 hap hr.1.2]
      change (1-ε)*nullTail a + ε*weakStrongPower z a = _
      rw [weakStrong_selection]
      have hh : ε*z = s := by unfold z; field_simp [he.1.ne']
      rw [hh]
    rw [h]
    exact mul_pos (sub_pos.mpr ((div_lt_one hd).2 hsel)) hap
  have hg : Tendsto g atTop (𝓝 ((1-(vLimit ε a + ε*u)/δ)*a)) :=
    ((tendsto_const_nhds.sub (((hW.const_mul ε).const_add _).div_const δ)).mul_const a)
  have hLam : Tendsto (fun x => g x*x) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop hgu hg tendsto_id
  have hW' := (Metric.tendsto_nhds.1 hW e he').mono fun x hx => by simpa [Real.dist_eq] using hx
  have hQ' := (Metric.tendsto_nhds.1 hQ e he').mono fun x hx => by simpa [Real.dist_eq] using hx
  have hev : ∀ᶠ x : ℝ in atTop, 0 < x ∧ max 1 lo ≤ g x*x ∧
      Z x ∈ Ioo 0 1 ∧ L x < R x ∧ R x < H x ∧ |W x-u| < e ∧ |Q x-qStar δ ε u| < e := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_atTop.1 hLam) (max 1 lo),
      hZ.eventually_const_lt hz.1, hZ.eventually_lt_const hz.2,
      hL.eventually_lt hR hLlt, hR.eventually_lt hH hHlt, hW', hQ'] with x hx hxp hZ₁ hZ₂ hLR hRH hw hq
    exact ⟨hx, hxp, ⟨hZ₁, hZ₂⟩, hLR, hRH, hw, hq⟩
  obtain ⟨x, hx, hxlam, hZx, hLR, hRH, hWx, hQx⟩ := hev.exists
  let G := threeAtom ε (Z x) 1 (x*x)
  letI : IsProbabilityMeasure G := threeAtom_prob he ⟨hZx.1.le, hZx.2.le⟩ _ _
  have hzero : G.real {0} = 1-ε := threeAtom_zero he one_ne_zero (mul_ne_zero hx.ne' hx.ne')
  have hxG : selected G a x = vLimit ε a + ε * W x := by
    unfold selected
    rw [threeAtom_int he ⟨hZx.1.le, hZx.2.le⟩]
    simp only [zero_div, selectProb_zero, mul_div_cancel_right₀ _ hx.ne']
    unfold W vLimit
    ring
  have hxR : ampRisk G a x = R x := by
    unfold ampRisk
    rw [threeAtom_int he ⟨hZx.1.le, hZx.2.le⟩]
    simp only [zero_div, scalarRisk_zero, mul_div_cancel_right₀ _ hx.ne']
    have hel : H x - L x ≠ 0 := (sub_pos.mpr (hLR.trans hRH)).ne'
    have hZeq : Z x * (H x - L x) = R x - L x := by
      unfold Z
      field_simp [hel]
    change (1-ε)*nullRisk a + ε*(1-Z x)*scalarRisk a (1/x) +
      ε*Z x*scalarRisk a x = R x
    unfold H L at hZeq
    nlinarith only [hZeq]
  have hxU : nonzeroPower G ε a x = W x := by
    have hs := selected_split hap he.1 hzero x
    rw [hxG] at hs
    unfold vLimit at hs
    exact mul_left_cancel₀ he.1.ne' (by linarith)
  refine ⟨G, inferInstance, threeAtom_finiteMoment _ _ _ _, hzero,
      g x*x, a, x, (le_max_right 1 lo).trans hxlam, (zero_lt_one.trans_le ((le_max_left 1 lo).trans hxlam)), ?_, ?_, ?_⟩
  · refine ⟨hap, hx, ?_, ?_⟩
    · rw [hxR]
      unfold R
      field_simp [hd.ne', hx.ne']
      ring
    · unfold g
      rw [hxG]
  · rwa [hxU]
  · change |vLimit ε a / (vLimit ε a + ε * nonzeroPower G ε a x) - qStar δ ε u| < e
    rwa [hxU]

theorem nullTail_zero : nullTail 0 = 1 := by
  have h := Phi_symm 0
  simp [nullTail, two_mul] at *
  linarith

theorem selectProb_anti_threshold (t : ℝ) : StrictAnti (fun a => selectProb a t) := by
  intro a b hab
  unfold selectProb
  exact add_lt_add (mono_Phi (sub_lt_sub_left hab _)) (mono_Phi (sub_lt_sub_left hab _))

theorem selectProb_mono_abs {a x y : ℝ} (ha : 0 < a) (hxy : |x| ≤ |y|) :
    selectProb a x ≤ selectProb a y := by
  have he (t : ℝ) : selectProb a |t| = selectProb a t := by
    by_cases h : 0 ≤ t
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h), selectProb_even]
  rw [← he x, ← he y]
  exact (selectProb_strictMonoOn ha).monotoneOn
    (show |x| ∈ Ici (0 : ℝ) by exact abs_nonneg x)
    (show |y| ∈ Ici (0 : ℝ) by exact abs_nonneg y) hxy

theorem scalarRisk_mono_abs {a x y : ℝ} (ha : 0 < a) (hxy : |x| ≤ |y|) :
    scalarRisk a x ≤ scalarRisk a y := by
  have he (t : ℝ) : scalarRisk a |t| = scalarRisk a t := by
    by_cases h : 0 ≤ t
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h), scalarRisk_even]
  rw [← he x, ← he y]
  have hm : MonotoneOn (scalarRisk a) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) (scalarRisk_cont a).continuousOn
    · intro t _
      exact (hasDerivAt_scalarRisk a t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, mem_Ioi] at ht
      rw [(hasDerivAt_scalarRisk a t).deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (selectProb_lt_one ha _).le)
  exact hm (show |x| ∈ Ici (0 : ℝ) by exact abs_nonneg x)
    (show |y| ∈ Ici (0 : ℝ) by exact abs_nonneg y) hxy

theorem scalarRisk_le_nullRisk_add_sq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    scalarRisk a t ≤ nullRisk a + t^2 := by
  let f := fun x => x^2 - scalarRisk a x
  have hf (t : ℝ) : HasDerivAt f (2*t*selectProb a t) t := by
    convert ((hasDerivAt_id t).pow 2).sub (hasDerivAt_scalarRisk a t) using 1
    simp
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      ((continuous_iff_continuousAt.2 fun x => (hf x).continuousAt).continuousOn)
    · intro x _
      exact (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hf x).deriv]
      exact mul_nonneg (by positivity) ((nullTail_pos a).le.trans (nullTail_le_selectProb ha _))
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp)
    (show |t| ∈ Ici (0 : ℝ) by exact abs_nonneg t) (abs_nonneg t)
  have he : scalarRisk a |t| = scalarRisk a t := by
    by_cases h : 0 ≤ t
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h), scalarRisk_even]
  dsimp [f] at h
  rw [he, scalarRisk_zero, sq_abs] at h
  linarith

theorem scalarRisk_ge_sq_of_small_select {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (1-selectProb a t)*t^2 ≤ scalarRisk a t := by
  let f := fun x => scalarRisk a x - (1-selectProb a t)*x^2
  have hf (x : ℝ) : HasDerivAt f (2*x*(selectProb a t-selectProb a x)) x := by
    convert (hasDerivAt_scalarRisk a x).sub (((hasDerivAt_id x).pow 2).const_mul
      (1-selectProb a t)) using 1
    dsimp
    ring
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuous_iff_continuousAt.2 fun x => (hf x).continuousAt).continuousOn)
    · intro x _
      exact (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      obtain ⟨h₁, h₂⟩ := interior_subset hx
      exact mul_nonneg (mul_nonneg two_pos.le h₁)
        (sub_nonneg.mpr ((selectProb_strictMonoOn ha).monotoneOn
          (show x ∈ Ici (0 : ℝ) from h₁) (show t ∈ Ici (0 : ℝ) from ht) h₂))
  have hh := hm (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩) ht
  dsimp [f] at hh
  rw [scalarRisk_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hh
  linarith only [hh, nullRisk_nonneg ha.le]

theorem strict_mills {a : ℝ} (_ha : 0 < a) : a*Phi (-a) < phi a := by
  rw [Phi_neg_tail_integral, ← integral_const_mul, ← integral_t_phi a]
  have hμ : 0 < volume (Ioi a) := by
    refine lt_of_lt_of_le ?_ (measure_mono (Ioo_subset_Ioi_self : Ioo a (a+1) ⊆ Ioi a))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hI : Integrable (fun t => t * phi t) := by
    convert (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).const_mul
      (sqrt (2 * π))⁻¹ using 1
    funext t
    rw [phi_def, show -(1 / 2 : ℝ) * t^2 = -t^2 / 2 by ring]
    ring
  exact strict_set_integral measurableSet_Ioi hμ (integrable_phi.const_mul _).integrableOn
    hI.integrableOn (fun x hx => mul_lt_mul_of_pos_right hx (phi_pos _))

theorem nullRisk_lt_tail {a : ℝ} (ha : 0 < a) : nullRisk a < nullTail a := by
  have hm := mul_pos ha (sub_pos.mpr (strict_mills ha))
  unfold nullRisk nullTail
  nlinarith only [hm]

theorem state_selection {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ σ lam a τ : ℝ} (hd : 0 < δ) (hlam : 0 < lam) (h : State μ δ σ lam a τ) :
    nullTail a ≤ selected μ a τ ∧ selected μ a τ < δ ∧ lam ≤ a*τ := by
  obtain ⟨ha, hτ, _, hcal⟩ := h
  have hs : nullTail a ≤ selected μ a τ := by
    unfold selected
    simpa using integral_mono (μ := μ) (integrable_const (nullTail a)) (select_integrable ha τ)
      (fun x => nullTail_le_selectProb ha (x/τ))
  have hpos : 0 < 1 - selected μ a τ / δ := by
    by_contra! hn
    linarith only [hcal, hlam,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn ha.le) hτ.le]
  have h' := (div_lt_one hd).1 (sub_pos.mp hpos)
  have hh : 1 - selected μ a τ / δ ≤ 1 := by
    linarith only [div_nonneg ((nullTail_pos a).le.trans hs) hd.le]
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh ha.le) hτ.le
  exact ⟨hs, h', by rw [hcal]; simpa using hle⟩

theorem state_risk_tau_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ σ lam a τ : ℝ} (hd : 0 < δ) (hm : priorMoment μ) (hσ : σ^2 ≤ 1) (h : State μ δ σ lam a τ) :
    (δ - nullRisk a)*τ^2 ≤ δ + ∫ x, x^2 ∂μ := by
  obtain ⟨ha, hτ, hs, _⟩ := h
  have hz : ampRisk μ a τ ≤ nullRisk a + (∫ x, x^2 ∂μ)/τ^2 := by
    unfold ampRisk
    have hh := integral_mono (risk_integrable ha τ) ((integrable_const (nullRisk a)).add (hm.div_const (τ^2)))
      (fun x => by change _ ≤ nullRisk a + x^2/τ^2; rw [← div_pow]; exact scalarRisk_le_nullRisk_add_sq ha (x/τ))
    simpa [integral_add (integrable_const _) (hm.div_const (τ^2)), integral_div] using hh
  have he' : τ^2 * ampRisk μ a τ ≤ τ^2*nullRisk a + ∫ x, x^2 ∂μ := by
    have heq : τ^2 * (nullRisk a + (∫ x, x^2 ∂μ)/τ^2) =
        τ^2*nullRisk a + ∫ x, x^2 ∂μ := by field_simp [hτ.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
  have hr : δ*τ^2 = δ*σ^2 + τ^2*ampRisk μ a τ := by
    have hh := congrArg (δ * ·) hs
    convert hh using 1
    field_simp [hd.ne']
  nlinarith only [hr, he', mul_le_mul_of_nonneg_left hσ hd.le]

theorem nullRisk_linear_gap :
    ∃ b > 0, ∃ c > 0, ∀ a > 0, c * min a b ≤ 1 - nullRisk a := by
  let c := phi 0
  have hc : 0 < c := phi_pos 0
  let der := fun a => 2*a*nullTail a - 4*phi a
  have hcont : Continuous der :=
    ((continuous_const.mul continuous_id).mul cont_nullTail).sub (continuous_const.mul cont_phi)
  have hh : der 0 < -c := by dsimp [der, c]; nlinarith [phi_pos 0]
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.tendsto.eventually_lt_const hh)
  let b := r/2
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b, hb, c, hc, ?_⟩
  intro a ha
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) b) : c*x ≤ 1-nullRisk x := by
    let f := fun t => nullRisk t + c*t
    have hf (t : ℝ) : HasDerivAt f (der t+c) t := by
      simpa [f, der] using (hasDerivAt_nullRisk t).add ((hasDerivAt_id t).const_mul c)
    have hm : AntitoneOn f (Icc 0 b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (cont_nullRisk.add (continuous_const.mul continuous_id)).continuousOn
      · intro t _
        exact (hf t).differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨ht₁, ht₂⟩ := interior_subset ht
        change deriv f t ≤ 0
        rw [(hf t).deriv]
        have ht' : dist t 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht₁]
          dsimp [b] at ht₂
          linarith
        linarith only [h ht']
    have hle := hm (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb.le⟩) hx hx.1
    dsimp [f] at hle
    rw [nullRisk_zero] at hle
    linarith
  by_cases hba : a ≤ b
  · rw [min_eq_left hba]
    exact hl a ⟨ha.le, hba⟩
  · rw [min_eq_right (le_of_not_ge hba)]
    have hh := nullRisk_antitone (show b ∈ Ici 0 from hb.le) (show a ∈ Ici 0 from ha.le)
      (le_of_not_ge hba)
    linarith only [hh, hl b ⟨hb.le, le_rfl⟩]

theorem state_tau_bounded_above {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ lo : ℝ}
    (hd : 0 < δ) (hlo : 0 < lo) (hm : priorMoment μ) :
    ∃ U > 0, ∀ σ lam a τ, σ^2 ≤ 1 → lo ≤ lam → State μ δ σ lam a τ → τ ≤ U := by
  let D := δ + ∫ x, x^2 ∂μ
  have hDp : 0 < D := add_pos_of_pos_of_nonneg hd (integral_nonneg fun x => sq_nonneg x)
  by_cases hδ : δ = 1
  · obtain ⟨b, hb, c, hc, hgap⟩ := nullRisk_linear_gap
    let U := max (sqrt (D/(c*b))) (D/(c*lo)) + 1
    have hU : 0 < U := by dsimp [U]; linarith [le_max_left (sqrt (D/(c*b))) (D/(c*lo)), sqrt_nonneg (D/(c*b))]
    refine ⟨U, hU, ?_⟩
    intro σ lam a τ hσ hlam h
    have ht := h.2.1
    have hF := state_risk_tau_upper hd hm hσ h
    have hsel := (state_selection hd (hlo.trans_le hlam) h).2.2
    have hF' : (c*min a b)*τ^2 ≤ D := by
      have hF₁ : (1-nullRisk a)*τ^2 ≤ D := by simpa [D, hδ] using hF
      exact (mul_le_mul_of_nonneg_right (hgap a h.1) (sq_nonneg _)).trans hF₁
    by_cases hba : b ≤ a
    · rw [min_eq_right hba] at hF'
      have hle : τ ≤ sqrt (D/(c*b)) := by
        apply le_of_sq_le_sq _ (sqrt_nonneg _)
        rw [sq_sqrt (by positivity : 0 ≤ D/(c*b))]
        apply (le_div_iff₀ (mul_pos hc hb)).2
        nlinarith only [hF']
      dsimp [U]
      linarith [hle, le_max_left (sqrt (D/(c*b))) (D/(c*lo))]
    · rw [min_eq_left (le_of_not_ge hba)] at hF'
      have hh := mul_le_mul_of_nonneg_right (hlam.trans hsel) (mul_nonneg hc.le ht.le)
      have hle : τ ≤ D/(c*lo) := by
        apply (le_div_iff₀ (mul_pos hc hlo)).2
        nlinarith only [hh, hF']
      dsimp [U]
      linarith [hle, le_max_right (sqrt (D/(c*b))) (D/(c*lo))]
  · have hse : ∃ r : ℝ, r < δ ∧ ∀ σ lam a τ,
        lo ≤ lam → State μ δ σ lam a τ → nullRisk a ≤ r := by
      rcases lt_or_gt_of_ne hδ with hδ' | hδ'
      · obtain ⟨b, hb, hbd⟩ : ∃ b, 0 ≤ b ∧ nullTail b < δ :=
          ((eventually_ge_atTop 0).and (nullTail_tendsto.eventually_lt_const hd)).exists
        have ht := intermediate_value_Icc' hb cont_nullTail.continuousOn
          (show δ ∈ Icc (nullTail b) (nullTail 0) by rw [nullTail_zero]; exact ⟨hbd.le, hδ'.le⟩)
        obtain ⟨aδ, haδ, heq⟩ := ht
        have haδp : 0 < aδ := by
          by_contra! hn
          have h0 : aδ = 0 := le_antisymm hn haδ.1
          rw [h0, nullTail_zero] at heq
          linarith
        refine ⟨nullRisk aδ, (nullRisk_lt_tail haδp).trans_le heq.le, ?_⟩
        intro σ lam a τ hlam h
        have hs := (state_selection hd (hlo.trans_le hlam) h).1.trans_lt
          (state_selection hd (hlo.trans_le hlam) h).2.1
        have hle : aδ ≤ a := by
          by_contra! h'
          have h'' := nullTail_anti h'
          rw [heq] at h''
          exact (not_lt_of_ge h''.le) hs
        exact nullRisk_antitone haδ.1 h.1.le hle
      · refine ⟨1, hδ', ?_⟩
        intro σ lam a τ hlam h
        rw [← nullRisk_zero]
        exact nullRisk_antitone (show (0 : ℝ) ∈ Ici 0 by simp)
          (show a ∈ Ici (0 : ℝ) by exact h.1.le) h.1.le
    obtain ⟨r, hr, hR⟩ := hse
    let U := sqrt (D/(δ-r))
    have hU : 0 < U := sqrt_pos.2 (div_pos hDp (sub_pos.mpr hr))
    refine ⟨U, hU, ?_⟩
    intro σ lam a τ hσ hlam h
    have hh := mul_le_mul_of_nonneg_right (sub_le_sub_left (hR σ lam a τ hlam h) δ) (sq_nonneg τ)
    apply le_of_sq_le_sq _ hU.le
    dsimp [U]
    rw [sq_sqrt (div_nonneg hDp.le (sub_pos.mpr hr).le)]
    apply (le_div_iff₀ (sub_pos.mpr hr)).2
    nlinarith only [hh, state_risk_tau_upper hd hm hσ h]

theorem prior_positive_away {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε lo : ℝ}
    (he : 0 < ε) (hlo : 0 < lo) (hatom : μ.real {0} = 1 - ε) :
    ∃ d > 0, d ≤ lo/2 ∧ 0 < μ.real {x | d ≤ |x|} := by
  let S := fun k : ℕ => {x : ℝ | 1 / (k+1 : ℝ) ≤ |x|}
  have heq : (⋃ k, S k) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_iUnion, S, mem_setOf_eq, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨k, hk⟩ rfl
      have h : 0 < 1/(k+1 : ℝ) := by positivity
      simp at hk
      linarith
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      exact ⟨k, hk.le⟩
  have hμ : μ (({0} : Set ℝ)ᶜ) ≠ 0 := by
    intro hz
    have h := nonzero_mass hatom
    change (μ (({0} : Set ℝ)ᶜ)).toReal = ε at h
    rw [hz, ENNReal.toReal_zero] at h
    exact he.ne' h.symm
  rw [← heq] at hμ
  obtain ⟨k, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null hμ
  let d := min (1/(k+1 : ℝ)) (lo/2)
  refine ⟨d, lt_min (by positivity) (by positivity), min_le_right _ _, ?_⟩
  have hs : S k ⊆ {x : ℝ | d ≤ |x|} := fun x hx => by
    change d ≤ |x|
    exact (min_le_left _ _).trans (show 1 / (k+1 : ℝ) ≤ |x| from hx)
  exact ENNReal.toReal_pos (hk.trans_le (measure_mono hs)).ne' (measure_ne_top _ _)

theorem state_tau_bounded_below {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ ε lo : ℝ}
    (hd : 0 < δ) (he : 0 < ε) (hlo : 0 < lo) (hatom : μ.real {0} = 1-ε) :
    ∃ l > 0, ∀ σ lam a τ, lo ≤ lam → State μ δ σ lam a τ → l ≤ τ := by
  obtain ⟨d, hdp, hdle, hmass⟩ := prior_positive_away he hlo hatom
  obtain ⟨r, hr⟩ := eventually_atTop.1 (nullTail_tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2))
  let l := min (d/(max 1 r)) (sqrt (μ.real {x | d ≤ |x|} * (d^2/2) / δ))
  have hl : 0 < l := by
    dsimp [l]
    exact lt_min (div_pos hdp (zero_lt_one.trans_le (le_max_left 1 r)))
      (sqrt_pos.2 (div_pos (mul_pos hmass (by positivity)) hd))
  refine ⟨l, hl, ?_⟩
  intro σ lam a τ hLam h
  by_contra! hless
  have hτ := h.2.1
  have hcal := (state_selection hd (hlo.trans_le hLam) h).2.2
  have hD : d/τ ≤ a - d/τ := by
    have hh : 2*d/τ ≤ a := (div_le_iff₀ hτ).2 (by linarith only [hdle, hLam, hcal])
    rw [mul_div_assoc] at hh
    linarith only [hh]
  have hsel : selectProb a (d/τ) ≤ nullTail (d/τ) := by
    unfold selectProb nullTail
    have hh₁ := mono_Phi.monotone (show d/τ - a ≤ -(d/τ) by linarith)
    have hh₂ := mono_Phi.monotone (show -(d/τ) - a ≤ -(d/τ) by linarith [h.1])
    linarith
  have hdt : r ≤ d/τ := by
    have hh := hless.le.trans (min_le_left (d/(max 1 r)) (sqrt (μ.real {x | d ≤ |x|} * (d^2/2) / δ)))
    have hm : 0 < max (1 : ℝ) r := zero_lt_one.trans_le (le_max_left _ _)
    have ht := (le_div_iff₀ hm).mp hh
    apply (le_div_iff₀ hτ).2
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 r) hτ.le).trans (by simpa [mul_comm] using ht)
  have hB : ∀ x : ℝ, d ≤ |x| → (d/τ)^2/2 ≤ scalarRisk a (x/τ) := by
    intro x hx
    have ht : 0 ≤ d/τ := div_nonneg hdp.le hτ.le
    have h₁ := scalarRisk_ge_sq_of_small_select h.1 ht
    have h₂ := (hsel.trans_lt (hr _ hdt)).le
    have h₃ := scalarRisk_mono_abs h.1 (x := d/τ) (y := x/τ) (by
      rw [abs_of_nonneg ht, abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right hx hτ.le)
    nlinarith only [h₁, h₃, mul_le_mul_of_nonneg_right h₂ (sq_nonneg (d/τ))]
  have hm : μ.real {x | d ≤ |x|} * ((d/τ)^2/2) ≤ ampRisk μ a τ := by
    let S := {x : ℝ | d ≤ |x|}
    have hs : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.measurable)
    have hh := setIntegral_mono_on (μ := μ) (f := fun _ : ℝ => (d/τ)^2/2)
      (integrable_const _).integrableOn (risk_integrable h.1 τ).integrableOn hs hB
    rw [setIntegral_const, smul_eq_mul] at hh
    exact hh.trans (setIntegral_le_integral (risk_integrable h.1 τ)
      (Eventually.of_forall fun x => (scalarRisk_range h.1 _).1))
  have hh : μ.real {x | d ≤ |x|} * (d^2/2) ≤ δ*τ^2 := by
    have hmul := mul_le_mul_of_nonneg_left hm (sq_nonneg τ)
    have hEq : τ^2 * (μ.real {x | d ≤ |x|} * ((d/τ)^2/2)) =
      μ.real {x | d ≤ |x|} * (d^2/2) := by field_simp [hτ.ne']
    rw [hEq] at hmul
    have hs : δ * τ^2 = δ * (σ^2 + τ^2/δ * ampRisk μ a τ) := congrArg (δ * ·) h.2.2.1
    have heq : δ * (σ^2 + τ^2/δ * ampRisk μ a τ) =
      δ*σ^2 + τ^2*ampRisk μ a τ := by field_simp [hd.ne']
    rw [heq] at hs
    nlinarith only [hmul, hs, mul_nonneg hd.le (sq_nonneg σ)]
  have hL : sqrt (μ.real {x | d ≤ |x|} * (d^2/2) / δ) ≤ τ := by
    apply le_of_sq_le_sq _ hτ.le
    rw [sq_sqrt (by positivity)]
    exact (div_le_iff₀ hd).2 (by simpa [mul_comm] using hh)
  exact (not_lt_of_ge ((min_le_right _ _).trans hL)) hless

theorem selected_threshold_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ] (τ : ℝ) :
    Tendsto (fun a => selected μ a τ) atTop (𝓝 0) := by
  unfold selected
  have hpoint (x : ℝ) : Tendsto (fun a => selectProb a (x/τ)) atTop (𝓝 0) := by
    have h₁ := Phi_neg_atTop.comp (tendsto_atTop_add_const_right atTop (-(x/τ)) tendsto_id)
    have h₂ := Phi_neg_atTop.comp (tendsto_atTop_add_const_right atTop (x/τ) tendsto_id)
    have hh := h₁.add h₂
    simp only [add_zero] at hh
    apply hh.congr
    intro a
    unfold selectProb
    simp only [Function.comp_apply, id_eq]
    congr 2 <;> ring
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun a x => selectProb a (x/τ)) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
  simpa [integral_zero] using h (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact (select_integrable ha τ).aestronglyMeasurable)
    (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((nullTail_pos a).le.trans (nullTail_le_selectProb ha _))]
        exact (selectProb_lt_one ha _).le)
    (integrable_const _) (Eventually.of_forall hpoint)

theorem selected_mono_scale {μ : Measure ℝ} [IsProbabilityMeasure μ] {a l τ : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hlt : l ≤ τ) :
    selected μ a τ ≤ selected μ a l := by
  apply integral_mono (select_integrable ha τ) (select_integrable ha l)
  intro x
  apply selectProb_mono_abs ha
  simp only [abs_div, abs_of_pos hl, abs_of_pos (hl.trans_le hlt)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hl hlt

/-- The state parameters stay in a positive compact rectangle for bounded
penalties separated from zero, including when the noise tends to zero. -/
theorem state_compact_rectangle {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ ε lo hi : ℝ}
    (hd : 0 < δ) (he : 0 < ε) (hlo : 0 < lo) (_hhi : lo ≤ hi)
    (hatom : μ.real {0} = 1-ε) (hm : priorMoment μ) :
    ∃ a₀ > 0, ∃ a₁ > 0, ∃ t₀ > 0, ∃ t₁ > 0,
      ∀ σ lam a τ, σ^2 ≤ 1 → lam ∈ Icc lo hi → State μ δ σ lam a τ →
        a ∈ Icc a₀ a₁ ∧ τ ∈ Icc t₀ t₁ := by
  obtain ⟨t₀, ht₀, hLo⟩ := state_tau_bounded_below hd he hlo hatom
  obtain ⟨t₁, ht₁, hHi⟩ := state_tau_bounded_above hd hlo hm
  obtain ⟨r, hr⟩ := eventually_atTop.1
    ((selected_threshold_tendsto (μ := μ) t₀).eventually_lt_const (by positivity : 0 < δ/2))
  let a₁ := max (max 1 r) (2*hi/t₀)
  refine ⟨lo/t₁, div_pos hlo ht₁, a₁, zero_lt_one.trans_le ((le_max_left 1 r).trans (le_max_left _ _)),
    t₀, ht₀, t₁, ht₁, ?_⟩
  intro σ lam a τ hσ hlam h
  have hl := hLo σ lam a τ hlam.1 h
  have hu := hHi σ lam a τ hσ hlam.1 h
  have hle := (state_selection hd (hlo.trans_le hlam.1) h).2.2
  have ha₀ : lo/t₁ ≤ a := (div_le_iff₀ ht₁).2
    (hlam.1.trans (hle.trans (mul_le_mul_of_nonneg_left hu h.1.le)))
  have har : a ≤ a₁ := by
    by_contra! hh
    have h₁ : selected μ a τ < δ/2 :=
      (selected_mono_scale h.1 ht₀ hl).trans_lt (hr _ ((le_max_right 1 r).trans ((le_max_left _ _).trans hh.le)))
    have h₂ : (1/2 : ℝ) ≤ 1 - selected μ a τ / δ := by
      have hh' : selected μ a τ / δ < 1/2 := (div_lt_iff₀ hd).2 (by linarith only [h₁])
      linarith
    have h₃ := h.2.2.2
    have h₄ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ h.1.le) h.2.1.le
    have h₅ := mul_le_mul_of_nonneg_left hl (show 0 ≤ a/2 by positivity [h.1])
    have haux : 2*hi/t₀ < a := (le_max_right (max 1 r) (2*hi/t₀)).trans_lt hh
    have h₆ := (div_lt_iff₀ ht₀).mp haux
    nlinarith only [h₃, h₄, h₅, h₆, hlam.2]
  exact ⟨⟨ha₀, har⟩, ⟨hl, hu⟩⟩

def noNoise {n p : ℕ} (s : Sample n p) : Sample n p := (s.1, s.2.1, 0)

def noiseVec {n p : ℕ} (s : Sample n p) : E n := WithLp.toLp 2 s.2.2

theorem noise_response {n p : ℕ} (s : Sample n p) :
    response s = response (noNoise s) + noiseVec s := by
  simp [response, noNoise, coefficients, noiseVec]

theorem sample_noiseless {n p : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∀ᵐ s ∂sampleLaw n p μ 0, noNoise s = s := by
  have hmp := sample_noise_push (n := n) (p := p) μ 0
  have hm := ae_map_iff (μ := sampleLaw n p μ 0)
    (f := fun s : Sample n p => s.2.2) hmp.measurable.aemeasurable
    (p := fun z : Fin n → ℝ => z = 0) (measurableSet_singleton 0)
  rw [hmp.map_eq] at hm
  have ha : ∀ᵐ z ∂(Measure.pi fun _ : Fin n =>
    gaussianReal 0 (⟨(0 : ℝ)^2, sq_nonneg _⟩ : ℝ≥0)), z = 0 := by
    let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n =>
      gaussianReal 0 (⟨(0 : ℝ)^2, sq_nonneg _⟩ : ℝ≥0)
    have hν : ν {0} = 1 := by
      unfold ν
      rw [Measure.pi_singleton]
      simp [gaussianReal_zero_var]
    change ∀ᵐ z ∂ν, z = 0
    rw [ae_iff, show {z : Fin n → ℝ | ¬ z = 0} = ({0} : Set (Fin n → ℝ))ᶜ from rfl]
    rw [measure_compl (measurableSet_singleton _) (by simp [hν]), hν]
    simp [ν]
  filter_upwards [hm.mp ha] with s hs
  ext <;> simp [noNoise, hs]

theorem measure_ignoring_noise {n p : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ σ' : ℝ}
    (P : Sample n p → Prop) :
    sampleLaw n p μ σ {s | ¬ P (noNoise s)} = sampleLaw n p μ σ' {s | ¬ P (noNoise s)} := by
  let A : Set (Design n p × (Fin p → ℝ)) := {s | ¬ P (s.1, s.2, 0)}
  let E : (Design n p × (Fin p → ℝ)) × (Fin n → ℝ) ≃ᵐ Sample n p := MeasurableEquiv.prodAssoc
  have go (s : ℝ) : sampleLaw n p μ s {s | ¬ P (noNoise s)} =
      (designLaw n p).prod (Measure.pi fun _ : Fin p => μ) A := by
    let ν := Measure.pi fun _ : Fin p => μ
    let ζ := Measure.pi fun _ : Fin n => gaussianReal 0 (⟨s^2, sq_nonneg _⟩ : ℝ≥0)
    have h := MeasureTheory.measurePreserving_prodAssoc (designLaw n p) ν ζ
    rw [show sampleLaw n p μ s = (designLaw n p).prod (ν.prod ζ) by rfl,
      ← h.map_eq, E.map_apply]
    have heq : E ⁻¹' {s | ¬ P (noNoise s)} = A ×ˢ (univ : Set (Fin n → ℝ)) := by
      ext z
      change (¬ P (z.1.1, z.1.2, 0)) ↔ z.1 ∈ A ∧ z.2 ∈ univ
      simp [A]
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  rw [go, go]

theorem highProb_from_noNoise {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ}
    {P : ∀ i, Sample (n i) (p i) → Prop}
    (h : HighProb (experiment n p μ σ) (fun i s => P i (noNoise s))) :
    HighProb (experiment n p μ 0) P := by
  unfold HighProb at *
  apply h.congr
  intro i
  rw [measure_ignoring_noise (σ' := 0)]
  apply measure_congr
  filter_upwards [sample_noiseless (n := n i) (p := p i) (μ := μ)] with s hs
  change (¬ P i (noNoise s)) = (¬ P i s)
  rw [hs]

theorem noise_energy {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ σ : ℝ} (hd : 0 < δ) (hDim : WorkingDimensions n p δ) (hσ : 0 < σ) :
    HighProb (experiment n p μ σ) (fun i s => ‖noiseVec s‖ ≤
      (σ * sqrt (2*(δ+1))) * sqrt (p i)) := by
  let v : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩
  have hσ₂ := sq_pos_of_pos hσ
  have h := average_iid_finite (gaussianReal 0 v) (fun x => x^2) (by fun_prop)
    (gaussian_second_integrable v) n hDim.2.2.1 (σ^2) hσ₂
  rw [gaussian_second_integral] at h
  have h' := highProb_pullback (fun i => sample_noise_push (n := n i) (p := p i) μ σ)
    (fun i => (measurableSet_le (f := fun u : Fin (n i) → ℝ =>
      |(∑ j, (u j)^2) / (n i : ℝ) - (v : ℝ)|) (by fun_prop) measurable_const).compl) h
  apply highProb_mono h'
  filter_upwards [hDim.2.2.2.eventually_lt_const (lt_add_one δ)] with i hi s hs
  have hn : 0 < (n i : ℝ) := by exact_mod_cast (hDim.1 i).1
  have hp : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
  have hss := (abs_le.mp hs).2
  change (∑ j : Fin (n i), (s.2.2 j)^2) / (n i : ℝ) - σ^2 ≤ σ^2 at hss
  have hs' : (∑ j : Fin (n i), (s.2.2 j)^2) ≤ (2*σ^2) * (n i : ℝ) :=
    (div_le_iff₀ hn).1 (by linarith only [hss])
  have hh := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hp).mp hi).le
    (show 0 ≤ 2*σ^2 by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (_ * _) (sqrt (p i : ℝ)), mul_pow σ, sq_sqrt (by positivity : 0 ≤ 2*(δ+1)),
    sq_sqrt hp.le, sq_norm_eq]
  change (∑ j : Fin (n i), (s.2.2 j)^2) ≤ _
  nlinarith only [hh, hs']

theorem Phi_lipschitz (a b : ℝ) : |Phi a - Phi b| ≤ phi 0 * |a-b| := by
  wlog hab : a ≤ b generalizing a b
  · simpa [abs_sub_comm] using this b a (le_of_not_ge hab)
  have hφ (x : ℝ) : phi x ≤ phi 0 := by
    simp only [phi_def]
    apply mul_le_mul_of_nonneg_left
    · apply exp_le_exp.mpr
      nlinarith [sq_nonneg x]
    · positivity
  have h := intervalIntegral.integral_mono_on hab integrable_phi.intervalIntegrable
    (intervalIntegrable_const (μ := volume)) (fun x _ => hφ x)
  rw [← Phi_sub, intervalIntegral.integral_const, smul_eq_mul] at h
  have hh : Phi a ≤ Phi b := mono_Phi.monotone hab
  rw [abs_of_nonpos (sub_nonpos.mpr hh), abs_of_nonpos (sub_nonpos.mpr hab)]
  linarith

theorem select_threshold_lipschitz (a b t : ℝ) :
    |selectProb a t - selectProb b t| ≤ 2*phi 0*|a-b| := by
  unfold selectProb
  rw [show Phi (t-a)+Phi (-t-a)-(Phi (t-b)+Phi (-t-b)) =
    (Phi (t-a)-Phi (t-b))+(Phi (-t-a)-Phi (-t-b)) by ring]
  have h₁ := Phi_lipschitz (t-a) (t-b)
  have h₂ := Phi_lipschitz (-t-a) (-t-b)
  rw [show t-a-(t-b) = b-a by ring, abs_sub_comm b a] at h₁
  rw [show -t-a-(-t-b) = b-a by ring, abs_sub_comm b a] at h₂
  linarith only [abs_add_le (Phi (t-a)-Phi (t-b)) (Phi (-t-a)-Phi (-t-b)), h₁, h₂]

theorem selected_threshold_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    |selected μ a τ - selected μ b τ| ≤ 2*phi 0*|a-b| := by
  unfold selected
  rw [← integral_sub (select_integrable ha τ) (select_integrable hb τ)]
  apply abs_integral_le_integral_abs.trans
  have hh := integral_mono (μ := μ) ((select_integrable (μ := μ) ha τ).sub (select_integrable hb τ)).abs
    (integrable_const (2*phi 0*|a-b|)) (fun x => select_threshold_lipschitz a b (x/τ))
  simpa using hh

theorem support_pass_between {n p : ℕ} {X : Design n p} {y₀ y₁ : E n}
    {b₀ b₁ : E p} {lam₀ lam₁ c : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁)
    (hd : |lam₁-lam₀| ≤ c*lam₀/2) (hK : KKT X y₁ lam₁ b₁) :
    support b₁ ⊆ near (score X y₀ lam₀ b₀) c ∪
      large (correlation X (residual X y₁ b₁ - residual X y₀ b₀)) (c*lam₀/2) := by
  intro j hj
  rw [Finset.mem_union, mem_near, mem_large]
  by_cases h : 1-c ≤ |score X y₀ lam₀ b₀ j|
  · exact Or.inl h
  right
  have he : correlation X (residual X y₁ b₁ - residual X y₀ b₀) j =
        lam₁*score X y₁ lam₁ b₁ j - lam₀*score X y₀ lam₀ b₀ j := by
    simp only [correlation, map_sub]
    change correlation X (residual X y₁ b₁) j - correlation X (residual X y₀ b₀) j = _
    rw [← score_identity X y₁ h₁.ne' b₁, ← score_identity X y₀ h₀.ne' b₀]
    rfl
  rw [he]
  have hh := abs_sub_abs_le_abs_sub (lam₁*score X y₁ lam₁ b₁ j) (lam₀*score X y₀ lam₀ b₀ j)
  rw [abs_mul, abs_mul, abs_of_pos h₁, abs_of_pos h₀, score_abs_eq_one hK hj, mul_one] at hh
  linarith only [hh, (abs_le.mp hd).1,
    mul_le_mul_of_nonneg_left (le_of_not_ge h) h₀.le]

theorem displacement_diff_response {n p : ℕ} {X : Design n p} {y z : E n}
    {b₀ b₁ : E p} {lam₀ lam₁ C : ℝ} (h₀ : 0 < lam₀) (h₁ : 0 < lam₁) (hC : 0 ≤ C)
    (hK₀ : KKT X (y+z) lam₀ b₀) (hK₁ : KKT X y lam₁ b₁)
    (hB : ∀ b lam, KKT X (y+z) lam b → lam = lam₀ ∨ lam = lam₁ → l1 b ≤ C*p) :
    let E := ‖z‖ + sqrt (2*|lam₁-lam₀| *C*p)
    ‖X.toEuclideanLin (b₁-b₀)‖ ≤ E ∧
      ‖residual X y b₁ - residual X (y+z) b₀‖ ≤ E := by
  dsimp only
  obtain ⟨b', hK'⟩ := lasso_kkt_exists X (y+z) h₁
  have hfit := B2_fit_off_near h₀ h₁ (a := 0) le_rfl hK₀ hK' (hB b₀ lam₀ hK₀ (Or.inl rfl))
    (hB b' lam₁ hK' (Or.inr rfl))
  have hn : ‖X.toEuclideanLin (b'-b₀)‖ ≤ sqrt (2*|lam₁-lam₀| *C*p) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by positivity)]
    simp only [mul_zero, zero_mul, add_zero] at hfit
    linarith
  have hnon := residual_fit_nonexpansive h₁ hK' hK₁
  rw [show y-(y+z) = -z by abel, norm_neg] at hnon
  have h₁' : X.toEuclideanLin (b₁-b₀) = X.toEuclideanLin (b₁-b') + X.toEuclideanLin (b'-b₀) := by
    rw [← map_add]
    congr 1
    abel
  have h₂' : residual X (y+z) b' - residual X (y+z) b₀ = -(X.toEuclideanLin (b'-b₀)) := by
    unfold residual
    rw [map_sub]
    abel
  refine ⟨?_, ?_⟩
  · rw [h₁']
    exact (norm_add_le _ _).trans (add_le_add hnon.2 hn)
  · rw [show residual X y b₁ - residual X (y+z) b₀ =
      (residual X y b₁ - residual X (y+z) b') + (residual X (y+z) b' - residual X (y+z) b₀) by abel]
    rw [h₂']
    exact (norm_add_le _ _).trans (add_le_add hnon.1 (by simpa only [norm_neg] using hn))

/-- The noise comparison with the support changes counted separately,
also allowing a nearby positive penalty at the noisy anchor. -/
theorem D12_local {n p : ℕ} {X : Design n p} {y₀ y₁ : E n}
    {b₀ b₁ : E p} {lam₀ lam₁ c v κ M ρ Y : ℝ}
    (h₀ : 0 < lam₀) (h₁ : 0 < lam₁) (hc : 0 < c) (hv : 0 < v) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hd : |lam₁-lam₀| ≤ c*lam₀/2) (hK₀ : KKT X y₀ lam₀ b₀) (hK₁ : KKT X y₁ lam₁ b₁)
    (hfit : ‖X.toEuclideanLin (b₁-b₀)‖ ≤ Y)
    (hres : ‖residual X y₁ b₁ - residual X y₀ b₀‖ ≤ Y)
    (hOp : ∀ w, ‖correlation X w‖ ≤ M*‖w‖)
    (hbudget : (M*Y)^2 ≤ ρ*p*(c*lam₀/2)^2)
    (hbudget' : (Y/κ)^2 ≤ ρ*p*v^2)
    (hInactive : ((inactiveNear b₀ (score X y₀ lam₀ b₀) c).card : ℝ) ≤ ρ*p)
    (hSmall : ((smallNonzero b₀ v).card : ℝ) ≤ ρ*p)
    (hRest : ∀ J : Finset (Fin p), (J.card : ℝ) ≤ ρ*p →
      restrictedLower X (near (score X y₀ lam₀ b₀) c ∪ J) κ) :
    ((support b₁ \ support b₀).card : ℝ) + (support b₀ \ support b₁).card ≤ 4*ρ*p := by
  let R := residual X y₁ b₁ - residual X y₀ b₀
  let J := large (correlation X R) (c*lam₀/2)
  have hJ : (J.card : ℝ) ≤ ρ*p := by
    apply (le_of_mul_le_mul_right · (show 0 < (c*lam₀/2)^2 by positivity))
    exact (B1_correlation_count X M hOp R (by positivity)).trans
      ((pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hres hM) _).trans hbudget)
  have hInc := support_pass_between h₀ h₁ hd hK₁ (c := c) (b₀ := b₀) (y₀ := y₀)
  have hEnter : support b₁ \ support b₀ ⊆ inactiveNear b₀ (score X y₀ lam₀ b₀) c ∪ J := by
    intro j hj
    obtain ⟨h₁', h₀'⟩ := Finset.mem_sdiff.mp hj
    rcases Finset.mem_union.mp (hInc h₁') with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h₀'⟩)
    · exact Finset.mem_union_right _ h
  have hE : ((support b₁ \ support b₀).card : ℝ) ≤
      (inactiveNear b₀ (score X y₀ lam₀ b₀) c).card + J.card := by
    exact_mod_cast (Finset.card_le_card hEnter).trans (Finset.card_union_le _ _)
  have hS : SupportedIn (b₁-b₀) (near (score X y₀ lam₀ b₀) c ∪ J) := by
    intro j hj
    by_cases hj₀ : j ∈ support b₀
    · exact Finset.mem_union_left _ (support_subset_near hK₀ hc.le hj₀)
    · have hz : b₀ j = 0 := by simpa using hj₀
      apply hInc
      have hn : b₁ j - b₀ j ≠ 0 := (mem_support _ _).mp hj
      rw [hz, sub_zero] at hn
      exact (mem_support _ _).mpr hn
  have hcoef : ‖b₀-b₁‖ ≤ Y/κ := by
    rw [norm_sub_rev]
    exact (le_div_iff₀ hκ).2 (by simpa [mul_comm] using (hRest J hJ _ hS).trans hfit)
  have hL : ‖b₀-b₁‖^2 / v^2 ≤ ρ*p :=
    (div_le_iff₀ (sq_pos_of_pos hv)).2 ((pow_le_pow_left₀ (norm_nonneg _) hcoef _).trans hbudget')
  linarith only [hE, hJ, hInactive, hSmall, hL, count_leave b₀ b₁ hv]

theorem normCounts_change {n p : ℕ} (hp : 0 < p) (s : Sample n p) (b₀ b₁ : E p) (e : ℝ)
    (h : ((support b₁ \ support b₀).card : ℝ) + (support b₀ \ support b₁).card ≤ e*p) :
    |countFalseNorm s b₁ - countFalseNorm s b₀| ≤ e ∧
      |countTrueNorm s b₁ - countTrueNorm s b₀| ≤ e := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hf (z : E p) : falseCount (coefficients s) z =
      (support z ∩ (Finset.univ \ support (coefficients s))).card := by
    unfold falseCount
    congr 1
    ext j
    simp
  constructor
  · unfold countFalseNorm
    rw [← sub_div, abs_div, abs_of_pos hp']
    apply (div_le_iff₀ hp').2
    simp_rw [hf]
    exact (count_change _ _ _).trans h
  · unfold countTrueNorm
    rw [← sub_div, abs_div, abs_of_pos hp']
    exact (div_le_iff₀ hp').2 ((count_change _ _ _).trans h)

theorem highProb_change_noise {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ σ' : ℝ} {P : ∀ i, Sample (n i) (p i) → Prop}
    (hinv : ∀ i s, P i (noNoise s) ↔ P i s)
    (h : HighProb (experiment n p μ σ) P) :
    HighProb (experiment n p μ σ') P := by
  unfold HighProb at *
  apply h.congr
  intro i
  calc
    _ = experiment n p μ σ i {s | ¬ P i (noNoise s)} := by
      congr 1; ext s; exact not_congr (hinv i s).symm
    _ = experiment n p μ σ' i {s | ¬ P i (noNoise s)} := measure_ignoring_noise (P i)
    _ = _ := by congr 1; ext s; exact not_congr (hinv i s)

theorem fixed_bands_with_cutoffs {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ c v ρ q : ℝ} (hDim : WorkingDimensions n p δ)
    (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hatom : μ.real {0} = 1 - ε) (hMom : priorMoment μ) (hState : State μ δ σ lam a τ)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hv : 0 < v) (hρ : 0 < ρ)
    (hNear : |selected μ ((1-c)*a) τ - selected μ a τ| ≤ ρ/4)
    (hSmall : |selected μ (a+v/τ) τ - selected μ a τ| ≤ ρ/4)
    (hQ : selected μ a τ + 2*ρ ≤ q) :
    HighProb (experiment n p μ σ) (fun i s =>
      ∀ b, KKT s.1 (response s) lam b →
        ((near (score s.1 (response s) lam b) c).card : ℝ) + ρ*p i ≤ q*p i ∧
        ((inactiveNear b (score s.1 (response s) lam b) c).card : ℝ) ≤ ρ*p i ∧
        ((smallNonzero b v).card : ℝ) ≤ ρ*p i ∧
        |countFalseNorm s b - vLimit ε a| ≤ ρ/8 ∧
        |countTrueNorm s b - tLimit μ ε a τ| ≤ ρ/8) := by
  have hfix := External.bogdan_fixed_counts hDim he hσ hlam hatom hMom hState (ρ/8) (by positivity)
  have hscore := External.bayatiMontanari_score_count hDim he hσ hlam hatom hMom hState
    hc (ρ/4) (by positivity)
  have htail := External.bayatiMontanari_coefficient_tail hDim he hσ hlam hatom hMom hState
    hv (ρ/4) (by positivity)
  apply highProb_mono (highProb_and hfix (highProb_and hscore htail))
  refine Eventually.of_forall fun i s ⟨hfix', hscore', htail'⟩ b hb => ?_
  obtain ⟨hV, hT⟩ := hfix' b hb
  have hsup : |((support b).card : ℝ) / p i - selected μ a τ| ≤ ρ / 4 := by
    rw [selected_split hState.1 he.1 hatom]
    have h := abs_add_le (countFalseNorm s b-vLimit ε a) (countTrueNorm s b-tLimit μ ε a τ)
    have heq : ((support b).card : ℝ) / p i - ((1-ε)*nullTail a + ε*nonzeroPower μ ε a τ) =
        (countFalseNorm s b-vLimit ε a) + (countTrueNorm s b-tLimit μ ε a τ) := by
      rw [← counts_add (coefficients s) b, Nat.cast_add, add_div]
      unfold countFalseNorm countTrueNorm vLimit tLimit
      ring
    rw [heq]
    linarith only [h, hV, hT]
  have hpi : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
  have hnearCard : (inactiveNear b (score s.1 (response s) lam b) c).card + (support b).card =
      (near (score s.1 (response s) lam b) c).card := by
    have h := Finset.card_inter_add_card_sdiff (near (score s.1 (response s) lam b) c) (support b)
    rw [Finset.inter_eq_right.mpr (support_subset_near hb hc.1.le)] at h
    simpa [inactiveNear, add_comm] using h
  have htailSub : large b v ⊆ support b := by
    intro j hj
    rw [mem_support]
    intro hz
    simp [mem_large, hz, hv.not_ge] at hj
  have htailCard : (smallNonzero b v).card + (large b v).card = (support b).card := by
    have h := Finset.card_inter_add_card_sdiff (support b) (large b v)
    rw [Finset.inter_eq_right.mpr htailSub] at h
    have hfil : smallNonzero b v = support b \ large b v := by
      ext j
      simp [smallNonzero, not_le]
    simpa [hfil, add_comm] using h
  have hts := (abs_le.mp (hscore' b hb)).2
  refine ⟨?_, ?_, ?_, hV, hT⟩
  · have hh : ((near (score s.1 (response s) lam b) c).card : ℝ) / p i ≤ q - ρ := by
      linarith only [hts, (abs_le.mp hNear).2, hQ, hρ]
    have hh' := (div_le_iff₀ hpi).mp hh
    nlinarith only [hh']
  · apply (div_le_iff₀ hpi).mp
    have hh : ((inactiveNear b (score s.1 (response s) lam b) c).card : ℝ) / p i =
        ((near (score s.1 (response s) lam b) c).card : ℝ) / p i -
          ((support b).card : ℝ) / p i := by
      have hc' : ((inactiveNear b (score s.1 (response s) lam b) c).card : ℝ) +
        (support b).card = (near (score s.1 (response s) lam b) c).card := by exact_mod_cast hnearCard
      rw [← hc', add_div]; ring
    rw [hh]
    linarith only [hts, (abs_le.mp hsup).1, (abs_le.mp hNear).2, hρ]
  · apply (div_le_iff₀ hpi).mp
    have hh : ((smallNonzero b v).card : ℝ) / p i = ((support b).card : ℝ) / p i -
        ((large b v).card : ℝ) / p i := by
      have hc' : ((smallNonzero b v).card : ℝ) + (large b v).card = (support b).card := by
        exact_mod_cast htailCard
      rw [← hc', add_div]; ring
    rw [hh]
    linarith only [(abs_le.mp (htail' b hb)).1, (abs_le.mp hsup).2, (abs_le.mp hSmall).1, hρ]

theorem state_selection_separation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ σ lam a τ lo A T : ℝ} (hd : 0 < δ) (hlo : 0 < lo)
    (hLam : lo ≤ lam) (ha : a ≤ A) (hτ : τ ≤ T) (hState : State μ δ σ lam a τ) :
    selected μ a τ ≤ δ - δ*lo/(A*T) := by
  have hc := (state_selection hd (hlo.trans_le hLam) hState).2.1
  have hcal := hState.2.2.2
  have hbound : a*τ ≤ A*T :=
    mul_le_mul ha hτ hState.2.1.le (hState.1.le.trans ha)
  have h₁ : 0 ≤ 1 - selected μ a τ / δ := sub_nonneg.mpr ((div_lt_one hd).2 hc).le
  have h₂ : lo ≤ (1-selected μ a τ/δ)*(A*T) := hLam.trans (by
    rw [hcal, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound h₁)
  have h₃ : lo/(A*T) ≤ 1 - selected μ a τ / δ :=
    (div_le_iff₀ (mul_pos (hState.1.trans_le ha) (hState.2.1.trans_le hτ))).2 h₂
  have h₄ := mul_le_mul_of_nonneg_left h₃ hd.le
  have heq : δ*(1-selected μ a τ/δ) = δ-selected μ a τ := by field_simp [hd.ne']
  rw [heq] at h₄
  rw [← mul_div_assoc] at h₄
  linarith only [h₄]

theorem noise_proxy_uniform {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε lo hi emin σmax : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hDim : WorkingDimensions n p δ) (hMom : priorMoment μ)
    (hatom : μ.real {0} = 1-ε) (hlo : 0 < lo) (hhi : lo ≤ hi) (hem : 0 < emin) (hσmax : 0 < σmax) :
    ∃ σ ∈ Ioc (0 : ℝ) (min 1 σmax), ∃ a τ : ℝ → ℝ,
    (∀ t ∈ Icc lo hi, State μ δ σ t (a t) (τ t)) ∧
    HighProb (experiment n p μ 0) (fun _ s =>
      ∀ t ∈ Icc lo hi, ∀ b, KKT s.1 (response s) t b →
        |countFalseNorm s b - vLimit ε (a t)| ≤ emin ∧
          |countTrueNorm s b - tLimit μ ε (a t) (τ t)| ≤ emin) := by
  classical
  obtain ⟨a₀, ha₀, A, hA, t₀, ht₀, T, hT, hK⟩ :=
    state_compact_rectangle hd he.1 hlo hhi hatom hMom
  let gap := min (δ/4) (δ*lo/(A*T)/4)
  have hg : 0 < gap := lt_min (by positivity) (by positivity)
  have hgu : gap ≤ δ/4 := min_le_left _ _
  let ρ := min (emin/8) gap
  have hρ : 0 < ρ := lt_min (by positivity) hg
  have hργ : ρ ≤ gap := min_le_right _ _
  let q := δ-gap
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hqd : q < δ := by dsimp [q]; linarith
  obtain ⟨M, hM, hO⟩ := External.vershynin_op_bound hd hDim (μ := μ) (σ := 0)
  have hpO : HighProb (experiment n p μ 0) (fun _ s => ∀ v, ‖s.1.toEuclideanLin v‖ ≤ M*‖v‖) :=
    highProb_mono hO (Eventually.of_forall fun _ _ h => h.2)
  obtain ⟨κ, hκ, hR⟩ := restricted_all_tall hDim hd hq hqd hM hpO
  let c := min (1/2) (ρ/(8*phi 0*A))
  have hc : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by positivity [phi_pos 0]),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  let v := ρ*t₀/(8*phi 0)
  have hv : 0 < v := by dsimp [v]; positivity [phi_pos 0]
  let r := min ((c*lo/2)*sqrt ρ/M) (κ*v*sqrt ρ)
  have hr : 0 < r := lt_min (by positivity [hc.1]) (by positivity)
  let N := sqrt (2*(δ+1))
  have hN : 0 < N := by dsimp [N]; positivity
  let σ := min (min 1 σmax) (r/(2*N))
  have hσ : σ ∈ Ioc (0 : ℝ) (min 1 σmax) :=
    ⟨lt_min (lt_min one_pos hσmax) (by positivity), min_le_left _ _⟩
  have hσ₂ : σ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hσ.1.le (hσ.2.trans (min_le_left 1 σmax)) 2
  obtain ⟨a, τ, ha, hτ, hSt⟩ := External.bayatiMontanari_state hd he hσ.1 hatom hMom
  have hS (t : ℝ) (ht : t ∈ Icc lo hi) := (hSt t (hlo.trans_le ht.1)).1
  refine ⟨σ, hσ, a, τ, hS, highProb_from_noNoise (σ := σ) ?_⟩
  have hR' := highProb_change_noise (σ' := σ) (fun _ _ => Iff.rfl) hR
  have hO' := highProb_change_noise (σ' := σ) (fun _ _ => Iff.rfl) hO
  obtain ⟨M', hM', Y, hY, hE⟩ := response_energy hd hDim hMom (σ := σ)
  have hZ := noise_energy (μ := μ) hd hDim hσ.1
  let C := Y^2/(2*lo)
  have hC : 0 < C := by dsimp [C]; positivity
  let I := Icc lo hi
  have hsub : I ⊆ Ioi 0 := fun x hx => hlo.trans_le hx.1
  have hFd : ContinuousOn (fun x => vLimit ε (a x)) I :=
    continuousOn_const.mul (cont_nullTail.comp_continuousOn (ha.mono hsub))
  have hTd : ContinuousOn (fun x => tLimit μ ε (a x) (τ x)) I :=
    continuousOn_const.mul (continuousOn_nonzeroPower (ha.mono hsub) (hτ.mono hsub)
      (fun x hx => ⟨(hS x hx).1, (hS x hx).2.1⟩))
  obtain ⟨dF, hDF, hDF'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hFd) (emin/4) (by positivity)
  obtain ⟨dT, hDT, hDT'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hTd) (emin/4) (by positivity)
  let d₀ := min (c*lo/2) (r^2/(8*C))
  let d := min d₀ (min dF dT)
  have hdp : 0 < d := lt_min (lt_min (by positivity [hc.1]) (by positivity)) (lt_min hDF hDT)
  have hd₀ : d ≤ d₀ := min_le_left _ _
  let U := fun t : Icc lo hi => Metric.ball (t : ℝ) d
  have hcover : Icc lo hi ⊆ ⋃ t, U t := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hdp⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  have hstats (t : Icc lo hi) := fixed_bands_with_cutoffs hDim he hσ.1 (hlo.trans_le t.2.1)
    hatom hMom (hS t t.2) hc hv hρ (q := q)
  have hstat (t : Icc lo hi) : _ := hstats t (by
      have h := (hK σ t (a t) (τ t) hσ₂ t.2 (hS t t.2)).1
      have h' := selected_threshold_lipschitz (μ := μ)
        (mul_pos (sub_pos.mpr hc.2) (hS t t.2).1) (hS t t.2).1 (τ t)
      rw [show (1-c)*a t-a t = -(c*a t) by ring, abs_neg, abs_of_pos (mul_pos hc.1 (hS t t.2).1)] at h'
      have h'' := (le_div_iff₀ (show 0 < 8*phi 0*A by positivity [phi_pos 0])).1
        (show c ≤ ρ/(8*phi 0*A) from min_le_right _ _)
      nlinarith only [h', h'', mul_le_mul_of_nonneg_left h.2 (show 0 ≤ 2*phi 0*c by positivity [phi_pos 0, hc.1])])
    (by
      have h := (hK σ t (a t) (τ t) hσ₂ t.2 (hS t t.2)).2
      have h' := selected_threshold_lipschitz (μ := μ)
        (show 0 < a t + v/τ t by positivity [(hS t t.2).1, (hS t t.2).2.1])
        (hS t t.2).1 (τ t)
      rw [add_sub_cancel_left, abs_of_pos (div_pos hv (hS t t.2).2.1)] at h'
      have h'' : 2*phi 0*(v/τ t) ≤ ρ/4 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (hS t t.2).2.1).2
        have heq : 2*phi 0*v = ρ*t₀/4 := by unfold v; field_simp [(phi_pos 0).ne']; ring
        rw [heq]
        nlinarith only [mul_le_mul_of_nonneg_left h.1 hρ.le]
      exact h'.trans h'')
    (by
      have h := hK σ t (a t) (τ t) hσ₂ t.2 (hS t t.2)
      have hh := state_selection_separation hd hlo t.2.1 h.1.2 h.2.2 (hS t t.2)
      have hgap : gap ≤ δ*lo/(A*T)/4 := min_le_right _ _
      unfold q
      linarith only [hh, hργ, hgap, hg])
  have hfinite := highProb_all_finite (μ := experiment n p μ σ) F _
    (fun t _ => hstat t)
  apply highProb_mono (highProb_and hO' (highProb_and hR' (highProb_and hE (highProb_and hZ hfinite))))
  refine Eventually.of_forall fun i s ⟨⟨hop, hop'⟩, hRest, ⟨_, _, hy⟩, hNoise, hAnchors⟩
    t ht b hb => ?_
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hF ht)
  obtain ⟨hlF, hball⟩ := mem_iUnion.1 hl
  have htl : |t - (l : ℝ)| < d := by
    have h : dist t (l : ℝ) < d := hball
    simpa [Real.dist_eq] using h
  have hp : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
  obtain ⟨b₀, hK₀⟩ := lasso_kkt_exists s.1 (response s) (hlo.trans_le l.2.1)
  obtain ⟨hNC, hInactive, hSmall, hV, hT⟩ := hAnchors l hlF b₀ hK₀
  have hR' : ∀ J : Finset (Fin (p i)), (J.card : ℝ) ≤ ρ*p i →
      restrictedLower s.1 (near (score s.1 (response s) l b₀) c ∪ J) κ := by
    intro J hJ
    apply hRest _
    have hcard := Finset.card_union_le (near (score s.1 (response s) l b₀) c) J
    have hh : ((near (score s.1 (response s) l b₀) c ∪ J).card : ℝ) ≤
      (near (score s.1 (response s) l b₀) c).card + J.card := by exact_mod_cast hcard
    linarith only [hh, hNC, hJ]
  have hL (x : ℝ) (hx : lo ≤ x) (w : E (p i)) (hw : KKT s.1 (response s) x w) :
      l1 w ≤ C*p i := by
    have h := (objective_bounds (hlo.trans_le hx) hw).2
    have hh := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [mul_pow, sq_sqrt hp.le] at hh
    have heq : lo*C = Y^2/2 := by unfold C; field_simp [hlo.ne']
    apply (le_of_mul_le_mul_left · hlo)
    nlinarith only [h, hh, mul_le_mul_of_nonneg_right hx (l1_nonneg w), congrArg (· * (p i : ℝ)) heq]
  have hD := displacement_diff_response (hlo.trans_le l.2.1) (hlo.trans_le ht.1) hC.le
    (by rw [← noise_response]; exact hK₀) hb
    (fun w x hx hy' => by
      rw [← noise_response] at hx
      rcases hy' with rfl | rfl
      · exact hL _ l.2.1 w hx
      · exact hL _ ht.1 w hx)
  dsimp only at hD
  rw [← noise_response] at hD
  have hN' : ‖noiseVec s‖ ≤ (r/2)*sqrt (p i) := by
    have hh := (le_div_iff₀ (show 0 < 2*N by positivity)).mp (min_le_right (min 1 σmax) (r/(2*N)))
    have hh' : σ*N ≤ r/2 := by change σ*(2*N) ≤ r at hh; linarith only [hh]
    exact hNoise.trans (mul_le_mul_of_nonneg_right hh' (sqrt_nonneg _))
  have hg' : sqrt (2*|t-(l : ℝ)| *C*p i) ≤ (r/2)*sqrt (p i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt hp.le]
    have hh := (le_div_iff₀ (show 0 < 8*C by positivity)).mp
      (htl.le.trans (hd₀.trans (min_le_right (c*lo/2) (r^2/(8*C)))))
    have hh' := mul_le_mul_of_nonneg_right hh hp.le
    nlinarith only [hh']
  have hB : (M*(r*sqrt (p i)))^2 ≤ ρ*p i*(c*(l : ℝ)/2)^2 := by
    have hh := (le_div_iff₀ hM).mp (min_le_left ((c*lo/2)*sqrt ρ/M) (κ*v*sqrt ρ))
    have hh' := mul_le_mul_of_nonneg_left l.2.1 (show 0 ≤ c/2*sqrt ρ by positivity [hc.1])
    have heq : M*(r*sqrt (p i)) ≤ (c*(l : ℝ)/2)*sqrt ρ*sqrt (p i) := by
      have h : M*r ≤ (c*(l : ℝ)/2)*sqrt ρ := by nlinarith only [hh, hh']
      nlinarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg (p i))]
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ M*(r*sqrt (p i))) heq 2
    rw [mul_pow (_ * _) (sqrt (p i : ℝ)), mul_pow (_ / 2) (sqrt ρ), sq_sqrt hρ.le, sq_sqrt hp.le] at ht
    nlinarith only [ht]
  have hB' : (r*sqrt (p i)/κ)^2 ≤ ρ*p i*v^2 := by
    have hh : r*sqrt (p i)/κ ≤ v*sqrt ρ*sqrt (p i) := by
      apply (div_le_iff₀ hκ).mpr
      nlinarith only [mul_le_mul_of_nonneg_right
        (min_le_right ((c*lo/2)*sqrt ρ/M) (κ*v*sqrt ρ)) (sqrt_nonneg (p i : ℝ))]
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ r*sqrt (p i)/κ) hh 2
    rw [mul_pow (_ * _) (sqrt (p i : ℝ)), mul_pow v (sqrt ρ), sq_sqrt hρ.le, sq_sqrt hp.le] at ht
    nlinarith only [ht]
  have hhS := D12_local (hlo.trans_le l.2.1) (hlo.trans_le ht.1) hc.1 hv hκ hM.le
    (htl.le.trans (hd₀.trans ((min_le_left _ _).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left l.2.1 hc.1.le])))) hK₀ hb
    (hD.1.trans (by linarith only [hN', hg'])) (hD.2.trans (by linarith only [hN', hg']))
    hop hB hB' hInactive hSmall hR'
  obtain ⟨hcV, hcT⟩ := normCounts_change (hDim.1 i).2 s b₀ b (4*ρ) hhS
  have hstep : 4*ρ + ρ/8 + emin/4 ≤ emin := by
    linarith only [min_le_left (emin/8) gap, hem]
  have hFclose := hDF' l l.2 t ht (by
    rw [dist_comm, Real.dist_eq]
    exact htl.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hTclose := hDT' l l.2 t ht (by
    rw [dist_comm, Real.dist_eq]
    exact htl.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq] at hFclose hTclose
  refine ⟨?_, ?_⟩
  · have h := abs_sub_le (countFalseNorm s b) (countFalseNorm s b₀) (vLimit ε (a l))
    have h' := abs_sub_le (countFalseNorm s b) (vLimit ε (a l)) (vLimit ε (a t))
    change |countFalseNorm s b - vLimit ε (a t)| ≤ emin
    linarith only [h, h', hV, hcV, hstep, hFclose]
  · have h := abs_sub_le (countTrueNorm s b) (countTrueNorm s b₀) (tLimit μ ε (a l) (τ l))
    have h' := abs_sub_le (countTrueNorm s b) (tLimit μ ε (a l) (τ l)) (tLimit μ ε (a t) (τ t))
    change |countTrueNorm s b - tLimit μ ε (a t) (τ t)| ≤ emin
    linarith only [h, h', hT, hcT, hstep, hTclose]

theorem Boundary.state_power_margin {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lam a τ γ : ℝ} (B : Boundary δ ε)
    (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hatom : μ.real {0} = 1-ε)
    (hLam : 0 < lam) (h : State μ δ σ lam a τ)
    (hγ : 0 < γ) (hgap : selected μ a τ ≤ δ-2*γ)
    (hphase : B.mass ≠ ε) :
    nonzeroPower μ ε a τ ≤ B.powerCap - γ*(ε-B.mass)/(ε*(1-B.mass)) := by
  obtain ⟨z, hz, huz, hr, hs⟩ := state_feasible hd he hatom hLam h
  have hp := B.phase.resolve_left hphase
  have hs' : mixSelection (ε*z) a = selected μ a τ := by
    rw [selected_split h.1 he.1 hatom, huz, weakStrong_selection]
  have hMass : ε*z ≤ B.mass := by
    have hh := hr.trans_le (hp.2.1 a h.1)
    have h₀ : (ε*z)*(upperRisk a-nullRisk a) < B.mass*(upperRisk a-nullRisk a) := by
      unfold mixRisk at hh
      nlinarith only [hh]
    exact (lt_of_mul_lt_mul_right h₀ (riskGap_pos h.1).le).le
  have hh := C2_power_bound (δ := δ-γ) (by linarith only [hp.1, hγ]) he.1 he.2
    B.mass_pos.le (lt_of_le_of_ne B.mass_le hphase) hz.1.le hMass
    (show mixSelection (ε*z) a < δ-γ by rw [hs']; linarith)
  rw [huz, B.powerCap_eq he.1, if_neg hphase]
  apply hh.le.trans_eq
  ring

theorem tradeoff_tolerances {δ ε η fmin mCap : ℝ} (B : Boundary δ ε)
    (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hη : 0 < η)
    (hfmin : 0 < fmin) (hmc : 0 < mCap) :
    ∃ e > 0, ∀ F U f t k z : ℝ,
      fmin ≤ F → F ≤ 1 → U ∈ Icc 0 B.powerCap →
      (B.powerCap = 1 ∨ U ≤ B.powerCap - mCap) →
      qStar δ ε U ≤ F/(F+ε*U) →
      0 ≤ f → 0 ≤ t → |f-F| ≤ e → |t-ε*U| ≤ e → |k-ε| ≤ e →
      z ≤ e → t/(max k z) ∈ Icc 0 1 →
      t/(max k z) ∈ Icc 0 B.powerCap ∧
      qStar δ ε (t/(max k z)) - η ≤ f/(max (f+t) z) := by
  have hU := isCompact_Icc.uniformContinuousOn_of_continuous (B.q_cont hd he)
  obtain ⟨d, hd', huc⟩ := Metric.uniformContinuousOn_iff.1 hU (η/2) (by positivity)
  let m := min (fmin/4) (ε/4)
  have hm : 0 < m := lt_min (by positivity) (div_pos he.1 (by norm_num))
  let tol := min d (min (η/2) mCap)
  have htol : 0 < tol := lt_min hd' (lt_min (by positivity) hmc)
  let e := min m (tol/(4*(1/m+1/m^2)))
  have hep : 0 < e := lt_min hm (by positivity)
  have em : e ≤ m := min_le_left _ _
  have hFmin := min_le_left (fmin/4) (ε/4)
  have hEmin := min_le_right (fmin/4) (ε/4)
  have herror : 2*e/m + 2*e/m^2 < tol := by
    have hh := (le_div_iff₀ (show 0 < 4*(1/m+1/m^2) by positivity)).1
      (min_le_right m (tol/(4*(1/m+1/m^2))))
    change e*(4*(1/m+1/m^2)) ≤ tol at hh
    calc
      _ = (e*(4*(1/m+1/m^2)))/2 := by ring
      _ ≤ tol/2 := div_le_div_of_nonneg_right hh two_pos.le
      _ < tol := by linarith
  refine ⟨e, hep, ?_⟩
  intro F U f t k z hF hF1 hU' hCase hBound hf ht hfe hte hk hz htpp
  have hk' : m ≤ k := by linarith only [(abs_le.mp hk).1, em, hEmin, he.1]
  have hf' : m ≤ f+t := by linarith only [(abs_le.mp hfe).1, em, hFmin, hfmin, hF, ht]
  rw [max_eq_left (hz.trans (em.trans hk')), max_eq_left (hz.trans (em.trans hf'))] at *
  have hε : m ≤ ε := by linarith only [hEmin, he.1]
  have hεU : |ε*U| ≤ 1 := by
    have h1 : U ≤ 1 := hU'.2.trans (B.power_range he (le_refl B.first)).2
    rw [abs_of_nonneg (mul_nonneg he.1.le hU'.1)]
    nlinarith only [mul_le_mul_of_nonneg_left h1 he.1.le, he.2]
  have he₂ : e ≤ 2*e := by linarith
  have hratioT := ratio_error hm hk' hε hεU (hte.trans he₂) (hk.trans he₂)
  rw [show ε*U/ε = U by field_simp [he.1.ne']] at hratioT
  have hratioF := ratio_error (e := 2*e) hm hf' (show m ≤ F+ε*U by
    linarith only [hFmin, hfmin, hF, mul_nonneg he.1.le hU'.1])
    (show |F| ≤ 1 by rwa [abs_of_nonneg (hfmin.le.trans hF)])
    (hfe.trans he₂) (by
      have hh := abs_add_le (f-F) (t-ε*U)
      rw [show f-F+(t-ε*U) = f+t-(F+ε*U) by ring] at hh
      linarith only [hh, hfe, hte])
  have htclose := hratioT.trans_lt herror
  have htmem : t/k ∈ Icc 0 B.powerCap := by
    refine ⟨htpp.1, ?_⟩
    rcases hCase with h | h
    · simpa [h] using htpp.2
    · have hh := (le_abs_self _).trans_lt htclose
      linarith only [hh, h, (min_le_right d (min (η/2) mCap)).trans (min_le_right _ _)]
  have hq := huc _ htmem _ hU' (by
    simpa only [Real.dist_eq] using htclose.trans_le (min_le_left d (min (η/2) mCap)))
  rw [Real.dist_eq] at hq
  have hfclose := (neg_le_abs _).trans_lt (hratioF.trans_lt herror)
  refine ⟨htmem, ?_⟩
  linarith only [hfclose, (le_abs_self _).trans_lt hq, hBound,
    (min_le_right d (min (η/2) mCap)).trans (min_le_left _ _)]

theorem theorem2_1a_with_domain {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε lo η : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hDim : WorkingDimensions n p δ) (hMom : priorMoment μ)
    (hatom : μ.real {0} = 1 - ε) (hlo : 0 < lo) (hη : 0 < η) :
    HighProb (experiment n p μ 0) (fun _ s =>
      ∀ t ≥ lo, TradeoffEvent δ ε B.powerCap η s t) := by
  obtain ⟨M, hM, Y, hY, hE⟩ := response_energy hd hDim hMom (σ := 0)
  have hTail := D1 hM.le hY.le (Eventually.of_forall fun i => (hDim.1 i).2)
    (highProb_mono hE (Eventually.of_forall fun _ _ h => ⟨h.1, h.2.2⟩))
  have hcnt := signal_fraction_lln hDim hatom (σ := 0) (ε/2) (div_pos he.1 two_pos)
  have hcnt' : HighProb (experiment n p μ 0) (fun _ s => ε/2 ≤ countSignalNorm s) :=
    highProb_mono hcnt (Eventually.of_forall fun _ _ h => by linarith [(abs_le.mp h).1])
  obtain ⟨L, hL, hT⟩ := penalty_tail B he hd hη
    (Eventually.of_forall fun i => (hDim.1 i).2) hcnt' hTail
  let hi := max lo L
  have hhi : lo ≤ hi := le_max_left _ _
  have hT' : HighProb (experiment n p μ 0) (fun _ s =>
      ∀ lam > hi, TradeoffEvent δ ε B.powerCap η s lam) :=
    highProb_mono hT (Eventually.of_forall fun _ _ h lam hl => h _ ((le_max_right lo L).trans_lt hl))
  obtain ⟨a₀, ha₀, A, hA, t₀, ht₀, T, hT₀, hK⟩ :=
    state_compact_rectangle hd he.1 hlo hhi hatom hMom
  let γ := δ*lo/(A*T)/4
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let mCap := if B.mass = ε then 1 else γ*(ε-B.mass)/(ε*(1-B.mass))
  have hmc : 0 < mCap := by
    unfold mCap
    split_ifs with h
    · norm_num
    · exact div_pos (mul_pos hγ (sub_pos.mpr (lt_of_le_of_ne B.mass_le h)))
        (mul_pos he.1 (sub_pos.mpr (B.mass_le.trans_lt he.2)))
  let fmin := (1-ε)*nullTail A
  have hfmin : 0 < fmin := mul_pos (sub_pos.mpr he.2) (nullTail_pos A)
  obtain ⟨e, hep, hTol⟩ := tradeoff_tolerances B hd he hη hfmin hmc
  obtain ⟨σ, hσ, a, τ, hSt, hP⟩ := noise_proxy_uniform hd he hDim hMom hatom hlo hhi hep (σmax := 1) one_pos
  have hσ₂ : σ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hσ.1.le hσ.2 2
  have hp : ∀ᶠ i in atTop, 1/(p i : ℝ) ≤ e := by
    filter_upwards [(tendsto_atTop.1 hDim.2.1) (⌈1/e⌉₊+1)] with i hi'
    have hpi : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
    have hh : 1/e ≤ (p i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hi')
    exact (div_le_iff₀ hpi).2 (by nlinarith only [(div_le_iff₀ hep).mp hh])
  have hC : HighProb (experiment n p μ 0) (fun _ s =>
      ∀ t ∈ Icc lo hi, TradeoffEvent δ ε B.powerCap η s t) := by
    apply highProb_mono (highProb_and hP (signal_fraction_lln hDim hatom e hep))
    filter_upwards [hp] with i hpi s ⟨hPr, hCnt⟩ t ht b hb
    obtain ⟨hf, ht'⟩ := hPr t ht b hb
    let l := t
    have hl : l ∈ Icc lo hi := ht
    have hs := hSt l hl
    have hcfg := hK σ l (a l) (τ l) hσ₂ hl hs
    have hV : fmin ≤ vLimit ε (a l) := mul_le_mul_of_nonneg_left
      (nullTail_anti.antitone hcfg.1.2) (sub_nonneg.mpr he.2.le)
    have hV1 : vLimit ε (a l) ≤ 1 := by
      unfold vLimit
      nlinarith only [mul_le_mul_of_nonneg_left (nullTail_lt_one hs.1).le (sub_nonneg.mpr he.2.le), he.1]
    have hq := state_tradeoff B hd he hatom (hlo.trans_le hl.1) hs
    have hpower : B.powerCap = 1 ∨ nonzeroPower μ ε (a l) (τ l) ≤ B.powerCap - mCap := by
      by_cases hphase : B.mass = ε
      · exact Or.inl (by rw [B.powerCap_eq he.1, if_pos hphase])
      · right
        have hh := state_selection_separation hd hlo hl.1 hcfg.1.2 hcfg.2.2 hs
        have hh' : selected μ (a l) (τ l) ≤ δ-2*γ := by
          have hg' : 0 ≤ δ*lo/(A*T) := by positivity
          dsimp [γ]; linarith only [hh, hg']
        simpa [mCap, hphase] using Boundary.state_power_margin B hd he hatom (hlo.trans_le hl.1)
          hs hγ hh' hphase
    have hpi' := (hDim.1 i).2
    have hu := hTol (vLimit ε (a l)) (nonzeroPower μ ε (a l) (τ l))
      (countFalseNorm s b) (countTrueNorm s b) (countSignalNorm s) (1/(p i : ℝ))
      hV hV1 ⟨hq.1.1.le, hq.1.2.le⟩ hpower hq.2.le (by unfold countFalseNorm; positivity)
      (by unfold countTrueNorm; positivity) hf ht' hCnt hpi (by rw [← tpp_normalized hpi']; exact tpp_mem _ _)
    rwa [← tpp_normalized hpi', ← fdp_normalized hpi'] at hu
  exact highProb_two_ranges hC hT'

theorem theorem2_1a {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε lo η : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hDim : WorkingDimensions n p δ) (hMom : priorMoment μ)
    (hatom : μ.real {0} = 1 - ε) (hlo : 0 < lo) (hη : 0 < η) :
    HighProb (experiment n p μ 0) (fun _ s =>
      ∀ t ≥ lo, TradeoffEvent δ ε (boundary δ ε hd he).powerCap η s t) :=
  theorem2_1a_with_domain _ hd he hDim hMom hatom hlo hη

theorem theorem2_1c {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lo η : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ)
    (hDim : WorkingDimensions n p δ) (hMom : priorMoment μ)
    (hatom : μ.real {0} = 1 - ε) (hlo : 0 < lo) (hη : 0 < η)
    (choosePenalty : ∀ i, Design (n i) (p i) → E (n i) → ℝ)
    (hChoice : ∀ i X y, lo ≤ choosePenalty i X y) :
    HighProb (experiment n p μ σ) (fun i s =>
      TradeoffEvent δ ε (boundary δ ε hd he).powerCap η s (choosePenalty i s.1 (response s))) := by
  apply adaptive_penalty _ choosePenalty hChoice
  rcases eq_or_lt_of_le hσ with rfl | hσ'
  · exact theorem2_1a hd he hDim hMom hatom hlo hη
  · exact theorem2_1b hd he hσ' hDim hMom hatom hlo hη

/-- The same weak/strong prior can be held fixed while a small positive
Gaussian noise is added. Recalibrating the penalty gives a nearby state
with the same τ. This supplies the noiseless sharpness argument. -/
theorem sharpness_small_noise_family {δ ε lo σreq : ℝ} (B : Boundary δ ε) (hd : 0 < δ)
    (he : ε ∈ Ioo (0 : ℝ) 1) (hlo : 0 < lo) (hσreq : 0 ≤ σreq) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) B.powerCap)
    {e : ℝ} (he' : 0 < e) :
    ∃ a, largestRoot δ ε u a ∧ ∃ (μ : Measure ℝ), ∃ (_ : IsProbabilityMeasure μ),
      priorMoment μ ∧ μ.real {0} = 1-ε ∧ ∃ hi ≥ lo, ∃ σmax > σreq,
        ∀ σ ∈ Ioc (0 : ℝ) σmax, ∃ lam ∈ Icc lo hi, ∃ a' τ : ℝ,
          State μ δ σ lam a' τ ∧
          |vLimit ε a' - vLimit ε a| ≤ e ∧
          |tLimit μ ε a' τ - ε*u| ≤ e := by
  obtain ⟨a, ha, hr⟩ := B.largest_root he (show u ∈ Ioc 0 B.powerCap from ⟨hu.1, hu.2.le⟩)
  let s := branchMass δ a
  let z := s/ε
  have hap := hr.1.1
  have hm : 0 < s := B.mass_pos_right ha
  have hdrisk : mixRisk s a = δ := branchMass_eq hap
  have hsel : mixSelection s a < δ := B.root_selection_lt he ha hr hu.2
  have hfirst : B.first < a := by
    rcases ha.eq_or_lt with h | h
    · have h' := root_branchPower he.1 hap hr.1.2
      rw [← h] at h'
      exact False.elim (hu.2.not_ge h'.le)
    · exact h
  have hmε : s < ε := ((branchMass_lt_iff hap).2 (B.right _ hfirst)).trans_le B.mass_le
  have hz : z ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hm he.1, (div_lt_one he.1).mpr hmε⟩
  have heqz : ε*z = s := by unfold z; field_simp [he.1.ne']
  let L := (δ - mixSelection s a)/4
  have hL : 0 < L := div_pos (sub_pos.mpr hsel) (by norm_num)
  let tol := min e L / 4
  have htol : 0 < tol := by dsimp [tol]; positivity
  have htolE : 4*tol ≤ e := by dsimp [tol]; linarith [min_le_left e L]
  have htolL : 4*tol ≤ L := by dsimp [tol]; linarith [min_le_right e L]
  have hderiv : 0 < deriv (mixRisk s) a := by
    have h := mixRisk_sub_selection s a
    rw [hdrisk] at h
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hap.le hn
    linarith only [h, hh, hsel]
  have hnear : ∀ᶠ x : ℝ in 𝓝[≠] a, 0 < slope (mixRisk s) a x :=
    (mixRisk_deriv s a).tendsto_slope.eventually_const_lt
      (by simpa only [(mixRisk_deriv s a).deriv] using hderiv)
  obtain ⟨rD, hrD, hRD⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 hnear)
  obtain ⟨rF, hrF, hRF⟩ := Metric.continuousAt_iff.1
    ((continuous_const.mul cont_nullTail : Continuous (vLimit ε)).continuousAt (x := a)) tol htol
  let r := min (a/4) (min (rD/2) (min (rF/2) (tol/(4*phi 0))))
  have hrp : 0 < r := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity [phi_pos 0])))
  have hra : r ≤ a/4 := min_le_left _ _
  have hrDr : r < rD := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrFr : r < rF := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hrP : 2*phi 0*r ≤ tol := by
    have hh : r ≤ tol/(4*phi 0) := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (show 0 < 4*phi 0 by positivity [phi_pos 0])).1 hh
    linarith only [hh', htol]
  have hLr : mixRisk s (a-r) < δ := by
    have hh := hRD (y := a-r) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hrp]; exact hrDr)
      (show a-r ∈ ({a} : Set ℝ)ᶜ by simp [hrp.ne'])
    rw [slope_def_field, hdrisk] at hh
    apply sub_neg.mp
    by_contra! hn
    have hn' := div_nonpos_of_nonneg_of_nonpos hn (by linarith : a-r-a ≤ 0)
    linarith
  have hHr : δ < mixRisk s (a+r) := by
    have hh := hRD (y := a+r) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hrp]; exact hrDr)
      (show a+r ∈ ({a} : Set ℝ)ᶜ by simp [hrp.ne'])
    rw [slope_def_field, hdrisk] at hh
    exact sub_pos.1 (by simpa only [zero_mul] using (lt_div_iff₀ (show 0 < a+r-a by linarith)).1 hh)
  let J := fun m a' => (1-ε)*nullRisk a' +
    ε*((1-z)*scalarRisk a' (1/m) + z*scalarRisk a' m)
  let W := fun m a' => (1-z)*selectProb a' (1/m) + z*selectProb a' m
  have htInv : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0))
  have hJ (x : ℝ) (hx : 0 < x) : Tendsto (fun m => J m x) atTop (𝓝 (mixRisk s x)) := by
    have hh := (((((scalarRisk_cont x).continuousAt (x := 0)).tendsto.comp htInv).const_mul
      (1-z)).add ((scalarRisk_limit x hx).const_mul z)).const_mul ε
    rw [scalarRisk_zero] at hh
    have hp := hh.const_add ((1-ε)*nullRisk x)
    have heq : mixRisk s x = (1 - ε) * nullRisk x + ε * ((1 - z) * nullRisk x + z * upperRisk x) := by
      unfold mixRisk
      conv_lhs => rw [← heqz]
      ring
    rwa [heq]
  have hW : Tendsto (fun m => W m a) atTop (𝓝 u) := by
    have hh := ((((selectProb_cont a).continuousAt (x := 0)).tendsto.comp htInv).const_mul (1-z)).add
      ((selectProb_tendsto a).const_mul z)
    rw [selectProb_zero, mul_one] at hh
    change Tendsto _ atTop (𝓝 (branchPower δ ε a)) at hh
    rwa [root_branchPower he.1 hap hr.1.2] at hh
  have hev : ∀ᶠ m in atTop, 0 < m ∧ J m (a-r) < δ ∧ δ < J m (a+r) ∧ |W m a-u| < tol := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), (hJ (a-r) (by linarith)).eventually_lt_const hLr,
      (hJ (a+r) (by linarith)).eventually_const_lt hHr, Metric.tendsto_nhds.1 hW tol htol]
      with m hm hL hH hW
    exact ⟨hm,hL,hH, by simpa [Real.dist_eq] using hW⟩
  obtain ⟨m, hmp, hJL, hJH, hWm⟩ := hev.exists
  let N := sqrt ((δ-J m (a-r))/(2*δ))
  have hN : 0 < N := sqrt_pos.2 (div_pos (sub_pos.mpr hJL) (by positivity))
  let τbase := (2*lo+2)*δ/(a*L)
  have hτbase : 0 < τbase := by dsimp [τbase]; positivity
  let τ := τbase + (σreq+1)/N
  have hτle : τbase ≤ τ := by dsimp [τ]; linarith [div_nonneg (show 0 ≤ σreq+1 by linarith) hN.le]
  have hτ : 0 < τ := hτbase.trans_le hτle
  have hcalBase : lo+1 ≤ (L/δ)*(a/2)*τ := by
    have heq : (L/δ)*(a/2)*τbase = lo+1 := by unfold τbase; field_simp [hL.ne', hd.ne', hap.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hτle (by positivity)
  let μ := threeAtom ε z (τ/m) (τ*m)
  letI : IsProbabilityMeasure μ := threeAtom_prob he ⟨hz.1.le, hz.2.le⟩ _ _
  have hatom : μ.real {0} = 1-ε := threeAtom_zero he (div_ne_zero hτ.ne' hmp.ne')
    (mul_ne_zero hτ.ne' hmp.ne')
  let hi := (a+r)*τ
  have hhi : lo ≤ hi := by
    have h₁ : lo < τ*a*(L/δ) := by
      rw [show τ*a*(L/δ) = 2*((L/δ)*(a/2)*τ) by ring]
      linarith only [hcalBase, hlo]
    have h₂ : L ≤ δ := by
      have hnn : 0 ≤ mixSelection s a :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr (hmε.le.trans he.2.le)) (nullTail_pos a).le) hm.le
      dsimp [L]
      linarith only [hnn, hd]
    have h₃ := mul_le_mul_of_nonneg_left ((div_le_one hd).2 h₂) (show 0 ≤ τ*a by positivity)
    change lo ≤ (a+r)*τ
    nlinarith only [h₁,h₃,mul_pos hrp hτ]
  let σmax := τ * N
  have hσmax : σreq < σmax := by
    dsimp [σmax, τ]
    rw [add_mul, div_mul_cancel₀ _ hN.ne']
    linarith only [mul_pos hτbase hN]
  refine ⟨a, hr, μ, inferInstance, threeAtom_finiteMoment _ _ _ _, hatom, hi, hhi, σmax, hσmax, ?_⟩
  intro σ hσ
  let target := δ - δ*σ^2/τ^2
  have htL : J m (a-r) ≤ target := by
    have hh := pow_le_pow_left₀ hσ.1.le hσ.2 2
    unfold σmax N at hh
    rw [mul_pow, sq_sqrt (div_nonneg (sub_nonneg.mpr hJL.le) (by positivity))] at hh
    have hh' : δ*σ^2/τ^2 ≤ (δ-J m (a-r))/2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hτ)).2
      have eq : τ^2*((δ-J m (a-r))/(2*δ))*δ = (δ-J m (a-r))/2*τ^2 := by
        field_simp [hd.ne']
      nlinarith only [mul_le_mul_of_nonneg_right hh hd.le, eq]
    dsimp [target]
    linarith
  have htH : target ≤ J m (a+r) := by dsimp [target]; linarith [div_nonneg (mul_nonneg hd.le (sq_nonneg σ)) (sq_nonneg τ)]
  have hJc : Continuous (J m) := by
    have cR := cont_nullRisk
    have cP := cont_Phi
    have cφ := cont_phi
    unfold J scalarRisk selectProb
    fun_prop
  obtain ⟨a', ha', hEq⟩ := intermediate_value_Icc (show a-r ≤ a+r by linarith)
    hJc.continuousOn (show target ∈ Icc (J m (a-r)) (J m (a+r)) from ⟨htL, htH⟩)
  have ha'p : 0 < a' := by linarith [ha'.1]
  have hnear' : |a'-a| ≤ r := abs_le.2 ⟨by linarith [ha'.1], by linarith [ha'.2]⟩
  have hV' : |vLimit ε a' - vLimit ε a| < tol := by
    simpa [Real.dist_eq] using hRF (x := a') (by rw [Real.dist_eq]; exact hnear'.trans_lt hrFr)
  have hW' : |W m a' - W m a| ≤ tol := by
    have h₁ := select_threshold_lipschitz a' a (1/m)
    have h₂ := select_threshold_lipschitz a' a m
    have h₃ := (mul_le_mul_of_nonneg_left hnear' (show 0 ≤ 2*phi 0 by positivity [phi_pos 0])).trans hrP
    unfold W
    have eq : (1-z)*selectProb a' (1/m)+z*selectProb a' m -
      ((1-z)*selectProb a (1/m)+z*selectProb a m) =
      (1-z)*(selectProb a' (1/m)-selectProb a (1/m))+z*(selectProb a' m-selectProb a m) := by ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2.le), abs_of_pos hz.1]
    nlinarith only [mul_le_mul_of_nonneg_left (h₁.trans h₃) (sub_nonneg.mpr hz.2.le),
      mul_le_mul_of_nonneg_left (h₂.trans h₃) hz.1.le]
  have hPW : |W m a'-u| ≤ 2*tol := by linarith only [abs_sub_le (W m a') (W m a) u, hW', hWm]
  have hselected : selected μ a' τ = vLimit ε a' + ε*W m a' := by
    unfold selected
    rw [threeAtom_int he ⟨hz.1.le, hz.2.le⟩]
    have h₁ : (τ/m)/τ = 1/m := by field_simp [hτ.ne', hmp.ne']
    have h₂ : τ*m/τ = m := by field_simp [hτ.ne']
    rw [h₁,h₂,zero_div,selectProb_zero]
    unfold W vLimit
    ring
  have hpower : nonzeroPower μ ε a' τ = W m a' := by
    have hh := selected_split ha'p he.1 hatom τ
    rw [hselected] at hh
    unfold vLimit at hh
    exact mul_left_cancel₀ he.1.ne' (by linarith only [hh.symm])
  have hrisk' : ampRisk μ a' τ = target := by
    unfold ampRisk
    rw [threeAtom_int he ⟨hz.1.le, hz.2.le⟩]
    have h₁ : (τ/m)/τ = 1/m := by field_simp [hτ.ne', hmp.ne']
    have h₂ : τ*m/τ = m := by field_simp [hτ.ne']
    rw [h₁,h₂,zero_div,scalarRisk_zero]
    unfold J at hEq
    nlinarith only [hEq]
  have hsel' : L ≤ δ-selected μ a' τ := by
    have heq : vLimit ε a + ε*u = mixSelection s a := by
      rw [← root_branchPower he.1 hap hr.1.2]
      change (1-ε)*nullTail a + ε*weakStrongPower z a = _
      rw [weakStrong_selection, heqz]
    rw [hselected]
    have hL4 : 4*L = δ-mixSelection s a := by unfold L; ring
    have hWb : ε*W m a' - ε*u ≤ 2*tol :=
      (show ε*W m a' - ε*u ≤ ε*(2*tol) by
        nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hPW).2 he.1.le]).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he.2.le (show 0 ≤ 2*tol by positivity))
    linarith only [hL4, heq, (abs_lt.mp hV').2, hWb, htolL, hL]
  let lam := (1-selected μ a' τ/δ)*a'*τ
  have hcal : 0 < 1-selected μ a' τ/δ := by
    apply sub_pos.mpr ((div_lt_one hd).2 _)
    linarith only [hsel', hL]
  have hla : lo ≤ lam := by
    have h₁ : L/δ ≤ 1-selected μ a' τ/δ := by
      apply (div_le_iff₀ hd).2
      have heq : (1-selected μ a' τ/δ)*δ = δ-selected μ a' τ := by field_simp [hd.ne']
      rwa [heq]
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul h₁
      (show a/2 ≤ a' by linarith [ha'.1]) (by positivity : 0 ≤ a/2) hcal.le) hτ.le
    dsimp [lam]
    linarith only [hcalBase,h₂]
  have hNonneg : 0 ≤ selected μ a' τ := by
    unfold selected
    exact integral_nonneg (fun x => (nullTail_pos a').le.trans (nullTail_le_selectProb ha'p _))
  have hlu : lam ≤ hi := by
    have hh : 1-selected μ a' τ/δ ≤ 1 := by
      linarith only [div_nonneg hNonneg hd.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul hh ha'.2 ha'p.le zero_le_one) hτ.le
  refine ⟨lam, ⟨hla, hlu⟩, a', τ, ⟨ha'p, hτ, ?_, rfl⟩, ?_, ?_⟩
  · rw [hrisk']
    unfold target
    field_simp [hd.ne', hτ.ne']
    ring
  · linarith only [hV', htolE, htol]
  · unfold tLimit
    rw [hpower, ← mul_sub, abs_mul, abs_of_pos he.1]
    nlinarith only [mul_le_mul_of_nonneg_left hPW he.1.le,
      mul_le_mul_of_nonneg_right he.2.le (show 0 ≤ 2*tol by positivity), htolE, htol]

theorem RatioNeighborhood {F U ε e : ℝ} (hF : 0 < F) (hF' : F ≤ 1)
    (hU : U ∈ Icc (0 : ℝ) 1) (he : ε ∈ Ioo (0 : ℝ) 1) (he' : 0 < e) :
    ∃ d > 0, ∀ f t k z : ℝ,
      0 ≤ t → |f-F| ≤ d → |t-ε*U| ≤ d → |k-ε| ≤ d → z ≤ d →
      |t/(max k z)-U| < e ∧ |f/(max (f+t) z)-F/(F+ε*U)| < e := by
  let m := min (F/4) (ε/4)
  have hm : 0 < m := lt_min (by positivity) (by positivity [he.1])
  let d := min m (e/(4*(1/m+1/m^2)))
  have hd : 0 < d := lt_min hm (by positivity)
  have hdm : d ≤ m := min_le_left _ _
  have herror : 2*d/m+2*d/m^2 < e := by
    have h := (le_div_iff₀ (show 0 < 4*(1/m+1/m^2) by positivity)).1 (min_le_right m (e/(4*(1/m+1/m^2))))
    change d*(4*(1/m+1/m^2)) ≤ e at h
    calc
      _ = (d*(4*(1/m+1/m^2)))/2 := by ring
      _ ≤ e/2 := div_le_div_of_nonneg_right h two_pos.le
      _ < e := by linarith
  refine ⟨d, hd, ?_⟩
  intro f t k z ht hf htp hk hz
  have hmε : m ≤ ε := by linarith [min_le_right (F/4) (ε/4), he.1]
  have hk' : m ≤ k := by linarith [min_le_right (F/4) (ε/4), (abs_le.mp hk).1, he.1]
  have hf' : m ≤ f+t := by linarith [min_le_left (F/4) (ε/4), (abs_le.mp hf).1, ht]
  rw [max_eq_left (hz.trans (hdm.trans hk')), max_eq_left (hz.trans (hdm.trans hf'))]
  have hεU : |ε*U| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg he.1.le hU.1)]
    nlinarith only [mul_le_mul_of_nonneg_left hU.2 he.1.le, he.2]
  have hle : d ≤ 2*d := by linarith
  have hT := ratio_error hm hk' hmε hεU (htp.trans hle) (hk.trans hle)
  rw [show ε*U/ε = U by field_simp [he.1.ne']] at hT
  have hFs := ratio_error (e := 2*d) (X := F) (Y := F+ε*U) hm hf' (by
    linarith only [min_le_left (F/4) (ε/4), hF, mul_nonneg he.1.le hU.1])
    (by rwa [abs_of_pos hF]) (hf.trans hle) (by
      have hh := abs_add_le (f-F) (t-ε*U)
      rw [show f-F+(t-ε*U) = f+t-(F+ε*U) by ring] at hh
      linarith only [hh,hf,htp])
  exact ⟨hT.trans_lt herror, hFs.trans_lt herror⟩

theorem sharpness_empirical {n p : ℕ → ℕ} {δ ε σ lo : ℝ}
    (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ)
    (hDim : WorkingDimensions n p δ) (hlo : 0 < lo) {u : ℝ} (hu : u ∈ Ioo 0 B.powerCap)
    {e : ℝ} (he' : 0 < e) :
    ∃ (μ : Measure ℝ), ∃ (_ : IsProbabilityMeasure μ), priorMoment μ ∧ μ.real {0} = 1-ε ∧
    ∀ σ' ∈ Icc 0 σ, ∃ lam ≥ lo, HighProb (experiment n p μ σ') (fun _ s =>
      ∀ b, KKT s.1 (response s) lam b →
        |tpp (coefficients s) b-u| < e ∧ |fdp (coefficients s) b-qStar δ ε u| < e) := by
  obtain ⟨a, ha, hr⟩ := B.largest_root he (show u ∈ Ioc 0 B.powerCap from ⟨hu.1, hu.2.le⟩)
  have hv := (show 0 < vLimit ε a from mul_pos (sub_pos.mpr he.2) (nullTail_pos _))
  have hv' : vLimit ε a ≤ 1 := by
    unfold vLimit
    nlinarith only [mul_le_mul_of_nonneg_left (nullTail_lt_one hr.1.1).le
      (sub_nonneg.mpr he.2.le), he.1]
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le.trans (B.power_range he (le_refl B.first)).2⟩
  obtain ⟨d, hdp, hRes⟩ := RatioNeighborhood hv hv' hu' he he'
  obtain ⟨a', ha', μ, hμ, hMom, hAtom, hi, hhi, σmax, hσmax, hSc⟩ :=
    sharpness_small_noise_family B hd he hlo hσ hu (e := d/2) (by positivity)
  letI := hμ
  have heq : a' = a := le_antisymm (hr.2 _ ha'.1.1 ha'.1.2) (ha'.2 _ hr.1.1 hr.1.2)
  subst a'
  have hp : ∀ᶠ i in atTop, 1/(p i : ℝ) ≤ d := by
    filter_upwards [(tendsto_atTop.1 hDim.2.1) (⌈1/d⌉₊+1)] with i hi'
    have hp' : 0 < (p i : ℝ) := by exact_mod_cast (hDim.1 i).2
    apply (div_le_iff₀ hp').2
    have hh : 1/d ≤ (p i : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hi')
    nlinarith only [(div_le_iff₀ hdp).mp hh]
  refine ⟨μ, inferInstance, hMom, hAtom, ?_⟩
  intro σ' hσ'
  have hvv : ∃ lam ≥ lo, HighProb (experiment n p μ σ') (fun _ s =>
      ∀ b, KKT s.1 (response s) lam b →
        |countFalseNorm s b - vLimit ε a| ≤ d ∧ |countTrueNorm s b - ε*u| ≤ d) := by
    have close {sNoise lam a₁ τ₁ : ℝ} (hF : |vLimit ε a₁ - vLimit ε a| ≤ d/2)
        (hT : |tLimit μ ε a₁ τ₁ - ε*u| ≤ d/2)
        (hL : HighProb (experiment n p μ sNoise) (fun _ s =>
          ∀ b, KKT s.1 (response s) lam b →
            |countFalseNorm s b - vLimit ε a₁| ≤ d/2 ∧
            |countTrueNorm s b - tLimit μ ε a₁ τ₁| ≤ d/2)) :
        HighProb (experiment n p μ sNoise) (fun _ s =>
          ∀ b, KKT s.1 (response s) lam b →
            |countFalseNorm s b - vLimit ε a| ≤ d ∧ |countTrueNorm s b - ε*u| ≤ d) := by
      apply highProb_mono hL
      refine Eventually.of_forall fun i s h b hb => ?_
      obtain ⟨hV,hT'⟩ := h b hb
      constructor
      · linarith only [hV,hF,abs_sub_le (countFalseNorm s b) (vLimit ε a₁) (vLimit ε a)]
      · linarith only [hT',hT,abs_sub_le (countTrueNorm s b) (tLimit μ ε a₁ τ₁) (ε*u)]
    rcases eq_or_lt_of_le hσ'.1 with hzero | hpos
    · have hmax : 0 < σmax := hσ.trans_lt hσmax
      obtain ⟨σ'', hσ'', aF, τF, hSt, hU⟩ :=
        noise_proxy_uniform hd he hDim hMom hAtom hlo hhi (emin := d/2) (by positivity) hmax
      obtain ⟨lam, hlam, a₁, τ₁, hs, hF, hT⟩ := hSc σ'' ⟨hσ''.1, hσ''.2.trans (min_le_right _ _)⟩
      obtain ⟨af, tf, _, _, hUnique⟩ := External.bayatiMontanari_state hd he hσ''.1 hAtom hMom
      obtain ⟨h₁, h₂⟩ := (hUnique lam (hlo.trans_le hlam.1)).2 a₁ τ₁ hs
      obtain ⟨h₃, h₄⟩ := (hUnique lam (hlo.trans_le hlam.1)).2 (aF lam) (τF lam) (hSt lam hlam)
      have ea : aF lam = a₁ := h₃.trans h₁.symm
      have et : τF lam = τ₁ := h₄.trans h₂.symm
      refine ⟨lam, hlam.1, close hF hT ?_⟩
      rw [← hzero]
      apply highProb_mono hU
      refine Eventually.of_forall fun i s h b hb => ?_
      have hh := h lam hlam b hb
      rwa [ea, et] at hh
    · obtain ⟨lam, hlam, a₁, τ₁, hs, hF, hT⟩ := hSc σ' ⟨hpos, hσ'.2.trans hσmax.le⟩
      exact ⟨lam, hlam.1, close hF hT
        (External.bogdan_fixed_counts hDim he hpos (hlo.trans_le hlam.1) hAtom hMom hs (d/2) (by positivity))⟩
  obtain ⟨lam, hlam, hV⟩ := hvv
  refine ⟨lam, hlam, ?_⟩
  apply highProb_mono (highProb_and hV (signal_fraction_lln hDim hAtom d hdp))
  filter_upwards [hp] with i hp' s ⟨hCount, hK⟩ b hb
  obtain ⟨hV, hT⟩ := hCount b hb
  have h := hRes (countFalseNorm s b) (countTrueNorm s b) (countSignalNorm s) (1/(p i:ℝ))
    (by unfold countTrueNorm; positivity) hV hT hK hp'
  have hq : qStar δ ε u = vLimit ε a / (vLimit ε a + ε*u) := qStar_eq hu.1.ne' hr
  rwa [← tpp_normalized (hDim.1 i).2, ← fdp_normalized (hDim.1 i).2, ← hq] at h

theorem pick_interior_strict {δ ε : ℝ} (B : Boundary δ ε) (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1)
    {q : ℝ → ℝ} (hc : ContinuousOn q (Icc 0 B.powerCap))
    (hs : ∃ u ∈ Icc 0 B.powerCap, qStar δ ε u < q u) :
    ∃ u ∈ Ioo 0 B.powerCap, qStar δ ε u < q u := by
  obtain ⟨u, hu, hstrict⟩ := hs
  have hcap : 0 < B.powerCap := (B.power_range he le_rfl).1
  have h : ContinuousWithinAt (fun x => q x - qStar δ ε x) (Icc 0 B.powerCap) u :=
    (hc u hu).sub (B.q_cont hd he u hu)
  have hh := h.tendsto.eventually_const_lt (sub_pos.mpr hstrict)
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hh)
  have hclosure : u ∈ closure (Ioo (0 : ℝ) B.powerCap) := by rw [closure_Ioo hcap.ne]; exact hu
  obtain ⟨v,hv,hvr⟩ := Metric.mem_closure_iff.1 hclosure r hr
  exact ⟨v, hv, sub_pos.mp (hR (by simpa [dist_comm] using hvr) ⟨hv.1.le,hv.2.le⟩)⟩

/-- Part (d), for every prescribed noise level including zero. A larger
continuous curve fails by a positive margin at a deterministic penalty
above any prescribed positive lower bound. -/
theorem theorem2_1d {n p : ℕ → ℕ} {δ ε σ lo : ℝ}
    (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ)
    (hDim : WorkingDimensions n p δ) (hlo : 0 < lo)
    {q : ℝ → ℝ} (hc : ContinuousOn q (Icc 0 (boundary δ ε hd he).powerCap))
    (_hge : ∀ u ∈ Icc 0 (boundary δ ε hd he).powerCap, qStar δ ε u ≤ q u)
    (hstrict : ∃ u ∈ Icc 0 (boundary δ ε hd he).powerCap, qStar δ ε u < q u) :
    ∃ (μ : Measure ℝ), ∃ (_ : IsProbabilityMeasure μ), priorMoment μ ∧ μ.real {0} = 1-ε ∧
      ∃ η > 0, ∀ σ' ∈ Icc 0 σ, ∃ lam ≥ lo, HighProb (experiment n p μ σ') (fun _ s =>
        ∀ b, KKT s.1 (response s) lam b →
          fdp (coefficients s) b < q (tpp (coefficients s) b) - η) := by
  let B := boundary δ ε hd he
  obtain ⟨u, hu, hq⟩ := pick_interior_strict B hd he hc hstrict
  let η := (q u - qStar δ ε u)/4
  have hη : 0 < η := div_pos (sub_pos.mpr hq) (by norm_num)
  obtain ⟨r, hr, hr'⟩ := Metric.continuousWithinAt_iff.1 (hc u ⟨hu.1.le,hu.2.le⟩) η hη
  let e := min η (min r (min u (B.powerCap-u)))
  have hep : 0 < e := lt_min hη (lt_min hr (lt_min hu.1 (sub_pos.mpr hu.2)))
  obtain ⟨μ,hμ,hMom,hAtom,hP'⟩ := sharpness_empirical B hd he hσ hDim hlo hu hep
  letI := hμ
  refine ⟨μ,inferInstance,hMom,hAtom,η,hη,?_⟩
  intro σ' hσ'
  obtain ⟨lam,hlam,hP⟩ := hP' σ' hσ'
  refine ⟨lam,hlam,highProb_mono hP ?_⟩
  refine Eventually.of_forall fun i s h b hb => ?_
  obtain ⟨hU,hF⟩ := h b hb
  have hUd := abs_lt.mp hU
  have hMem : tpp (coefficients s) b ∈ Icc 0 B.powerCap := by
    refine ⟨(tpp_mem _ _).1, ?_⟩
    linarith only [hUd.2, (min_le_right η (min r (min u (B.powerCap-u)))).trans
      ((min_le_right r (min u (B.powerCap-u))).trans (min_le_right u (B.powerCap-u)))]
  have hQ := hr' hMem (by
    rw [Real.dist_eq]
    exact hU.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [Real.dist_eq] at hQ
  have heη : e ≤ η := min_le_left _ _
  have hηeq : 4*η = q u - qStar δ ε u := by unfold η; ring
  linarith only [(abs_lt.mp hF).2, (abs_lt.mp hQ).1, heη, hηeq, hη]

/-- Theorem 2.1, with the domain of (2.4) recorded in the simultaneous
event. The sharpness clause uses one fixed prior for the whole range of
noise levels between zero and the specified σ. -/
theorem theorem2_1 {n p : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ ε σ lo η : ℝ} (hd : 0 < δ) (he : ε ∈ Ioo (0 : ℝ) 1) (hσ : 0 ≤ σ)
    (hDim : WorkingDimensions n p δ) (hMom : priorMoment μ)
    (hatom : μ.real {0} = 1 - ε) (hlo : 0 < lo) (hη : 0 < η) :
    let cap := (boundary δ ε hd he).powerCap
    (HighProb (experiment n p μ 0) (fun _ s => ∀ t ≥ lo, TradeoffEvent δ ε cap η s t)) ∧
    (HighProb (experiment n p μ σ) (fun _ s => ∀ t ≥ lo, TradeoffEvent δ ε cap η s t)) ∧
    (∀ choosePenalty : ∀ i, Design (n i) (p i) → E (n i) → ℝ,
      (∀ i X y, lo ≤ choosePenalty i X y) →
      HighProb (experiment n p μ σ) (fun i s =>
        TradeoffEvent δ ε cap η s (choosePenalty i s.1 (response s)))) ∧
    (∀ q : ℝ → ℝ, ContinuousOn q (Icc 0 cap) →
      (∀ u ∈ Icc 0 cap, qStar δ ε u ≤ q u) →
      (∃ u ∈ Icc 0 cap, qStar δ ε u < q u) →
      ∃ (prior : Measure ℝ), ∃ (_ : IsProbabilityMeasure prior),
        priorMoment prior ∧ prior.real {0} = 1-ε ∧
        ∃ η' > 0, ∀ σ' ∈ Icc 0 σ, ∃ lam ≥ lo,
          HighProb (experiment n p prior σ') (fun _ s =>
            ∀ b, KKT s.1 (response s) lam b →
              fdp (coefficients s) b < q (tpp (coefficients s) b) - η')) := by
  dsimp only
  refine ⟨theorem2_1a hd he hDim hMom hatom hlo hη, ?_, ?_, ?_⟩
  · rcases hσ.eq_or_lt with rfl | hs
    · exact theorem2_1a hd he hDim hMom hatom hlo hη
    · exact theorem2_1b hd he hs hDim hMom hatom hlo hη
  · exact theorem2_1c hd he hσ hDim hMom hatom hlo hη
  · intro q hq hqle hq'
    exact theorem2_1d hd he hσ hDim hlo hq hqle hq'

theorem integrable_t_phi : Integrable (fun t => t * phi t) := by
  convert (integrable_mul_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))).const_mul
    (sqrt (2 * π))⁻¹ using 1
  funext t
  rw [phi_def, show -(1 / 2 : ℝ) * t^2 = -t^2 / 2 by ring]
  ring

theorem integrable_t_sq_phi : Integrable (fun t => t^2 * phi t) := by
  convert (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℝ))
    (by norm_num : (-1 : ℝ) < 2)).const_mul (sqrt (2*π))⁻¹ using 1
  funext t
  rw [phi_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change t^2 * ((sqrt (2*π))⁻¹ * exp (-t^2/2)) =
    (sqrt (2*π))⁻¹ * (t^2 * exp (-(1/2)*t^2))
  rw [show -(1/2 : ℝ)*t^2 = -t^2/2 by ring]
  ring

theorem integral_t_sq_phi (a : ℝ) :
    (∫ t in Ioi a, t^2 * phi t) = Phi (-a) + a*phi a := by
  have hder (t : ℝ) :
      HasDerivAt (fun t => -(t*phi t)) (t^2*phi t - phi t) t := by
    convert (((hasDerivAt_id t).mul (hasDerivAt_phi t)).neg) using 1
    dsimp
    ring
  have hlim : Tendsto (fun t => -(t*phi t)) atTop (𝓝 0) := by
    simpa using (phi_poly_tendsto 1).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun t _ => hder t)
    (integrable_t_sq_phi.sub integrable_phi).integrableOn hlim
  rw [integral_sub integrable_t_sq_phi.integrableOn integrable_phi.integrableOn, ← Phi_neg_tail_integral] at h
  linarith

theorem gaussian_right_risk (a t : ℝ) :
    (∫ w in Ioi t, (w-a)^2 * phi w) =
      (1+a^2)*Phi (-t) + (t-2*a)*phi t := by
  have hf (x : ℝ) : (x-a)^2 * phi x =
      x^2*phi x - (2*a)*(x*phi x) + a^2*phi x := by ring
  simp_rw [hf]
  let f := fun w => w^2*phi w
  let g := fun w => (2*a)*(w*phi w)
  let h := fun w => a^2*phi w
  change (∫ w in Ioi t, (f-g) w + h w) = _
  rw [integral_add (integrable_t_sq_phi.sub (integrable_t_phi.const_mul (2*a))).integrableOn
        (integrable_phi.const_mul (a^2)).integrableOn]
  change (∫ w in Ioi t, f w - g w) + (∫ w in Ioi t, h w) = _
  rw [integral_sub integrable_t_sq_phi.integrableOn (integrable_t_phi.const_mul (2*a)).integrableOn]
  dsimp only [f,g,h]
  rw [integral_const_mul, integral_const_mul, integral_t_sq_phi, integral_t_phi, ← Phi_neg_tail_integral]
  ring

theorem gaussian_left_risk (a t : ℝ) :
    (∫ w in Iio t, (w+a)^2 * phi w) =
      (1+a^2)*Phi t + (-t-2*a)*phi t := by
  have hneg := integral_comp_neg_Ioi (f := fun w => (w+a)^2*phi w) (-t)
  rw [neg_neg] at hneg
  rw [← integral_Iic_eq_integral_Iio, ← hneg]
  simp_rw [phi_even]
  have h := gaussian_right_risk a (-t)
  simp only [neg_neg, phi_even] at h
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  ring

theorem scalarRisk_is_gaussian_risk {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    scalarRisk a t = ∫ w, (Soft a (t+w)-t)^2 ∂gaussian := by
  rw [gaussian, integral_gaussianReal_eq_integral_smul one_ne_zero]
  change scalarRisk a t = ∫ w, phi w * (Soft a (t+w)-t)^2
  let f := fun w => phi w * (Soft a (t+w)-t)^2
  let l := -a-t
  let r := a-t
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hleft (w : ℝ) (hw : w ∈ Iio l) : f w = (w+a)^2 * phi w := by
    have hw' : w < -a-t := hw
    unfold f Soft
    rw [max_eq_left (show t+w-a ≤ 0 by linarith),
      max_eq_right (show 0 ≤ -(t+w)-a by linarith)]
    ring
  have hright (w : ℝ) (hw : w ∈ Ioi r) : f w = (w-a)^2 * phi w := by
    have hw' : a-t < w := hw
    unfold f Soft
    rw [max_eq_right (show 0 ≤ t+w-a by linarith),
      max_eq_left (show -(t+w)-a ≤ 0 by linarith)]
    ring
  have hmid (w : ℝ) (hw : w ∈ Icc l r) : f w = t^2*phi w := by
    have hw₁ : -a-t ≤ w := hw.1
    have hw₂ : w ≤ a-t := hw.2
    unfold f Soft
    rw [max_eq_left (show t+w-a ≤ 0 by linarith),
      max_eq_left (show -(t+w)-a ≤ 0 by linarith)]
    ring
  have hPoly (b : ℝ) : Integrable (fun w => (w-b)^2*phi w) := by
    convert ((integrable_t_sq_phi.sub (integrable_t_phi.const_mul (2*b))).add
      (integrable_phi.const_mul (b^2))) using 1
    funext w
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hLi : IntegrableOn f (Iio l) :=
    (hPoly (-a)).integrableOn.congr_fun (fun w hw => by simpa [sub_neg_eq_add] using (hleft w hw).symm)
      measurableSet_Iio
  have hRi : IntegrableOn f (Ioi r) :=
    (hPoly a).integrableOn.congr_fun (fun w hw => (hright w hw).symm) measurableSet_Ioi
  have hMi : IntegrableOn f (Icc l r) :=
    (integrable_phi.const_mul (t^2)).integrableOn.congr_fun
      (fun w hw => (hmid w hw).symm) measurableSet_Icc
  have hM : (∫ w in Icc l r, f w) = t^2 * (Phi r - Phi l) := by
    rw [setIntegral_congr_fun measurableSet_Icc hmid, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr, ← Phi_sub]
  have hdis : Disjoint (Iio l) (Icc l r) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => (not_lt_of_ge hy.1) hx
  have hdis' : Disjoint (Iio l ∪ Icc l r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases hx with hx | hx
    · exact (not_lt_of_ge (hlr.trans hy.le)) hx
    · exact (not_lt_of_ge hx.2) hy
  have hu : Iio l ∪ Icc l r ∪ Ioi r = univ := by
    ext x
    constructor
    · simp
    · intro _
      rcases lt_or_ge x l with h | h
      · exact Or.inl (Or.inl h)
      · rcases le_or_gt x r with h' | h'
        · exact Or.inl (Or.inr ⟨h,h'⟩)
        · exact Or.inr h'
  change scalarRisk a t = ∫ w, f w
  rw [← setIntegral_univ, ← hu, setIntegral_union hdis' measurableSet_Ioi (hLi.union hMi) hRi,
    setIntegral_union hdis measurableSet_Icc hLi hMi, hM,
    setIntegral_congr_fun measurableSet_Iio hleft, setIntegral_congr_fun measurableSet_Ioi hright,
    gaussian_left_risk, gaussian_right_risk]
  have he := Phi_symm (t-a)
  have h₀ : r = -(t-a) := by dsimp [r]; ring
  have h₁ : l = -t-a := by dsimp [l]; ring
  rw [h₀,h₁, neg_neg, phi_even]
  unfold scalarRisk selectProb
  nlinarith only [he, congrArg (· * t^2) he]

theorem selectProb_is_gaussian_probability {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    selectProb a t = gaussian.real {w : ℝ | a < |t+w|} := by
  have he : {w : ℝ | a < |t+w|} = Iio (-t-a) ∪ Ioi (a-t) := by
    ext w
    change a < |t+w| ↔ w < -t-a ∨ a-t < w
    rw [lt_abs]
    constructor <;> intro hh <;> rcases hh with h | h
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hDis : Disjoint (Iio (-t-a)) (Ioi (a-t)) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change x < -t-a at hx
    change a-t < x at hy
    linarith
  rw [he, measureReal_def, measure_union hDis measurableSet_Ioi]
  unfold gaussian
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, gaussianReal_apply_eq_integral 0 one_ne_zero]
  change selectProb a t = (ENNReal.ofReal (∫ x in Iio (-t-a), phi x) +
    ENNReal.ofReal (∫ x in Ioi (a-t), phi x)).toReal
  rw [← ENNReal.ofReal_add (integral_nonneg fun x => (phi_pos x).le) (integral_nonneg fun x => (phi_pos x).le),
    ENNReal.toReal_ofReal (add_nonneg (integral_nonneg fun x => (phi_pos x).le)
      (integral_nonneg fun x => (phi_pos x).le))]
  rw [← integral_Iic_eq_integral_Iio, ← Phi, ← Phi_neg_tail_integral]
  unfold selectProb
  rw [show -(a-t) = t-a by ring, add_comm]

/-- Convex optimality for the concrete squared-residual plus ℓ1 objective. -/
theorem soft_scale {τ : ℝ} (hτ : 0 ≤ τ) (a t : ℝ) :
    Soft (a*τ) (τ*t) = τ*Soft a t := by
  unfold Soft
  have hmax (s : ℝ) : τ * max 0 s = max 0 (τ*s) := by
    rw [mul_max_of_nonneg 0 s hτ, mul_zero]
  rw [mul_sub τ (max 0 (t-a)) (max 0 (-t-a)), hmax, hmax]
  rw [show τ*t-a*τ = τ*(t-a) by ring, show -(τ*t)-a*τ = τ*(-t-a) by ring]

def ampGaussianSelection (μ : Measure ℝ) (a τ : ℝ) : ℝ :=
  ∫ x, gaussian.real {w : ℝ | a * τ < |x + τ*w|} ∂μ

def ampGaussianRisk (μ : Measure ℝ) (a τ : ℝ) : ℝ :=
  ∫ x, (∫ w, (Soft (a*τ) (x+τ*w)-x)^2 ∂gaussian) ∂μ

theorem ampGaussianSelection_eq (μ : Measure ℝ) {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) :
    ampGaussianSelection μ a τ = selected μ a τ := by
  unfold ampGaussianSelection selected
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change gaussian.real {w : ℝ | a*τ < |x+τ*w|} = selectProb a (x/τ)
  rw [selectProb_is_gaussian_probability ha]
  congr 1
  ext w
  change a*τ < |x+τ*w| ↔ a < |x/τ+w|
  have hx : τ*(x/τ) = x := by field_simp [hτ.ne']
  have h : x + τ*w = τ*(x/τ+w) := by rw [mul_add,hx]
  rw [h, abs_mul, abs_of_pos hτ, mul_comm a τ]
  exact mul_lt_mul_iff_right₀ hτ

theorem ampGaussianRisk_eq (μ : Measure ℝ) {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) :
    ampGaussianRisk μ a τ = τ^2 * ampRisk μ a τ := by
  unfold ampGaussianRisk ampRisk
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (∫ w, (Soft (a*τ) (x+τ*w)-x)^2 ∂gaussian) = τ^2 * scalarRisk a (x/τ)
  rw [scalarRisk_is_gaussian_risk ha, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  change (Soft (a*τ) (x+τ*w)-x)^2 = τ^2 * (Soft a (x/τ+w)-x/τ)^2
  have hx : τ*(x/τ) = x := by field_simp [hτ.ne']
  have h : x+τ*w = τ*(x/τ+w) := by rw [mul_add,hx]
  rw [h, soft_scale hτ.le, show τ * Soft a (x/τ+w) - x =
    τ * (Soft a (x/τ+w) - x/τ) by rw [mul_sub,hx], mul_pow]

/-- The scalar formulas in the AMP interface agree with the two equations
(A.1) written as Gaussian expectations. -/
theorem state_iff_gaussian_equations {μ : Measure ℝ} {δ σ lam a τ : ℝ} :
    State μ δ σ lam a τ ↔
      0 < a ∧ 0 < τ ∧ τ^2 = σ^2 + ampGaussianRisk μ a τ / δ ∧
        lam = (1 - ampGaussianSelection μ a τ / δ)*a*τ := by
  constructor
  · rintro ⟨ha,hτ,h,h'⟩
    rw [ampGaussianRisk_eq μ ha.le hτ, ampGaussianSelection_eq μ ha.le hτ]
    exact ⟨ha,hτ,by simpa only [mul_div_right_comm] using h,h'⟩
  · rintro ⟨ha,hτ,h,h'⟩
    rw [ampGaussianRisk_eq μ ha.le hτ] at h
    rw [ampGaussianSelection_eq μ ha.le hτ] at h'
    exact ⟨ha,hτ,by simpa only [mul_div_right_comm] using h,h'⟩

end LassoPath

#print axioms LassoPath.theorem2_1a
#print axioms LassoPath.theorem2_1b
#print axioms LassoPath.theorem2_1c
#print axioms LassoPath.theorem2_1d

#print axioms LassoPath.theorem2_1
