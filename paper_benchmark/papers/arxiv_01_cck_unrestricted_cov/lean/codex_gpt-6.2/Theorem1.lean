import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal Topology

namespace CCK

universe u v

noncomputable section

/-- The coordinate space, with its supremum norm. -/
abbrev Vec (p : ℕ) := Fin p → ℝ

/-- Sum of the independent centered summands in (1). -/
def total {Ω : Type*} {n p : ℕ} (ξ : Fin n → Ω → Vec p) (ω : Ω) : Vec p :=
  ∑ i, ξ i ω

/-- The covariance matrix of the coordinate random variables. -/
def covMatrix {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) (X : Ω → Vec p) : Matrix (Fin p) (Fin p) ℝ :=
  fun j k => covariance (fun ω => X ω j) (fun ω => X ω k) μ

/-- Rectangles, admitting all endpoint conventions and unbounded intervals. -/
def IsRectangle {p : ℕ} (A : Set (Vec p)) : Prop :=
  ∃ I : Fin p → Set ℝ, (∀ j, OrdConnected (I j)) ∧ A = Set.pi Set.univ I

/-- Kolmogorov distance over axis-aligned rectangles. -/
def rectangleDist {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {p : ℕ} (μ : Measure Ω) (ν : Measure Ω') (W : Ω → Vec p) (Z : Ω' → Vec p) : ℝ :=
  ⨆ A : {A : Set (Vec p) // IsRectangle A},
    |μ.real (W ⁻¹' A.1) - ν.real (Z ⁻¹' A.1)|

/-- The Gaussian width in (2). -/
def gaussianWidth {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : Measure Ω) (Z : Ω → Vec p) : ℝ := ∫ ω, ‖Z ω‖ ∂μ

/-- L = log(ep). -/
def dimensionLog (p : ℕ) : ℝ := Real.log (Real.exp 1 * (p : ℝ))

/-- The hypotheses of (1), formulated on two arbitrary probability spaces.
No invertibility condition is imposed on the covariance. -/
structure BoundedSetup {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {n p : ℕ} (μ : Measure Ω) (ν : Measure Ω')
    (ξ : Fin n → Ω → Vec p) (Z : Ω' → Vec p) (δ : ℝ) : Prop where
  positive_dim : 0 < p
  positive_envelope : 0 ≤ δ
  measurable_summand : ∀ i, Measurable (ξ i)
  independent : iIndepFun ξ μ
  centered : ∀ i j, ∫ ω, ξ i ω j ∂μ = 0
  envelope : ∀ i, ∀ᵐ ω ∂μ, ‖ξ i ω‖ ≤ δ
  unit_variance : ∀ j, covMatrix μ (total ξ) j j = 1
  measurable_gaussian : Measurable Z
  gaussian : IsGaussian (Measure.map Z ν)
  gaussian_centered : ∀ j, ∫ ω, Z ω j ∂ν = 0
  matching_covariance : covMatrix ν Z = covMatrix μ (total ξ)

/-- The exact statement of Theorem 1, including both displays (3) and (4). -/
def Theorem1Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']
      {n p : ℕ} (μ : Measure Ω) (ν : Measure Ω')
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (ξ : Fin n → Ω → Vec p) (Z : Ω' → Vec p) (δ : ℝ),
      BoundedSetup μ ν ξ Z δ →
      rectangleDist μ ν (total ξ) Z ≤ C * min 1 (δ * gaussianWidth ν Z * dimensionLog p) ∧
      rectangleDist μ ν (total ξ) Z ≤ C * min 1 (δ * (dimensionLog p) ^ (3 / 2 : ℝ))

lemma dimensionLog_ge_one {p : ℕ} (hp : 0 < p) : 1 ≤ dimensionLog p := by
  rw [dimensionLog, Real.log_mul (Real.exp_ne_zero _) (by exact_mod_cast Nat.ne_of_gt hp), Real.log_exp]
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
  linarith [Real.log_nonneg h]

lemma real_measure_mem_unit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact ENNReal.toReal_nonneg
  · exact measureReal_le_one

lemma abs_probability_diff_le_one {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set Ω) (t : Set Ω') : |μ.real s - ν.real t| ≤ 1 := by
  have hs := real_measure_mem_unit μ s
  have ht := real_measure_mem_unit ν t
  exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

lemma rectangleDist_le_one {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {p : ℕ} (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : Ω → Vec p) (Z : Ω' → Vec p) : rectangleDist μ ν W Z ≤ 1 := by
  unfold rectangleDist
  haveI : Nonempty {A : Set (Vec p) // IsRectangle A} :=
    ⟨⟨Set.pi Set.univ (fun _ => Set.univ), ⟨fun _ => Set.univ, fun _ => Set.ordConnected_univ, rfl⟩⟩⟩
  apply ciSup_le
  intro A
  exact abs_probability_diff_le_one μ ν _ _

/-- Signed coordinate faces. -/
def signed {p : ℕ} (x : Vec p) : (Fin p ⊕ Fin p) → ℝ
  | Sum.inl j => x j
  | Sum.inr j => -x j

def thresholds {p : ℕ} (lo hi : Vec p) : (Fin p ⊕ Fin p) → ℝ
  | Sum.inl j => hi j
  | Sum.inr j => -lo j

def closedBox {p : ℕ} (lo hi : Vec p) : Set (Vec p) := Set.Icc lo hi

/-- Rectangle to half-space correspondence in Section 2.1. -/
lemma mem_box_iff_faces {p : ℕ} (x lo hi : Vec p) :
    x ∈ closedBox lo hi ↔ ∀ j, signed x j ≤ thresholds lo hi j := by
  constructor
  · intro hx j
    cases j with
    | inl j => exact hx.2 j
    | inr j => exact neg_le_neg (hx.1 j)
  · intro h
    constructor
    · intro j
      exact neg_le_neg_iff.mp (h (Sum.inr j))
    · intro j
      exact h (Sum.inl j)

/-- Logistic approximation (12), expressed in signed coordinate variables. -/
def logistic {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ) : ℝ :=
  (1 + ∑ j, Real.exp ((x j - a j) / h))⁻¹

def weight {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ) (j : J) : ℝ :=
  logistic h x a * Real.exp ((x j - a j) / h)

lemma logistic_pos {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ) :
    0 < logistic h x a := by
  unfold logistic
  positivity

lemma logistic_le_one {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ) :
    logistic h x a ≤ 1 := by
  unfold logistic
  apply inv_le_one_of_one_le₀
  have : 0 ≤ ∑ j, Real.exp ((x j - a j) / h) := by positivity
  linarith

lemma weight_nonneg {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ) (j : J) :
    0 ≤ weight h x a j := mul_nonneg (logistic_pos h x a).le (Real.exp_pos _).le

/-- The probabilities of the faces add to 1 minus the baseline probability. -/
lemma sum_weight {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ) :
    ∑ j, weight h x a j = 1 - logistic h x a := by
  simp only [weight, ← Finset.mul_sum]
  unfold logistic
  have hpos : 0 < 1 + ∑ j, Real.exp ((x j - a j) / h) := by positivity
  field_simp
  ring

def seedTime (ε : ℝ) : ℝ := ε / (1 + ε)

def amplitude (t : ℝ) : ℝ := 1 + t

def retainProb (t : ℝ) : ℝ := (1 - t) / (amplitude t)^2

lemma calibrated_second {t : ℝ} (ht : 0 ≤ t) : retainProb t * (amplitude t)^2 = 1 - t := by
  unfold retainProb amplitude
  have hn : 1 + t ≠ 0 := by linarith
  field_simp

lemma calibrated_third {t : ℝ} (ht : 0 ≤ t) : retainProb t * (amplitude t)^3 = 1 - t^2 := by
  unfold retainProb amplitude
  have hn : 1 + t ≠ 0 := by linarith
  field_simp
  ring

lemma retainProb_mem_unit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : retainProb t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold retainProb amplitude
  have hp : 0 < (1 + t)^2 := pow_pos (by linarith [ht.1]) 2
  constructor
  · exact div_nonneg (by linarith [ht.2]) hp.le
  · apply (div_le_iff₀ hp).2
    nlinarith [ht.1, sq_nonneg t]

lemma calibrated_covariance {t ε : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    (retainProb t * (amplitude t)^2 + (t + ε)) / (1 + ε) = 1 := by
  rw [calibrated_second ht]
  have hn : 1 + ε ≠ 0 := by linarith
  field_simp
  ring

lemma seedTime_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ seedTime ε := by
  exact div_nonneg hε (by linarith)

lemma seedTime_le {ε : ℝ} (hε : 0 ≤ ε) : seedTime ε ≤ ε := by
  unfold seedTime
  apply (div_le_iff₀ (by linarith : 0 < 1 + ε)).2
  nlinarith [sq_nonneg ε]

section Rademacher

abbrev Cube (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def flip {n : ℕ} (i : Fin n) (x : Cube n) : Cube n := Function.update x i (! x i)

@[simp] lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

@[simp] lemma flip_at {n : ℕ} (i : Fin n) (x : Cube n) : flip i x i = !x i := by
  simp [flip]

lemma flip_other {n : ℕ} (i j : Fin n) (x : Cube n) (h : j ≠ i) : flip i x j = x j := by
  simp [flip, Function.update_of_ne h]

lemma flip_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst j; simp
  · rw [flip_other i j _ hj, flip_other i j _ hj]

def flipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n :=
  (flip_involutive i).toPerm _

def affine {n : ℕ} {J : Type*} (b : J → Vec n) (a : J → ℝ) (j : J) (x : Cube n) : ℝ :=
  (∑ i, b j i * sign (x i)) - a j

lemma affine_flip {n : ℕ} {J : Type*} (b : J → Vec n) (a : J → ℝ) (j : J)
    (i : Fin n) (x : Cube n) :
    affine b a j (flip i x) = affine b a j x - 2 * b j i * sign (x i) := by
  unfold affine
  have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
  have heq : ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, b j k * sign (flip i x k) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, b j k * sign (x k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [flip_other i k x (Finset.mem_erase.mp hk).1]
  rw [heq, flip_at, sign_not]
  ring

/-- Ramp used in the cube-edge estimate in Appendix C.1. -/
def ramp (c H y : ℝ) : ℝ := min 1 (max 0 ((y - c) / H))

lemma ramp_nonneg {c H y : ℝ} : 0 ≤ ramp c H y := by
  unfold ramp
  exact le_min zero_le_one (le_max_left _ _)

lemma ramp_le_one {c H y : ℝ} : ramp c H y ≤ 1 := min_le_left _ _

lemma ramp_monotone {c H : ℝ} (hH : 0 < H) : Monotone (ramp c H) := by
  intro y z hyz
  unfold ramp
  exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hyz _) hH.le))

lemma ramp_eq_linear {c H y : ℝ} (hH : 0 < H) (hl : c ≤ y) (hu : y ≤ c + H) :
    ramp c H y = (y - c) / H := by
  have h0 : 0 ≤ (y - c) / H := div_nonneg (sub_nonneg.mpr hl) hH.le
  have h1 : (y - c) / H ≤ 1 := (div_le_iff₀ hH).mpr (by linarith)
  simp [ramp, max_eq_right h0, min_eq_right h1]

/-- Conditional average of the derivative along one edge of the cube.
This proves the central deterministic estimate in the proof of (C.1). -/
lemma cube_edge_estimate {t h b fm fp dm dp : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b)
    (hdm : -b ≤ dm) (hdp : dp ≤ b)
    (hsec1 : dm ≤ (fp - fm) / 2) (hsec2 : (fp - fm) / 2 ≤ dp) :
    let H := h + 8*b
    let c := t - 6*b
    let D := (ramp c H fp * dp - ramp c H fm * dm) / 2
    0 ≤ D ∧
    (fm ∈ Set.Icc t (t + h) ∨ fp ∈ Set.Icc t (t + h) →
      dm^2 ≤ H * D ∧ dp^2 ≤ H * D) := by
  dsimp only
  let H := h + 8*b
  let c := t - 6*b
  have hH : 0 < H := by dsimp [H]; linarith
  have hdm_dp : dm ≤ dp := le_trans hsec1 hsec2
  have hfm_fp : |fp - fm| ≤ 2*b := abs_le.mpr ⟨by linarith, by linarith⟩
  have hD : 0 ≤ (ramp c H fp * dp - ramp c H fm * dm) / 2 := by
    have mono := ramp_monotone (c := c) hH
    have hm := ramp_nonneg (c := c) (H := H) (y := fm)
    have hp := ramp_nonneg (c := c) (H := H) (y := fp)
    by_cases hf : fm ≤ fp
    · have hz : 0 ≤ dp := by linarith
      have hmhp := mono hf
      have h1 := mul_le_mul_of_nonneg_right hmhp hz
      have h2 := mul_le_mul_of_nonneg_left hdm_dp hm
      linarith
    · have hf' : fp ≤ fm := le_of_not_ge hf
      have hz : dm ≤ 0 := by linarith
      have hphm := mono hf'
      have h1 := mul_le_mul_of_nonpos_right hphm hz
      have h2 := mul_le_mul_of_nonneg_left hdm_dp hp
      linarith
  constructor
  · exact hD
  · intro he
    have hdiff := abs_le.mp hfm_fp
    have hfl : t - 2*b ≤ fm ∧ t - 2*b ≤ fp := by
      rcases he with hm | hp
      · exact ⟨by linarith [hm.1], by linarith [hm.1, hdiff.1]⟩
      · exact ⟨by linarith [hp.1, hdiff.2], by linarith [hp.1]⟩
    have hfu : fm ≤ t + h + 2*b ∧ fp ≤ t + h + 2*b := by
      rcases he with hm | hp
      · exact ⟨by linarith [hm.2], by linarith [hm.2, hdiff.2]⟩
      · exact ⟨by linarith [hp.2, hdiff.1], by linarith [hp.2]⟩
    have hm := ramp_eq_linear hH (c := c) (y := fm) (by dsimp [c]; linarith [hfl.1])
      (by dsimp [c, H]; linarith [hfu.1])
    have hp := ramp_eq_linear hH (c := c) (y := fp) (by dsimp [c]; linarith [hfl.2])
      (by dsimp [c, H]; linarith [hfu.2])
    change dm^2 ≤ H * ((ramp c H fp * dp - ramp c H fm * dm) / 2) ∧
      dp^2 ≤ H * ((ramp c H fp * dp - ramp c H fm * dm) / 2)
    rw [hm, hp]
    have heq : H * (((fp - c) / H * dp - (fm - c) / H * dm) / 2) =
         ((fp - c) * dp - (fm - c) * dm) / 2 := by field_simp
    rw [heq]
    have hV : 0 ≤ dp - dm := sub_nonneg.mpr hdm_dp
    have hA : 0 ≤ (fp - c) / 2 - b := by dsimp [c]; linarith [hfl.2]
    have hB : 0 ≤ (fm - c) / 2 - b := by dsimp [c]; linarith [hfl.1]
    have h1 : dm^2 ≤ (fp - fm) / 2 * dm + b * (dp - dm) := by
      have h0 := mul_nonneg (show 0 ≤ dm + b by linarith) (sub_nonneg.mpr hsec1)
      have h2 := mul_nonneg hb.le (sub_nonneg.mpr hsec2)
      nlinarith
    have h2 : dp^2 ≤ (fp - fm) / 2 * dp + b * (dp - dm) := by
      have h0 := mul_nonneg (show 0 ≤ b - dp by linarith) (sub_nonneg.mpr hsec2)
      have h3 := mul_nonneg hb.le (sub_nonneg.mpr hsec1)
      nlinarith
    constructor
    · nlinarith [mul_nonneg hA hV]
    · nlinarith [mul_nonneg hB hV]

/-- Maximum of the affine scores. -/
def maxAffine {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (b : J → Vec n) (a : J → ℝ) (x : Cube n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => affine b a j x)

lemma affine_le_maxAffine {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (b : J → Vec n) (a : J → ℝ) (x : Cube n) (j : J) :
    affine b a j x ≤ maxAffine b a x := by
  unfold maxAffine
  exact Finset.le_sup' (fun j => affine b a j x) (Finset.mem_univ j)

lemma exists_active {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (b : J → Vec n) (a : J → ℝ) (x : Cube n) :
    ∃ j, affine b a j x = maxAffine b a x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => affine b a j x) Finset.univ_nonempty
  exact ⟨j, le_antisymm (affine_le_maxAffine b a x j) (Finset.sup'_le _ _ hj)⟩

/-- The intrinsic cube boundary bound (C.1). A maximizing branch can be
selected at every vertex, including ties, since the secant bounds only use
its supporting affine function. Averages have been multiplied by the
cardinality of the cube on both sides. -/
lemma rademacher_boundary {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    (b : J → Vec n) (a : J → ℝ) (t h B σ2 : ℝ)
    (hh : 0 ≤ h) (hB : 0 < B) (hσ : 0 < σ2)
    (hb : ∀ j i, |b j i| ≤ B) (hvar : ∀ j, σ2 ≤ ∑ i, (b j i)^2) :
    σ2 * (∑ x : Cube n, if maxAffine b a x ∈ Set.Icc t (t+h) then (1 : ℝ) else 0) ≤
      (h+8*B) * ∑ x : Cube n, max 0 (maxAffine b (fun _ => 0) x) := by
  classical
  let F := maxAffine b a
  let M := fun x : Cube n => max 0 (maxAffine b (fun _ => 0) x)
  choose A hA using exists_active b a
  let H := h+8*B
  let c := t-6*B
  have hH : 0 < H := by dsimp [H]; linarith
  let D := fun (x : Cube n) (i : Fin n) => sign (x i) * ramp c H (F x) * b (A x) i
  let E := fun (x : Cube n) => F x ∈ Set.Icc t (t+h)
  let I := fun (x : Cube n) => if E x then (1 : ℝ) else 0
  let Q := fun (x : Cube n) (i : Fin n) => I x * (b (A x) i)^2
  have edge (x : Cube n) (i : Fin n) (hx : x i = false) :
      Q x i + Q (flip i x) i ≤ H * (D x i + D (flip i x) i) := by
    let y := flip i x
    have hy : y i = true := by simp [y, hx]
    have hxm : affine b a (A x) x = F x := hA x
    have hym : affine b a (A y) y = F y := hA y
    have sec1 : b (A x) i ≤ (F y - F x) / 2 := by
      have hle := affine_le_maxAffine b a y (A x)
      change affine b a (A x) (flip i x) ≤ F y at hle
      rw [affine_flip, hxm, hx, show sign false = -1 by rfl] at hle
      linarith
    have sec2 : (F y - F x) / 2 ≤ b (A y) i := by
      have hle := affine_le_maxAffine b a x (A y)
      have heq := affine_flip b a (A y) i y
      rw [show flip i y = x from flip_involutive i x, hym, hy, show sign true = 1 by rfl] at heq
      change affine b a (A y) x ≤ F x at hle
      linarith
    have hh1 := (abs_le.mp (hb (A x) i)).1
    have hh2 := (abs_le.mp (hb (A y) i)).2
    obtain ⟨hD, hD'⟩ := cube_edge_estimate (t := t) hh hB hh1 hh2 sec1 sec2
    change Q x i + Q y i ≤ H * (D x i + D y i)
    simp only [D, hx, hy, sign, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul]
    change Q x i + Q y i ≤ H * (-(ramp c H (F x) * b (A x) i) + ramp c H (F y) * b (A y) i)
    have hn : 0 ≤ H * (ramp c H (F y) * b (A y) i - ramp c H (F x) * b (A x) i) := by
      apply mul_nonneg hH.le
      change 0 ≤ (ramp c H (F y) * b (A y) i - ramp c H (F x) * b (A x) i) / 2 at hD
      linarith only [hD]
    by_cases ex : E x <;> by_cases ey : E y
    · have hs := hD' (Or.inl ex)
      simp [Q, I, ex, ey]
      nlinarith [hs.1, hs.2]
    · have hs := hD' (Or.inl ex)
      simp [Q, I, ex, ey]
      nlinarith [hs.1, hn]
    · have hs := hD' (Or.inr ey)
      simp [Q, I, ex, ey]
      nlinarith [hs.2, hn]
    · simp [Q, I, ex, ey]
      linarith
  have edge_all (x : Cube n) (i : Fin n) :
      Q x i + Q (flip i x) i ≤ H * (D x i + D (flip i x) i) := by
    cases hx : x i
    · exact edge x i hx
    · have h := edge (flip i x) i (by simp [hx])
      rw [flip_involutive i x] at h
      linarith
  have column (i : Fin n) : ∑ x, Q x i ≤ H * ∑ x, D x i := by
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => edge_all x i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hQ : ∑ x, Q (flip i x) i = ∑ x, Q x i := (flipEquiv i).sum_comp (fun x => Q x i)
    have hD : ∑ x, D (flip i x) i = ∑ x, D x i := (flipEquiv i).sum_comp (fun x => D x i)
    rw [hQ, hD] at hs
    linarith
  have total_col := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => column i)
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))] at total_col
  have sumQ : ∀ x, σ2 * I x ≤ ∑ i, Q x i := by
    intro x
    simp only [Q, ← Finset.mul_sum]
    by_cases ex : E x <;> simp [I, ex, hvar]
  have sumD : ∀ x, ∑ i, D x i ≤ M x := by
    intro x
    have hraw : ∑ i, b (A x) i * sign (x i) ≤ maxAffine b (fun _ => 0) x := by
      simpa [affine] using affine_le_maxAffine b (fun _ => 0) x (A x)
    have heq : ∑ i, D x i = ramp c H (F x) * ∑ i, b (A x) i * sign (x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [D]
      ring
    rw [heq]
    by_cases hb : 0 ≤ ∑ i, b (A x) i * sign (x i)
    · calc
        _ ≤ 1 * ∑ i, b (A x) i * sign (x i) := mul_le_mul_of_nonneg_right ramp_le_one hb
        _ ≤ M x := by simpa [M] using hraw.trans (le_max_right 0 (maxAffine b (fun _ => 0) x))
    · exact (mul_nonpos_of_nonneg_of_nonpos ramp_nonneg (le_of_not_ge hb)).trans (le_max_left _ _)
  calc
    σ2 * ∑ x, I x = ∑ x, σ2 * I x := Finset.mul_sum _ _ _
    _ ≤ ∑ x, ∑ i, Q x i := Finset.sum_le_sum fun x _ => sumQ x
    _ ≤ H * ∑ x, ∑ i, D x i := total_col
    _ ≤ H * ∑ x, M x := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => sumD x) hH.le


end Rademacher

section Logistic

variable {J : Type*} [Fintype J]

def shiftThreshold (a : J → ℝ) (s : ℝ) : J → ℝ := fun j => a j + s

lemma logistic_shift (h : ℝ) (hh : h ≠ 0) (x a : J → ℝ) (s : ℝ) :
    logistic h x (shiftThreshold a s) =
      (1 + Real.exp (-s / h) * ∑ j, Real.exp ((x j - a j) / h))⁻¹ := by
  unfold logistic shiftThreshold
  congr 1
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Real.exp_add]
  congr 1
  ring

/-- Common-threshold derivative in Section 2.3. -/
lemma logistic_shift_derivative (h : ℝ) (hh : 0 < h) (x a : J → ℝ) (s : ℝ) :
    HasDerivAt (fun s => logistic h x (shiftThreshold a s))
      (h⁻¹ * logistic h x (shiftThreshold a s) * (1 - logistic h x (shiftThreshold a s))) s := by
  let S := ∑ j, Real.exp ((x j - a j) / h)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have d : HasDerivAt (fun s => Real.exp (-s / h))
      (Real.exp (-s / h) * (-1 / h)) s := by
    exact (((hasDerivAt_id s).neg).div_const h).exp
  have d' := (d.mul_const S).const_add 1
  have pos : 0 < 1 + Real.exp (-s / h) * S := by positivity
  have der := d'.inv pos.ne'
  simp_rw [logistic_shift h hh.ne' x a]
  change HasDerivAt (fun s => (1 + Real.exp (-s / h) * S)⁻¹)
    (h⁻¹ * (1 + Real.exp (-s / h) * S)⁻¹ * (1 - (1 + Real.exp (-s / h) * S)⁻¹)) s
  convert der using 1
  field_simp
  ring

/-- The conditional exponential-race integral giving (13). -/
lemma exponential_race_integral (h : ℝ) (x a : J → ℝ) :
    (∫ z : ℝ in Set.Ioi 0,
      Real.exp (-z) * ∏ j, Real.exp (-z * Real.exp ((x j - a j) / h))) = logistic h x a := by
  let S := ∑ j, Real.exp ((x j - a j) / h)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hpos : -(1 + S) < 0 := by linarith
  have heq : (fun z : ℝ => Real.exp (-z) * ∏ j, Real.exp (-z * Real.exp ((x j - a j) / h))) =
      fun z => Real.exp (-(1 + S) * z) := by
    funext z
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    dsimp [S]
    ring
  rw [heq, integral_exp_mul_Ioi hpos]
  change -Real.exp (-(1 + S) * 0) / (-(1 + S)) = (1 + S)⁻¹
  simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, one_div]

/-- Shell bound used for the boundary weight (A.9) and (H.9). -/
lemma logistic_half_double (h : ℝ) (hh : 0 < h) (x a : J → ℝ) :
    logistic h x a * (1 - logistic h x a) ≤
      2 * (logistic h x (shiftThreshold a (h * Real.log 2)) -
        logistic h x (shiftThreshold a (-(h * Real.log 2)))) := by
  rw [logistic_shift h hh.ne', logistic_shift h hh.ne']
  have hs₁ : -(h * Real.log 2) / h = -Real.log 2 := by field_simp
  have hs₂ : -(-(h * Real.log 2)) / h = Real.log 2 := by field_simp
  rw [hs₁, hs₂, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
  let S := ∑ j, Real.exp ((x j - a j) / h)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  change (1 + S)⁻¹ * (1 - (1 + S)⁻¹) ≤
    2 * ((1 + (2:ℝ)⁻¹ * S)⁻¹ - (1 + 2 * S)⁻¹)
  have hp : 0 < 1 + S := by positivity
  have hp1 : 0 < 1 + (2 : ℝ)⁻¹ * S := by positivity
  have hp2 : 0 < 1 + 2 * S := by positivity
  field_simp
  nlinarith [sq_nonneg S, mul_nonneg hS (sq_nonneg S)]

end Logistic

section Rectangles

lemma rectangle_measurable {p : ℕ} {A : Set (Vec p)} (hA : IsRectangle A) : MeasurableSet A := by
  obtain ⟨I, hI, rfl⟩ := hA
  exact MeasurableSet.pi Set.countable_univ (fun j _ => (hI j).measurableSet)

/-- Every nonempty compact subset of a rectangle has a bounded closed
rectangular hull contained in the rectangle. -/
lemma compact_box_hull {p : ℕ} {A K : Set (Vec p)} (hA : IsRectangle A)
    (hK : IsCompact K) (hn : K.Nonempty) (hsub : K ⊆ A) :
    ∃ l u : Vec p, K ⊆ closedBox l u ∧ closedBox l u ⊆ A := by
  classical
  obtain ⟨I, hI, rfl⟩ := hA
  have hmin (j : Fin p) := hK.exists_isMinOn hn (continuous_apply j).continuousOn
  have hmax (j : Fin p) := hK.exists_isMaxOn hn (continuous_apply j).continuousOn
  choose l hl hlmin using hmin
  choose u hu humax using hmax
  refine ⟨fun j => l j j, fun j => u j j, ?_, ?_⟩
  · intro x hx
    exact ⟨fun j => hlmin j hx, fun j => humax j hx⟩
  · intro x hx
    apply Set.mem_pi.mpr
    intro j hj
    have hlI := (Set.mem_pi.mp (hsub (hl j))) j (Set.mem_univ j)
    have huI := (Set.mem_pi.mp (hsub (hu j))) j (Set.mem_univ j)
    exact (hI j).out hlI huI ⟨hx.1 j, hx.2 j⟩

/-- Section 2.1 reduction from general rectangles to bounded closed rectangles.
Inner regular approximation gives the same supremum by closed boxes. -/
lemma rectangleDist_of_closed {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {p : ℕ} (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : Ω → Vec p) (Z : Ω' → Vec p) (hW : Measurable W) (hZ : Measurable Z)
    (C : ℝ) (hC : 0 ≤ C)
    (hbox : ∀ l u, |μ.real (W ⁻¹' closedBox l u) - ν.real (Z ⁻¹' closedBox l u)| ≤ C) :
    rectangleDist μ ν W Z ≤ C := by
  classical
  let μ' := Measure.map W μ
  let ν' := Measure.map Z ν
  haveI : IsProbabilityMeasure μ' := Measure.isProbabilityMeasure_map hW.aemeasurable
  haveI : IsProbabilityMeasure ν' := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have hmap (A : Set (Vec p)) (hA : MeasurableSet A) :
      μ'.real A = μ.real (W ⁻¹' A) ∧ ν'.real A = ν.real (Z ⁻¹' A) := by
    simp [μ', ν', measureReal_def, Measure.map_apply hW hA, Measure.map_apply hZ hA]
  have hclosed (l u : Vec p) : MeasurableSet (closedBox l u) := by
    exact isClosed_Icc.measurableSet
  have hbox' (l u : Vec p) : |μ'.real (closedBox l u) - ν'.real (closedBox l u)| ≤ C := by
    rw [(hmap _ (hclosed l u)).1, (hmap _ (hclosed l u)).2]
    exact hbox l u
  have one_direction (μ₁ ν₁ : Measure (Vec p)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
      (hb : ∀ l u, μ₁.real (closedBox l u) - ν₁.real (closedBox l u) ≤ C)
      (A : Set (Vec p)) (hA : IsRectangle A) : μ₁.real A - ν₁.real A ≤ C := by
    by_contra! hf
    have hn : 0 ≤ ν₁.real A + C := add_nonneg ENNReal.toReal_nonneg hC
    have hlt : ENNReal.ofReal (ν₁.real A + C) < μ₁ A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ A)]
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).2
      change ν₁.real A + C < μ₁.real A
      linarith [hf]
    obtain ⟨K, hKA, hK, hKm⟩ := (rectangle_measurable hA).exists_lt_isCompact hlt
    have hKnon : K.Nonempty := by
      by_contra! h
      rw [h, measure_empty] at hKm
      exact not_lt_zero hKm
    obtain ⟨l, u, hKB, hBA⟩ := compact_box_hull hA hK hKnon hKA
    have hμK : ν₁.real A + C < μ₁.real K := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ₁ K)).2 hKm
      rwa [ENNReal.toReal_ofReal hn] at this
    have hμB : μ₁.real K ≤ μ₁.real (closedBox l u) := measureReal_mono hKB
    have hνB : ν₁.real (closedBox l u) ≤ ν₁.real A := measureReal_mono hBA
    linarith [hb l u]
  unfold rectangleDist
  haveI : Nonempty {A : Set (Vec p) // IsRectangle A} :=
    ⟨⟨Set.pi Set.univ (fun _ => Set.univ), ⟨fun _ => Set.univ, fun _ => Set.ordConnected_univ, rfl⟩⟩⟩
  apply ciSup_le
  intro A
  have hm := hmap A.1 (rectangle_measurable A.2)
  rw [← hm.1, ← hm.2]
  apply abs_le.mpr
  constructor
  · have := one_direction ν' μ' (fun l u => by linarith [(abs_le.mp (hbox' l u)).1]) A.1 A.2
    linarith
  · exact one_direction μ' ν' (fun l u => le_trans (le_abs_self _) (hbox' l u)) A.1 A.2

end Rectangles

section GaussianWidth

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {n p : ℕ} {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ξ : Fin n → Ω → Vec p} {Z : Ω' → Vec p} {δ : ℝ}

/-- Every Gaussian marginal in (1) is standard normal. -/
lemma gaussian_marginal (H : BoundedSetup μ ν ξ Z δ) (j : Fin p) :
    Measure.map (fun ω => Z ω j) ν = gaussianReal 0 1 := by
  let L : Vec p →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let νZ := Measure.map Z ν
  have hν : IsGaussian νZ := H.gaussian
  have hL : Measurable L := L.continuous.measurable
  have hm : νZ.map L = gaussianReal (∫ x, L x ∂νZ) (variance L νZ).toNNReal := hν.map_eq_gaussianReal L
  have hm0 : (∫ x, L x ∂νZ) = 0 := by
    rw [integral_map H.measurable_gaussian.aemeasurable hL.aestronglyMeasurable]
    exact H.gaussian_centered j
  have hvar : variance L νZ = 1 := by
    rw [variance_map hL.aemeasurable H.measurable_gaussian.aemeasurable]
    have he := congrFun (congrFun H.matching_covariance j) j
    change covariance (fun ω => Z ω j) (fun ω => Z ω j) ν = _ at he
    rw [covariance_self] at he
    · exact he.trans (H.unit_variance j)
    · exact ((measurable_pi_apply j).comp H.measurable_gaussian).aemeasurable
  rw [hm0, hvar] at hm
  rw [show (fun ω => Z ω j) = (L ∘ Z) from rfl, ← Measure.map_map hL H.measurable_gaussian]
  simpa [νZ] using hm

/-- Universal positive lower bound on the Gaussian width (normal absolute moment). -/
def standardWidth : ℝ := ∫ x : ℝ, |x| ∂gaussianReal 0 1

lemma standardWidth_pos : 0 < standardWidth := by
  let ν := gaussianReal 0 1
  have hf : Integrable (fun x : ℝ => |x|) ν := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
    rw [ENNReal.coe_one, memLp_one_iff_integrable] at h
    simpa [Real.norm_eq_abs] using h.norm
  by_contra! h
  have hzero : ∫ x : ℝ, |x| ∂ν = 0 := le_antisymm h (integral_nonneg (fun x => abs_nonneg x))
  have hz : ∀ᵐ x : ℝ ∂ν, |x| = 0 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hf).mp hzero
  have hza : (id : ℝ → ℝ) =ᵐ[ν] 0 := by
    filter_upwards [hz] with x hx
    simpa using abs_eq_zero.mp hx
  have hv := variance_congr hza
  rw [variance_id_gaussianReal, variance_zero] at hv
  norm_num at hv

lemma gaussianWidth_integrable (H : BoundedSetup μ ν ξ Z δ) : Integrable Z ν := by
  have h : Integrable (id : Vec p → Vec p) (Measure.map Z ν) := by
    haveI : IsGaussian (Measure.map Z ν) := H.gaussian
    rw [← memLp_one_iff_integrable]
    exact IsGaussian.memLp_id _ 1 (by simp)
  exact (integrable_map_measure (by fun_prop) H.measurable_gaussian.aemeasurable).mp h

lemma gaussianWidth_lower (H : BoundedSetup μ ν ξ Z δ) : standardWidth ≤ gaussianWidth ν Z := by
  let j : Fin p := ⟨0, H.positive_dim⟩
  have hZj : Measurable (fun ω => Z ω j) := (measurable_pi_apply j).comp H.measurable_gaussian
  have he : (∫ ω, |Z ω j| ∂ν) = standardWidth := by
    rw [standardWidth, ← gaussian_marginal H j, integral_map hZj.aemeasurable (by fun_prop)]
  rw [← he, gaussianWidth]
  have hZ := gaussianWidth_integrable H
  have hZi : Integrable (fun ω => |Z ω j|) ν :=
    hZ.norm.mono' (by fun_prop) (Eventually.of_forall (fun ω => by
      simpa [Real.norm_eq_abs, abs_abs] using norm_le_pi_norm (Z ω) j))
  apply integral_mono_ae hZi hZ.norm
  exact Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Z ω) j)

/-- The supremum of the coordinate norms is attained in positive dimension. -/
lemma exists_norm_coordinate {p : ℕ} (hp : 0 < p) (x : Vec p) : ∃ j, ‖x‖ = |x j| := by
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  refine ⟨j, le_antisymm ?_ ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg (x j))).2
    intro k
    simpa [Real.norm_eq_abs] using hj k (Finset.mem_univ k)
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm x j

lemma exp_norm_le_sum {p : ℕ} (hp : 0 < p) (x : Vec p) (lam : ℝ) :
    Real.exp (lam * ‖x‖) ≤ ∑ j, (Real.exp (lam * x j) + Real.exp (-lam * x j)) := by
  obtain ⟨j, hj⟩ := exists_norm_coordinate hp x
  rw [hj]
  have hsum := Finset.single_le_sum (f := fun j => Real.exp (lam * x j) + Real.exp (-lam * x j))
    (fun k _ => by positivity) (Finset.mem_univ j)
  apply le_trans _ hsum
  rcases le_total 0 (x j) with hn | hn
  · rw [abs_of_nonneg hn]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hn, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Exponential maximum argument used in Appendix C.1. -/
lemma gaussianWidth_mgf_bound (H : BoundedSetup μ ν ξ Z δ) {lam : ℝ} (hlam : 0 < lam) :
    lam * gaussianWidth ν Z ≤ Real.log (2 * (p : ℝ)) + lam^2 / 2 := by
  let f : Ω' → ℝ := fun ω => lam * ‖Z ω‖
  let S : Ω' → ℝ := fun ω => ∑ j, (Real.exp (lam * Z ω j) + Real.exp (-lam * Z ω j))
  have hZ := gaussianWidth_integrable H
  have hmeas := H.measurable_gaussian
  have hfi : Integrable f ν := hZ.norm.const_mul lam
  have hintegrable (j : Fin p) (q : ℝ) : Integrable (fun ω => Real.exp (q * Z ω j)) ν := by
    let f' := fun ω => Z ω j
    have hmap : Measure.map f' ν = gaussianReal 0 1 := gaussian_marginal H j
    have hi : Integrable (fun x : ℝ => Real.exp (q * x)) (Measure.map f' ν) := by
      rw [hmap]
      exact integrable_exp_mul_gaussianReal q
    exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (q * x)) (Measure.map f' ν))
      ((measurable_pi_apply j).comp H.measurable_gaussian).aemeasurable).mp hi
  have hsint : Integrable S ν := by
    apply integrable_finset_sum
    intro j _
    exact (hintegrable j lam).add (hintegrable j (-lam))
  have hpoint (ω : Ω') : Real.exp (f ω) ≤ S ω := exp_norm_le_sum H.positive_dim (Z ω) lam
  have hexp : Integrable (Real.exp ∘ f) ν := by
    apply hsint.mono' (by fun_prop : AEStronglyMeasurable (Real.exp ∘ f) ν)
    filter_upwards with ω
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hpoint ω
  have hjens := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hfi hexp
  have hE := integral_mono_ae hexp hsint (Eventually.of_forall hpoint)
  have hmgf (j : Fin p) (q : ℝ) : (∫ ω, Real.exp (q * Z ω j) ∂ν) = Real.exp (q^2/2) := by
    simpa [mgf] using mgf_gaussianReal (gaussian_marginal H j) q
  have hsum : ∫ ω, S ω ∂ν = (2 * (p : ℝ)) * Real.exp (lam^2/2) := by
    unfold S
    rw [integral_finset_sum]
    · simp_rw [integral_add (hintegrable _ lam) (hintegrable _ (-lam)), hmgf, neg_sq]
      simp
      ring
    · intro j _
      exact (hintegrable j lam).add (hintegrable j (-lam))
  have hEf : ∫ ω, f ω ∂ν = lam * gaussianWidth ν Z := by simp [f, gaussianWidth, integral_const_mul]
  have hl := hjens.trans hE
  rw [hEf, hsum] at hl
  have hp : 0 < (2 * (p : ℝ)) := by exact mul_pos (by norm_num) (by exact_mod_cast H.positive_dim)
  have := Real.log_le_log (Real.exp_pos _) hl
  rwa [Real.log_exp, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp] at this

lemma gaussianWidth_upper (H : BoundedSetup μ ν ξ Z δ) :
    gaussianWidth ν Z ≤ 2 * Real.sqrt (dimensionLog p) := by
  let L := dimensionLog p
  have hL : 1 ≤ L := dimensionLog_ge_one H.positive_dim
  have hlam : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hlog : Real.log (2 * (p : ℝ)) ≤ L := by
    have hp : 0 < (p : ℝ) := by exact_mod_cast H.positive_dim
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right he hp.le)
  have hw := gaussianWidth_mgf_bound H hlam
  rw [Real.sq_sqrt (by linarith : 0 ≤ L)] at hw
  apply (le_of_mul_le_mul_left (a := Real.sqrt L) ?_ hlam)
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ L)]

end GaussianWidth

section RelativeMoments

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {n p : ℕ} {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ξ : Fin n → Ω → Vec p} {Z : Ω' → Vec p} {δ : ℝ}

def contrast (u x : Vec p) : ℝ := ∑ j, u j * x j

lemma contrast_measurable (u : Vec p) : Measurable (contrast u) := by
  unfold contrast
  fun_prop

lemma summand_coord_memLp (H : BoundedSetup μ ν ξ Z δ) (i : Fin n) (j : Fin p) (q : ℝ≥0∞) :
    MemLp (fun ω => ξ i ω j) q μ := by
  apply MemLp.of_bound ((measurable_pi_apply j).comp (H.measurable_summand i)).aestronglyMeasurable δ
  filter_upwards [H.envelope i] with ω hω
  exact (norm_le_pi_norm _ j).trans hω

lemma summand_contrast_memLp (H : BoundedSetup μ ν ξ Z δ) (i : Fin n) (u : Vec p) (q : ℝ≥0∞) :
    MemLp (fun ω => contrast u (ξ i ω)) q μ := by
  apply MemLp.of_bound ((contrast_measurable u).comp (H.measurable_summand i)).aestronglyMeasurable
    (∑ j, |u j| * δ)
  filter_upwards [H.envelope i] with ω hω
  simp only [Real.norm_eq_abs, contrast]
  calc
    |∑ j, u j * ξ i ω j| ≤ ∑ j, |u j * ξ i ω j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |u j| * δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (norm_le_pi_norm (ξ i ω) j).trans hω

lemma summand_contrast_centered (H : BoundedSetup μ ν ξ Z δ) (i : Fin n) (u : Vec p) :
    (∫ ω, contrast u (ξ i ω) ∂μ) = 0 := by
  unfold contrast
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, H.centered, mul_zero, Finset.sum_const_zero]
  · intro j _
    exact (memLp_one_iff_integrable.mp (summand_coord_memLp H i j 1)).const_mul _

/-- Aggregate covariance in any direction, using independence of the summands. -/
lemma summed_contrast_variance (H : BoundedSetup μ ν ξ Z δ) (u : Vec p) :
    variance (fun ω => contrast u (total ξ ω)) μ =
      ∑ i, ∫ ω, (contrast u (ξ i ω))^2 ∂μ := by
  let X := fun i ω => contrast u (ξ i ω)
  have heq : (fun ω => contrast u (total ξ ω)) = ∑ i, X i := by
    funext ω
    simp only [contrast, total, X, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [heq, IndepFun.variance_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact variance_of_integral_eq_zero (summand_contrast_memLp H i u 2).aemeasurable
      (summand_contrast_centered H i u)
  · intro i _
    exact summand_contrast_memLp H i u 2
  · intro i _ k _ hik
    exact (H.independent.indepFun hik).comp (contrast_measurable u) (contrast_measurable u)

/-- The envelope implies all three relative moment bounds (M), expressed
as quadratic contrasts. In particular no covariance inverse is needed. -/
lemma envelope_relative_moments (H : BoundedSetup μ ν ξ Z δ) (j : Fin p) (u : Vec p) :
    |∑ i, ∫ ω, ξ i ω j * (contrast u (ξ i ω))^2 ∂μ| ≤
        δ * variance (fun ω => contrast u (total ξ ω)) μ ∧
    (∑ i, ∫ ω, (ξ i ω j)^2 * (contrast u (ξ i ω))^2 ∂μ) ≤
        δ^2 * variance (fun ω => contrast u (total ξ ω)) μ ∧
    (∑ i, (∫ ω, (ξ i ω j)^2 ∂μ) * (∫ ω, (contrast u (ξ i ω))^2 ∂μ)) ≤
        δ^2 * variance (fun ω => contrast u (total ξ ω)) μ := by
  let X := fun i ω => ξ i ω j
  let Y := fun i ω => contrast u (ξ i ω)
  have hX (i : Fin n) : ∀ᵐ ω ∂μ, |X i ω| ≤ δ := by
    filter_upwards [H.envelope i] with ω hω
    exact (norm_le_pi_norm (ξ i ω) j).trans hω
  have hYint (i : Fin n) : Integrable (fun ω => (Y i ω)^2) μ :=
    (summand_contrast_memLp H i u 2).integrable_sq
  have hmeas (i : Fin n) : Measurable (X i) := (measurable_pi_apply j).comp (H.measurable_summand i)
  have hmeasY (i : Fin n) : Measurable (Y i) := (contrast_measurable u).comp (H.measurable_summand i)
  have h3 (i : Fin n) : |∫ ω, X i ω * (Y i ω)^2 ∂μ| ≤ δ * ∫ ω, (Y i ω)^2 ∂μ := by
    have hpoint : ∀ᵐ ω ∂μ, |X i ω * (Y i ω)^2| ≤ δ * (Y i ω)^2 := by
      filter_upwards [hX i] with ω hx
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Y i ω))]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have hbase := (hYint i).const_mul δ
    have hI : Integrable (fun ω => |X i ω * (Y i ω)^2|) μ :=
      hbase.mono' (by fun_prop) (by simpa [Real.norm_eq_abs, abs_abs] using hpoint)
    calc
      _ ≤ ∫ ω, |X i ω * (Y i ω)^2| ∂μ := by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) (fun ω => X i ω * (Y i ω)^2))
      _ ≤ ∫ ω, δ * (Y i ω)^2 ∂μ := integral_mono_ae hI hbase hpoint
      _ = _ := integral_const_mul _ _
  have h4 (i : Fin n) : (∫ ω, (X i ω)^2 * (Y i ω)^2 ∂μ) ≤ δ^2 * ∫ ω, (Y i ω)^2 ∂μ := by
    have hpoint : ∀ᵐ ω ∂μ, (X i ω)^2 * (Y i ω)^2 ≤ δ^2 * (Y i ω)^2 := by
      filter_upwards [hX i] with ω hx
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2) (sq_nonneg _)
    have hbase := (hYint i).const_mul (δ^2)
    have hI : Integrable (fun ω => (X i ω)^2 * (Y i ω)^2) μ :=
      hbase.mono' (by fun_prop) (by
        filter_upwards [hpoint] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg (X i ω)) (sq_nonneg (Y i ω)))]
        exact hω)
    calc
      _ ≤ ∫ ω, δ^2 * (Y i ω)^2 ∂μ := integral_mono_ae hI hbase hpoint
      _ = _ := integral_const_mul _ _
  have h4' (i : Fin n) : (∫ ω, (X i ω)^2 ∂μ) * (∫ ω, (Y i ω)^2 ∂μ) ≤ δ^2 * ∫ ω, (Y i ω)^2 ∂μ := by
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun ω => sq_nonneg _))
    calc
      _ ≤ ∫ _ : Ω, δ^2 ∂μ := integral_mono_ae (summand_coord_memLp H i j 2).integrable_sq (integrable_const _) (by
        filter_upwards [hX i] with ω hx
        exact sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2)
      _ = δ^2 := by simp
  rw [summed_contrast_variance H u]
  constructor
  · calc
      _ ≤ ∑ i, |∫ ω, X i ω * (Y i ω)^2 ∂μ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, δ * ∫ ω, (Y i ω)^2 ∂μ := Finset.sum_le_sum fun i _ => h3 i
      _ = _ := (Finset.mul_sum _ _ _).symm
  · constructor
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h4 i
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => h4' i

end RelativeMoments

section InterpolationCalculus

/-- Comparison of increments by an antiderivative of an absolute derivative bound. -/
lemma abs_increment_le {b c : ℝ} (hbc : b ≤ c) {P Q dP dQ : ℝ → ℝ}
    (hP : ContinuousOn P (Set.Icc b c)) (hQ : ContinuousOn Q (Set.Icc b c))
    (hPd : ∀ t ∈ Set.Ioo b c, HasDerivAt P (dP t) t)
    (hQd : ∀ t ∈ Set.Ioo b c, HasDerivAt Q (dQ t) t)
    (hbound : ∀ t ∈ Set.Ioo b c, |dP t| ≤ dQ t) :
    |P c - P b| ≤ Q c - Q b := by
  have hm : MonotoneOn (fun t => Q t - P t) (Set.Icc b c) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b c) (hQ.sub hP)
      (f' := fun t => dQ t - dP t)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hQd t ht).sub (hPd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr (le_trans (le_abs_self _) (hbound t ht))
  have hp : MonotoneOn (fun t => Q t + P t) (Set.Icc b c) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b c) (hQ.add hP)
      (f' := fun t => dQ t + dP t)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hQd t ht).add (hPd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      linarith [(abs_le.mp (hbound t ht)).1]
  have hm' := hm (left_mem_Icc.mpr hbc) (right_mem_Icc.mpr hbc) hbc
  have hp' := hp (left_mem_Icc.mpr hbc) (right_mem_Icc.mpr hbc) hbc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_increment_le_constant {b c C : ℝ} (hbc : b ≤ c) {P dP : ℝ → ℝ}
    (hP : ContinuousOn P (Set.Icc b c))
    (hPd : ∀ t ∈ Set.Ioo b c, HasDerivAt P (dP t) t)
    (hbound : ∀ t ∈ Set.Ioo b c, |dP t| ≤ C) :
    |P c - P b| ≤ C * (c-b) := by
  have h := abs_increment_le hbc hP (Q := fun t => C*t) (dQ := fun _ => C)
    (by fun_prop) hPd (fun t _ => by simpa using (hasDerivAt_id t).const_mul C) hbound
  linarith

/-- Complementary pair bounds (G.7) imply the geometric-mean bound in (G.8). -/
lemma pair_geometric_mean {R d h r v ang : ℝ}
    (hd : 0 ≤ d) (hh : 0 < h) (hr : 0 ≤ r) (hv : 0 < v) (ha : 0 < ang)
    (hR₁ : |R| ≤ d^2 * ang / h^2) (hR₂ : |R| ≤ r * d^2 / (ang*v)) :
    |R| ≤ Real.sqrt r * d^2 / (h * Real.sqrt v) := by
  have hp := mul_nonneg (abs_nonneg R) (abs_nonneg R)
  have hA : 0 ≤ d^2 * ang / h^2 := by positivity
  have hB : 0 ≤ r * d^2 / (ang*v) := by positivity
  have hm := mul_le_mul hR₁ hR₂ (abs_nonneg R) hA
  have heq : (d^2 * ang / h^2) * (r*d^2/(ang*v)) =
      (Real.sqrt r * d^2 / (h * Real.sqrt v))^2 := by
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    field_simp
    rw [Real.sq_sqrt hr, Real.sq_sqrt hv.le]
    ring
  rw [heq] at hm
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa [pow_two] using hm)

/-- Primitive for the single-face and two-face derivative estimates in (G.8). -/
lemma middle_primitive_deriv (a B D : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => a*x - 2*B / Real.sqrt x + 2*D*Real.sqrt x)
      (a + B / (t * Real.sqrt t) + D / Real.sqrt t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hspos := Real.sqrt_pos.2 ht
  have hA := (hasDerivAt_id t).const_mul a
  have hB := (hasDerivAt_const t (2*B)).div hs hspos.ne'
  have hD := hs.const_mul (2*D)
  convert (hA.sub hB).add hD using 1
  field_simp
  rw [Real.sq_sqrt ht.le, show (Real.sqrt t)^3 = t * Real.sqrt t by rw [pow_succ, Real.sq_sqrt ht.le]]
  ring

/-- Integral of the bound (G.8) between the two dimension-dependent cutoffs.
Here A, B, D stand for the cubic, single-face, and pair coefficients. -/
lemma middle_increment_le {P dP : ℝ → ℝ} {a B D h m : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : 0 ≤ a)
    (hcut : (h*m^3)^2 ≤ (1/m^3)^2)
    (hP : ContinuousOn P (Set.Icc ((h*m^3)^2) ((1/m^3)^2)))
    (hdP : ∀ t ∈ Set.Ioo ((h*m^3)^2) ((1/m^3)^2), HasDerivAt P (dP t) t)
    (hder : ∀ t ∈ Set.Ioo ((h*m^3)^2) ((1/m^3)^2),
      |dP t| ≤ a + B / (t * Real.sqrt t) + D / Real.sqrt t) :
    |P ((1/m^3)^2) - P ((h*m^3)^2)| ≤
      a * ((1/m^3)^2 - (h*m^3)^2) + 2*B/(h*m^3) + 2*D/m^3 := by
  let b := (h*m^3)^2
  let c := (1/m^3)^2
  let Q := fun t => a*t - 2*B/Real.sqrt t + 2*D*Real.sqrt t
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hQ : ContinuousOn Q (Set.Icc b c) := by
    have hs : ContinuousOn (fun t : ℝ => Real.sqrt t) (Set.Icc b c) := Real.continuous_sqrt.continuousOn
    have hpos (t : ℝ) (ht : t ∈ Set.Icc b c) : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 (hb.trans_le ht.1)).ne'
    have haC : ContinuousOn (fun t : ℝ => a * t) (Set.Icc b c) := by fun_prop
    have hDC : ContinuousOn (fun t : ℝ => 2 * D * Real.sqrt t) (Set.Icc b c) := by fun_prop
    exact (haC.sub (continuousOn_const.div hs hpos)).add hDC
  have hincr := abs_increment_le hcut hP hQ hdP
    (fun t ht => middle_primitive_deriv a B D (hb.trans ht.1)) hder
  have hsb : Real.sqrt b = h*m^3 := Real.sqrt_sq (by positivity)
  have hsc : Real.sqrt c = 1/m^3 := Real.sqrt_sq (by positivity)
  change |P c - P b| ≤ a*(c-b) + 2*B/(h*m^3) + 2*D/m^3
  apply hincr.trans
  dsimp [Q]
  rw [hsb, hsc]
  have h1 : 0 ≤ 2*B/(1/m^3) := by positivity
  have h2 : 0 ≤ 2*D*(h*m^3) := by positivity
  rw [show 2*D*(1/m^3) = 2*D/m^3 by ring]
  linarith

/-- The time intervals used in Section 2.4 cover the full first half of the path,
with a middle interval only when the two cutoffs fail to overlap. -/
lemma combine_dropout_intervals (P : ℝ → ℝ) {tminus tplus Eouter Emiddle Elate : ℝ}
    (hminus : 0 ≤ tminus) (hplus : 0 ≤ tplus) (hplus' : tplus ≤ 1/2)
    (houter : 0 ≤ Eouter)
    (hmiddle : 0 ≤ Emiddle)
    (hout : ∀ b c, 0 ≤ b → b ≤ c → c ≤ 1/2 → (c ≤ tminus ∨ tplus ≤ b) →
      |P c - P b| ≤ Eouter)
    (hmid : tminus < tplus → |P tplus - P tminus| ≤ Emiddle)
    (hlate : |P 1 - P (1/2)| ≤ Elate) :
    |P 1 - P 0| ≤ 2*Eouter + Emiddle + Elate := by
  by_cases h : tplus ≤ tminus
  · have h₁ := hout 0 tplus (by norm_num) hplus hplus' (Or.inl h)
    have h₂ := hout tplus (1/2) hplus hplus' le_rfl (Or.inr le_rfl)
    calc
      |P 1 - P 0| ≤ |P 1 - P (1/2)| + |P (1/2) - P tplus| + |P tplus - P 0| := by
        rw [show P 1 - P 0 = ((P 1 - P (1/2)) + (P (1/2) - P tplus)) + (P tplus - P 0) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  · have hlt := lt_of_not_ge h
    have h₁ := hout 0 tminus (by norm_num) hminus (hlt.le.trans hplus') (Or.inl le_rfl)
    have h₂ := hout tplus (1/2) hplus hplus' le_rfl (Or.inr le_rfl)
    have h₃ := hmid hlt
    calc
      |P 1 - P 0| ≤ |P 1 - P (1/2)| + |P (1/2) - P tplus| + |P tplus - P tminus| + |P tminus - P 0| := by
        rw [show P 1 - P 0 = (((P 1 - P (1/2)) + (P (1/2) - P tplus)) + (P tplus - P tminus)) + (P tminus - P 0) by ring]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by linarith

end InterpolationCalculus

section EntropyPerturbation

/-- The scalar primitive in the regularized entropy of Appendix H, Step 4. -/
def entropyPrimitive (tau beta v : ℝ) : ℝ :=
    (v+tau) * Real.log (beta*(v+tau)) - (v+tau) - (tau*Real.log (beta*tau)-tau)

lemma entropyPrimitive_zero (tau beta : ℝ) : entropyPrimitive tau beta 0 = 0 := by
  simp [entropyPrimitive]

lemma entropyPrimitive_deriv {tau beta v : ℝ} (ht : 0 < tau) (hb : 0 < beta) (hv : 0 ≤ v) :
    HasDerivAt (entropyPrimitive tau beta) (Real.log (beta*(v+tau))) v := by
  have hvt : 0 < v+tau := by linarith
  have h1 := (hasDerivAt_id v).add_const tau
  have h2 := (h1.const_mul beta).log (mul_pos hb hvt).ne'
  unfold entropyPrimitive
  convert (((h1.mul h2).sub h1).sub_const (tau*Real.log (beta*tau)-tau)) using 1
  simp only [id_eq, one_mul]
  field_simp
  ring

/-- Endpoint entropy expression in Step 6, after the fixed-point cancellation. -/
lemma entropy_endpoint_identity {tau beta v : ℝ} (ht : 0 < tau) (hb : 0 < beta) (hv : 0 ≤ v) :
    entropyPrimitive tau beta v - v * Real.log (beta*(v+tau)) =
      tau * Real.log (1+v/tau) - v := by
  have hvt : 0 < v+tau := by linarith
  have hp : 0 < 1+v/tau := by positivity
  have heq : beta*(v+tau) = (beta*tau)*(1+v/tau) := by
    field_simp
    ring
  unfold entropyPrimitive
  rw [heq, Real.log_mul (mul_pos hb ht).ne' hp.ne']
  ring

lemma entropy_endpoint_bounds {tau beta v : ℝ} (ht : 0 < tau) (hb : 0 < beta) (hv : 0 ≤ v) :
    -v ≤ entropyPrimitive tau beta v - v * Real.log (beta*(v+tau)) ∧
    entropyPrimitive tau beta v - v * Real.log (beta*(v+tau)) ≤ 0 := by
  rw [entropy_endpoint_identity ht hb hv]
  have hp : 1 ≤ 1+v/tau := by linarith [div_nonneg hv ht.le]
  have hlog := Real.log_nonneg hp
  have hlog' := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hp)
  constructor
  · linarith [mul_nonneg ht.le hlog]
  · have hh := mul_le_mul_of_nonneg_left hlog' ht.le
    have heq : tau * (1+v/tau-1) = v := by field_simp <;> ring
    linarith

/-- Algebraic Hessian calculation (H.6). Given the Jacobian equation and
an inverse of the regularized matrix, the perturbation of the Hessian
is quadratic in the original Hessian. -/
lemma entropy_hessian_identity {J : Type*} [Fintype J] [DecidableEq J]
    (H D Q N : Matrix J J ℝ) (lam : ℝ)
    (hQ : (D-lam • H) * Q = D)
    (hN : N * (D-lam • H) = 1) :
    H*Q - H = lam • (H*N*H) := by
  have heq : (D-lam • H)*(Q-1) = lam • H := by
    rw [Matrix.mul_sub, hQ, Matrix.mul_one]
    abel
  have hsub : Q-1 = lam • (N*H) := by
    calc
      _ = (N*(D-lam • H))*(Q-1) := by rw [hN, Matrix.one_mul]
      _ = N*((D-lam • H)*(Q-1)) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [heq, Matrix.mul_smul]
  calc
    _ = H*(Q-1) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = _ := by rw [hsub, Matrix.mul_smul, Matrix.mul_assoc]

lemma entropy_heat_equation {J : Type*} [Fintype J] [DecidableEq J]
    (H D Q N Omega : Matrix J J ℝ) (lam : ℝ)
    (hQ : (D-lam • H) * Q = D)
    (hN : N * (D-lam • H) = 1) :
    Matrix.trace (Omega*H)/2 - Matrix.trace (Omega*(H*Q))/2 =
      -lam/2 * Matrix.trace (Omega*(H*N*H)) := by
  have heq := entropy_hessian_identity H D Q N lam hQ hN
  have htrace := congrArg (fun X => Matrix.trace (Omega*X)) heq
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htrace
  linarith

/-- The algebraic absorption of the Taylor error by the quadratic
entropy term, as in the conclusion of Proposition H.1. -/
lemma entropy_absorb {d ell i k e z : ℝ} (hd : 0 ≤ d) (hi : 0 ≤ i)
    (hdell : 2304*d ≤ ell/4) (he : 0 ≤ e) (hz : 0 ≤ z)
    (hk : k ≤ 4*i + 4*e + 4*z) {D : ℝ}
    (hD : D ≤ -ell/4*i + 576*d*k) : D ≤ ell/4*(e+z) := by
  have hk' := mul_le_mul_of_nonneg_left hk (show 0 ≤ 576*d by positivity)
  have hi' := mul_le_mul_of_nonneg_right hdell hi
  have he' := mul_le_mul_of_nonneg_right hdell he
  have hz' := mul_le_mul_of_nonneg_right hdell hz
  linarith

/-- Pair-angle factor used by the drift estimate (H.12). -/
lemma pair_angle_bound {rho : ℝ} (hr : -1 ≤ rho) (hr' : rho ≤ 1) :
    (1-rho) * Real.sqrt (1+rho) = Real.sqrt (1-rho) * Real.sqrt (1-rho^2) := by
  have h1 : 0 ≤ 1-rho := by linarith
  have h2 : 0 ≤ 1+rho := by linarith
  rw [show 1-rho^2 = (1-rho)*(1+rho) by ring, Real.sqrt_mul h1]
  rw [← mul_assoc, Real.mul_self_sqrt h1]

/-- The exact pair cancellation identity (G.9), written in projections. -/
lemma pair_cancellation {rho s c zj zk wj wk qz qw : ℝ}
    (hs : s^2 = 1) (hc : s*c = s-rho)
    (hq : 2*c*qz*qw = (zj-s*zk)*(wj-s*wk)) :
    zj*wk+zk*wj-rho*(zj*wj+zk*wk) = s*c*(zj*wj+zk*wk-2*qz*qw) := by
  have h := congrArg (fun x : ℝ => s*x) hq
  have h1 := congrArg (fun x : ℝ => x * zk * wk) hs
  have h2 := congrArg (fun x : ℝ => x * zj * wk) hs
  have h3 := congrArg (fun x : ℝ => x * zk * wj) hs
  have h4 := congrArg (fun x : ℝ => x * s * zk * wk) hs
  have h5 := congrArg (fun x : ℝ => x*(zj*wj+zk*wk)) hc
  nlinarith

/-- Combining the two signs of the entropy perturbation at the endpoints,
as in the conclusion of Proposition H.1. -/
lemma entropy_two_sign_endpoint {P Uplus Uminus : ℝ → ℝ} {b c E I : ℝ}
    (hpb : |Uplus b-P b| ≤ E) (hpc : |Uplus c-P c| ≤ E)
    (hmb : |Uminus b-P b| ≤ E) (hmc : |Uminus c-P c| ≤ E)
    (hp : Uplus c-Uplus b ≤ I) (hm : Uminus b-Uminus c ≤ I) :
    |P c-P b| ≤ I+2*E := by
  have hpb' := abs_le.mp hpb
  have hpc' := abs_le.mp hpc
  have hmb' := abs_le.mp hmb
  have hmc' := abs_le.mp hmc
  exact abs_le.mpr ⟨by linarith [hmb'.1, hmc'.2], by linarith [hpb'.2, hpc'.1]⟩

end EntropyPerturbation

section Contraction

variable {J : Type*} [Fintype J] [Nonempty J]

def finiteMax (f : J → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

lemma le_finiteMax (f : J → ℝ) (j : J) : f j ≤ finiteMax f := by
  exact Finset.le_sup' f (Finset.mem_univ j)

lemma finiteMax_le (f : J → ℝ) {a : ℝ} (h : ∀ j, f j ≤ a) : finiteMax f ≤ a := by
  exact Finset.sup'_le _ _ (fun j _ => h j)

lemma exists_finiteMax (f : J → ℝ) : ∃ j, f j = finiteMax f := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨j, le_antisymm (le_finiteMax f j) (finiteMax_le f (fun k => hj k (Finset.mem_univ k)))⟩

/-- One-coordinate contraction, the argument leading to (C.4). -/
lemma contraction_pair (a w z : J → ℝ)
    (h : ∀ j k, |w j - w k| ≤ |z j - z k|) :
    finiteMax (fun j => a j + w j) + finiteMax (fun j => a j - w j) ≤
      finiteMax (fun j => a j + z j) + finiteMax (fun j => a j - z j) := by
  obtain ⟨j, hj⟩ := exists_finiteMax (fun j => a j + w j)
  obtain ⟨k, hk⟩ := exists_finiteMax (fun j => a j - w j)
  rw [← hj, ← hk]
  have h' := (le_abs_self (w j - w k)).trans (h j k)
  rcases le_total (z j) (z k) with h1 | h2
  · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at h'
    have h₁ := le_finiteMax (fun j => a j + z j) k
    have h₂ := le_finiteMax (fun j => a j - z j) j
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h'
    have h₁ := le_finiteMax (fun j => a j + z j) j
    have h₂ := le_finiteMax (fun j => a j - z j) k
    linarith

/-- A squared coefficient has Lipschitz constant 2η on [-η,η], as used
in the conditional variance estimate. -/
lemma square_contraction {eta : ℝ} (hη : 0 ≤ eta) {x y : ℝ}
    (hx : |x| ≤ eta) (hy : |y| ≤ eta) : |x^2-y^2| ≤ |2*eta*x-2*eta*y| := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring, abs_mul, show 2*eta*x-2*eta*y = (2*eta)*(x-y) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*eta)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [abs_add_le x y]

/-- Sum over all sign patterns of the one-coordinate replacement estimate. -/
lemma contraction_one {n : ℕ} (i : Fin n) (B : J → Vec n) (z : J → ℝ)
    (h : ∀ j k, |B j i - B k i| ≤ |z j-z k|) :
    (∑ x : Cube n, finiteMax (fun j => ∑ k, B j k * sign (x k))) ≤
    ∑ x : Cube n, finiteMax (fun j => ∑ k, (Function.update (B j) i (z j)) k * sign (x k)) := by
  classical
  let C := fun j => Function.update (B j) i (z j)
  let F := fun x : Cube n => finiteMax (fun j => ∑ k, B j k * sign (x k))
  let G := fun x : Cube n => finiteMax (fun j => ∑ k, C j k * sign (x k))
  have hp (x : Cube n) : F x + F (flip i x) ≤ G x + G (flip i x) := by
    let a := fun j => ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, B j k * sign (x k)
    have h1 (j : J) : ∑ k, B j k * sign (x k) = a j + B j i * sign (x i) := by
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have h2 (j : J) : ∑ k, B j k * sign (flip i x k) = a j - B j i * sign (x i) := by
      have h := affine_flip B (fun _ => 0) j i x
      simp only [affine, sub_zero] at h
      rw [h, h1]
      ring
    have hc1 (j : J) : ∑ k, C j k * sign (x k) = a j + z j * sign (x i) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have heq : ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, C j k * sign (x k) = a j := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [C, Function.update_of_ne (Finset.mem_erase.mp hk).1]
      rw [heq]
      simp [C]
    have hc2 (j : J) : ∑ k, C j k * sign (flip i x k) = a j - z j * sign (x i) := by
      have h := affine_flip C (fun _ => 0) j i x
      simp only [affine, sub_zero] at h
      rw [h, hc1]
      simp [C]
      ring
    have hF : F x = finiteMax (fun j => a j + B j i * sign (x i)) := by
      exact congrArg finiteMax (funext h1)
    have hF' : F (flip i x) = finiteMax (fun j => a j - B j i * sign (x i)) := by
      exact congrArg finiteMax (funext h2)
    have hG : G x = finiteMax (fun j => a j + z j * sign (x i)) := by
      exact congrArg finiteMax (funext hc1)
    have hG' : G (flip i x) = finiteMax (fun j => a j - z j * sign (x i)) := by
      exact congrArg finiteMax (funext hc2)
    rw [hF, hF', hG, hG']
    apply contraction_pair
    intro j k
    cases hx : x i
    · simp only [hx, sign, Bool.false_eq_true, if_false, mul_neg, mul_one]
      rw [show -B j i - -B k i = -(B j i-B k i) by ring, abs_neg, show -z j - -z k = -(z j-z k) by ring, abs_neg]
      exact h j k
    · simpa [hx, sign] using h j k
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hp x)
  simp only [Finset.sum_add_distrib] at ht
  have hFs : ∑ x, F (flip i x) = ∑ x, F x := (flipEquiv i).sum_comp F
  have hGs : ∑ x, G (flip i x) = ∑ x, G x := (flipEquiv i).sum_comp G
  rw [hFs, hGs] at ht
  change ∑ x, F x ≤ ∑ x, G x
  linarith

/-- Iteration over all sign coordinates, comparing the positive maximum
under a coordinatewise Lipschitz replacement. -/
lemma contraction_all {n : ℕ} (W B : J → Vec n)
    (h : ∀ i j k, |W j i - W k i| ≤ |B j i-B k i|) :
    (∑ x : Cube n, finiteMax (fun j => ∑ i, W j i * sign (x i))) ≤
      ∑ x : Cube n, finiteMax (fun j => ∑ i, B j i * sign (x i)) := by
  classical
  let A := fun (s : Finset (Fin n)) (j : J) (i : Fin n) => if i ∈ s then B j i else W j i
  let T := fun s => ∑ x : Cube n, finiteMax (fun j => ∑ i, A s j i * sign (x i))
  have hmono (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) : T s ≤ T (insert i s) := by
    have hrep : ∀ j, Function.update (A s j) i (B j i) = A (insert i s) j := by
      intro j
      funext k
      by_cases hk : k=i
      · subst k; simp [A]
      · simp [A, Function.update_of_ne hk, hk]
    have hineq := contraction_one i (A s) (fun j => B j i) (by simpa [A, hi] using h i)
    simp_rw [hrep] at hineq
    exact hineq
  have hsub (s : Finset (Fin n)) : T ∅ ≤ T s := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | insert i s hi ih => exact ih.trans (hmono s i hi)
  simpa [T, A] using hsub Finset.univ

end Contraction

section SmoothingReduction

variable {J : Type*} [Fintype J]

def faceSet (a : J → ℝ) : Set (J → ℝ) := {x | ∀ j, x j ≤ a j}

def shell (a : J → ℝ) (s : ℝ) : Set (J → ℝ) :=
  faceSet (shiftThreshold a s) \ faceSet (shiftThreshold a (-s))

lemma faceSet_measurable (a : J → ℝ) : MeasurableSet (faceSet a) := by
  have heq : faceSet a = Set.pi Set.univ (fun j => Set.Iic (a j)) := by
    ext x
    simp only [faceSet, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
  rw [heq]
  exact MeasurableSet.pi Set.countable_univ (fun j _ => measurableSet_Iic)

lemma faceSet_mono {a b : J → ℝ} (h : ∀ j, a j ≤ b j) : faceSet a ⊆ faceSet b :=
  fun _ hx j => (hx j).trans (h j)

/-- Deterministic inclusions in the random-threshold smoothing argument. -/
lemma threshold_shift_inclusions (a z : J → ℝ) {R : ℝ}
    (hR : ∀ j, |z j| ≤ R) :
    faceSet (shiftThreshold a (-R)) ⊆ faceSet (fun j => a j + z j) ∧
    faceSet (fun j => a j + z j) ⊆ faceSet (shiftThreshold a R) := by
  exact ⟨faceSet_mono (fun j => by unfold shiftThreshold; linarith [(abs_le.mp (hR j)).1]),
    faceSet_mono (fun j => by unfold shiftThreshold; linarith [(abs_le.mp (hR j)).2])⟩

/-- The change in probability is bounded by the mass of the shell. -/
lemma probability_shift_le_shell (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
    (a z : J → ℝ) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ j, |z j| ≤ R) :
    |μ.real (faceSet (fun j => a j+z j)) - μ.real (faceSet a)| ≤ μ.real (shell a R) := by
  obtain ⟨hl, hu⟩ := threshold_shift_inclusions a z hR
  have hla : faceSet (shiftThreshold a (-R)) ⊆ faceSet a := faceSet_mono (fun j => by unfold shiftThreshold; linarith)
  have hau : faceSet a ⊆ faceSet (shiftThreshold a R) := faceSet_mono (fun j => by unfold shiftThreshold; linarith)
  have hsh : μ.real (shell a R) = μ.real (faceSet (shiftThreshold a R)) - μ.real (faceSet (shiftThreshold a (-R))) :=
    measureReal_diff (hla.trans hau) (faceSet_measurable _)
  rw [hsh]
  have h₁ := measureReal_mono (μ := μ) hl
  have h₂ := measureReal_mono (μ := μ) hu
  have h₃ := measureReal_mono (μ := μ) hla
  have h₄ := measureReal_mono (μ := μ) hau
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Integrating the shell estimate over random threshold shifts, as in
Lemma 2. This statement isolates the smoothing step from the
distribution-specific anti-concentration and radius estimates. -/
lemma averaged_smoothing_bound {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ]
    (a : J → ℝ) (z : Ω → J → ℝ) (hz : Measurable z) (R : Ω → ℝ)
    (hR : Integrable R ν) (hR0 : ∀ᵐ w ∂ν, 0 ≤ R w)
    (hRdom : ∀ᵐ w ∂ν, ∀ j, |z w j| ≤ R w)
    (k δ : ℝ) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hAC : ∀ s ≥ 0, μ.real (shell a s) ≤ k*(s+δ)) :
    |(∫ w, μ.real (faceSet (fun j => a j + z w j)) ∂ν) - μ.real (faceSet a)| ≤
      k*((∫ w, R w ∂ν)+δ) := by
  let f := fun w => μ.real (faceSet (fun j => a j + z w j))
  let base := μ.real (faceSet a)
  have hm : Measurable f := by
    let S : Set (Ω × (J → ℝ)) := {wx | ∀ j, wx.2 j ≤ a j + z wx.1 j}
    have hS : MeasurableSet S := by
      have heq : S = ⋂ j, {wx : Ω × (J → ℝ) | wx.2 j ≤ a j + z wx.1 j} := by ext wx; simp [S]
      rw [heq]
      apply MeasurableSet.iInter
      intro j
      exact measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
        (measurable_const.add ((measurable_pi_apply j).comp (hz.comp measurable_fst)))
    have h := measurable_measure_prodMk_left (ν := μ) hS
    exact h.ennreal_toReal
  have hf : Integrable f ν := memLp_one_iff_integrable.mp (MemLp.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun w => by
      change |μ.real (faceSet (fun j => a j + z w j))| ≤ 1
      rw [abs_of_nonneg (show 0 ≤ μ.real (faceSet (fun j => a j+z w j)) from ENNReal.toReal_nonneg)]
      exact measureReal_le_one))
  have hbase : Integrable (fun _ : Ω => base) ν := integrable_const _
  have hb : ∀ᵐ w ∂ν, |f w - base| ≤ k*(R w+δ) := by
    filter_upwards [hR0, hRdom] with w hw hw'
    exact (probability_shift_le_shell μ a (z w) hw hw').trans (hAC _ hw)
  calc
    _ = |∫ w, (f w - base) ∂ν| := by rw [integral_sub hf hbase, integral_const]; simp [f, base]
    _ ≤ ∫ w, |f w - base| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun w => f w - base)
    _ ≤ ∫ w, k*(R w+δ) ∂ν := integral_mono_ae (hf.sub hbase).abs ((hR.add (integrable_const _)).const_mul k) hb
    _ = _ := by rw [integral_const_mul, integral_add hR (integrable_const _), integral_const]; simp

end SmoothingReduction

section Paths

/-- Slepian path, in the original coordinates. Applying Γ to the support
path in Section 2.2 gives this path. -/
def slepian {p : ℕ} (v : ℝ) (w z : Vec p) : Vec p :=
  Real.sqrt (1-v) • w + Real.sqrt v • z

/-- The calibrated dropout path for a realization of the Bernoulli masks. -/
def dropout {n p : ℕ} (eps t : ℝ) (mask : Cube n) (x : Fin n → Vec p) (z : Vec p) : Vec p :=
  (Real.sqrt (1+eps))⁻¹ • (amplitude t • (∑ i, if mask i then x i else 0) + Real.sqrt (t+eps) • z)

def maskMass {n : ℕ} (t : ℝ) (mask : Cube n) : ℝ :=
  ∏ i, if mask i then retainProb t else 1-retainProb t

lemma maskMass_nonneg {n : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (mask : Cube n) :
    0 ≤ maskMass t mask := by
  apply Finset.prod_nonneg
  intro i _
  have hp := retainProb_mem_unit ht
  cases h : mask i <;> simp [h, hp.1, sub_nonneg.mpr hp.2]

lemma maskMass_sum {n : ℕ} (t : ℝ) : ∑ mask : Cube n, maskMass t mask = 1 := by
  unfold maskMass
  classical
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then retainProb t else 1-retainProb t)]
  apply Finset.prod_eq_one
  intro i _
  simp [show (Finset.univ : Finset Bool) = {true,false} by decide]

@[simp] lemma slepian_zero {p : ℕ} (w z : Vec p) : slepian 0 w z = w := by simp [slepian]
@[simp] lemma slepian_one {p : ℕ} (w z : Vec p) : slepian 1 w z = z := by simp [slepian]

lemma dropout_zero {n p : ℕ} (eps : ℝ) (heps : 0 ≤ eps) (x : Fin n → Vec p) (z : Vec p) :
    dropout eps 0 (fun _ => true) x z = slepian (seedTime eps) (∑ i, x i) z := by
  have h1 : 0 < 1+eps := by linarith
  have h2 : 1-seedTime eps = 1/(1+eps) := by unfold seedTime; field_simp; ring
  unfold dropout slepian
  simp only [if_true, amplitude, zero_add, add_zero, one_smul, smul_add, smul_smul]
  rw [h2, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, seedTime, Real.sqrt_div heps]
  congr 1
  rw [mul_comm, ← div_eq_mul_inv]

lemma dropout_one {n p : ℕ} (eps : ℝ) (heps : 0 ≤ eps) (x : Fin n → Vec p) (z : Vec p) :
    dropout eps 1 (fun _ => false) x z = z := by
  have hpos : 0 < Real.sqrt (1+eps) := Real.sqrt_pos.2 (by linarith)
  simp [dropout, hpos.ne', smul_smul]

lemma maskMass_zero {n : ℕ} (mask : Cube n) : maskMass 0 mask = if mask = (fun _ => true) then 1 else 0 := by
  classical
  unfold maskMass
  simp only [retainProb, amplitude, zero_add, sub_zero, one_pow, div_one, sub_self]
  split_ifs with hm
  · subst mask; simp
  · have hn : ∃ i, mask i = false := by
      by_contra! h
      apply hm
      funext i
      cases hi : mask i
      · exact False.elim (h i hi)
      · rfl
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma maskMass_one {n : ℕ} (mask : Cube n) : maskMass 1 mask = if mask = (fun _ => false) then 1 else 0 := by
  classical
  unfold maskMass
  simp only [retainProb, amplitude, sub_self, zero_div, sub_zero]
  split_ifs with hm
  · subst mask; simp
  · have hn : ∃ i, mask i = true := by
      by_contra! h
      apply hm
      funext i
      cases hi : mask i
      · rfl
      · exact False.elim (h i hi)
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma retention_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt retainProb ((t-3)/(1+t)^3) t := by
  have h1 : 1+t ≠ 0 := by linarith
  have hd := ((hasDerivAt_id t).const_sub 1).div (((hasDerivAt_id t).const_add 1).pow 2) (pow_ne_zero _ h1)
  unfold retainProb amplitude
  convert hd using 1
  simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, mul_one]
  field_simp
  ring

/-- The third moment derivative vanishes at the seeded initial endpoint. -/
lemma calibrated_third_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => retainProb t * (amplitude t)^3) (-2*t) t := by
  have hd := (retention_deriv ht).mul (((hasDerivAt_id t).const_add 1).pow 3)
  unfold retainProb amplitude at *
  convert hd using 1
  have hn : 1+t ≠ 0 := by linarith
  simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, mul_one]
  field_simp
  ring

/-- Smoothed Slepian probabilities. The product law makes the two endpoints
independent without restricting their covariance matrices. -/
def slepianExpectation {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : ℕ}
    (μ : Measure Ω) (ν : Measure Ω') (W : Ω → Vec p) (Z : Ω' → Vec p)
    (h : ℝ) (a : Fin p ⊕ Fin p → ℝ) (v : ℝ) : ℝ :=
    ∫ wz, logistic h (signed (slepian v (W wz.1) (Z wz.2))) a ∂(μ.prod ν)

/-- Smoothed dropout probabilities (18), using the finite mask expansion. -/
def dropoutExpectation {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
    (μ : Measure Ω) (ν : Measure Ω') (ξ : Fin n → Ω → Vec p) (Z : Ω' → Vec p)
    (h eps : ℝ) (a : Fin p ⊕ Fin p → ℝ) (t : ℝ) : ℝ :=
    ∑ mask : Cube n, maskMass t mask *
      ∫ wz, logistic h (signed (dropout eps t mask (fun i => ξ i wz.1) (Z wz.2))) a ∂(μ.prod ν)

lemma paths_meet {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
    (μ : Measure Ω) (ν : Measure Ω') (ξ : Fin n → Ω → Vec p) (Z : Ω' → Vec p)
    (h eps : ℝ) (heps : 0 ≤ eps) (a : Fin p ⊕ Fin p → ℝ) :
    dropoutExpectation μ ν ξ Z h eps a 0 = slepianExpectation μ ν (total ξ) Z h a (seedTime eps) := by
  classical
  unfold dropoutExpectation slepianExpectation
  simp_rw [maskMass_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ => true)]
  simp only [Finset.mem_univ, if_true, dropout_zero eps heps, total]

lemma dropoutEndpoint {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
    (μ : Measure Ω) (ν : Measure Ω') (ξ : Fin n → Ω → Vec p) (Z : Ω' → Vec p)
    (h eps : ℝ) (heps : 0 ≤ eps) (a : Fin p ⊕ Fin p → ℝ) :
    dropoutExpectation μ ν ξ Z h eps a 1 = slepianExpectation μ ν (total ξ) Z h a 1 := by
  classical
  unfold dropoutExpectation slepianExpectation
  simp_rw [maskMass_one, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ => false)]
  simp only [Finset.mem_univ, if_true, dropout_one eps heps, slepian_one]

end Paths

section GaussianIntegrationByParts

/-- Unnormalized standard Gaussian density. -/
def gaussianKernel (x : ℝ) : ℝ := Real.exp (-(x^2)/2)

lemma gaussianKernel_pos (x : ℝ) : 0 < gaussianKernel x := Real.exp_pos _

lemma gaussianKernel_deriv (x : ℝ) : HasDerivAt gaussianKernel (-x*gaussianKernel x) x := by
  unfold gaussianKernel
  convert (((hasDerivAt_id x).pow 2).neg.div_const 2).exp using 1
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
  ring

lemma gaussianKernel_integrable : Integrable gaussianKernel := by
  have h := integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)
  convert h using 1
  funext x
  unfold gaussianKernel
  congr 1
  ring

lemma gaussianKernel_mul_integrable : Integrable (fun x => x*gaussianKernel x) := by
  have h := integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
  convert h using 1
  funext x
  unfold gaussianKernel
  congr 2
  ring

/-- The first Gaussian integration-by-parts identity, used in Appendices B,
C, G and H. Integrability assumptions are those of the ordinary real-line
integration-by-parts theorem. -/
lemma gaussian_ibp_kernel {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : Integrable (fun x => f x * gaussianKernel x))
    (h1 : Integrable (fun x => f' x * gaussianKernel x))
    (h2 : Integrable (fun x => x * f x * gaussianKernel x)) :
    (∫ x, f' x * gaussianKernel x) = ∫ x, x * f x * gaussianKernel x := by
  have h2' : Integrable (f * fun x => -x * gaussianKernel x) := by
    have heq : (f * fun x => -x * gaussianKernel x) = fun x => -(x * f x * gaussianKernel x) := by
      funext x; simp [Pi.mul_apply]; ring
    rw [heq]
    exact h2.neg
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable hf gaussianKernel_deriv h2' h1 h0
  have heq : (fun x => f x * (-x*gaussianKernel x)) = fun x => -(x * f x * gaussianKernel x) := by
    funext x; ring
  rw [heq, integral_neg] at he
  linarith

/-- A bounded differentiable test with bounded derivative satisfies the
integrability conditions in the standard Gaussian identity. -/
lemma gaussian_ibp_bounded {f f' : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hM : 0 ≤ M) (h0 : ∀ x, |f x| ≤ M) (h1 : ∀ x, |f' x| ≤ M) :
    (∫ x, f' x * gaussianKernel x) = ∫ x, x * f x * gaussianKernel x := by
  have hm : Measurable f := (show Differentiable ℝ f from fun x => (hf x).differentiableAt).continuous.measurable
  have hm' : Measurable f' := by
    have heq : f' = deriv f := funext fun x => (hf x).deriv.symm
    rw [heq]
    exact measurable_deriv f
  have hk : Measurable gaussianKernel := (show Differentiable ℝ gaussianKernel from fun x => (gaussianKernel_deriv x).differentiableAt).continuous.measurable
  have hK := gaussianKernel_integrable.const_mul M
  have hKx := gaussianKernel_mul_integrable.norm.const_mul M
  apply gaussian_ibp_kernel hf
  · refine hK.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos x)]
    exact mul_le_mul_of_nonneg_right (h0 x) (gaussianKernel_pos x).le
  · refine hK.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos x)]
    exact mul_le_mul_of_nonneg_right (h1 x) (gaussianKernel_pos x).le
  · refine hKx.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gaussianKernel_pos x), abs_mul, abs_of_pos (gaussianKernel_pos x)]
    have h := mul_le_mul_of_nonneg_left (h0 x) (abs_nonneg x)
    calc
      _ ≤ (|x| * M)*gaussianKernel x := mul_le_mul_of_nonneg_right h (gaussianKernel_pos x).le
      _ = _ := by ring

end GaussianIntegrationByParts

section FinalRates

/-- The definition (16). -/
def kappa (p : ℕ) (w g : ℝ) : ℝ := min (Real.sqrt (dimensionLog p)) (1 + max w g)

lemma kappa_ge_one {p : ℕ} (hp : 0 < p) {w g : ℝ} (hg : 0 ≤ g) : 1 ≤ kappa p w g := by
  apply le_min
  · exact (Real.le_sqrt (by norm_num) (by linarith [dimensionLog_ge_one hp])).2 (by linarith [dimensionLog_ge_one hp])
  · linarith [le_max_right w g]

/-- The width substitution at the end of Section 2.4. The premise hw is
precisely the expected-maximum comparison from Lemma C.2. -/
lemma kappa_width_comparison {p : ℕ} {w g d C : ℝ} (hg : standardWidth ≤ g)
    (hd : d * dimensionLog p ≤ 1) (hC : 0 ≤ C)
    (hw : w ≤ C*(g+d*dimensionLog p)) :
    kappa p w g ≤ (1+C+(1+C)/standardWidth)*g := by
  have h0 := standardWidth_pos
  have h1 : 0 < g := h0.trans_le hg
  have hh : 1 ≤ g/standardWidth := (le_div_iff₀ h0).mpr (by simpa using hg)
  have hw' : w ≤ C*(g+1) := hw.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  have hdiv : 1+C ≤ (1+C)/standardWidth*g := by
    have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+C by linarith)
    rw [show (1+C)*(g/standardWidth) = (1+C)/standardWidth*g by ring] at this
    linarith
  apply (min_le_right _ _).trans
  have hmax : max w g ≤ (1+C+(1+C)/standardWidth)*g - 1 := by
    apply max_le
    · nlinarith
    · nlinarith
  linarith

/-- Extending the estimate from the nontrivial regime to all envelopes,
using ρ ≤ 1 and the universal lower bound on the Gaussian width. -/
lemma truncate_intrinsic_rate {rho d L g c C : ℝ}
    (hr : rho ≤ 1) (hd : 0 ≤ d) (hL : 1 ≤ L) (hg : standardWidth ≤ g)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hsmall : d*L ≤ c → rho ≤ C*(d*g*L)) :
    rho ≤ (1+C+(c*standardWidth)⁻¹)*min 1 (d*g*L) := by
  have hwidth := standardWidth_pos
  have hg' : 0 < g := hwidth.trans_le hg
  have hL' : 0 < L := by linarith
  have hpos : 0 < c*standardWidth := mul_pos hc hwidth
  have hrate : 0 ≤ d*g*L := by positivity
  have hconst : 1 ≤ 1+C+(c*standardWidth)⁻¹ := by linarith [inv_pos.mpr hpos]
  have hconstC : C ≤ 1+C+(c*standardWidth)⁻¹ := by linarith [inv_pos.mpr hpos]
  by_cases h : d*g*L ≤ 1
  · rw [min_eq_right h]
    by_cases hs : d*L ≤ c
    · exact (hsmall hs).trans (mul_le_mul_of_nonneg_right hconstC hrate)
    · have hr' : c*standardWidth ≤ d*g*L := by
        calc
          _ ≤ (d*L)*g := mul_le_mul (le_of_not_ge hs) hg hwidth.le (by positivity)
          _ = _ := by ring
      have hc' := mul_le_mul_of_nonneg_left hr' (inv_nonneg.mpr hpos.le)
      rw [inv_mul_cancel₀ hpos.ne'] at hc'
      have hC' : (c*standardWidth)⁻¹ ≤ 1+C+(c*standardWidth)⁻¹ := by linarith
      exact hr.trans (hc'.trans (mul_le_mul_of_nonneg_right hC' hrate))
  · rw [min_eq_left (le_of_not_ge h), mul_one]
    exact hr.trans hconst

/-- The dimension-only conclusion (4) follows from (3) and the
Gaussian expected-maximum bound. -/
lemma dimension_rate {rho d g L C : ℝ} (hd : 0 ≤ d) (hL : 1 ≤ L) (hg : g ≤ 2*Real.sqrt L)
    (hC : 0 ≤ C) (hr : rho ≤ C*min 1 (d*g*L)) :
    rho ≤ (2*C)*min 1 (d*L^(3/2:ℝ)) := by
  have hL0 : 0 ≤ L := by linarith
  have heq : L^(3/2:ℝ) = Real.sqrt L*L := by
    rw [show (3/2 : ℝ) = 1/2+1 by ring, Real.rpow_add (by linarith : 0<L), Real.rpow_one, Real.sqrt_eq_rpow]
  have hrate : d*g*L ≤ 2*(d*L^(3/2:ℝ)) := by
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hg hd
    have h := mul_le_mul_of_nonneg_right hh hL0
    linarith
  have hmin : min 1 (d*g*L) ≤ 2 * min 1 (d*L^(3/2:ℝ)) := by
    by_cases hb : d*L^(3/2:ℝ) ≤ 1
    · rw [min_eq_right hb]
      exact (min_le_right _ _).trans hrate
    · rw [min_eq_left (le_of_not_ge hb)]
      exact (min_le_left _ _).trans (by norm_num)
  exact hr.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hmin hC)

end FinalRates

section SupportReduction

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {n p : ℕ} {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ξ : Fin n → Ω → Vec p} {Z : Ω' → Vec p} {δ : ℝ}

lemma total_coord_memLp (H : BoundedSetup μ ν ξ Z δ) (j : Fin p) :
    MemLp (fun ω => total ξ ω j) 2 μ := by
  have h := memLp_finset_sum Finset.univ (fun i _ => summand_coord_memLp H i j 2)
  simpa [total, Finset.sum_apply] using h

/-- The quadratic form of the covariance equals the variance of the linear
contrast. -/
lemma variance_contrast_covariance (H : BoundedSetup μ ν ξ Z δ) (u : Vec p) :
    variance (fun ω => contrast u (total ξ ω)) μ =
      ∑ j, ∑ k, u j * u k * covMatrix μ (total ξ) j k := by
  let X := fun j ω => u j * total ξ ω j
  let Y := fun ω => contrast u (total ξ ω)
  have hX (j : Fin p) : MemLp (X j) 2 μ := (total_coord_memLp H j).const_mul _
  have heq : Y = ∑ j, X j := by funext ω; simp [Y, X, contrast, Finset.sum_apply]
  have hY : MemLp Y 2 μ := by rw [heq]; exact memLp_finset_sum' _ (fun j _ => hX j)
  rw [← covariance_self hY.aemeasurable, heq, covariance_sum_sum hX hX]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold X covMatrix
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- A zero-variance contrast vanishes for every summand almost surely.
Applying this to a finite basis of the covariance nullspace is exactly
the support reduction in Section 2.1. -/
lemma null_contrast_summands (H : BoundedSetup μ ν ξ Z δ) (u : Vec p)
    (h : ∑ j, ∑ k, u j * u k * covMatrix μ (total ξ) j k = 0) :
    ∀ i, ∀ᵐ ω ∂μ, contrast u (ξ i ω) = 0 := by
  have hv := (variance_contrast_covariance H u).trans h
  rw [summed_contrast_variance H u] at hv
  intro i
  have hnonneg (k : Fin n) : 0 ≤ ∫ ω, (contrast u (ξ k ω))^2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
  have hi : (∫ ω, (contrast u (ξ i ω))^2 ∂μ) = 0 := by
    apply le_antisymm _ (hnonneg i)
    rw [← hv]
    exact Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ i)
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (contrast u (ξ i ω)))
    (summand_contrast_memLp H i u 2).integrable_sq).mp hi
  filter_upwards [hz] with ω hω
  exact eq_zero_of_pow_eq_zero hω

/-- Simultaneous null contrasts for a finite family, in particular a finite
basis of the covariance nullspace. -/
lemma null_contrast_basis {r : ℕ} (H : BoundedSetup μ ν ξ Z δ) (basis : Fin r → Vec p)
    (h : ∀ l, ∑ j, ∑ k, basis l j * basis l k * covMatrix μ (total ξ) j k = 0) :
    ∀ i, ∀ᵐ ω ∂μ, ∀ l, contrast (basis l) (ξ i ω) = 0 := by
  intro i
  exact ae_all_iff.mpr (fun l => null_contrast_summands H (basis l) (h l) i)

/-- The covariance is positive semidefinite without requiring a positive
minimum eigenvalue. -/
lemma covariance_posSemidef (H : BoundedSetup μ ν ξ Z δ) :
    (covMatrix μ (total ξ)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext j k
    simp [covMatrix, Matrix.conjTranspose_apply, covariance_comm]
  · intro u
    have h := variance_nonneg (fun w => contrast u (total ξ w)) μ
    rw [variance_contrast_covariance H u] at h
    simp only [Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, mul_assoc]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- A square factor of the covariance exists even in the singular case.
Restricting its domain to the positive eigenspace gives the support factor
used in Section 2.1. -/
lemma covariance_square_factor (H : BoundedSetup μ ν ξ Z δ) :
    ∃ Gamma : Matrix (Fin p) (Fin p) ℝ, covMatrix μ (total ξ) = Gamma * Gamma.transpose := by
  obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (covariance_posSemidef H)
  refine ⟨B.transpose, ?_⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB

/-- Unit marginal variances give unit Euclidean face normals in support
coordinates, regardless of the number of columns in the factor. -/
lemma support_rows_unit {r : ℕ} (H : BoundedSetup μ ν ξ Z δ)
    (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (hfactor : covMatrix μ (total ξ) = Gamma * Gamma.transpose) (j : Fin p) :
    ∑ k, (Gamma j k)^2 = 1 := by
  have hd := H.unit_variance j
  rw [hfactor, Matrix.mul_apply] at hd
  simpa [pow_two, Matrix.transpose_apply] using hd

/-- Every point in support coordinates has the same signed face
projections as its image in the original coordinates. -/
lemma support_rectangle {r : ℕ} (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (x : Vec r) (l u : Vec p) :
    Gamma.mulVec x ∈ closedBox l u ↔
      (∀ j, ∑ k, Gamma j k * x k ≤ u j) ∧ (∀ j, -(∑ k, Gamma j k*x k) ≤ -l j) := by
  rw [mem_box_iff_faces]
  constructor
  · intro h
    exact ⟨fun j => h (Sum.inl j), fun j => h (Sum.inr j)⟩
  · intro h j
    cases j with
    | inl j => exact h.1 j
    | inr j => exact h.2 j

end SupportReduction


section EntropyFixedPoint

variable {J : Type*} [Fintype J]

/-- A contraction estimate for the translate of the regularized entropy
perturbation map. The constant 1/3 is the bound used in Appendix H, Step 4. -/
lemma translate_contracting (v : (J → ℝ) → (J → ℝ))
    (hv : LipschitzWith (1/3 : ℝ≥0) v) (x : J → ℝ) :
    ContractingWith (1/3 : ℝ≥0) (fun y => x + v y) := by
  refine ⟨by norm_num, ?_⟩
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro y z
  rw [dist_add_left]
  exact hv.dist_le_mul y z

/-- The unique displaced point y = x + v(y). -/
def displaced (v : (J → ℝ) → (J → ℝ)) (hv : LipschitzWith (1/3 : ℝ≥0) v)
    (x : J → ℝ) : J → ℝ :=
  ContractingWith.fixedPoint (fun y => x + v y) (translate_contracting v hv x)

lemma displaced_eq (v : (J → ℝ) → (J → ℝ)) (hv : LipschitzWith (1/3 : ℝ≥0) v) (x : J → ℝ) :
    displaced v hv x = x + v (displaced v hv x) := by
  exact (translate_contracting v hv x).fixedPoint_isFixedPt.symm

lemma displaced_unique (v : (J → ℝ) → (J → ℝ)) (hv : LipschitzWith (1/3 : ℝ≥0) v)
    (x y : J → ℝ) (hy : y = x + v y) : y = displaced v hv x :=
  (translate_contracting v hv x).fixedPoint_unique hy.symm

/-- Difference bound for the implicit displacement at two base points. -/
lemma displaced_lipschitz (v : (J → ℝ) → (J → ℝ)) (hv : LipschitzWith (1/3 : ℝ≥0) v)
    (x x' : J → ℝ) : ‖displaced v hv x - displaced v hv x'‖ ≤ (3/2) * ‖x-x'‖ := by
  have h := (translate_contracting v hv x).fixedPoint_lipschitz_in_map (translate_contracting v hv x')
    (C := dist x x') (fun y => by rw [dist_add_right])
  change dist (displaced v hv x) (displaced v hv x') ≤ _ at h
  simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  convert h using 1 <;> ring

/-- The common random shift in Step 6 moves each displaced coordinate by
between one half and three halves of the original shift. -/
lemma displaced_common_shift (v : (J → ℝ) → (J → ℝ)) (hv : LipschitzWith (1/3 : ℝ≥0) v)
    (x : J → ℝ) {s s' : ℝ} (hss : s ≤ s') (j : J) :
    (s'-s)/2 ≤ displaced v hv (fun k => x k-s) j - displaced v hv (fun k => x k-s') j ∧
    displaced v hv (fun k => x k-s) j - displaced v hv (fun k => x k-s') j ≤ 3*(s'-s)/2 := by
  let X := fun k => x k-s
  let X' := fun k => x k-s'
  let Y := displaced v hv X
  let Y' := displaced v hv X'
  have hXX : ‖X-X'‖ ≤ s'-s := by
    apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr hss)).2
    intro k
    change |x k - s - (x k-s')| ≤ s'-s
    rw [show x k - s - (x k-s') = s'-s by ring, abs_of_nonneg (sub_nonneg.mpr hss)]
  have hYY : ‖Y-Y'‖ ≤ 3/2*(s'-s) :=
    (displaced_lipschitz v hv X X').trans (mul_le_mul_of_nonneg_left hXX (by norm_num))
  have hvY : ‖v Y - v Y'‖ ≤ (s'-s)/2 := by
    have hh := hv.norm_sub_le Y Y'
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hh
    linarith [hh, hYY]
  have hj : |v Y j - v Y' j| ≤ (s'-s)/2 := (norm_le_pi_norm (v Y-v Y') j).trans hvY
  have he := congrFun (displaced_eq v hv X) j
  have he' := congrFun (displaced_eq v hv X') j
  change Y j = x j-s+v Y j at he
  change Y' j = x j-s'+v Y' j at he'
  change (s'-s)/2 ≤ Y j - Y' j ∧ Y j - Y' j ≤ 3*(s'-s)/2
  exact ⟨by linarith [(abs_le.mp hj).1], by linarith [(abs_le.mp hj).2]⟩

end EntropyFixedPoint

section HermiteIdentities

/-- Integrability of polynomially weighted bounded functions against the
standard Gaussian density. -/
lemma gaussian_poly_integrable {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (k : ℕ) : Integrable (fun x => x^k * f x * gaussianKernel x) := by
  have hk := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num) (s := (k:ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))
  have hK : Integrable (fun x => x^k * gaussianKernel x) := by
    convert hk using 1
    funext x
    rw [Real.rpow_natCast]
    unfold gaussianKernel
    congr 2
    ring
  have hm : Measurable gaussianKernel := by unfold gaussianKernel; fun_prop
  refine (hK.norm.const_mul M).mono' (by fun_prop : AEStronglyMeasurable (fun x => x^k*f x*gaussianKernel x) volume) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernel_pos x)]
  calc
    _ ≤ (|x^k| * M)*gaussianKernel x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)) (gaussianKernel_pos x).le
    _ = _ := by ring

/-- Two consecutive Gaussian integrations by parts, producing the second
Hermite polynomial, as in Proposition 1 and Lemma G.2. -/
lemma gaussian_ibp_second {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h0 : ∀ k : ℕ, Integrable (fun x => x^k*f x*gaussianKernel x))
    (h1 : ∀ k : ℕ, Integrable (fun x => x^k*f₁ x*gaussianKernel x))
    (h2 : Integrable (fun x => f₂ x*gaussianKernel x)) :
    (∫ x, f₂ x*gaussianKernel x) = ∫ x, (x^2-1)*f x*gaussianKernel x := by
  have h00 : Integrable (fun x => f x*gaussianKernel x) := by simpa using h0 0
  have h01 : Integrable (fun x => x*f x*gaussianKernel x) := by simpa using h0 1
  have h10 : Integrable (fun x => f₁ x*gaussianKernel x) := by simpa using h1 0
  have h11 : Integrable (fun x => x*f₁ x*gaussianKernel x) := by simpa using h1 1
  have he := gaussian_ibp_kernel hf₁ h10 h2 h11
  have hg (x : ℝ) : HasDerivAt (fun x => x*f x) (f x+x*f₁ x) x := by
    simpa using (hasDerivAt_id x).mul (hf x)
  have hg₀ : Integrable (fun x => (x*f x)*gaussianKernel x) := h01
  have hg₁ : Integrable (fun x => (f x+x*f₁ x)*gaussianKernel x) := by
    simpa [add_mul] using h00.add h11
  have hg₂ : Integrable (fun x => x*(x*f x)*gaussianKernel x) := by
    simpa [pow_two, mul_assoc] using h0 2
  have hgE := gaussian_ibp_kernel hg hg₀ hg₁ hg₂
  simp only [add_mul] at hgE
  rw [integral_add h00 h11] at hgE
  have heq : (fun x => (x^2-1)*f x*gaussianKernel x) =
      fun x => x*(x*f x)*gaussianKernel x - f x*gaussianKernel x := by
    funext x; ring
  rw [heq, integral_sub hg₂ h00]
  linarith

end HermiteIdentities

section ExponentialThresholds

lemma expMeasure_real_tail {u : ℝ} (hu : 0 ≤ u) :
    (expMeasure 1).real (Set.Ioi u) = Real.exp (-u) := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one, if_pos hu]
  simp

lemma expMeasure_positive : ∀ᵐ w ∂expMeasure 1, 0 < w := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h := cdf_expMeasure_eq zero_lt_one 0
  rw [cdf_eq_real] at h
  simp only [le_refl, if_true, mul_zero, neg_zero, Real.exp_zero, sub_self] at h
  rw [ae_iff]
  rw [show {a : ℝ | ¬ 0 < a} = Set.Iic 0 by ext a; simp]
  exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top _ _)

/-- Conditional race probability for a fixed positive baseline exponential.
This is the product of the exponential survival probabilities in (13). -/
lemma conditional_exponential_race {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ)
    (w : ℝ) (hw : 0 ≤ w) :
    (Measure.pi (fun _ : J => expMeasure 1)).real
      (Set.pi Set.univ (fun j => Set.Ioi (w*Real.exp ((x j-a j)/h)))) =
      ∏ j, Real.exp (-w*Real.exp ((x j-a j)/h)) := by
  haveI : ∀ j : J, IsProbabilityMeasure ((fun _ : J => expMeasure 1) j) := fun _ => isProbabilityMeasure_expMeasure zero_lt_one
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  simpa only [measureReal_def, neg_mul] using (expMeasure_real_tail (mul_nonneg hw (Real.exp_pos ((x j-a j)/h)).le))

/-- The random threshold representation (13), in its conditional-integral
form. The independent exponential baseline has rate one. -/
lemma exponential_race_probability {J : Type*} [Fintype J] (h : ℝ) (x a : J → ℝ) :
    (∫ w, (Measure.pi (fun _ : J => expMeasure 1)).real
      (Set.pi Set.univ (fun j => Set.Ioi (w*Real.exp ((x j-a j)/h)))) ∂expMeasure 1) =
      logistic h x a := by
  have heq : (fun w => (Measure.pi (fun _ : J => expMeasure 1)).real
      (Set.pi Set.univ (fun j => Set.Ioi (w*Real.exp ((x j-a j)/h))))) =ᵐ[expMeasure 1]
      fun w => ∏ j, Real.exp (-w*Real.exp ((x j-a j)/h)) := by
    filter_upwards [expMeasure_positive] with w hw
    exact conditional_exponential_race h x a w hw.le
  rw [integral_congr_ae heq]
  rw [show expMeasure 1 = volume.withDensity (exponentialPDF 1) from rfl,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (exponentialPDF 1) from (measurable_exponentialPDFReal 1).ennreal_ofReal)
      (Eventually.of_forall fun w => by rw [exponentialPDF_eq]; exact ENNReal.ofReal_lt_top)]
  have hpdf (w : ℝ) : (exponentialPDF 1 w).toReal = if 0 ≤ w then 1*Real.exp (-(1*w)) else 0 := by
    rw [exponentialPDF_eq, ENNReal.toReal_ofReal]
    split_ifs <;> positivity
  simp_rw [hpdf, smul_eq_mul]
  have hfun : (fun w : ℝ => (if 0 ≤ w then 1*Real.exp (-(1*w)) else 0) *
      ∏ j, Real.exp (-w*Real.exp ((x j-a j)/h))) =
      (Set.Ici 0).indicator (fun w => Real.exp (-w) * ∏ j, Real.exp (-w*Real.exp ((x j-a j)/h))) := by
    funext w
    by_cases hw : 0 ≤ w <;> simp [hw]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  exact exponential_race_integral h x a

/-- The two-exponential ratio calculation used in Appendix A. -/
lemma exponential_ratio_tail (s : ℝ) :
    ((expMeasure 1).prod (expMeasure 1)).real {w : ℝ × ℝ | w.1 * Real.exp s < w.2} =
      1/(1+Real.exp s) := by
  haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let A : Set (ℝ × ℝ) := {w | w.1 * Real.exp s < w.2}
  have hA : MeasurableSet A := measurableSet_lt (measurable_fst.mul_const _) measurable_snd
  rw [show {w : ℝ × ℝ | w.1 * Real.exp s < w.2} = A from rfl, measureReal_def, Measure.prod_apply hA]
  have heq : (fun w => expMeasure 1 (Prod.mk w ⁻¹' A)) =ᵐ[expMeasure 1]
      fun w => ENNReal.ofReal (Real.exp (-w * Real.exp s)) := by
    filter_upwards [expMeasure_positive] with w hw
    change expMeasure 1 (Set.Ioi (w * Real.exp s)) = _
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1
    simpa [measureReal_def, neg_mul] using expMeasure_real_tail (mul_nonneg hw.le (Real.exp_pos s).le)
  rw [lintegral_congr_ae heq, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (by fun_prop)]
  have h := exponential_race_probability (J := Unit) 1 (fun _ => s) (fun _ => 0)
  have h' : (∫ w, Real.exp (-w*Real.exp s) ∂expMeasure 1) = logistic 1 (fun _ : Unit => s) (fun _ => 0) := by
    rw [← h]
    apply integral_congr_ae
    filter_upwards [expMeasure_positive] with w hw
    rw [conditional_exponential_race 1 (fun _ : Unit => s) (fun _ => 0) w hw.le]
    simp
  rw [h']
  simp [logistic, one_div]

/-- Integration of the union-bound tail in Appendix A. -/
lemma exponential_tail_integral {m : ℝ} (hm : 1 ≤ m) :
    (∫ s : ℝ in Set.Ioi 0, min 1 (2*m*Real.exp (-s))) = Real.log (2*m)+1 := by
  let a := Real.log (2*m)
  have hm' : 0 < 2*m := by linarith
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  have he : Real.exp a = 2*m := Real.exp_log hm'
  have hsplit : Set.Ioi (0:ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h; by_cases hx : x ≤ a
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr (lt_of_not_ge hx)
    · rintro (h|h)
      · exact h.1
      · exact ha.trans_lt h
  have hm1 (x : ℝ) (hx : x ∈ Set.Ioc 0 a) : min 1 (2*m*Real.exp (-x)) = 1 := by
    apply min_eq_left
    rw [← he, ← Real.exp_add]
    exact Real.one_le_exp (by linarith [hx.2])
  have hm2 (x : ℝ) (hx : x ∈ Set.Ioi a) : min 1 (2*m*Real.exp (-x)) = 2*m*Real.exp (-x) := by
    apply min_eq_right
    rw [← he, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith [show a < x from hx])
  have hi1 : IntegrableOn (fun x => min 1 (2*m*Real.exp (-x))) (Set.Ioc 0 a) := by
    apply (integrableOn_const (C := (1:ℝ)) (measure_Ioc_lt_top.ne)).congr_fun _ measurableSet_Ioc
    intro x hx; exact (hm1 x hx).symm
  have hi2 : IntegrableOn (fun x => min 1 (2*m*Real.exp (-x))) (Set.Ioi a) := by
    have hbase : IntegrableOn (fun x => 2*m*Real.exp (-x)) (Set.Ioi a) := by
      simpa using (exp_neg_integrableOn_Ioi a (by norm_num : (0:ℝ)<1)).const_mul (2*m)
    exact hbase.congr_fun (fun x hx => (hm2 x hx).symm) measurableSet_Ioi
  rw [hsplit, setIntegral_union (by exact Set.disjoint_left.mpr (fun x hx1 hx2 => (not_lt_of_ge hx1.2) hx2)) measurableSet_Ioi hi1 hi2]
  rw [setIntegral_congr_fun measurableSet_Ioc hm1, setIntegral_congr_fun measurableSet_Ioi hm2,
    setIntegral_const, integral_const_mul, integral_exp_neg_Ioi]
  rw [Real.volume_real_Ioc]
  simp only [smul_eq_mul, sub_zero, mul_one, max_eq_left ha, Real.exp_neg, he]
  field_simp
  ring

end ExponentialThresholds

section Chaining

variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]

/-- Admissible finite chains in Appendix C.2. For a finite index set, one
may take every level equal to the full set beyond a sufficiently large
level. -/
structure AdmissibleChain (J : Type*) [Fintype J] where
  level : ℕ → Finset J
  nonempty : ∀ k, (level k).Nonempty
  card_zero : (level 0).card = 1
  card_bound : ∀ k, (level k).card ≤ 2^(2^k)
  eventually_full : ∃ N, ∀ k ≥ N, level k = Finset.univ

def chainCost (alpha : ℝ) (d : J → J → ℝ) (T : AdmissibleChain J) : ℝ :=
    finiteMax (fun j => ∑' k : ℕ, (2:ℝ)^((k:ℝ)/alpha) *
      (T.level k).inf' (T.nonempty k) (d j))

def chainingFunctional (alpha : ℝ) (d : J → J → ℝ) : ℝ :=
    ⨅ T : AdmissibleChain J, chainCost alpha d T

def discreteDistance (d : ℝ) (j k : J) : ℝ := if j = k then 0 else d

lemma chainCost_nonneg (alpha : ℝ) (d : J → J → ℝ) (hd : ∀ j k, 0 ≤ d j k)
    (T : AdmissibleChain J) : 0 ≤ chainCost alpha d T := by
  obtain ⟨j, hj⟩ := exists_finiteMax (fun j => ∑' k : ℕ, (2:ℝ)^((k:ℝ)/alpha) *
      (T.level k).inf' (T.nonempty k) (d j))
  unfold chainCost
  rw [← hj]
  apply tsum_nonneg
  intro k
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Finset.le_inf' _ _ (fun i _ => hd j i))

/-- The explicit chain with singleton early levels from Appendix C.2. -/
def singletonChain (base : J) (N : ℕ) (hN : 0 < N) (hc : Fintype.card J ≤ 2^(2^N)) : AdmissibleChain J where
  level := fun k => if k < N then {base} else Finset.univ
  nonempty := by intro k; split_ifs <;> simp
  card_zero := by simp [hN]
  card_bound := by
    intro k
    split_ifs with h
    · simp
      exact Nat.one_le_two_pow
    · simpa using hc.trans (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.pow_le_pow_right (by omega : 0 < 2) (le_of_not_gt h)))
  eventually_full := ⟨N, fun k hk => by simp [not_lt.mpr hk]⟩

lemma discrete_chain_bound (delta : ℝ) (hd : 0 ≤ delta) (base : J) (N : ℕ)
    (hN : 0 < N) (hc : Fintype.card J ≤ 2^(2^N)) :
    chainingFunctional 1 (discreteDistance delta : J → J → ℝ) ≤ delta * (2:ℝ)^N := by
  classical
  let d : J → J → ℝ := discreteDistance delta
  let T := singletonChain base N hN hc
  have hnon (j k : J) : 0 ≤ d j k := by by_cases hj : j=k <;> simp [d, discreteDistance, hj, hd]
  have hbdd : BddBelow (Set.range (chainCost 1 d : AdmissibleChain J → ℝ)) :=
    ⟨0, fun _ ⟨T, hT⟩ => hT ▸ chainCost_nonneg _ _ hnon T⟩
  apply (ciInf_le hbdd T).trans
  unfold chainCost
  apply finiteMax_le
  intro j
  let f := fun k : ℕ => (2:ℝ)^((k:ℝ)/1) * (T.level k).inf' (T.nonempty k) (d j)
  have hzero (k : ℕ) (hk : N ≤ k) : f k = 0 := by
    have hlevel : T.level k = Finset.univ := by simp [T, singletonChain, not_lt.mpr hk]
    have hle : (T.level k).inf' (T.nonempty k) (d j) ≤ 0 := by
      have hj : j ∈ T.level k := hlevel ▸ Finset.mem_univ j
      simpa [d, discreteDistance] using Finset.inf'_le (d j) hj
    have hn : 0 ≤ (T.level k).inf' (T.nonempty k) (d j) := Finset.le_inf' _ _ (fun i _ => hnon j i)
    have heq := le_antisymm hle hn
    simp [f, heq]
  have hsum : ∑' k, f k = ∑ k ∈ Finset.range N, f k := tsum_eq_sum (fun k hk => hzero k (Nat.le_of_not_gt (by simpa using hk)))
  change ∑' k, f k ≤ _
  rw [hsum]
  have hbound (k : ℕ) (hk : k ∈ Finset.range N) : f k ≤ (2:ℝ)^k * delta := by
    have hlevel : T.level k = {base} := by simp [T, singletonChain, Finset.mem_range.mp hk]
    have hle : (T.level k).inf' (T.nonempty k) (d j) ≤ delta := by
      have hb : base ∈ T.level k := hlevel ▸ Finset.mem_singleton_self _
      exact (Finset.inf'_le (d j) hb).trans (by by_cases he : j=base <;> simp [d, discreteDistance, he, hd])
    simp only [f, div_one, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hgeom (k : ℕ) : (∑ i ∈ Finset.range k, (2:ℝ)^i) ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  calc
    _ ≤ ∑ k ∈ Finset.range N, (2:ℝ)^k*delta := Finset.sum_le_sum hbound
    _ = (∑ k ∈ Finset.range N, (2:ℝ)^k)*delta := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by rw [mul_comm delta]; exact mul_le_mul_of_nonneg_right (hgeom N) hd

/-- The logarithmic estimate of the discrete chaining functional in
Appendix C.2, with the explicit minimal admissible level. -/
lemma discrete_chain_log_bound (delta : ℝ) (hd : 0 ≤ delta) (base : J)
    (hc : 3 ≤ Fintype.card J) :
    chainingFunctional 1 (discreteDistance delta : J → J → ℝ) ≤
      (2 / Real.log 2) * delta * Real.log (Fintype.card J : ℝ) := by
  classical
  have hex : ∃ k : ℕ, Fintype.card J ≤ 2^(2^k) := by
    let N := Fintype.card J
    exact ⟨N, N.lt_two_pow_self.le.trans (2^N).lt_two_pow_self.le⟩
  let k := Nat.find hex
  have hspec : Fintype.card J ≤ 2^(2^k) := Nat.find_spec hex
  have hk : 0 < k := by
    by_contra! h
    have heq : k = 0 := by omega
    rw [heq] at hspec
    norm_num at hspec
    omega
  have hprev : 2^(2^(k-1)) < Fintype.card J := by
    exact lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
  have hprevR : (2:ℝ)^((2:ℕ)^(k-1)) < (Fintype.card J : ℝ) := by exact_mod_cast hprev
  have hlog := Real.log_lt_log (by positivity : 0 < (2:ℝ)^((2:ℕ)^(k-1))) hprevR
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk2 : (2:ℝ)^k = 2*(2:ℝ)^(k-1) := by rw [← pow_succ']; congr 1; omega
  have hpow : (2:ℝ)^k ≤ 2 * Real.log (Fintype.card J : ℝ) / Real.log 2 := by
    rw [hk2]
    apply (le_div_iff₀ hlog2).2
    linarith
  calc
    _ ≤ delta * (2:ℝ)^k := discrete_chain_bound delta hd base k hk hspec
    _ ≤ delta * (2 * Real.log (Fintype.card J : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_left hpow hd
    _ = _ := by ring

/-- Semimetrics used in the mixed-tail chaining theorem. -/
def IsSemimetric (d : J → J → ℝ) : Prop :=
  (∀ j k, 0 ≤ d j k) ∧ (∀ j, d j j = 0) ∧
    (∀ j k, d j k = d k j) ∧ (∀ i j k, d i k ≤ d i j + d j k)

def processWidth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : J → Ω → ℝ) : ℝ :=
  ∫ w, finiteMax (fun j => |X j w|) ∂μ

def gaussianDistance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : J → Ω → ℝ) (s t : J) : ℝ :=
  Real.sqrt (∫ w, (Y s w-Y t w)^2 ∂μ)

/-- Dirksen [21], Theorem 3.5 (moment order 1), for finite mixed-tail
processes with a zero base point. The absolute factor 2 in the increment
threshold is absorbed into the universal constant by homogeneity. -/
axiom dirksen_mixed_tail_finite : ∃ C : ℝ, 0 < C ∧
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Type*} [Fintype T] [Nonempty T]
    (X : T → Ω → ℝ) (base : T) (d1 d2 : T → T → ℝ),
    (∀ j, Integrable (X j) μ) → (∀ᵐ w ∂μ, X base w = 0) →
    IsSemimetric d1 → IsSemimetric d2 →
    (∀ s t u, 0 < u → μ.real {w | 2*(Real.sqrt u*d2 s t + u*d1 s t) < |X s w-X t w|} ≤ 2*Real.exp (-u)) →
    processWidth μ X ≤ C*(chainingFunctional 2 d2 + chainingFunctional 1 d1) +
      2*finiteMax (fun j => ∫ w, |X j w| ∂μ)

/-- Gaussian majorizing-measure theorem in the finite case, as recalled
in Dirksen [21, Remark 3.3(i)]. The canonical semimetric permits zero
variance contrasts. -/
axiom gaussian_majorizing_measure_finite : ∃ C : ℝ, 0 < C ∧
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Type*} [Fintype T] [Nonempty T]
    (Y : T → Ω → ℝ) (base : T),
    (∀ j, Measurable (Y j)) → IsGaussian (Measure.map (fun w j => Y j w) μ) →
    (∀ j, ∫ w, Y j w ∂μ = 0) → (∀ᵐ w ∂μ, Y base w = 0) →
    chainingFunctional 2 (gaussianDistance μ Y) ≤ C * processWidth μ Y

lemma discreteDistance_semimetric (delta : ℝ) (hd : 0 ≤ delta) :
    IsSemimetric (discreteDistance delta : J → J → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k; by_cases h : j=k <;> simp [discreteDistance, h, hd]
  · intro j; simp [discreteDistance]
  · intro j k; by_cases h : j=k
    · subst k; simp
    · simp [discreteDistance, h, Ne.symm h]
  · intro i j k
    by_cases h3 : i=k
    · subst k
      simp only [discreteDistance, if_pos rfl]
      exact add_nonneg (by split_ifs <;> simp [hd]) (by split_ifs <;> simp [hd])
    · by_cases h1 : i=j
      · subst j; simp [discreteDistance]
      · by_cases h2 : j=k
        · subst k; simp [discreteDistance]
        · simp [discreteDistance, h1, h2, h3, hd]

/-- Chaining comparison in Appendix C.2, once the Bernstein mixed-tail
estimate of the increments has been established. -/
lemma mixed_tail_width_comparison : ∃ C : ℝ, 0 < C ∧
  ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Type*} [Fintype T] [Nonempty T] [DecidableEq T]
    (X : T → Ω → ℝ) (Y : T → Ω' → ℝ) (base : T) (delta : ℝ),
    3 ≤ Fintype.card T → 0 ≤ delta →
    (∀ j, Integrable (X j) μ) → (∀ᵐ w ∂μ, X base w = 0) →
    (∀ j, Measurable (Y j)) → IsGaussian (Measure.map (fun w j => Y j w) ν) →
    (∀ j, ∫ w, Y j w ∂ν = 0) → (∀ᵐ w ∂ν, Y base w = 0) →
    IsSemimetric (gaussianDistance ν Y) →
    (∀ s t u, 0 < u → μ.real {w | 2*(Real.sqrt u*gaussianDistance ν Y s t + u*discreteDistance delta s t) < |X s w-X t w|} ≤ 2*Real.exp (-u)) →
    processWidth μ X ≤ C*(processWidth ν Y + delta*Real.log (Fintype.card T : ℝ)) +
      2*finiteMax (fun j => ∫ w, |X j w| ∂μ) := by
  obtain ⟨C, hC, hDirksen⟩ := dirksen_mixed_tail_finite
  obtain ⟨Cg, hCg, hMajor⟩ := gaussian_majorizing_measure_finite
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C*(1+Cg+2/Real.log 2), by positivity, ?_⟩
  intro Ω Ω' _ _ μ ν _ _ T _ _ _ X Y base delta hc hd hX hX0 hY hgauss hYcenter hY0 hd2 htail
  have h1 := hDirksen μ X base (discreteDistance delta) (gaussianDistance ν Y) hX hX0
    (discreteDistance_semimetric delta hd) hd2 htail
  have h2 := hMajor ν Y base hY hgauss hYcenter hY0
  have h3 := discrete_chain_log_bound delta hd base hc
  have h4 : 0 ≤ processWidth ν Y := by
    apply integral_nonneg
    intro w
    obtain ⟨j, hj⟩ := exists_finiteMax (fun j => |Y j w|)
    change 0 ≤ finiteMax (fun j => |Y j w|)
    rw [← hj]
    positivity
  have hN : 0 ≤ delta*Real.log (Fintype.card T : ℝ) := mul_nonneg hd (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card T by omega)))
  have hh : chainingFunctional 2 (gaussianDistance ν Y) + chainingFunctional 1 (discreteDistance (J := T) delta) ≤
      (1+Cg+2/Real.log 2)*(processWidth ν Y+delta*Real.log (Fintype.card T : ℝ)) := by
    have hcoeff : 0 ≤ 2/Real.log 2 := by positivity
    have h3' : (2 / Real.log 2)*delta*Real.log (Fintype.card T : ℝ) =
      (2/Real.log 2)*(delta*Real.log (Fintype.card T : ℝ)) := by ring
    rw [h3'] at h3
    nlinarith [mul_nonneg hCg.le hN, mul_nonneg hcoeff h4]
  have ht := mul_le_mul_of_nonneg_left hh hC.le
  linarith

end Chaining

section ExpectedMaximum

/-- Bernstein's exponential tail inequality for sums of centered bounded
independent real variables. See Boucheron, Lugosi and Massart [6]. -/
axiom bernstein_bounded_sum :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {n : ℕ} (X : Fin n → Ω → ℝ) (b u : ℝ),
      0 ≤ b → 0 < u → (∀ i, Measurable (X i)) → iIndepFun X μ →
      (∀ i, ∫ w, X i w ∂μ = 0) → (∀ i, ∀ᵐ w ∂μ, |X i w| ≤ b) →
      μ.real {w | Real.sqrt (2*u*(∑ i, ∫ w, (X i w)^2 ∂μ)) + (2/3)*b*u < |∑ i, X i w|} ≤ 2*Real.exp (-u)

/-- The signed-coordinate family, with the zero base point, from Appendix C.2. -/
abbrev WidthIndex (p : ℕ) := Option (Fin p ⊕ Fin p)

def widthCLM {p : ℕ} : WidthIndex p → Vec p →L[ℝ] ℝ
  | none => 0
  | some (Sum.inl j) => ContinuousLinearMap.proj j
  | some (Sum.inr j) => -(ContinuousLinearMap.proj j)

def widthCoeff {p : ℕ} : WidthIndex p → Vec p
  | none => 0
  | some (Sum.inl j) => Pi.single j 1
  | some (Sum.inr j) => Pi.single j (-1)

lemma widthCLM_eq_contrast {p : ℕ} (j : WidthIndex p) (x : Vec p) :
    widthCLM j x = contrast (widthCoeff j) x := by
  cases j with
  | none => simp [widthCLM, widthCoeff, contrast]
  | some j =>
    cases j with
    | inl j => simp [widthCLM, widthCoeff, contrast, Pi.single_apply]
    | inr j => simp [widthCLM, widthCoeff, contrast, Pi.single_apply]

lemma widthCLM_bound {p : ℕ} (j : WidthIndex p) (x : Vec p) : |widthCLM j x| ≤ ‖x‖ := by
  cases j with
  | none => simp [widthCLM, norm_nonneg]
  | some j => cases j <;> simpa [widthCLM, Real.norm_eq_abs] using norm_le_pi_norm x _

lemma widthCLM_maximum {p : ℕ} (hp : 0 < p) (x : Vec p) :
    finiteMax (fun j : WidthIndex p => |widthCLM j x|) = ‖x‖ := by
  apply le_antisymm
  · exact finiteMax_le _ (fun j => widthCLM_bound j x)
  · obtain ⟨j, hj⟩ := exists_norm_coordinate hp x
    have h := le_finiteMax (fun j : WidthIndex p => |widthCLM j x|) (some (Sum.inl j))
    simpa [widthCLM, ← hj] using h

lemma widthCLM_mean_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (X : Ω → Vec p) (h : ∀ j, ∫ w, X w j ∂μ = 0) (j : WidthIndex p) :
    ∫ w, widthCLM j (X w) ∂μ = 0 := by
  cases j with
  | none => simp [widthCLM]
  | some j => cases j <;> simp [widthCLM, h, integral_neg]

lemma widthCLM_gaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (X : Ω → Vec p) (hX : Measurable X) (hg : IsGaussian (Measure.map X μ)) :
    IsGaussian (Measure.map (fun (w : Ω) (j : WidthIndex p) => widthCLM j (X w)) μ) := by
  haveI := hg
  let L := ContinuousLinearMap.pi (widthCLM (p := p))
  have hmap : Measure.map (fun w j => widthCLM j (X w)) μ = Measure.map L (Measure.map X μ) := by
    rw [Measure.map_map L.continuous.measurable hX]
    rfl
  rw [hmap]
  infer_instance

lemma variance_generic_contrast {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : ℕ} (X : Ω → Vec p) (hX : ∀ j, MemLp (fun ω => X ω j) 2 μ) (u : Vec p) :
    variance (fun ω => contrast u (X ω)) μ = ∑ j, ∑ k, u j*u k*covMatrix μ X j k := by
  let S := fun j ω => u j * X ω j
  let Y := fun ω => contrast u (X ω)
  have hS (j : Fin p) : MemLp (S j) 2 μ := (hX j).const_mul _
  have heq : Y = ∑ j, S j := by funext ω; simp [Y, S, contrast, Finset.sum_apply]
  have hY : MemLp Y 2 μ := by rw [heq]; exact memLp_finset_sum' _ (fun j _ => hS j)
  rw [← covariance_self hY.aemeasurable, heq, covariance_sum_sum hS hS]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold S covMatrix
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

lemma contrast_sub {p : ℕ} (u v x : Vec p) : contrast (u-v) x = contrast u x - contrast v x := by
  simp [contrast, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma gaussianDistance_norm_L2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Type*} [Fintype T] [Nonempty T] (Y : T → Ω → ℝ) (hY : ∀ j, MemLp (Y j) 2 μ) (s t : T) :
    gaussianDistance μ Y s t = ‖(hY s).toLp (Y s) - (hY t).toLp (Y t)‖ := by
  let f := (hY s).toLp (Y s) - (hY t).toLp (Y t)
  have hcoe : (f : Ω → ℝ) =ᵐ[μ] fun w => Y s w - Y t w := by
    filter_upwards [Lp.coeFn_sub ((hY s).toLp (Y s)) ((hY t).toLp (Y t)), (hY s).coeFn_toLp, (hY t).coeFn_toLp] with w hw hs ht
    change (↑((hY s).toLp (Y s) - (hY t).toLp (Y t)) : Ω → ℝ) w = Y s w - Y t w
    rw [hw, Pi.sub_apply, hs, ht]
  have hf : ‖f‖^2 = ∫ w, (Y s w - Y t w)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcoe] with w hw
    rw [hw]
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  unfold gaussianDistance
  rw [← hf, Real.sqrt_sq (norm_nonneg _)]

lemma gaussianDistance_semimetric {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T : Type*} [Fintype T] [Nonempty T] (Y : T → Ω → ℝ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    IsSemimetric (gaussianDistance μ Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k; rw [gaussianDistance_norm_L2 μ Y hY]; positivity
  · intro j; rw [gaussianDistance_norm_L2 μ Y hY]; simp
  · intro j k; rw [gaussianDistance_norm_L2 μ Y hY, gaussianDistance_norm_L2 μ Y hY]; exact norm_sub_rev _ _
  · intro i j k
    simp_rw [gaussianDistance_norm_L2 μ Y hY]
    have heq : (hY i).toLp (Y i) - (hY k).toLp (Y k) = ((hY i).toLp (Y i) - (hY j).toLp (Y j)) + ((hY j).toLp (Y j) - (hY k).toLp (Y k)) := by abel
    rw [heq]
    exact norm_add_le _ _

/-- Expected maximum comparison, Lemma C.2 (C.7), using the cited
Bernstein and generic chaining bounds. -/
lemma expected_maximum_comparison : ∃ C : ℝ, 0 < C ∧
  ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n p : ℕ}
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ξ : Fin n → Ω → Vec p) (Z : Ω' → Vec p) (delta : ℝ),
    BoundedSetup μ ν ξ Z delta →
    (∫ w, ‖total ξ w‖ ∂μ) ≤ C*(gaussianWidth ν Z + delta*dimensionLog p) := by
  classical
  obtain ⟨C, hC, hchain⟩ := mixed_tail_width_comparison
  refine ⟨2*C+2/standardWidth, by positivity [standardWidth_pos], ?_⟩
  intro Ω Ω' _ _ n p μ ν _ _ ξ Z delta H
  let T := WidthIndex p
  let X : T → Ω → ℝ := fun j w => widthCLM j (total ξ w)
  let Y : T → Ω' → ℝ := fun j w => widthCLM j (Z w)
  have hWm : Measurable (total ξ) := by unfold total; exact Finset.measurable_sum _ (fun i _ => H.measurable_summand i)
  have hW : MemLp (total ξ) 2 μ := by
    unfold total
    apply memLp_finset_sum
    intro i _
    exact MemLp.of_bound (H.measurable_summand i).aestronglyMeasurable delta (H.envelope i)
  have hZ : MemLp Z 2 ν := by
    haveI : IsGaussian (Measure.map Z ν) := H.gaussian
    have h := IsGaussian.memLp_id (Measure.map Z ν) 2 ENNReal.ofNat_ne_top
    exact (memLp_map_measure_iff (by fun_prop) H.measurable_gaussian.aemeasurable).1 h
  have hYi (j : T) : MemLp (Y j) 2 ν := hZ.continuousLinearMap_comp (widthCLM j)
  have hXi (j : T) : MemLp (X j) 2 μ := hW.continuousLinearMap_comp (widthCLM j)
  have hcenter (j : Fin p) : ∫ w, total ξ w j ∂μ = 0 := by
    simp only [total, Finset.sum_apply]
    rw [integral_finset_sum]
    · simp [H.centered]
    · intro i _; exact memLp_one_iff_integrable.mp (summand_coord_memLp H i j 1)
  have hYmap : IsGaussian (Measure.map (fun w j => Y j w) ν) := widthCLM_gaussian ν Z H.measurable_gaussian H.gaussian
  have hcard : 3 ≤ Fintype.card T := by
    have hp := H.positive_dim
    simp [T, WidthIndex]
    omega
  have htail : ∀ s t u, 0 < u → μ.real {w | 2*(Real.sqrt u*gaussianDistance ν Y s t + u*discreteDistance delta s t) < |X s w-X t w|} ≤ 2*Real.exp (-u) := by
    intro s t u hu
    by_cases he : s=t
    · subst t
      have heq : {w | 2*(Real.sqrt u*gaussianDistance ν Y s s + u*discreteDistance delta s s) < |X s w-X s w|} = ∅ := by
        ext w
        simp [gaussianDistance, discreteDistance]
      rw [heq, measureReal_empty]
      positivity
    · let v := widthCoeff s - widthCoeff t
      let D := fun i w => contrast v (ξ i w)
      have hD (i : Fin n) : Measurable (D i) := (contrast_measurable v).comp (H.measurable_summand i)
      have hDec : iIndepFun D μ := H.independent.comp (fun _ => contrast v) (fun _ => contrast_measurable v)
      have hD0 (i : Fin n) : ∫ w, D i w ∂μ = 0 := summand_contrast_centered H i v
      have hDb (i : Fin n) : ∀ᵐ w ∂μ, |D i w| ≤ 2*delta := by
        filter_upwards [H.envelope i] with w hw
        change |contrast (widthCoeff s-widthCoeff t) (ξ i w)| ≤ 2*delta
        rw [contrast_sub, ← widthCLM_eq_contrast, ← widthCLM_eq_contrast]
        have h1 := (widthCLM_bound s (ξ i w)).trans hw
        have h2 := (widthCLM_bound t (ξ i w)).trans hw
        calc
          _ ≤ |widthCLM s (ξ i w) - 0| + |0-widthCLM t (ξ i w)| := abs_sub_le _ 0 _
          _ ≤ 2*delta := by simp only [sub_zero, zero_sub, abs_neg]; linarith
      have hsum (w : Ω) : (∑ i, D i w) = X s w-X t w := by
        change (∑ i, contrast v (ξ i w)) = widthCLM s (total ξ w)-widthCLM t (total ξ w)
        rw [widthCLM_eq_contrast, widthCLM_eq_contrast, ← contrast_sub]
        simp only [contrast, total, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hv : ∑ i, ∫ w, (D i w)^2 ∂μ = ∫ w, (Y s w-Y t w)^2 ∂ν := by
        rw [← summed_contrast_variance H v, variance_contrast_covariance H v, ← H.matching_covariance,
          ← variance_generic_contrast ν Z (fun j => hZ.continuousLinearMap_comp (ContinuousLinearMap.proj j : Vec p →L[ℝ] ℝ)) v]
        have hvc : (fun w => contrast v (Z w)) = fun w => Y s w-Y t w := by
          funext w; simp [v, contrast_sub, Y, widthCLM_eq_contrast]
        rw [hvc, variance_of_integral_eq_zero]
        · exact (hYi s).sub (hYi t) |>.aemeasurable
        · rw [integral_sub (memLp_one_iff_integrable.mp ((hYi s).mono_exponent (by norm_num))) (memLp_one_iff_integrable.mp ((hYi t).mono_exponent (by norm_num)))]
          simp [Y, widthCLM_mean_zero ν Z H.gaussian_centered]
      have hvar : 0 ≤ ∑ i, ∫ w, (D i w)^2 ∂μ := Finset.sum_nonneg (fun i _ => integral_nonneg (fun _ => sq_nonneg _))
      have hbern := bernstein_bounded_sum μ D (2*delta) u (by positivity [H.positive_envelope]) hu hD hDec hD0 hDb
      simp_rw [hsum] at hbern
      have hthresh : Real.sqrt (2*u*(∑ i, ∫ w, (D i w)^2 ∂μ)) + (2/3)*(2*delta)*u ≤
          2*(Real.sqrt u*gaussianDistance ν Y s t + u*discreteDistance delta s t) := by
        rw [hv, gaussianDistance, discreteDistance, if_neg he]
        have hv' : 0 ≤ ∫ w, (Y s w-Y t w)^2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
        rw [Real.sqrt_mul (show 0 ≤ 2*u by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
        have hs2 : Real.sqrt 2 ≤ 2 := by
          calc
            Real.sqrt 2 ≤ Real.sqrt ((2:ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg u)) (Real.sqrt_nonneg (∫ w, (Y s w-Y t w)^2 ∂ν))
        nlinarith [mul_nonneg H.positive_envelope hu.le]
      exact (measureReal_mono (fun w hw => hthresh.trans_lt hw)).trans hbern
  have h := hchain μ ν X Y none delta hcard H.positive_envelope
    (fun j => memLp_one_iff_integrable.mp ((hXi j).mono_exponent (by norm_num)))
    (Eventually.of_forall fun _ => rfl) (fun j => (widthCLM j).continuous.measurable.comp H.measurable_gaussian)
    hYmap (widthCLM_mean_zero ν Z H.gaussian_centered) (Eventually.of_forall fun _ => rfl)
    (gaussianDistance_semimetric ν Y hYi) htail
  have hXw : processWidth μ X = ∫ w, ‖total ξ w‖ ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun w => widthCLM_maximum H.positive_dim (total ξ w)
  have hYw : processWidth ν Y = gaussianWidth ν Z := by
    apply integral_congr_ae
    exact Eventually.of_forall fun w => widthCLM_maximum H.positive_dim (Z w)
  rw [hXw, hYw] at h
  have hE (j : Fin p) : ∫ w, |total ξ w j| ∂μ ≤ 1 := by
    have hLp := total_coord_memLp H j
    have hvar : ∫ w, (total ξ w j)^2 ∂μ = 1 := by
      have hv := H.unit_variance j
      change covariance (fun w => total ξ w j) (fun w => total ξ w j) μ = 1 at hv
      rw [covariance_self hLp.aemeasurable, variance_of_integral_eq_zero hLp.aemeasurable (hcenter j)] at hv
      exact hv
    have hpt (w : Ω) : |total ξ w j| ≤ ((total ξ w j)^2+1)/2 := by
      nlinarith [sq_nonneg (|total ξ w j|-1), sq_abs (total ξ w j)]
    have h1 := integral_mono_ae (memLp_one_iff_integrable.mp ((hLp.norm).mono_exponent (by norm_num)))
      ((hLp.integrable_sq.add (integrable_const _)).div_const 2) (Eventually.of_forall hpt)
    rw [integral_div] at h1
    change (∫ x, ‖total ξ x j‖ ∂μ) ≤ (∫ x, (total ξ x j)^2+1 ∂μ)/2 at h1
    rw [integral_add hLp.integrable_sq (integrable_const _), hvar, integral_const] at h1
    simpa [Real.norm_eq_abs] using h1
  have hsup : finiteMax (fun j => ∫ w, |X j w| ∂μ) ≤ 1 := by
    apply finiteMax_le
    intro j
    cases j with
    | none => simp [X, widthCLM]
    | some j => cases j <;> simpa [X, widthCLM] using hE _
  have hlog : Real.log (Fintype.card T : ℝ) ≤ 2*dimensionLog p := by
    have hp : 1 ≤ (p:ℝ) := by exact_mod_cast H.positive_dim
    have hN : (Fintype.card T:ℝ) ≤ Real.exp 1 * Real.exp 1 * (p:ℝ) := by
      simp [T, WidthIndex]
      have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hp), mul_nonneg (sub_nonneg.mpr he) (Real.exp_nonneg 1)]
    have hh := Real.log_le_log (by positivity : 0 < (Fintype.card T:ℝ)) hN
    rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) (by positivity), Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp] at hh
    rw [dimensionLog, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hp]
  have hg := gaussianWidth_lower H
  have hg0 : 0 ≤ gaussianWidth ν Z := standardWidth_pos.le.trans hg
  have hdL : 0 ≤ delta*dimensionLog p := mul_nonneg H.positive_envelope ((by norm_num : (0:ℝ) ≤ 1).trans (dimensionLog_ge_one H.positive_dim))
  have h2 : 2 ≤ 2/standardWidth * gaussianWidth ν Z := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ standardWidth_pos).2
    linarith
  have h3 := mul_le_mul_of_nonneg_left hlog H.positive_envelope
  nlinarith [mul_le_mul_of_nonneg_left h3 hC.le, mul_nonneg hC.le hg0, mul_nonneg (show 0 ≤ 2/standardWidth by positivity [standardWidth_pos]) hdL]

end ExpectedMaximum

section FaceDensities

variable {J : Type*} [Fintype J]

def logisticDen (h : ℝ) (x a : J → ℝ) : ℝ := 1 + ∑ j, Real.exp ((x j-a j)/h)

def faceDensity (h : ℝ) (x a : J → ℝ) (j : J) : ℝ := h⁻¹ * logistic h x a * weight h x a j

lemma logisticDen_pos (h : ℝ) (x a : J → ℝ) : 0 < logisticDen h x a := by
  unfold logisticDen; positivity

lemma logisticDen_ratio (h : ℝ) (hh : 0 < h) (x y a : J → ℝ) :
    logisticDen h x a ≤ Real.exp (‖x-y‖/h)*logisticDen h y a := by
  have hα : 0 ≤ ‖x-y‖/h := by positivity
  have he : 1 ≤ Real.exp (‖x-y‖/h) := Real.one_le_exp hα
  have hj (j : J) : Real.exp ((x j-a j)/h) ≤ Real.exp (‖x-y‖/h)*Real.exp ((y j-a j)/h) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hb : x j-y j ≤ ‖x-y‖ := (le_abs_self _).trans (norm_le_pi_norm (x-y) j)
    have := (div_le_div_of_nonneg_right hb hh.le)
    rw [sub_div] at this
    simp only [sub_div]
    linarith
  unfold logisticDen
  rw [mul_add, mul_one, Finset.mul_sum]
  exact add_le_add he (Finset.sum_le_sum fun j _ => hj j)

lemma logistic_arg_ratio (h : ℝ) (hh : 0 < h) (x y a : J → ℝ) :
    logistic h x a ≤ Real.exp (‖x-y‖/h) * logistic h y a := by
  have he := logisticDen_ratio h hh y x a
  rw [norm_sub_rev] at he
  have hx := logisticDen_pos h x a
  have hy := logisticDen_pos h y a
  change (logisticDen h x a)⁻¹ ≤ Real.exp (‖x-y‖/h)*(logisticDen h y a)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hy, inv_mul_eq_div, div_le_iff₀ hx]
  exact he

lemma faceDensity_nonneg (h : ℝ) (hh : 0 < h) (x a : J → ℝ) (j : J) :
    0 ≤ faceDensity h x a j := mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) (logistic_pos h x a).le) (weight_nonneg h x a j)

lemma faceDensity_pos (h : ℝ) (hh : 0 < h) (x a : J → ℝ) (j : J) :
    0 < faceDensity h x a j := by
  unfold faceDensity weight
  exact mul_pos (mul_pos (inv_pos.mpr hh) (logistic_pos h x a)) (mul_pos (logistic_pos h x a) (Real.exp_pos _))

/-- Local ratio bound for the unaveraged face densities, as in (H.2).
It yields the density-ratio bounds after Gaussian convolution. -/
lemma faceDensity_ratio (h : ℝ) (hh : 0 < h) (x y a : J → ℝ) (j : J) :
    faceDensity h x a j ≤ Real.exp (3*‖x-y‖/h) * faceDensity h y a j := by
  let e := Real.exp (‖x-y‖/h)
  have he : 0 < e := Real.exp_pos _
  have hF := logistic_arg_ratio h hh x y a
  have hW : Real.exp ((x j-a j)/h) ≤ e*Real.exp ((y j-a j)/h) := by
    unfold e
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hb : x j-y j ≤ ‖x-y‖ := (le_abs_self _).trans (norm_le_pi_norm (x-y) j)
    have := div_le_div_of_nonneg_right hb hh.le
    simp only [sub_div] at *
    linarith
  have hF2 := mul_le_mul hF hF (logistic_pos h x a).le (mul_nonneg he.le (logistic_pos h y a).le)
  have hF3 := mul_le_mul hF2 hW (Real.exp_pos _).le (mul_nonneg (mul_nonneg he.le (logistic_pos h y a).le) (mul_nonneg he.le (logistic_pos h y a).le))
  have hF4 := mul_le_mul_of_nonneg_left hF3 (inv_nonneg.mpr hh.le)
  have he3 : Real.exp (3*‖x-y‖/h) = e^3 := by
    unfold e
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [he3]
  unfold faceDensity weight
  calc
    _ = h⁻¹*((logistic h x a*logistic h x a)*Real.exp ((x j-a j)/h)) := by ring
    _ ≤ h⁻¹*((e*logistic h y a)*(e*logistic h y a)*(e*Real.exp ((y j-a j)/h))) := hF4
    _ = _ := by ring

lemma weight_le_one (h : ℝ) (x a : J → ℝ) (j : J) : weight h x a j ≤ 1 := by
  have hh := Finset.single_le_sum (f := weight h x a) (fun j _ => weight_nonneg h x a j) (Finset.mem_univ j)
  rw [sum_weight] at hh
  linarith [logistic_pos h x a]

lemma faceDensity_le_inv (h : ℝ) (hh : 0 < h) (x a : J → ℝ) (j : J) : faceDensity h x a j ≤ h⁻¹ := by
  unfold faceDensity
  have hi := inv_nonneg.mpr hh.le
  have hl := logistic_pos h x a
  have hW := weight_nonneg h x a j
  calc
    _ ≤ h⁻¹*1*weight h x a j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (logistic_le_one h x a) hi) hW
    _ ≤ h⁻¹*1*1 := mul_le_mul_of_nonneg_left (weight_le_one h x a j) (by positivity)
    _ = h⁻¹ := by ring

/-- Convolution of the logistic face densities with an arbitrary noise law,
including the singular Gaussian noise in Appendix H. -/
def convolvedDensity (nu : Measure (J → ℝ)) (h : ℝ) (x a : J → ℝ) (j : J) : ℝ :=
  ∫ z, faceDensity h (x+z) a j ∂nu

lemma faceDensity_integrable (nu : Measure (J → ℝ)) [IsProbabilityMeasure nu]
    (h : ℝ) (hh : 0 < h) (x a : J → ℝ) (j : J) : Integrable (fun z => faceDensity h (x+z) a j) nu := by
  apply memLp_one_iff_integrable.mp
  have hm : AEStronglyMeasurable (fun z => faceDensity h (x+z) a j) nu := by
    unfold faceDensity weight logistic
    fun_prop
  apply MemLp.of_bound hm h⁻¹
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (faceDensity_nonneg h hh _ a j)]
  exact faceDensity_le_inv h hh _ a j

lemma convolvedDensity_nonneg (nu : Measure (J → ℝ)) (h : ℝ) (hh : 0 < h) (x a : J → ℝ) (j : J) :
    0 ≤ convolvedDensity nu h x a j := integral_nonneg (fun z => faceDensity_nonneg h hh (x+z) a j)

lemma convolvedDensity_ratio (nu : Measure (J → ℝ)) [IsProbabilityMeasure nu]
    (h : ℝ) (hh : 0 < h) (x y a : J → ℝ) (j : J) :
    convolvedDensity nu h x a j ≤ Real.exp (3*‖x-y‖/h) * convolvedDensity nu h y a j := by
  unfold convolvedDensity
  rw [← integral_const_mul]
  apply integral_mono_ae (faceDensity_integrable nu h hh x a j)
    ((faceDensity_integrable nu h hh y a j).const_mul _)
  filter_upwards with z
  have h := faceDensity_ratio h hh (x+z) (y+z) a j
  rw [add_sub_add_right_eq_sub] at h
  exact h

/-- Lipschitz bound on the regularized log face densities. This implies the
contraction used in H.1, Step 4, even without differentiating the convolution. -/
lemma log_regularized_density_lipschitz (nu : Measure (J → ℝ)) [IsProbabilityMeasure nu]
    (h : ℝ) (hh : 0 < h) (x y a : J → ℝ) (j : J) {tau beta : ℝ} (htau : 0 < tau) (hbeta : 0 < beta) :
    |Real.log (beta*(convolvedDensity nu h x a j+tau)) - Real.log (beta*(convolvedDensity nu h y a j+tau))| ≤
      3*‖x-y‖/h := by
  let c := 3*‖x-y‖/h
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he : 1 ≤ Real.exp c := Real.one_le_exp hc
  let px := convolvedDensity nu h x a j
  let py := convolvedDensity nu h y a j
  have hx : 0 < beta*(px+tau) := mul_pos hbeta (add_pos_of_nonneg_of_pos (convolvedDensity_nonneg nu h hh x a j) htau)
  have hy : 0 < beta*(py+tau) := mul_pos hbeta (add_pos_of_nonneg_of_pos (convolvedDensity_nonneg nu h hh y a j) htau)
  have hr1 : beta*(px+tau) ≤ Real.exp c*(beta*(py+tau)) := by
    have hratio := convolvedDensity_ratio nu h hh x y a j
    change px ≤ Real.exp c*py at hratio
    have hh := mul_le_mul_of_nonneg_right he htau.le
    have hsum : px+tau ≤ Real.exp c*(py+tau) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hbeta.le]
  have hr2 : beta*(py+tau) ≤ Real.exp c*(beta*(px+tau)) := by
    have hratio := convolvedDensity_ratio nu h hh y x a j
    rw [norm_sub_rev] at hratio
    change py ≤ Real.exp c*px at hratio
    have hh := mul_le_mul_of_nonneg_right he htau.le
    have hsum : py+tau ≤ Real.exp c*(px+tau) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hbeta.le]
  have h1 := Real.log_le_log hx hr1
  have h2 := Real.log_le_log hy hr2
  rw [Real.log_mul (Real.exp_ne_zero _) hy.ne', Real.log_exp] at h1
  rw [Real.log_mul (Real.exp_ne_zero _) hx.ne', Real.log_exp] at h2
  change |Real.log (beta*(px+tau))-Real.log (beta*(py+tau))| ≤ c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The regularized-entropy displacement of Step 4. -/
def entropyShift (nu : Measure (J → ℝ)) (h : ℝ) (a : J → ℝ) (tau beta lam : ℝ) (y : J → ℝ) : J → ℝ :=
    fun j => lam*Real.log (beta*(convolvedDensity nu h y a j+tau))

lemma entropyShift_lipschitz (nu : Measure (J → ℝ)) [IsProbabilityMeasure nu]
    (h : ℝ) (hh : 0 < h) (a : J → ℝ) {tau beta lam : ℝ}
    (htau : 0 < tau) (hbeta : 0 < beta) (hlam : |lam| ≤ h/9) :
    LipschitzWith (1/3 : ℝ≥0) (entropyShift nu h a tau beta lam) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((1/3:ℝ≥0):ℝ)*‖x-y‖)).2
  intro j
  change |lam*Real.log (beta*(convolvedDensity nu h x a j+tau)) -
    lam*Real.log (beta*(convolvedDensity nu h y a j+tau))| ≤ ((1/3:ℝ≥0):ℝ)*‖x-y‖
  rw [← mul_sub, abs_mul]
  have hlog := log_regularized_density_lipschitz nu h hh x y a j htau hbeta
  calc
    _ ≤ |lam| * (3*‖x-y‖/h) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    _ ≤ (h/9)*(3*‖x-y‖/h) := mul_le_mul_of_nonneg_right hlam (by positivity)
    _ = _ := by simp; field_simp; ring

/-- The two finite-dimensional solutions used for the two signs of the
entropy perturbation exist for the scales in Step 4. -/
lemma entropy_displacement_exists (nu : Measure (J → ℝ)) [IsProbabilityMeasure nu]
    (h : ℝ) (hh : 0 < h) (a : J → ℝ) {tau beta lam : ℝ}
    (htau : 0 < tau) (hbeta : 0 < beta) (hlam : |lam| ≤ h/9) (x : J → ℝ) :
    ∃! y : J → ℝ, y = x + entropyShift nu h a tau beta lam y := by
  let v := entropyShift nu h a tau beta lam
  have hv := entropyShift_lipschitz nu h hh a htau hbeta hlam
  refine ⟨displaced v hv x, displaced_eq v hv x, ?_⟩
  intro y hy
  exact displaced_unique v hv x y hy

/-- The perturbed test in Appendix H, Step 4. -/
def entropyTest (U : (J → ℝ) → ℝ) (p : J → ℝ) (x y : J → ℝ) (tau beta lam : ℝ) : ℝ :=
  U y + (∑ j, p j*(x j-y j)) + lam*(∑ j, entropyPrimitive tau beta (p j))

/-- Returning from the perturbed test to the unperturbed value at the
implicit point has cost at most |λ| times the sum of the face densities. -/
lemma entropyTest_endpoint_bound (U : (J → ℝ) → ℝ) (p : J → ℝ) (x y : J → ℝ)
    {tau beta lam : ℝ} (htau : 0 < tau) (hbeta : 0 < beta) (hp : ∀ j, 0 ≤ p j)
    (hy : ∀ j, y j = x j + lam*Real.log (beta*(p j+tau))) :
    |entropyTest U p x y tau beta lam - U y| ≤ |lam| * ∑ j, p j := by
  have heq : entropyTest U p x y tau beta lam - U y =
      lam*∑ j, (entropyPrimitive tau beta (p j) - p j*Real.log (beta*(p j+tau))) := by
    unfold entropyTest
    have hsum : ∑ j, p j*(x j-y j) = lam*∑ j, -(p j*Real.log (beta*(p j+tau))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hy j]
      ring
    rw [hsum, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    ring
  rw [heq, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∑ j, |entropyPrimitive tau beta (p j) - p j*Real.log (beta*(p j+tau))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨hl, hu⟩ := entropy_endpoint_bounds htau hbeta (hp j)
      exact abs_le.mpr ⟨hl, hu.trans (hp j)⟩

/-- The maximum of the displaced coordinates has the same lower and upper
speed bounds under a common shift, as in Appendix H, Step 6. -/
lemma displaced_max_common_shift [Nonempty J]
    (v : (J → ℝ) → (J → ℝ)) (hv : LipschitzWith (1/3 : ℝ≥0) v)
    (x z : J → ℝ) {s s' : ℝ} (hss : s ≤ s') :
    let F := fun q => finiteMax (fun j => displaced v hv (fun k => x k-q) j + z j)
    (s'-s)/2 ≤ F s-F s' ∧ F s-F s' ≤ 3*(s'-s)/2 := by
  dsimp only
  let f := fun j => displaced v hv (fun k => x k-s) j+z j
  let g := fun j => displaced v hv (fun k => x k-s') j+z j
  have hp (j : J) := displaced_common_shift v hv x hss j
  obtain ⟨j, hj⟩ := exists_finiteMax f
  obtain ⟨k, hk⟩ := exists_finiteMax g
  change (s'-s)/2 ≤ finiteMax f-finiteMax g ∧ finiteMax f-finiteMax g ≤ 3*(s'-s)/2
  constructor
  · rw [← hk]
    have h := le_finiteMax f k
    have h' := (hp k).1
    dsimp [f, g] at *
    linarith
  · rw [← hj]
    have h := le_finiteMax g j
    have h' := (hp j).2
    dsimp [f, g] at *
    linarith

/-- A monotone decrease at speed at least 1/2 implies that the preimage of
an interval of width w under the common shift has length at most 2w. -/
lemma common_shift_interval_measure (F : ℝ → ℝ) (B c w : ℝ) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hspeed : ∀ s s', s ∈ Set.Icc 0 B → s' ∈ Set.Icc 0 B → s ≤ s' → (s'-s)/2 ≤ F s-F s') :
    volume.real {s : ℝ | s ∈ Set.Icc 0 B ∧ F s ∈ Set.Icc c (c+w)} ≤ 2*w := by
  let S : Set ℝ := {s | s ∈ Set.Icc 0 B ∧ F s ∈ Set.Icc c (c+w)}
  have hS : S ⊆ Set.Icc 0 B := fun _ h => h.1
  by_cases hne : S.Nonempty
  · have hbelow : BddBelow S := ⟨0, fun _ hs => (hS hs).1⟩
    have habove : BddAbove S := ⟨B, fun _ hs => (hS hs).2⟩
    have hp : ∀ x ∈ S, ∀ y ∈ S, y-x ≤ 2*w := by
      intro x hx y hy
      by_cases hxy : x ≤ y
      · have h := hspeed x y (hS hx) (hS hy) hxy
        linarith [hx.2.2, hy.2.1]
      · linarith
    have hwidth : sSup S - sInf S ≤ 2*w := by
      have hh (x : ℝ) (hx : x ∈ S) : sSup S ≤ x+2*w := by
        apply csSup_le hne
        intro y hy; linarith [hp x hx y hy]
      have h := le_csInf hne (fun x hx => show sSup S-2*w ≤ x by linarith [hh x hx])
      linarith
    have hS' : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx => ⟨csInf_le hbelow hx, le_csSup habove hx⟩
    have hvol := measureReal_mono (μ := volume) hS' (by simp)
    change volume.real S ≤ 2*w
    refine hvol.trans ?_
    rw [Real.volume_real_Icc]
    exact max_le hwidth (by linarith)
  · have hS' : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    change volume.real S ≤ 2*w
    rw [hS', measureReal_empty]
    linarith

/-- The unscaled single-face weight used in Appendix G. -/
def singleFaceWeight (h : ℝ) (x a : J → ℝ) (j : J) : ℝ := logistic h x a * weight h x a j

def pairFaceWeight (h : ℝ) (x a : J → ℝ) (j k : J) : ℝ := logistic h x a * weight h x a j * weight h x a k

/-- The one-dimensional majorant in the proof of Lemma G.1. -/
lemma single_face_majorant (h : ℝ) (x a : J → ℝ) (j : J) :
    singleFaceWeight h x a j ≤ Real.exp ((x j-a j)/h)/(1+Real.exp ((x j-a j)/h))^2 := by
  let E := fun j => Real.exp ((x j-a j)/h)
  have hd : 1+E j ≤ logisticDen h x a := by
    unfold logisticDen E
    exact add_le_add le_rfl (Finset.single_le_sum (fun k _ => (Real.exp_pos ((x k-a k)/h)).le) (Finset.mem_univ j))
  have hF : logistic h x a ≤ (1+E j)⁻¹ := inv_anti₀ (by dsimp [E]; positivity) hd
  have hF2 := mul_le_mul hF hF (logistic_pos h x a).le (inv_nonneg.mpr (by dsimp [E]; positivity))
  have hF3 := mul_le_mul_of_nonneg_right hF2 (Real.exp_pos ((x j-a j)/h)).le
  unfold singleFaceWeight weight
  change logistic h x a * (logistic h x a*E j) ≤ E j/(1+E j)^2
  calc
    _ = (logistic h x a*logistic h x a)*E j := by ring
    _ ≤ ((1+E j)⁻¹*(1+E j)⁻¹)*E j := hF3
    _ = _ := by
      have hpos : 0 < 1+E j := by dsimp [E]; positivity
      field_simp <;> ring

/-- The two-dimensional majorant in the proof of Lemma G.1. -/
lemma pair_face_majorant [DecidableEq J] (h : ℝ) (x a : J → ℝ) (j k : J) (hjk : j≠k) :
    pairFaceWeight h x a j k ≤
      Real.exp (((x j-a j)/h)+((x k-a k)/h))/(1+Real.exp ((x j-a j)/h)+Real.exp ((x k-a k)/h))^3 := by
  let E := fun j => Real.exp ((x j-a j)/h)
  have hs : E j + E k ≤ ∑ i, E i := by
    rw [← Finset.sum_pair hjk]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (Real.exp_pos ((x i-a i)/h)).le)
  have hd : 1+E j+E k ≤ logisticDen h x a := by
    unfold logisticDen
    change 1+E j+E k ≤ 1+∑ i,E i
    linarith
  let D := 1+E j+E k
  have hDp : 0 < D := by dsimp [D,E]; positivity
  have hF : logistic h x a ≤ D⁻¹ := inv_anti₀ hDp hd
  have hF3 : (logistic h x a)^3 ≤ (D⁻¹)^3 := pow_le_pow_left₀ (logistic_pos h x a).le hF 3
  have he : 0 ≤ E j*E k := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hF4 := mul_le_mul_of_nonneg_right hF3 he
  unfold pairFaceWeight weight
  rw [Real.exp_add]
  change logistic h x a*(logistic h x a*E j)*(logistic h x a*E k) ≤ E j*E k/D^3
  calc
    _ = (logistic h x a)^3*(E j*E k) := by ring
    _ ≤ (D⁻¹)^3*(E j*E k) := hF4
    _ = _ := by ring

end FaceDensities

section SectionTwoCompletion

/-- The initial path estimate in Section 2.4 from the two derivative
bounds of (21)–(22) and the seed ε=Lh². -/
lemma initialization_cost {P dP : ℝ → ℝ} {C h delta k L : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hd : 0 ≤ delta) (hhd : delta ≤ h)
    (hk : 0 ≤ k) (hL : 1 ≤ L)
    (hP : ContinuousOn P (Set.Icc 0 (seedTime (L*h^2))))
    (hdP : ∀ t ∈ Set.Ioo 0 (seedTime (L*h^2)), HasDerivAt P (dP t) t)
    (hder : ∀ t ∈ Set.Ioo 0 (seedTime (L*h^2)), |dP t| ≤ C*k*(delta/h^2+delta^2/h^3)) :
    |P (seedTime (L*h^2)) - P 0| ≤ 2*C*delta*k*L := by
  have he : 0 ≤ L*h^2 := by positivity
  have hv := seedTime_nonneg he
  have hc : 0 ≤ C*k*(delta/h^2+delta^2/h^3) := by positivity
  have hinc := abs_increment_le_constant hv hP hdP hder
  rw [sub_zero] at hinc
  refine hinc.trans ((mul_le_mul_of_nonneg_left (seedTime_le he) hc).trans ?_)
  have hratio : delta^2/h ≤ delta := (div_le_iff₀ hh).2 (by nlinarith)
  have heq : C*k*(delta/h^2+delta^2/h^3)*(L*h^2) = C*k*L*(delta+delta^2/h) := by field_simp <;> ring
  rw [heq]
  have h₂ := mul_le_mul_of_nonneg_left (show delta+delta^2/h ≤ 2*delta by linarith) (show 0 ≤ C*k*L by positivity)
  linarith

/-- The middle interval estimate with the specific single-face and pair
coefficients from (G.8), and the cubic contribution of (24). -/
lemma middle_cost {P dP : ℝ → ℝ} {C h delta k L m r : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hd : 0 ≤ delta) (hhd : delta ≤ h)
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hm : 2 ≤ m) (hr : 0 ≤ r) (hrm : r ≤ m)
    (hcut : (h*m^3)^2 ≤ (1/m^3)^2)
    (hP : ContinuousOn P (Set.Icc ((h*m^3)^2) ((1/m^3)^2)))
    (hdP : ∀ t ∈ Set.Ioo ((h*m^3)^2) ((1/m^3)^2), HasDerivAt P (dP t) t)
    (hder : ∀ t ∈ Set.Ioo ((h*m^3)^2) ((1/m^3)^2),
      |dP t| ≤ C*delta*k*L + (C*delta^2*m*r)/(t*Real.sqrt t) + (C*delta^2*m^2*Real.sqrt r/h)/Real.sqrt t) :
    |P ((1/m^3)^2)-P ((h*m^3)^2)| ≤ 5*C*delta*k*L := by
  have hm' : 0 < m := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hinc := middle_increment_le hh hm' (B := C*delta^2*m*r) (D := C*delta^2*m^2*Real.sqrt r/h)
    (a := C*delta*k*L) (by positivity) (by positivity) (by positivity) hcut hP hdP hder
  have hmp : 1 ≤ m^3 := one_le_pow₀ (by linarith)
  have hcut1 : (1/m^3)^2 ≤ 1 := by
    have he : 1/m^3 ≤ 1 := (div_le_iff₀ (by positivity : 0 < m^3)).2 (by linarith)
    have hf : 0 ≤ (1:ℝ)/m^3 := by positivity
    simpa using (sq_le_sq₀ hf (by norm_num : 0 ≤ (1:ℝ))).2 he
  have hA := mul_le_mul_of_nonneg_left (show (1/m^3)^2-(h*m^3)^2 ≤ 1 by linarith [sq_nonneg (h*m^3)])
      (show 0 ≤ C*delta*k*L by positivity)
  have hr2 : r ≤ m^2 := hrm.trans (by nlinarith [sq_nonneg (m-1)])
  have hrs : Real.sqrt r ≤ m := by
    calc
      _ ≤ Real.sqrt (m^2) := Real.sqrt_le_sqrt hr2
      _ = m := Real.sqrt_sq hm'.le
  have hratio : delta^2/h ≤ delta := (div_le_iff₀ hh).2 (by nlinarith)
  have hB : 2*(C*delta^2*m*r)/(h*m^3) ≤ 2*C*delta := by
    have he : 2*(C*delta^2*m*r)/(h*m^3) = 2*C*(delta^2/h)*(r/m^2) := by field_simp <;> ring
    rw [he]
    have hr' : r/m^2 ≤ 1 := (div_le_iff₀ (by positivity : 0 < m^2)).2 (by simpa using hr2)
    calc
      _ ≤ (2*C*(delta^2/h))*1 := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ ≤ 2*C*delta := by simpa using mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*C by positivity)
  have hD : 2*(C*delta^2*m^2*Real.sqrt r/h)/m^3 ≤ 2*C*delta := by
    have he : 2*(C*delta^2*m^2*Real.sqrt r/h)/m^3 = 2*C*(delta^2/h)*(Real.sqrt r/m) := by field_simp <;> ring
    rw [he]
    have hr' : Real.sqrt r/m ≤ 1 := (div_le_iff₀ hm').2 (by simpa using hrs)
    calc
      _ ≤ (2*C*(delta^2/h))*1 := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ ≤ 2*C*delta := by simpa using mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2*C by positivity)
  have hkl : 1 ≤ k*L := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hkl (show 0 ≤ 4*C*delta by positivity)
  linarith only [hinc, hA, hB, hD, h4]

/-- The numerical estimate for the seeded dropout path obtained by using
(24) on the final half, Proposition H.1 on the two outer intervals, and
(G.8) on the middle interval in Section 2.4. -/
lemma dropout_cost_from_path_estimates {P dP : ℝ → ℝ} {C h delta k L m r eps : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hd : 0 ≤ delta) (hhd : delta ≤ h)
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hm : 2 ≤ m) (hr : 0 ≤ r) (hrm : r ≤ m) (heps : 0 ≤ eps)
    (hP : ContinuousOn P (Set.Icc 0 1))
    (hdP : ∀ t ∈ Set.Ioo 0 1, HasDerivAt P (dP t) t)
    (h24 : ∀ t ∈ Set.Ioo 0 1, |dP t| ≤ C*delta*k*L*(t/(t+eps)) + C*delta^2*k*L/(h*(t+eps)))
    (hG : ∀ t ∈ Set.Ioo 0 1, |dP t| ≤ C*delta*k*L + (C*delta^2*m*r)/(t*Real.sqrt t) + (C*delta^2*m^2*Real.sqrt r/h)/Real.sqrt t)
    (hH : ∀ b c, 0 ≤ b → b ≤ c → c ≤ 1/2 → (c ≤ (h*m^3)^2 ∨ (1/m^3)^2 ≤ b) → |P c-P b| ≤ C*h*k*L) :
    |P 1-P 0| ≤ 10*C*h*k*L := by
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hm' : 0 < m := by linarith
  have hminus : 0 ≤ (h*m^3)^2 := sq_nonneg _
  have hplus : 0 ≤ (1/m^3)^2 := sq_nonneg _
  have hplus' : (1/m^3)^2 ≤ 1/2 := by
    have hmp : 2 ≤ m^3 := by
      calc
        (2:ℝ) ≤ 2^3 := by norm_num
        _ ≤ m^3 := pow_le_pow_left₀ (by norm_num) hm 3
    have he : 1/m^3 ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < m^3)).2 (by linarith)
    have hf := (sq_le_sq₀ (by positivity : 0 ≤ (1:ℝ)/m^3) (by norm_num : 0 ≤ (1/2:ℝ))).2 he
    linarith
  have hlate : |P 1-P (1/2)| ≤ 3*C*delta*k*L := by
    have hcont : ContinuousOn P (Set.Icc (1/2:ℝ) 1) := hP.mono (Set.Icc_subset_Icc_left (by norm_num))
    have hbound (t : ℝ) (ht : t ∈ Set.Ioo (1/2:ℝ) 1) : |dP t| ≤ 3*C*delta*k*L := by
      have ht' : t ∈ Set.Ioo 0 1 := ⟨by linarith [ht.1], ht.2⟩
      have hte : 0 < t+eps := by linarith [ht.1]
      have h1 : t/(t+eps) ≤ 1 := (div_le_iff₀ hte).2 (by linarith)
      have h2 : 1/(t+eps) ≤ 2 := (div_le_iff₀ hte).2 (by linarith [ht.1])
      have hd' : delta^2/h ≤ delta := (div_le_iff₀ hh).2 (by nlinarith)
      have h3 : C*delta^2*k*L/(h*(t+eps)) ≤ 2*C*delta*k*L := by
        have he : C*delta^2*k*L/(h*(t+eps)) = (C*k*L)*(delta^2/h)*(1/(t+eps)) := by field_simp <;> ring
        rw [he]
        have hmul := mul_le_mul hd' h2 (by positivity : 0 ≤ 1/(t+eps)) hd
        have hmul' := mul_le_mul_of_nonneg_left hmul (show 0 ≤ C*k*L by positivity)
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C*delta*k*L by positivity)
      linarith [h24 t ht']
    have h := abs_increment_le_constant (by norm_num : (1/2:ℝ) ≤ 1) hcont
      (fun t ht => hdP t ⟨by linarith [ht.1], ht.2⟩) hbound
    have hn : 0 ≤ 3*C*delta*k*L := by positivity
    linarith
  have hmid (hc : (h*m^3)^2 < (1/m^3)^2) : |P ((1/m^3)^2)-P ((h*m^3)^2)| ≤ 5*C*delta*k*L := by
    have hs : Set.Icc ((h*m^3)^2) ((1/m^3)^2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hminus (hplus'.trans (by norm_num))
    have hs' : Set.Ioo ((h*m^3)^2) ((1/m^3)^2) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo hminus (hplus'.trans (by norm_num))
    exact middle_cost hC hh hd hhd hk hL hm hr hrm hc.le (hP.mono hs)
      (fun t ht => hdP t (hs' ht)) (fun t ht => hG t (hs' ht))
  have htotal := combine_dropout_intervals P hminus hplus hplus'
    (Eouter := C*h*k*L) (Emiddle := 5*C*delta*k*L) (Elate := 3*C*delta*k*L)
    (by positivity) (by positivity) hH hmid hlate
  have hcompare := mul_le_mul_of_nonneg_right hhd (show 0 ≤ 8*C*k*L by positivity)
  nlinarith

end SectionTwoCompletion

section LogisticDirectional

variable {J : Type*} [Fintype J]

/-- Directional first derivative in Appendix A.1. -/
lemma logistic_line_deriv (h : ℝ) (hh : h ≠ 0) (x a z : J → ℝ) (t : ℝ) :
    HasDerivAt (fun t => logistic h (fun j => x j+t*z j) a)
      (-h⁻¹ * logistic h (fun j => x j+t*z j) a *
        ∑ j, weight h (fun j => x j+t*z j) a j*z j) t := by
  let e := fun t : ℝ => fun j => Real.exp ((x j+t*z j-a j)/h)
  have hd (j : J) : HasDerivAt (fun t => e t j) (e t j*(z j/h)) t := by
    unfold e
    convert ((((hasDerivAt_id t).mul_const (z j)).const_add (x j)).sub_const (a j)).div_const h |>.exp using 1
    simp only [id_eq]
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
  have hsum := hs.const_add 1
  have hp : 0 < 1+∑ j, e t j := by dsimp [e]; positivity
  have hinv := hsum.inv hp.ne'
  unfold logistic weight
  convert hinv using 1
  change -h⁻¹ * (1+∑ j, e t j)⁻¹ * (∑ j, (1+∑ k, e t k)⁻¹*e t j*z j) = _
  have he : ∑ j, (1+∑ k, e t k)⁻¹*e t j*z j = (1+∑ k, e t k)⁻¹*∑ j, e t j*z j := by simp [Finset.mul_sum, mul_assoc]
  rw [he]
  have he' : ∑ j, e t j*(z j/h) = (∑ j, e t j*z j)/h := by rw [Finset.sum_div]; simp [mul_div_assoc]
  rw [he']
  field_simp <;> ring

/-- Directional derivative of a face probability, as in Appendix A.1. -/
lemma weight_line_deriv (h : ℝ) (hh : h ≠ 0) (x a z : J → ℝ) (t : ℝ) (j : J) :
    HasDerivAt (fun t => weight h (fun k => x k+t*z k) a j)
      (h⁻¹ * weight h (fun k => x k+t*z k) a j *
        (z j-∑ k, weight h (fun k => x k+t*z k) a k*z k)) t := by
  have hF := logistic_line_deriv h hh x a z t
  have he := ((((hasDerivAt_id t).mul_const (z j)).const_add (x j)).sub_const (a j)).div_const h |>.exp
  unfold weight at *
  convert hF.mul he using 1
  simp only [id_eq]
  ring

/-- Directional derivative of the logistic face density. The explicit
factor of three controls the shift estimates in Appendices B and G. -/
lemma faceDensity_line_deriv (h : ℝ) (hh : h ≠ 0) (x a z : J → ℝ) (t : ℝ) (j : J) :
    HasDerivAt (fun t => faceDensity h (fun k => x k+t*z k) a j)
      (h⁻¹ * faceDensity h (fun k => x k+t*z k) a j *
        (z j-2*∑ k, weight h (fun k => x k+t*z k) a k*z k)) t := by
  have hF := logistic_line_deriv h hh x a z t
  have hPi := weight_line_deriv h hh x a z t j
  unfold faceDensity
  convert (hF.const_mul h⁻¹).mul hPi using 1
  ring

end LogisticDirectional

section AbsoluteRademacher

variable {J : Type*} [Fintype J] [Nonempty J]

def positiveLinearMax {n : ℕ} (B : J → Vec n) (x : Cube n) : ℝ :=
  max 0 (finiteMax (fun j => ∑ i, B j i * sign (x i)))

def absoluteLinearMax {n : ℕ} (B : J → Vec n) (x : Cube n) : ℝ :=
  finiteMax (fun j => |∑ i, B j i * sign (x i)|)

def extendZero {n : ℕ} (B : J → Vec n) : Option J → Vec n := fun j => j.elim 0 B

lemma positiveLinearMax_eq_option {n : ℕ} (B : J → Vec n) (x : Cube n) :
    positiveLinearMax B x = finiteMax (fun j => ∑ i, extendZero B j i * sign (x i)) := by
  apply le_antisymm
  · apply max_le
    · have h := le_finiteMax (fun j => ∑ i, extendZero B j i * sign (x i)) none
      simpa [extendZero] using h
    · apply finiteMax_le
      intro j
      exact le_finiteMax (fun j => ∑ i, extendZero B j i * sign (x i)) (some j)
  · apply finiteMax_le
    intro j
    cases j with
    | none => simp [extendZero, positiveLinearMax]
    | some j => exact (le_finiteMax (fun j => ∑ i, B j i * sign (x i)) j).trans (le_max_right _ _)

lemma positiveLinearMax_contract {n : ℕ} (B W : J → Vec n)
    (h : ∀ i j k, |extendZero W j i-extendZero W k i| ≤ |extendZero B j i-extendZero B k i|) :
    (∑ x : Cube n, positiveLinearMax W x) ≤ ∑ x : Cube n, positiveLinearMax B x := by
  simp_rw [positiveLinearMax_eq_option]
  exact contraction_all (extendZero W) (extendZero B) h

def allFlip {n : ℕ} : Cube n ≃ Cube n :=
  Function.Involutive.toPerm (fun x i => !x i) (by intro x; funext i; simp)

lemma absoluteLinearMax_le_positive_pair {n : ℕ} (B : J → Vec n) (x : Cube n) :
    absoluteLinearMax B x ≤ positiveLinearMax B x + positiveLinearMax B (allFlip x) := by
  apply finiteMax_le
  intro j
  have h1 : ∑ i, B j i * sign (x i) ≤ positiveLinearMax B x :=
    (le_finiteMax (fun j => ∑ i, B j i * sign (x i)) j).trans (le_max_right _ _)
  have h2 : -(∑ i, B j i * sign (x i)) ≤ positiveLinearMax B (allFlip x) := by
    have h := (le_finiteMax (fun j => ∑ i, B j i * sign ((allFlip x) i)) j).trans (le_max_right 0 _)
    change (∑ i, B j i * sign (!(x i))) ≤ positiveLinearMax B (allFlip x) at h
    simpa [sign_not, mul_neg, ← Finset.sum_neg_distrib] using h
  have hp : 0 ≤ positiveLinearMax B x := le_max_left _ _
  have hn : 0 ≤ positiveLinearMax B (allFlip x) := le_max_left _ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma sum_absoluteLinearMax_le_two_positive {n : ℕ} (B : J → Vec n) :
    (∑ x : Cube n, absoluteLinearMax B x) ≤ 2*(∑ x : Cube n, positiveLinearMax B x) := by
  calc
    _ ≤ ∑ x, (positiveLinearMax B x+positiveLinearMax B (allFlip x)) := Finset.sum_le_sum (fun x _ => absoluteLinearMax_le_positive_pair B x)
    _ = _ := by rw [Finset.sum_add_distrib, allFlip.sum_comp (positiveLinearMax B)]; ring

lemma positiveLinearMax_scaled_bound {n : ℕ} (B : J → Vec n) {c : ℝ} (hc : 0 ≤ c) (x : Cube n) :
    positiveLinearMax (fun j i => c*B j i) x ≤ c*absoluteLinearMax B x := by
  apply max_le
  · apply mul_nonneg hc
    obtain ⟨j, hj⟩ := exists_finiteMax (fun j => |∑ i, B j i * sign (x i)|)
    unfold absoluteLinearMax
    rw [← hj]
    positivity
  · apply finiteMax_le
    intro j
    have he : ∑ i, c*B j i*sign (x i) = c*∑ i, B j i*sign (x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_finiteMax (fun j => |∑ i, B j i*sign (x i)|) j)) hc

/-- The absolute contraction inequality (C.4). Both expectations are
multiplied by the cardinality of the sign cube. -/
lemma square_rademacher_contraction {n : ℕ} (B : J → Vec n) {eta : ℝ} (hη : 0 ≤ eta)
    (hB : ∀ j i, |B j i| ≤ eta) :
    (∑ x : Cube n, absoluteLinearMax (fun j i => (B j i)^2) x) ≤
      4*eta*(∑ x : Cube n, absoluteLinearMax B x) := by
  let W := fun j i => (B j i)^2
  let D := fun j i => 2*eta*B j i
  have hE (j : Option J) (i : Fin n) : |extendZero B j i| ≤ eta := by
    cases j <;> simp [extendZero, hη, hB]
  have hW (j : Option J) (i : Fin n) : extendZero W j i = (extendZero B j i)^2 := by cases j <;> simp [extendZero, W]
  have hD (j : Option J) (i : Fin n) : extendZero D j i = 2*eta*extendZero B j i := by cases j <;> simp [extendZero, D]
  have hcont := positiveLinearMax_contract D W (fun i j k => by
    rw [hW, hW, hD, hD]
    exact square_contraction hη (hE j i) (hE k i))
  calc
    _ ≤ 2*(∑ x, positiveLinearMax W x) := sum_absoluteLinearMax_le_two_positive W
    _ ≤ 2*(∑ x, positiveLinearMax D x) := mul_le_mul_of_nonneg_left hcont (by norm_num)
    _ ≤ 2*(∑ x, (2*eta)*absoluteLinearMax B x) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun x _ => positiveLinearMax_scaled_bound B (show 0 ≤ 2*eta by positivity) x)) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

end AbsoluteRademacher

section MaskMoment

/-- The marginal probability of a retained coordinate of the independent
mask vector is the calibrated retention probability. -/
lemma mask_marginal {n : ℕ} (t : ℝ) (i : Fin n) :
    ∑ mask : Cube n, maskMass t mask * (if mask i then (1:ℝ) else 0) = retainProb t := by
  classical
  let f := fun (_ : Fin n) (b : Bool) => if b then retainProb t else 1-retainProb t
  let g := fun j (b : Bool) => if j=i then f j b*(if b then (1:ℝ) else 0) else f j b
  have heq (mask : Cube n) : maskMass t mask*(if mask i then (1:ℝ) else 0) = ∏ j, g j (mask j) := by
    have hm : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    change (∏ j, f j (mask j))*(if mask i then (1:ℝ) else 0) = ∏ j, g j (mask j)
    rw [← Finset.prod_erase_mul _ _ hm, ← Finset.prod_erase_mul _ _ hm]
    have hprod : ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, g j (mask j) = ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, f j (mask j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [g, (Finset.mem_erase.mp hj).1]
    rw [hprod]
    simp [g, mul_assoc]
  simp_rw [heq]
  rw [← Fintype.prod_sum g]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have h1 : ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, ∑ b, g j b = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [g, f, (Finset.mem_erase.mp hj).1, Fintype.univ_bool]
  rw [h1, one_mul]
  simp [g, f, Fintype.univ_bool]

/-- The second-moment multiplier after masking and amplitude scaling. -/
lemma masked_second_multiplier {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
    ∑ mask : Cube n, maskMass t mask * (if mask i then (amplitude t)^2 else 0) = 1-t := by
  have hEq (mask : Cube n) : maskMass t mask * (if mask i then (amplitude t)^2 else 0) =
    (amplitude t)^2 * (maskMass t mask * (if mask i then (1:ℝ) else 0)) := by
    cases mask i <;> simp <;> ring
  simp_rw [hEq]
  rw [← Finset.mul_sum, mask_marginal, mul_comm, calibrated_second ht]

/-- The third-moment multiplier after masking and amplitude scaling. -/
lemma masked_third_multiplier {n : ℕ} (t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
    ∑ mask : Cube n, maskMass t mask * (if mask i then (amplitude t)^3 else 0) = 1-t^2 := by
  have hEq (mask : Cube n) : maskMass t mask * (if mask i then (amplitude t)^3 else 0) =
    (amplitude t)^3 * (maskMass t mask * (if mask i then (1:ℝ) else 0)) := by
    cases mask i <;> simp <;> ring
  simp_rw [hEq]
  rw [← Finset.mul_sum, mask_marginal, mul_comm, calibrated_third ht]

end MaskMoment

section VariancePartition

/-- Hoeffding's inequality for a sum of fixed coefficients with independent
fair signs, in finite-average form. See [6], cited in Appendix H. -/
axiom hoeffding_fair_signs {n : ℕ} (v : Vec n) (u : ℝ) (hu : 0 < u) :
    (∑ x : Cube n, if u < |∑ i, sign (x i)*v i| then (1:ℝ) else 0) /
      (Fintype.card (Cube n) : ℝ) ≤ 2*Real.exp (-(u^2)/(2*∑ i, (v i)^2))

/-- The deterministic variance-balanced partition in Appendix H, Step 2.
For each face j, the variance shares have total one and each contribution
is bounded by δ². -/
lemma variance_balanced_partition {n : ℕ} {J : Type*} [Fintype J] (v : J → Vec n) {delta : ℝ}
    (hd : 0 < delta) (hv : ∀ j i, 0 ≤ v j i ∧ v j i ≤ delta^2)
    (hsum : ∀ j, ∑ i, v j i = 1)
    (hsmall : 2*(Fintype.card J : ℝ)*Real.exp (-(1:ℝ)/(18*delta^2)) < 1) :
    ∃ S : Finset (Fin n), ∀ j, (∑ i ∈ S, v j i) ∈ Set.Icc (1/3:ℝ) (2/3) ∧
      (∑ i ∈ Sᶜ, v j i) ∈ Set.Icc (1/3:ℝ) (2/3) := by
  classical
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hsq (j : J) : ∑ i, (v j i)^2 ≤ delta^2 := by
    calc
      _ ≤ ∑ i, delta^2*v j i := by
        apply Finset.sum_le_sum
        intro i _
        simpa [pow_two] using mul_le_mul_of_nonneg_right (hv j i).2 (hv j i).1
      _ = _ := by rw [← Finset.mul_sum, hsum]; ring
  have hsqpos (j : J) : 0 < ∑ i, (v j i)^2 := by
    have hn : 0 ≤ ∑ i, (v j i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra! h
    have heq := le_antisymm h hn
    have h0 (i : Fin n) : (v j i)^2 = 0 := le_antisymm
      ((Finset.single_le_sum (fun k _ => sq_nonneg (v j k)) (Finset.mem_univ i)).trans_eq heq) (sq_nonneg _)
    have hs : ∑ i, v j i = 0 := Finset.sum_eq_zero (fun i _ => eq_zero_of_pow_eq_zero (h0 i))
    rw [hsum] at hs
    norm_num at hs
  let bad := fun (j : J) (x : Cube n) => (1/3:ℝ) < |∑ i, sign (x i)*v j i|
  have hbad (j : J) : (∑ x : Cube n, if bad j x then (1:ℝ) else 0) ≤ N*(2*Real.exp (-(1:ℝ)/(18*delta^2))) := by
    have h := hoeffding_fair_signs (v j) (1/3) (by norm_num)
    have h' := (div_le_iff₀ hN).mp h
    change (∑ x : Cube n, if bad j x then (1:ℝ) else 0) ≤ _ at h'
    have hle : -((1/3:ℝ)^2)/(2*∑ i, (v j i)^2) ≤ -(1:ℝ)/(18*delta^2) := by
      have hpos : 0 < 2*∑ i, (v j i)^2 := mul_pos (by norm_num) (hsqpos j)
      have hdpos : 0 < 18*delta^2 := by positivity
      apply (div_le_div_iff₀ hpos hdpos).2
      nlinarith [hsq j]
    have hr := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num : 0 ≤ (2:ℝ))
    calc
      _ ≤ 2*Real.exp (-((1/3:ℝ)^2)/(2*∑ i, (v j i)^2))*N := h'
      _ ≤ (2*Real.exp (-(1:ℝ)/(18*delta^2)))*N := mul_le_mul_of_nonneg_right hr hN.le
      _ = _ := mul_comm _ _
  have hex : ∃ x : Cube n, ∀ j, ¬bad j x := by
    by_contra! h
    have hcount (x : Cube n) : (1:ℝ) ≤ ∑ j, if bad j x then (1:ℝ) else 0 := by
      obtain ⟨j, hj⟩ := h x
      have hsingle := Finset.single_le_sum (f := fun j => if bad j x then (1:ℝ) else 0)
        (fun k _ => by change 0 ≤ (if bad k x then (1:ℝ) else 0); split_ifs <;> norm_num) (Finset.mem_univ j)
      simpa [hj] using hsingle
    have hc := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hcount x)
    rw [Finset.sum_comm] at hc
    have hc' : N ≤ ∑ j, ∑ x : Cube n, if bad j x then (1:ℝ) else 0 := by simpa [N] using hc
    have hb : (∑ j, ∑ x : Cube n, if bad j x then (1:ℝ) else 0) ≤ (Fintype.card J:ℝ)*(N*(2*Real.exp (-(1:ℝ)/(18*delta^2)))) := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => hbad j)
      simpa [nsmul_eq_mul] using this
    have hlt := mul_lt_mul_of_pos_right hsmall hN
    linarith [hc'.trans hb]
  obtain ⟨x, hx⟩ := hex
  let S := (Finset.univ : Finset (Fin n)).filter (fun i => x i = true)
  refine ⟨S, ?_⟩
  intro j
  have heq : ∑ i, sign (x i)*v j i = 2*∑ i ∈ S, v j i - 1 := by
    have hs (i : Fin n) : sign (x i)*v j i = (if x i = true then 2*v j i else 0) - v j i := by
      cases x i <;> simp [sign] <;> ring
    simp_rw [hs]
    rw [Finset.sum_sub_distrib, hsum, ← Finset.sum_filter, ← Finset.mul_sum]
  have hj : |∑ i, sign (x i)*v j i| ≤ 1/3 := le_of_not_gt (hx j)
  rw [heq] at hj
  have hcomp : (∑ i ∈ S, v j i) + (∑ i ∈ Sᶜ, v j i) = 1 := by
    rw [Finset.sum_add_sum_compl, hsum]
  have hb := abs_le.mp hj
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end VariancePartition

section TaylorKernels

/-- The signed weight ν_t(s) of (B.13). -/
def taylorWeight (eta s : ℝ) : ℝ := 2*(1+eta-(1+2*eta)*s)

lemma taylorWeight_mass (eta : ℝ) : (∫ s in (0:ℝ)..1, taylorWeight eta s) = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun s => 2*(1+eta)*s-(1+2*eta)*s^2) (taylorWeight eta s) s := by
    convert ((hasDerivAt_id s).const_mul (2*(1+eta))).sub (((hasDerivAt_id s).pow 2).const_mul (1+2*eta)) using 1
    simp [taylorWeight]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by apply Continuous.intervalIntegrable; unfold taylorWeight; fun_prop)]
  ring

lemma taylorWeight_first (eta : ℝ) : (∫ s in (0:ℝ)..1, s*taylorWeight eta s) = (1-eta)/3 := by
  have hd (s : ℝ) : HasDerivAt (fun s => (1+eta)*s^2-(2*(1+2*eta)/3)*s^3) (s*taylorWeight eta s) s := by
    convert (((hasDerivAt_id s).pow 2).const_mul (1+eta)).sub (((hasDerivAt_id s).pow 3).const_mul (2*(1+2*eta)/3)) using 1
    simp [taylorWeight]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by apply Continuous.intervalIntegrable; unfold taylorWeight; fun_prop)]
  ring

/-- The inner Taylor integral evaluated in Appendix B.2 to obtain the
fourth-order kernel a_t(s). -/
lemma taylorWeight_second_integral (eta s : ℝ) :
    (∫ v in s..1, (v-s)*taylorWeight eta v) = (1-s)^2*(1-eta-(1+2*eta)*s)/3 := by
  have hd (v : ℝ) : HasDerivAt
      (fun v => 2*(1+eta)*(v^2/2-s*v)-2*(1+2*eta)*(v^3/3-s*v^2/2))
      ((v-s)*taylorWeight eta v) v := by
    have h2 := ((hasDerivAt_id v).pow 2).div_const 2
    have h3 := ((hasDerivAt_id v).pow 3).div_const 3
    have h1 := (hasDerivAt_id v).const_mul s
    have h4 := (((hasDerivAt_id v).pow 2).const_mul s).div_const 2
    convert ((h2.sub h1).const_mul (2*(1+eta))).sub ((h3.sub h4).const_mul (2*(1+2*eta))) using 1
    simp [taylorWeight]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by apply Continuous.intervalIntegrable; unfold taylorWeight; fun_prop)]
  ring

/-- The fourth-order remainder kernels (B.9). -/
def kernelA (gamma eta s : ℝ) : ℝ := gamma^2/6*(1-s)^2*(eta-1+(1+2*eta)*s)
def kernelB (t s : ℝ) : ℝ := (1-t)/2*(1-s)
def kernelC (t eta : ℝ) : ℝ := (1-t)/6*(1-eta)

lemma kernelA_from_taylor (gamma eta s : ℝ) :
    kernelA gamma eta s = -gamma^2/2*(∫ v in s..1, (v-s)*taylorWeight eta v) := by
  rw [taylorWeight_second_integral, kernelA]
  ring

/-- Uniform absolute integrability of the three scalar kernels for the
calibrated path on the unit interval. Here η=(1-t)/(1+t). -/
lemma calibrated_kernel_bounds (t s : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |kernelA (amplitude t) ((1-t)/(1+t)) s| + |kernelB t s| + |kernelC t ((1-t)/(1+t))| ≤ 4 := by
  let eta := (1-t)/(1+t)
  have het0 : 0 ≤ eta := div_nonneg (by linarith [ht.2]) (by linarith [ht.1])
  have het1 : eta ≤ 1 := (div_le_iff₀ (by linarith [ht.1] : 0 < 1+t)).2 (by linarith [ht.1])
  have ht0 := ht.1
  have ht1 := ht.2
  have hs0 := hs.1
  have hs1 := hs.2
  have hA1 : 0 ≤ amplitude t^2/6 := by positivity
  have hA2 : amplitude t^2/6 ≤ 2/3 := by unfold amplitude; nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hA3 : 0 ≤ (1-s)^2 := sq_nonneg _
  have hA4 : (1-s)^2 ≤ 1 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hA5 : |eta-1+(1+2*eta)*s| ≤ 3 := by
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg het0 hs0]
    · nlinarith [mul_nonneg het0 (sub_nonneg.mpr hs1)]
  have hA : |kernelA (amplitude t) eta s| ≤ 2 := by
    rw [kernelA, abs_mul, abs_mul, abs_of_nonneg hA1, abs_of_nonneg hA3]
    calc
      _ ≤ (2/3)*1*3 := mul_le_mul (mul_le_mul hA2 hA4 hA3 (by norm_num)) hA5 (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hB : |kernelB t s| ≤ 1/2 := by
    rw [kernelB, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) (by norm_num)) (by linarith))]
    nlinarith [mul_nonneg ht0 hs0, mul_nonneg (sub_nonneg.mpr ht1) hs0]
  have hC : |kernelC t eta| ≤ 1/6 := by
    rw [kernelC, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) (by norm_num)) (by linarith))]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) het0]
  linarith

/-- The signed cubic coefficient of (B.15), equivalently (B.17). -/
lemma cubic_coefficient {t gamma gamma' : ℝ} (hg : gamma ≠ 0) :
    -gamma*(1-(1-t)*gamma'/gamma)/6 = ((1-t)*gamma'-gamma)/6 := by
  field_simp <;> ring

lemma third_multiplier_derivative {gamma : ℝ → ℝ} {t gamma' : ℝ} (hg : HasDerivAt gamma gamma' t) :
    HasDerivAt (fun s => (1-s)*gamma s) ((1-t)*gamma'-gamma t) t := by
  convert ((hasDerivAt_id t).const_sub 1).mul hg using 1
  simp
  ring

end TaylorKernels

end
end CCK

#print axioms CCK.rademacher_boundary
#print axioms CCK.contraction_all
#print axioms CCK.null_contrast_summands
#print axioms CCK.envelope_relative_moments
#print axioms CCK.gaussianWidth_upper
#print axioms CCK.averaged_smoothing_bound
#print axioms CCK.paths_meet
#print axioms CCK.gaussian_ibp_bounded
#print axioms CCK.entropy_heat_equation
#print axioms CCK.middle_increment_le
#print axioms CCK.dimension_rate

#print axioms CCK.expected_maximum_comparison
#print axioms CCK.exponential_race_probability
#print axioms CCK.square_rademacher_contraction
#print axioms CCK.variance_balanced_partition
#print axioms CCK.taylorWeight_second_integral
#print axioms CCK.entropy_displacement_exists
#print axioms CCK.log_regularized_density_lipschitz
#print axioms CCK.covariance_square_factor
#print axioms CCK.dropout_cost_from_path_estimates
