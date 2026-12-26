import Mathlib

open scoped BigOperators InnerProductSpace
open scoped Topology
open MeasureTheory Filter Real ProbabilityTheory

noncomputable section

namespace AdaptiveHuber

/-! ## Huber loss and its derivative -/

/-- The clipping derivative of the Huber loss, `x ↦ max (-τ) (min τ x)`. -/
def clip (τ x : ℝ) : ℝ := max (-τ) (min τ x)

/-- Huber loss as the integral of its continuous clipping derivative.  This is equivalent to
Definition 1 of the paper, proved in `huberLoss_eq_piecewise`. -/
def huberLoss (τ x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, clip τ s

lemma clip_mono (τ : ℝ) : Monotone (clip τ) := by
  intro x y hxy
  unfold clip
  exact max_le_max_left (-τ) (min_le_min_left τ hxy)

@[fun_prop] lemma continuous_clip (τ : ℝ) : Continuous (clip τ) := by
  unfold clip
  fun_prop

lemma clip_eq_self {τ x : ℝ} (h : |x| ≤ τ) : clip τ x = x := by
  rw [abs_le] at h
  unfold clip
  rw [min_eq_right h.2, max_eq_right h.1]

lemma clip_eq_of_ge {τ x : ℝ} (hτ : 0 ≤ τ) (h : τ ≤ x) : clip τ x = τ := by
  unfold clip
  rw [min_eq_left h, max_eq_right (by linarith)]

lemma clip_eq_of_le {τ x : ℝ} (hτ : 0 ≤ τ) (h : x ≤ -τ) : clip τ x = -τ := by
  unfold clip
  have hx : x ≤ τ := by linarith
  rw [min_eq_right hx, max_eq_left h]

lemma abs_clip_le (τ x : ℝ) (hτ : 0 ≤ τ) : |clip τ x| ≤ τ := by
  unfold clip
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma clip_odd (τ : ℝ) (hτ : 0 ≤ τ) (x : ℝ) : clip τ (-x) = -clip τ x := by
  by_cases hlow : x ≤ -τ
  · rw [clip_eq_of_le hτ hlow]
    have hneg : τ ≤ -x := by linarith
    rw [clip_eq_of_ge hτ hneg]
    ring
  · by_cases hhigh : τ ≤ x
    · rw [clip_eq_of_ge hτ hhigh]
      have hneg : -x ≤ -τ := by linarith
      rw [clip_eq_of_le hτ hneg]
    · have hx1 : -τ ≤ x := le_of_not_ge hlow
      have hx2 : x ≤ τ := le_of_not_ge hhigh
      have hxabs : |x| ≤ τ := abs_le.2 ⟨hx1, hx2⟩
      have hnxabs : |-x| ≤ τ := by simpa using hxabs
      rw [clip_eq_self hxabs, clip_eq_self hnxabs]

lemma huberLoss_neg (τ : ℝ) (hτ : 0 ≤ τ) (x : ℝ) : huberLoss τ (-x) = huberLoss τ x := by
  unfold huberLoss
  calc
    (∫ s in (0 : ℝ)..(-x), clip τ s)
        = -(∫ s in (-x)..(0 : ℝ), clip τ s) := by
      rw [intervalIntegral.integral_symm]
    _ = -(∫ s in (-x)..(0 : ℝ), -clip τ (-s)) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      simpa using (clip_odd τ hτ (-s))
    _ = (∫ s in (-x)..(0 : ℝ), clip τ (-s)) := by
      rw [intervalIntegral.integral_neg]
      ring
    _ = ∫ s in (0 : ℝ)..x, clip τ s := by
      simpa using (intervalIntegral.integral_comp_neg (f := clip τ) (a := -x) (b := (0 : ℝ)))

lemma huberLoss_nonneg_of_nonneg {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 ≤ x) :
    0 ≤ huberLoss τ x := by
  unfold huberLoss
  have hnonneg : ∀ s ∈ Set.Ioc (0 : ℝ) x, 0 ≤ clip τ s := by
    intro s hs
    unfold clip
    have hmin : 0 ≤ min τ s := le_min hτ (le_of_lt hs.1)
    exact le_max_iff.2 (Or.inr hmin)
  rw [intervalIntegral.integral_of_le hx]
  exact setIntegral_nonneg measurableSet_Ioc hnonneg

lemma huberLoss_nonneg (τ : ℝ) (hτ : 0 ≤ τ) (x : ℝ) : 0 ≤ huberLoss τ x := by
  by_cases hx : 0 ≤ x
  · exact huberLoss_nonneg_of_nonneg hτ hx
  · rw [← huberLoss_neg τ hτ]
    exact huberLoss_nonneg_of_nonneg hτ (by linarith)

lemma huberLoss_zero (τ : ℝ) : huberLoss τ 0 = 0 := by
  unfold huberLoss
  simp

lemma intervalIntegral_clip_Icc (τ a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ τ) :
    (∫ s in a..b, clip τ s) = (b ^ 2 - a ^ 2) / 2 := by
  have hcongr : Set.EqOn (clip τ) (fun s : ℝ => s) (Set.uIcc a b) := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    exact clip_eq_self (by rw [abs_of_nonneg (ha.trans hs.1)]; exact hs.2.trans hb)
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  exact integral_id

lemma intervalIntegral_clip_const (τ a b : ℝ) (hab : a ≤ b)
    (h : ∀ s ∈ Set.Ioc a b, clip τ s = τ) :
    (∫ s in a..b, clip τ s) = τ * (b - a) := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc h]
  rw [setIntegral_const]
  simp [Measure.real_def, Real.volume_Ioc, hab, mul_comm]

lemma huberLoss_eq_piecewise (τ x : ℝ) (hτ : 0 < τ) :
    huberLoss τ x = if |x| ≤ τ then x ^ 2 / 2 else τ * |x| - τ ^ 2 / 2 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y →
      huberLoss τ y = if y ≤ τ then y ^ 2 / 2 else τ * y - τ ^ 2 / 2 := by
    intro y hy
    by_cases hyτ : y ≤ τ
    · rw [if_pos hyτ]
      have h := intervalIntegral_clip_Icc τ 0 y le_rfl hy hyτ
      simpa [huberLoss] using h
    · have hyτ' : τ ≤ y := by linarith
      rw [if_neg hyτ]
      unfold huberLoss
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := τ) (c := y)
        ((continuous_clip τ).intervalIntegrable _ _)
        ((continuous_clip τ).intervalIntegrable _ _)]
      have h1 := intervalIntegral_clip_Icc τ 0 τ le_rfl hτ.le le_rfl
      have h2 : (∫ s in τ..y, clip τ s) = τ * (y - τ) :=
        intervalIntegral_clip_const τ τ y hyτ'
          (fun s hs => clip_eq_of_ge hτ.le (le_of_lt hs.1))
      rw [h1, h2]
      ring
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact hnonneg x hx
  · have hxneg : x < 0 := by linarith
    have hy : 0 ≤ -x := by linarith
    rw [← huberLoss_neg τ hτ.le]
    rw [hnonneg (-x) hy]
    rw [abs_of_neg hxneg]
    by_cases hle : -x ≤ τ
    · rw [if_pos hle, if_pos hle]
      ring
    · rw [if_neg hle, if_neg hle]

lemma huberLoss_ge_linear (τ x : ℝ) (hτ : 0 ≤ τ) :
    τ * |x| - τ ^ 2 / 2 ≤ huberLoss τ x := by
  by_cases hτ0 : τ = 0
  · subst τ
    have hzero : clip 0 = fun _ : ℝ => 0 := by
      funext s
      unfold clip
      simp
    simp [huberLoss, hzero]
  have hpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
  by_cases hx : |x| ≤ τ
  · rw [huberLoss_eq_piecewise τ x hpos, if_pos hx]
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    have hnonneg : 0 ≤ (τ - |x|) ^ 2 / 2 := by positivity
    nlinarith [hsq, hnonneg]
  · rw [huberLoss_eq_piecewise τ x hpos, if_neg hx]

lemma hasDerivAt_huberLoss (τ x : ℝ) : HasDerivAt (huberLoss τ) (clip τ x) x := by
  unfold huberLoss
  have hc : Continuous (clip τ) := continuous_clip τ
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt

lemma deriv_huberLoss (τ x : ℝ) : deriv (huberLoss τ) x = clip τ x :=
  (hasDerivAt_huberLoss τ x).deriv

lemma differentiable_huberLoss (τ : ℝ) : Differentiable ℝ (huberLoss τ) :=
  fun x => (hasDerivAt_huberLoss τ x).differentiableAt

@[fun_prop]
lemma huberLoss_continuous (τ : ℝ) : Continuous (huberLoss τ) :=
  (differentiable_huberLoss τ).continuous

lemma huberLoss_convex (τ : ℝ) (hτ : 0 ≤ τ) : ConvexOn ℝ Set.univ (huberLoss τ) := by
  apply Monotone.convexOn_univ_of_deriv (differentiable_huberLoss τ)
  intro x y hxy
  simpa [deriv_huberLoss] using clip_mono τ hxy

/-! ## Euclidean vectors, fixed designs, and empirical loss -/

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def vecOf {d : ℕ} (f : Fin d → ℝ) : Vec d := WithLp.toLp 2 f

lemma inner_vecOf {d : ℕ} (f : Fin d → ℝ) (v : Vec d) :
    ⟪vecOf f, v⟫_ℝ = ∑ j, f j * v j := by
  simp [vecOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma inner_eq_sum {d : ℕ} (u v : Vec d) : ⟪u, v⟫_ℝ = ∑ j, u j * v j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma norm_sq_eq_sum {d : ℕ} (v : Vec d) : ‖v‖ ^ 2 = ∑ j, (v j) ^ 2 := by
  simpa using EuclideanSpace.norm_sq_eq v

lemma norm_le_sqrt_mul_of_coord_bound {d : ℕ} (v : Vec d) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, |v j| ≤ c) : ‖v‖ ≤ Real.sqrt d * c := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ j : Fin d, ‖v j‖ ^ 2) ≤ ∑ _j : Fin d, c ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [Real.norm_eq_abs]
      exact (sq_le_sq).2 (by simpa [abs_of_nonneg hc] using h j)
    calc
      (∑ j : Fin d, ‖v j‖ ^ 2) ≤ ∑ _j : Fin d, c ^ 2 := hsum
      _ = (d : ℝ) * c ^ 2 := by simp
      _ = (Real.sqrt d * c) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hc' : 0 ≤ Real.sqrt d * c := mul_nonneg (Real.sqrt_nonneg _) hc
  have := (sq_le_sq).1 hsq
  simpa [abs_of_nonneg (norm_nonneg v), abs_of_nonneg hc'] using this

variable {n d : ℕ} [NeZero n] [NeZero d]

def avgGramQuad (x : Fin n → Vec d) (u : Vec d) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, (⟪x i, u⟫_ℝ) ^ 2

/-- Condition 1 in spectral/quadratic-form form. -/
def Condition1 (x : Fin n → Vec d) (cl cu : ℝ) : Prop :=
  0 < cl ∧
    (∀ u : Vec d, cl * ‖u‖ ^ 2 ≤ avgGramQuad x u) ∧
    (∀ u : Vec d, avgGramQuad x u ≤ cu * ‖u‖ ^ 2)

def maxRowL2 (x : Fin n → Vec d) : ℝ :=
  Finset.univ.sup' ⟨(0 : Fin n), Finset.mem_univ _⟩ (fun i => ‖x i‖)

def maxCoord (v : Vec d) : ℝ :=
  Finset.univ.sup' ⟨(0 : Fin d), Finset.mem_univ _⟩ (fun j => |v j|)

def maxRowLinf (x : Fin n → Vec d) : ℝ :=
  Finset.univ.sup' ⟨(0 : Fin n), Finset.mem_univ _⟩ (fun i => maxCoord (x i))

lemma le_maxCoord (v : Vec d) (j : Fin d) : |v j| ≤ maxCoord v :=
  Finset.le_sup' (fun j => |v j|) (Finset.mem_univ j)

lemma le_maxRowL2 (x : Fin n → Vec d) (i : Fin n) : ‖x i‖ ≤ maxRowL2 x :=
  Finset.le_sup' (fun i => ‖x i‖) (Finset.mem_univ i)

lemma le_maxRowLinf (x : Fin n → Vec d) (i : Fin n) (j : Fin d) :
    |x i j| ≤ maxRowLinf x := by
  exact (le_maxCoord (x i) j).trans
    (Finset.le_sup' (fun i => maxCoord (x i)) (Finset.mem_univ i))

lemma maxRowLinf_nonneg (x : Fin n → Vec d) : 0 ≤ maxRowLinf x := by
  have h := le_maxRowLinf x (0 : Fin n) (0 : Fin d)
  exact (abs_nonneg _).trans h

lemma maxRowL2_le_sqrt_mul_linf (x : Fin n → Vec d) :
    maxRowL2 x ≤ Real.sqrt d * maxRowLinf x := by
  unfold maxRowL2
  apply Finset.sup'_le
  intro i _
  apply norm_le_sqrt_mul_of_coord_bound
  · exact maxRowLinf_nonneg x
  · intro j
    exact le_maxRowLinf x i j

lemma maxRowL2_pos {x : Fin n → Vec d} {cl cu : ℝ} (hcond : Condition1 x cl cu) :
    0 < maxRowL2 x := by
  by_contra hnot
  have hle : maxRowL2 x ≤ 0 := le_of_not_gt hnot
  have hzero : ∀ i, x i = 0 := by
    intro i
    have hi : ‖x i‖ ≤ 0 := (le_maxRowL2 x i).trans hle
    exact norm_eq_zero.mp (le_antisymm hi (norm_nonneg _))
  let u : Vec d := EuclideanSpace.single (0 : Fin d) 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hquad : avgGramQuad x u = 0 := by
    unfold avgGramQuad
    simp [hzero]
  have hlow := hcond.2.1 u
  rw [hquad, hu] at hlow
  have hcl := hcond.1
  norm_num at hlow
  linarith

lemma maxRowL2_nonneg (x : Fin n → Vec d) : 0 ≤ maxRowL2 x := by
  exact (norm_nonneg (x 0)).trans (le_maxRowL2 x 0)

def maxInner (x : Fin n → Vec d) (v : Vec d) : ℝ :=
  Finset.univ.sup' ⟨(0 : Fin n), Finset.mem_univ _⟩ (fun i => |⟪x i, v⟫_ℝ|)

lemma maxInner_nonneg (x : Fin n → Vec d) (v : Vec d) : 0 ≤ maxInner x v := by
  unfold maxInner
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun i => |⟪x i, v⟫_ℝ|) (Finset.mem_univ (0 : Fin n)))

lemma maxInner_ge_sqrt_cl {x : Fin n → Vec d} {cl cu : ℝ} (hcond : Condition1 x cl cu)
    {v : Vec d} (hv : ‖v‖ = 1) : Real.sqrt cl ≤ maxInner x v := by
  have hsqsum : (∑ i, (⟪x i, v⟫_ℝ) ^ 2) / (n : ℝ) = avgGramQuad x v := by
    simp [avgGramQuad, div_eq_inv_mul]
  have hlow := hcond.2.1 v
  rw [hv] at hlow
  norm_num at hlow
  have hsum : (n : ℝ) * cl ≤ ∑ i, (⟪x i, v⟫_ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hdiv : cl ≤ (∑ i, (⟪x i, v⟫_ℝ) ^ 2) / (n : ℝ) := by
      simpa [hsqsum] using hlow
    simpa [mul_comm] using (le_div_iff₀ hpos).mp hdiv
  have hpoint : ∀ i, (⟪x i, v⟫_ℝ) ^ 2 ≤ maxInner x v ^ 2 := by
    intro i
    have hle : |⟪x i, v⟫_ℝ| ≤ maxInner x v := by
      unfold maxInner
      exact Finset.le_sup' (fun i => |⟪x i, v⟫_ℝ|) (Finset.mem_univ i)
    have hle' : |⟪x i, v⟫_ℝ| ≤ |maxInner x v| := by
      simpa [abs_of_nonneg (maxInner_nonneg x v)] using hle
    have hsq := (sq_le_sq).2 hle'
    simpa [sq_abs] using hsq
  have hsumle : (∑ i, (⟪x i, v⟫_ℝ) ^ 2) ≤ (n : ℝ) * maxInner x v ^ 2 := by
    calc
      (∑ i, (⟪x i, v⟫_ℝ) ^ 2) ≤ ∑ _i : Fin n, maxInner x v ^ 2 :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = (n : ℝ) * maxInner x v ^ 2 := by simp
  have hcl_sq : cl ≤ maxInner x v ^ 2 := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    nlinarith
  exact Real.sqrt_le_iff.2 ⟨maxInner_nonneg x v, hcl_sq⟩

def empiricalLoss (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ) (β : Vec d) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, huberLoss τ (y i - ⟪x i, β⟫_ℝ)

lemma empiricalLoss_continuous (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ) :
    Continuous (empiricalLoss x y τ) := by
  unfold empiricalLoss
  fun_prop

lemma empiricalLoss_zero_nonneg (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    0 ≤ empiricalLoss x y τ 0 := by
  unfold empiricalLoss
  have hsum : 0 ≤ ∑ i, huberLoss τ (y i - ⟪x i, (0 : Vec d)⟫_ℝ) :=
    Finset.sum_nonneg (fun i _ => huberLoss_nonneg τ hτ _)
  positivity

def gradientLoss (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ) (β : Vec d) : Vec d :=
  vecOf (fun j => -((1 / (n : ℝ)) *
    ∑ i, clip τ (y i - ⟪x i, β⟫_ℝ) * x i j))

lemma inner_gradientLoss (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ) (β v : Vec d) :
    ⟪gradientLoss x y τ β, v⟫_ℝ =
      -((1 / (n : ℝ)) * ∑ i, clip τ (y i - ⟪x i, β⟫_ℝ) * ⟪x i, v⟫_ℝ) := by
  unfold gradientLoss
  rw [inner_vecOf]
  let c : ℝ := 1 / (n : ℝ)
  have hinner_sum : (∑ i, clip τ (y i - ⟪x i, β⟫_ℝ) * ⟪x i, v⟫_ℝ) =
      ∑ i, ∑ j, clip τ (y i - ⟪x i, β⟫_ℝ) * x i j * v j := by
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_eq_sum (x i) v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hinner_sum]
  calc
    (∑ j, (-(c * ∑ i, clip τ (y i - ⟪x i, β⟫_ℝ) * x i j)) * v j)
        = ∑ j, -∑ i, c * (clip τ (y i - ⟪x i, β⟫_ℝ) * x i j) * v j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, neg_mul, Finset.sum_mul]
    _ = ∑ j, ∑ i, -(c * (clip τ (y i - ⟪x i, β⟫_ℝ) * x i j * v j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ j, -(c * (clip τ (y i - ⟪x i, β⟫_ℝ) * x i j * v j)) := Finset.sum_comm
    _ = -∑ i, ∑ j, c * (clip τ (y i - ⟪x i, β⟫_ℝ) * x i j * v j) := by
      simp_rw [Finset.sum_neg_distrib]
    _ = -(c * ∑ i, ∑ j, clip τ (y i - ⟪x i, β⟫_ℝ) * x i j * v j) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

lemma hasDerivAt_empiricalLoss_line (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ)
    (β v : Vec d) (s : ℝ) :
    HasDerivAt (fun t : ℝ => empiricalLoss x y τ (β + t • v))
      ⟪gradientLoss x y τ (β + s • v), v⟫_ℝ s := by
  let r : Fin n → ℝ → ℝ := fun i t => y i - ⟪x i, β + t • v⟫_ℝ
  have hr : ∀ i, HasDerivAt (r i) (-⟪x i, v⟫_ℝ) s := by
    intro i
    have hinner : (fun t : ℝ => ⟪x i, β + t • v⟫_ℝ) = fun t => ⟪x i, β⟫_ℝ + t * ⟪x i, v⟫_ℝ := by
      funext t
      simp [inner_add_right, inner_smul_right]
    have h1 : HasDerivAt (fun t : ℝ => ⟪x i, β + t • v⟫_ℝ) (⟪x i, v⟫_ℝ) s := by
      rw [hinner]
      simpa using ((hasDerivAt_id s).mul_const (⟪x i, v⟫_ℝ)).const_add (⟪x i, β⟫_ℝ)
    have h2 := h1.const_sub (y i)
    simpa using h2
  have hsum : HasDerivAt
      (fun t : ℝ => (1 / (n : ℝ)) * ∑ i, huberLoss τ (r i t))
      ((1 / (n : ℝ)) * ∑ i, clip τ (r i s) * (-⟪x i, v⟫_ℝ)) s := by
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => huberLoss τ (r i t))
          (clip τ (r i s) * (-⟪x i, v⟫_ℝ)) s := by
      intro i _
      exact (hasDerivAt_huberLoss τ (r i s)).comp s (hr i)
    have hsum0 := HasDerivAt.fun_sum hi
    exact hsum0.const_mul (1 / (n : ℝ))
  have hval : ⟪gradientLoss x y τ (β + s • v), v⟫_ℝ =
      (1 / (n : ℝ)) * ∑ i, clip τ (r i s) * (-⟪x i, v⟫_ℝ) := by
    rw [inner_gradientLoss]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa [empiricalLoss, r, hval] using hsum

lemma gradient_eq_zero_of_isMin (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ)
    {β : Vec d} (hmin : ∀ γ, empiricalLoss x y τ β ≤ empiricalLoss x y τ γ) :
    gradientLoss x y τ β = 0 := by
  have hline_min : IsLocalMin (fun t : ℝ => empiricalLoss x y τ (β + t • gradientLoss x y τ β)) 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [univ_mem] with t _
    simpa using hmin (β + t • gradientLoss x y τ β)
  have hder := hasDerivAt_empiricalLoss_line x y τ β (gradientLoss x y τ β) 0
  have hinner0 := hline_min.hasDerivAt_eq_zero hder
  have hinner0' : ⟪gradientLoss x y τ β, gradientLoss x y τ β⟫_ℝ = 0 := by
    simpa using hinner0
  exact (inner_self_eq_zero (𝕜 := ℝ)).1 hinner0'

def maxAbscissa (y : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(0 : Fin n), Finset.mem_univ _⟩ (fun i => |y i|)

lemma maxAbscissa_nonneg (y : Fin n → ℝ) : 0 ≤ maxAbscissa y := by
  unfold maxAbscissa
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun i => |y i|) (Finset.mem_univ (0 : Fin n)))

lemma le_maxAbscissa (y : Fin n → ℝ) (i : Fin n) : |y i| ≤ maxAbscissa y := by
  unfold maxAbscissa
  exact Finset.le_sup' (fun i => |y i|) (Finset.mem_univ i)

lemma empiricalLoss_large_ge {x : Fin n → Vec d} {y : Fin n → ℝ} {τ cl cu : ℝ}
    (hcond : Condition1 x cl cu) (hτ : 0 < τ) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ β : Vec d, R ≤ ‖β‖ → empiricalLoss x y τ 0 ≤ empiricalLoss x y τ β := by
  let L0 := empiricalLoss x y τ 0
  let Y := maxAbscissa y
  let R := ((n : ℝ) * L0 + τ * Y + τ ^ 2 / 2) / (τ * Real.sqrt cl)
  have hL0 : 0 ≤ L0 := empiricalLoss_zero_nonneg x y τ hτ.le
  have hY : 0 ≤ Y := maxAbscissa_nonneg y
  have hsqrt : 0 < Real.sqrt cl := Real.sqrt_pos.2 hcond.1
  have hR : 0 ≤ R := by
    unfold R
    positivity
  refine ⟨R, hR, ?_⟩
  intro β hβnorm
  by_cases hβ0 : β = 0
  · subst β
    exact le_rfl
  have htpos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  let t : ℝ := ‖β‖
  let v : Vec d := t⁻¹ • β
  have htnorm : t = ‖β‖ := rfl
  have hvnorm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr htpos.le)]
    simp [t, inv_mul_cancel₀ htpos.ne']
  have hβtv : t • v = β := by
    calc
      t • v = (t * t⁻¹) • β := by simp [v, smul_smul]
      _ = β := by rw [mul_inv_cancel₀ htpos.ne', one_smul]
  let f : Fin n → ℝ := fun i => |⟪x i, v⟫_ℝ|
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin n)))
    ⟨(0 : Fin n), Finset.mem_univ _⟩ f
  have hinner : Real.sqrt cl ≤ |⟪x i₀, v⟫_ℝ| := by
    change Real.sqrt cl ≤ f i₀
    rw [← hi₀]
    exact maxInner_ge_sqrt_cl hcond hvnorm
  have hsum_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ huberLoss τ (y i - ⟪x i, β⟫_ℝ) := by
    intro i _
    exact huberLoss_nonneg τ hτ.le _
  have hsingle := Finset.single_le_sum hsum_nonneg (Finset.mem_univ i₀)
  have hterm_low : τ * |y i₀ - ⟪x i₀, β⟫_ℝ| - τ ^ 2 / 2 ≤
      huberLoss τ (y i₀ - ⟪x i₀, β⟫_ℝ) := huberLoss_ge_linear τ _ hτ.le
  have hinnerβ : ⟪x i₀, β⟫_ℝ = t * ⟪x i₀, v⟫_ℝ := by
    rw [← hβtv, inner_smul_right]
  have habs_low : t * Real.sqrt cl - |y i₀| ≤ |y i₀ - ⟪x i₀, β⟫_ℝ| := by
    rw [hinnerβ]
    have h1 := abs_sub_abs_le_abs_sub (t * ⟪x i₀, v⟫_ℝ) (y i₀)
    have h1' : |t * ⟪x i₀, v⟫_ℝ| - |y i₀| ≤ |y i₀ - t * ⟪x i₀, v⟫_ℝ| := by
      simpa [abs_sub_comm (t * ⟪x i₀, v⟫_ℝ) (y i₀)] using h1
    have hmul : |t * ⟪x i₀, v⟫_ℝ| = t * |⟪x i₀, v⟫_ℝ| := by
      rw [abs_mul, abs_of_nonneg htpos.le]
    have hmul_low : t * Real.sqrt cl ≤ t * |⟪x i₀, v⟫_ℝ| :=
      mul_le_mul_of_nonneg_left hinner htpos.le
    nlinarith [h1', hmul, hmul_low]
  have hY_i : |y i₀| ≤ Y := le_maxAbscissa y i₀
  have hsum_low : (∑ i, huberLoss τ (y i - ⟪x i, β⟫_ℝ)) ≥
      τ * (t * Real.sqrt cl - Y) - τ ^ 2 / 2 := by
    have h1 : τ * (t * Real.sqrt cl - Y) - τ ^ 2 / 2 ≤
        τ * |y i₀ - ⟪x i₀, β⟫_ℝ| - τ ^ 2 / 2 := by
      have hlin : t * Real.sqrt cl - Y ≤ |y i₀ - ⟪x i₀, β⟫_ℝ| := by
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hlin hτ.le]
    exact h1.trans (hterm_low.trans hsingle)
  have hβnorm_R : R ≤ t := by simpa [t] using hβnorm
  have hden : 0 < τ * Real.sqrt cl := mul_pos hτ hsqrt
  have hRineq : (n : ℝ) * L0 + τ * Y + τ ^ 2 / 2 ≤ t * (τ * Real.sqrt cl) := by
    have := (div_le_iff₀ hden).mp hβnorm_R
    simpa [R, mul_comm, mul_left_comm, mul_assoc] using this
  have hnn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hlow_final : L0 ≤ (1 / (n : ℝ)) * (τ * (t * Real.sqrt cl - Y) - τ ^ 2 / 2) := by
    have hmul : (1 / (n : ℝ)) * ((n : ℝ) * L0) = L0 := by field_simp [hnn.ne']
    have hcore : (n : ℝ) * L0 ≤ τ * (t * Real.sqrt cl - Y) - τ ^ 2 / 2 := by
      nlinarith
    calc
      L0 = (1 / (n : ℝ)) * ((n : ℝ) * L0) := by rw [hmul]
      _ ≤ (1 / (n : ℝ)) * (τ * (t * Real.sqrt cl - Y) - τ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
  calc
    L0 ≤ (1 / (n : ℝ)) * (τ * (t * Real.sqrt cl - Y) - τ ^ 2 / 2) := hlow_final
    _ ≤ (1 / (n : ℝ)) * ∑ i, huberLoss τ (y i - ⟪x i, β⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hsum_low (by positivity)
    _ = empiricalLoss x y τ β := rfl

lemma exists_huberMinimizer {x : Fin n → Vec d} {y : Fin n → ℝ} {τ cl cu : ℝ}
    (hcond : Condition1 x cl cu) (hτ : 0 < τ) :
    ∃ β : Vec d, ∀ γ : Vec d, empiricalLoss x y τ β ≤ empiricalLoss x y τ γ := by
  obtain ⟨R, hR, hlarge⟩ := empiricalLoss_large_ge (y := y) hcond hτ
  have hcocompact : (fun β : Vec d => empiricalLoss x y τ 0 ≤ empiricalLoss x y τ β) =
      {β : Vec d | empiricalLoss x y τ 0 ≤ empiricalLoss x y τ β} := rfl
  have hmem : {β : Vec d | empiricalLoss x y τ 0 ≤ empiricalLoss x y τ β} ∈
      Filter.cocompact (Vec d) := by
    rw [Metric.mem_cocompact_iff_closedBall_compl_subset (0 : Vec d)]
    refine ⟨R, ?_⟩
    intro β hβ
    have hle : R ≤ ‖β‖ := by
      have hnot : ¬ dist β 0 ≤ R := by simpa using hβ
      rw [dist_eq_norm, sub_zero] at hnot
      linarith
    exact hlarge β hle
  exact (empiricalLoss_continuous x y τ).exists_forall_le' 0 (by simpa using hmem)

noncomputable def huberEstimator (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ) : Vec d := by
  classical
  exact if h : ∃ β : Vec d, ∀ γ : Vec d, empiricalLoss x y τ β ≤ empiricalLoss x y τ γ then
    Classical.choose h
  else 0

lemma huberEstimator_isMin {x : Fin n → Vec d} {y : Fin n → ℝ} {τ cl cu : ℝ}
    (hcond : Condition1 x cl cu) (hτ : 0 < τ) :
    ∀ γ : Vec d, empiricalLoss x y τ (huberEstimator x y τ) ≤ empiricalLoss x y τ γ := by
  have hex : ∃ β : Vec d, ∀ γ : Vec d, empiricalLoss x y τ β ≤ empiricalLoss x y τ γ :=
    exists_huberMinimizer hcond hτ
  unfold huberEstimator
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma huberEstimator_gradient_zero {x : Fin n → Vec d} {y : Fin n → ℝ} {τ cl cu : ℝ}
    (hcond : Condition1 x cl cu) (hτ : 0 < τ) :
    gradientLoss x y τ (huberEstimator x y τ) = 0 :=
  gradient_eq_zero_of_isMin x y τ (huberEstimator_isMin hcond hτ)

lemma huber_loss_along_line_convex (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ)
    (βstar dvec : Vec d) : ConvexOn ℝ Set.univ (fun t : ℝ => empiricalLoss x y τ (βstar + t • dvec)) := by
  let q : ℝ → ℝ := fun t => empiricalLoss x y τ (βstar + t • dvec)
  have hderiv : ∀ t : ℝ, deriv q t = ⟪gradientLoss x y τ (βstar + t • dvec), dvec⟫_ℝ := by
    intro t
    exact (hasDerivAt_empiricalLoss_line x y τ βstar dvec t).deriv
  have hmono : Monotone (deriv q) := by
    intro s t hst
    rw [hderiv s, hderiv t]
    let r : Fin n → ℝ := fun i => y i - ⟪x i, (βstar + s • dvec)⟫_ℝ
    let z : Fin n → ℝ := fun i => ⟪x i, dvec⟫_ℝ
    have hterm : ∀ i, 0 ≤
        (-(clip τ (r i - (t - s) * z i)) * z i) - (-(clip τ (r i)) * z i) := by
      intro i
      by_cases hz : 0 ≤ z i
      · have harg : r i - (t - s) * z i ≤ r i := by nlinarith
        have hc := clip_mono τ harg
        have hprod : 0 ≤ (clip τ (r i) - clip τ (r i - (t - s) * z i)) * z i :=
          mul_nonneg (sub_nonneg.mpr hc) hz
        calc
          0 ≤ (clip τ (r i) - clip τ (r i - (t - s) * z i)) * z i := hprod
          _ = (-(clip τ (r i - (t - s) * z i)) * z i) - (-(clip τ (r i)) * z i) := by ring
      · have hzneg : z i ≤ 0 := le_of_not_ge hz
        have harg : r i ≤ r i - (t - s) * z i := by nlinarith
        have hc := clip_mono τ harg
        have hprod : 0 ≤ (clip τ (r i - (t - s) * z i) - clip τ (r i)) * (-z i) :=
          mul_nonneg (sub_nonneg.mpr hc) (by linarith)
        calc
          0 ≤ (clip τ (r i - (t - s) * z i) - clip τ (r i)) * (-z i) := hprod
          _ = (-(clip τ (r i - (t - s) * z i)) * z i) - (-(clip τ (r i)) * z i) := by ring
    have hgs : ⟪gradientLoss x y τ (βstar + s • dvec), dvec⟫_ℝ =
        -(1 / (n : ℝ)) * ∑ i, clip τ (r i) * z i := by
      simp [inner_gradientLoss, r, z]
    have hgt : ⟪gradientLoss x y τ (βstar + t • dvec), dvec⟫_ℝ =
        -(1 / (n : ℝ)) * ∑ i, clip τ (r i - (t - s) * z i) * z i := by
      rw [inner_gradientLoss]
      have hprodi : ∀ i, clip τ (y i - ⟪x i, (βstar + t • dvec)⟫_ℝ) * ⟪x i, dvec⟫_ℝ =
          clip τ (r i - (t - s) * z i) * z i := by
        intro i
        have harg : y i - ⟪x i, (βstar + t • dvec)⟫_ℝ = r i - (t - s) * z i := by
          simp [r, z, inner_add_right, inner_smul_right]
          ring
        rw [harg]
      rw [Finset.sum_congr rfl (fun i _ => hprodi i)]
      ring
    rw [hgs, hgt]
    have hsum_le : (∑ i, clip τ (r i - (t - s) * z i) * z i) ≤
        ∑ i, clip τ (r i) * z i := by
      have hnn : 0 ≤ ∑ i,
          (clip τ (r i) * z i - clip τ (r i - (t - s) * z i) * z i) := by
        apply Finset.sum_nonneg
        intro i _
        have hi := hterm i
        linarith
      simpa [Finset.sum_sub_distrib] using hnn
    have hmul := mul_le_mul_of_nonpos_left hsum_le
      (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)))
    simpa [neg_mul] using hmul
  have hqdiff : Differentiable ℝ q := by
    intro t
    exact (hasDerivAt_empiricalLoss_line x y τ βstar dvec t).differentiableAt
  apply Monotone.convexOn_univ_of_deriv hqdiff
  exact hmono

lemma derivation_line_eq_inner (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ)
    (βstar dvec : Vec d) (t : ℝ) :
    deriv (fun s : ℝ => empiricalLoss x y τ (βstar + s • dvec)) t =
      ⟪gradientLoss x y τ (βstar + t • dvec), dvec⟫_ℝ :=
  (hasDerivAt_empiricalLoss_line x y τ βstar dvec t).deriv

lemma lemma2_symmetric_bregman (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ)
    (β βstar : Vec d) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let γ : Vec d := βstar + η • (β - βstar)
    ⟪gradientLoss x y τ γ - gradientLoss x y τ βstar, γ - βstar⟫_ℝ ≤
      η * ⟪gradientLoss x y τ β - gradientLoss x y τ βstar, β - βstar⟫_ℝ := by
  intro γ
  let q : ℝ → ℝ := fun t => empiricalLoss x y τ (βstar + t • (β - βstar))
  have hconv : ConvexOn ℝ Set.univ q :=
    huber_loss_along_line_convex x y τ βstar (β - βstar)
  have hdiff : Differentiable ℝ q := fun t =>
    (hasDerivAt_empiricalLoss_line x y τ βstar (β - βstar) t).differentiableAt
  have hmono : MonotoneOn (deriv q) (Set.univ : Set ℝ) :=
    hconv.monotoneOn_deriv (fun t _ => hdiff t)
  have hderiv_le : deriv q η ≤ deriv q 1 := hmono (Set.mem_univ η) (Set.mem_univ 1) hη1
  rw [derivation_line_eq_inner x y τ βstar (β - βstar) η,
    derivation_line_eq_inner x y τ βstar (β - βstar) 1] at hderiv_le
  have hγ : γ - βstar = η • (β - βstar) := by
    simp [γ]
  have hβ1 : βstar + (1 : ℝ) • (β - βstar) = β := by simp
  rw [hβ1] at hderiv_le
  have hηeq : βstar + η • (β - βstar) = γ := by simp [γ]
  rw [hηeq] at hderiv_le
  have hLHS : ⟪gradientLoss x y τ γ - gradientLoss x y τ βstar, γ - βstar⟫_ℝ =
      η * (⟪gradientLoss x y τ γ, β - βstar⟫_ℝ -
        ⟪gradientLoss x y τ βstar, β - βstar⟫_ℝ) := by
    rw [hγ]
    simp_rw [inner_sub_left, inner_smul_right]
    ring
  have hRHS : η * ⟪gradientLoss x y τ β - gradientLoss x y τ βstar, β - βstar⟫_ℝ =
      η * (⟪gradientLoss x y τ β, β - βstar⟫_ℝ -
        ⟪gradientLoss x y τ βstar, β - βstar⟫_ℝ) := by
    rw [inner_sub_left]
  rw [hLHS, hRHS]
  have hsub := sub_le_sub_right hderiv_le ⟪gradientLoss x y τ βstar, β - βstar⟫_ℝ
  exact mul_le_mul_of_nonneg_left hsub hη0

/-! ## Probability toolkit for the fixed-design concentration argument -/

noncomputable def absMoment (μ : Measure ℝ) (p : ℝ) : ℝ := ∫ x, |x| ^ p ∂μ

lemma absMoment_nonneg (μ : Measure ℝ) (p : ℝ) : 0 ≤ absMoment μ p := by
  exact integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg x) p)

lemma integrable_abs_of_integrable_rpow {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p)
    (h : Integrable (fun x : ℝ => |x| ^ p) μ) : Integrable (fun x : ℝ => x) μ := by
  have hbound : ∀ x : ℝ, |x| ≤ 1 + |x| ^ p := by
    intro x
    by_cases hx : |x| ≤ 1
    · have hpow : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
      linarith
    · have hx1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
      have hp' : |x| ^ (1 : ℝ) ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le hx1 hp
      have hle : |x| ≤ |x| ^ p := by simpa [Real.rpow_one] using hp'
      have hpow : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
      exact hle.trans (by linarith)
  have hint : Integrable (fun x : ℝ => 1 + |x| ^ p) μ :=
    (integrable_const (1 : ℝ)).add h
  apply Integrable.mono hint (by fun_prop)
  filter_upwards with x
  calc
    ‖x‖ = |x| := Real.norm_eq_abs x
    _ ≤ 1 + |x| ^ p := hbound x
    _ = ‖1 + |x| ^ p‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_of_nonneg (by positivity)).symm

lemma integrable_abs_rpow_of_integrable_rpow {μ : Measure ℝ} [IsFiniteMeasure μ] {p q : ℝ}
    (hpq : 0 < q) (hpq2 : q ≤ p) (h : Integrable (fun x : ℝ => |x| ^ p) μ) :
    Integrable (fun x : ℝ => |x| ^ q) μ := by
  have hbound : ∀ x : ℝ, |x| ^ q ≤ 1 + |x| ^ p := by
    intro x
    by_cases hx : |x| ≤ 1
    · have h1 : |x| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx hpq.le
      have hp : 0 ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
      linarith
    · have hx1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
      have hpow : |x| ^ q ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le hx1 hpq2
      linarith
  have hint : Integrable (fun x : ℝ => 1 + |x| ^ p) μ :=
    (integrable_const (1 : ℝ)).add h
  have hq0 : 0 ≤ q := hpq.le
  apply Integrable.mono hint (((Real.continuous_rpow_const hq0).comp continuous_abs).aestronglyMeasurable)
  filter_upwards with x
  calc
    ‖|x| ^ q‖ = |x| ^ q := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) q)]
    _ ≤ 1 + |x| ^ p := hbound x
    _ = ‖1 + |x| ^ p‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_of_nonneg (by positivity)).symm

lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound hx (n := 2) (by decide)
  have hsum : (∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  have hright := (abs_le.mp h).2
  rw [sq_abs] at hright
  have hcoef : x ^ 2 * ((2 + 1 : ℕ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ x ^ 2 := by
    norm_num
    nlinarith [sq_nonneg x]
  nlinarith [hright, hcoef]

lemma exp_clip_le_one {p a u : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (ha : |a| ≤ 1) :
    Real.exp (a * clip 1 u) ≤ 1 + a * u + |u| ^ p := by
  have ha_abs : -1 ≤ a ∧ a ≤ 1 := abs_le.mp ha
  by_cases hu : |u| ≤ 1
  · rw [clip_eq_self hu]
    have hx : |a * u| ≤ 1 := by
      rw [abs_mul]
      have h := mul_le_mul ha hu (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 1)
      simpa using h
    have hexp := exp_le_one_add_add_sq hx
    have hx2 : (a * u) ^ 2 ≤ |u| ^ p := by
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_abs a]
      have hu2 : u ^ 2 ≤ |u| ^ p := by
        by_cases huz : u = 0
        · subst u
          simp [Real.zero_rpow (by linarith : p ≠ 0)]
        · have hpos : 0 < |u| := abs_pos.mpr huz
          have hle1 : |u| ≤ 1 := hu
          have hr := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp2
          simpa [Real.rpow_two] using hr
      have hmul : (a * u) ^ 2 = a ^ 2 * u ^ 2 := by ring
      rw [hmul]
      have hu2' : u ^ 2 ≤ |u| ^ p := hu2
      have hsu : (a ^ 2) * u ^ 2 ≤ 1 * |u| ^ p := by
        exact mul_le_mul ha2 hu2' (by positivity) zero_le_one
      simpa using hsu
    nlinarith
  · have huabs : 1 < |u| := by
      exact lt_of_not_ge hu
    by_cases hupos : 0 ≤ u
    · have hu1 : 1 < u := by
        rw [abs_of_nonneg hupos] at huabs
        exact huabs
      rw [clip_eq_of_ge (by norm_num) hu1.le, abs_of_nonneg hupos]
      have hup_ge : u ≤ u ^ p := by
        have := Real.rpow_le_rpow_of_exponent_le hu1.le hp1
        simpa [Real.rpow_one] using this
      by_cases ha0 : 0 ≤ a
      · have hexp : Real.exp a ≤ 1 + a + a ^ 2 := exp_le_one_add_add_sq ha
        have hx2 : a ^ 2 ≤ 1 := by nlinarith [sq_abs a]
        have hau : a ≤ a * u := by
          simpa using mul_le_mul_of_nonneg_left hu1.le ha0
        have hu_sq : a ^ 2 ≤ u := by linarith
        have hmain : 1 + a + a ^ 2 ≤ 1 + a * u + u ^ p := by
          nlinarith [hup_ge, hau, hu_sq]
        simpa using hexp.trans hmain
      · have haneg : a < 0 := lt_of_not_ge ha0
        have hexp : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr haneg.le
        have hmain : 1 ≤ 1 + a * u + u ^ p := by
          have hamin : -1 ≤ a := ha_abs.1
          have h1 : -u ≤ a * u := by nlinarith
          have h2 : u ≤ u ^ p := hup_ge
          linarith
        simpa using hexp.trans hmain
    · have huneg : u < 0 := lt_of_not_ge hupos
      have hu1 : u < -1 := by
        rw [abs_of_neg huneg] at huabs
        linarith
      rw [clip_eq_of_le (by norm_num) (by linarith)]
      have hub : |u| = -u := abs_of_neg huneg
      rw [hub]
      have hneg : Real.exp (a * -1) = Real.exp (-a) := by ring_nf
      rw [hneg]
      have hvp_ge : -u ≤ (-u) ^ p := by
        have hv1 : 1 ≤ -u := by linarith
        have := Real.rpow_le_rpow_of_exponent_le hv1 hp1
        simpa [Real.rpow_one] using this
      by_cases ha0 : 0 ≤ a
      · have hexp : Real.exp (-a) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          linarith
        have hmain : 1 ≤ 1 + a * u + (-u) ^ p := by
          have h1 : a * u ≤ a * (-1) := by
            have hu_neg : u ≤ -1 := by linarith
            exact mul_le_mul_of_nonneg_left (by linarith) ha0
          have h2 : a * (-1) ≥ -1 := by linarith [ha_abs.2]
          have h3 : -u ≤ (-u) ^ p := hvp_ge
          nlinarith
        exact hexp.trans hmain
      · have haneg : a < 0 := lt_of_not_ge ha0
        let b : ℝ := -a
        have hb0 : 0 ≤ b := by simp [b]; linarith
        have hb1 : b ≤ 1 := by simp [b]; linarith [ha_abs.1]
        have hbabs : |b| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
        have hexp : Real.exp (-a) = Real.exp b := by simp [b]
        rw [hexp]
        have he := exp_le_one_add_add_sq hbabs
        have hbv : b ≤ b * (-u) := by
          have hv1 : 1 ≤ -u := by linarith
          simpa using mul_le_mul_of_nonneg_left hv1 hb0
        have hb2 : b ^ 2 ≤ (-u) ^ p := by
          have hb2le1 : b ^ 2 ≤ 1 := by nlinarith [sq_abs b]
          have hv : 1 ≤ (-u) ^ p := by
            calc (1 : ℝ) = 1 ^ p := (Real.one_rpow p).symm
              _ ≤ (-u) ^ p := Real.rpow_le_rpow zero_le_one (by linarith) (by linarith)
          linarith
        have hmain : 1 + b + b ^ 2 ≤ 1 + a * u + (-u) ^ p := by
          have hbu : b * (-u) = a * u := by simp [b]
          nlinarith [hbv, hb2, hbu]
        exact he.trans hmain

lemma integrable_exp_clip {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ a : ℝ}
    (ha : |a| ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (a * clip 1 (x / τ))) μ := by
  refine Integrable.of_bound ?_ (Real.exp 1) ?_
  · fun_prop
  · filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hc := abs_clip_le (1 : ℝ) (x / τ) (by norm_num)
    have hm : |a * clip 1 (x / τ)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ha hc (abs_nonneg _) (by norm_num)).trans_eq (mul_one 1)
    exact (le_abs_self _).trans hm

lemma mgf_clip_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {p τ a : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ) (ha : |a| ≤ 1)
    (hmean : ∫ x, x ∂μ = 0)
    (hmoment : Integrable (fun x : ℝ => |x| ^ p) μ) :
    ∫ x, Real.exp (a * clip 1 (x / τ)) ∂μ ≤ 1 + absMoment μ p * (τ⁻¹) ^ p := by
  have hint_abs : Integrable (fun x : ℝ => x) μ := integrable_abs_of_integrable_rpow hp1 hmoment
  have hbound : ∀ x : ℝ, Real.exp (a * clip 1 (x / τ)) ≤
      1 + (a / τ) * x + (τ⁻¹) ^ p * |x| ^ p := by
    intro x
    have hscalar := exp_clip_le_one hp1 hp2 ha (u := x / τ)
    have hdiv : |x / τ| ^ p = (τ⁻¹) ^ p * |x| ^ p := by
      rw [abs_div, abs_of_pos hτ, Real.div_rpow (abs_nonneg x) hτ.le, div_eq_mul_inv]
      rw [Real.inv_rpow hτ.le]
      ring
    rw [hdiv] at hscalar
    have hxv : a * (x / τ) = (a / τ) * x := by ring
    rw [hxv] at hscalar
    exact hscalar
  have hint_rhs : Integrable (fun x : ℝ => 1 + (a / τ) * x + (τ⁻¹) ^ p * |x| ^ p) μ := by
    simpa [Pi.add_apply, add_assoc] using
      (integrable_const (1 : ℝ)).add ((hint_abs.const_mul (a / τ)).add (hmoment.const_mul ((τ⁻¹) ^ p)))
  have hmono := integral_mono (integrable_exp_clip ha) hint_rhs hbound
  have hcalc : ∫ x, (1 + (a / τ) * x + (τ⁻¹) ^ p * |x| ^ p) ∂μ =
      1 + absMoment μ p * (τ⁻¹) ^ p := by
    have hlin : Integrable (fun x : ℝ => 1 + (a / τ) * x) μ := by
      simpa [Pi.add_apply] using (integrable_const (1 : ℝ)).add (hint_abs.const_mul (a / τ))
    have hsum := integral_add hlin (hmoment.const_mul ((τ⁻¹) ^ p))
    have hlinint := integral_add (integrable_const (1 : ℝ)) (hint_abs.const_mul (a / τ))
    have hsum' : ∫ x, (1 + (a / τ) * x + (τ⁻¹) ^ p * |x| ^ p) ∂μ =
        ∫ x, (1 + (a / τ) * x) ∂μ + ∫ x, (τ⁻¹) ^ p * |x| ^ p ∂μ := by
      simpa [Pi.add_apply] using hsum
    have hlinint' : ∫ x, (1 + (a / τ) * x) ∂μ =
        ∫ x, (1 : ℝ) ∂μ + ∫ x, (a / τ) * x ∂μ := by
      simpa [Pi.add_apply] using hlinint
    rw [hsum', hlinint', integral_const, integral_const_mul, integral_const_mul, hmean]
    simp [absMoment]
    ring_nf
  simpa [hcalc] using hmono

lemma pi_mgf_bound {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p τ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∫ x, x ∂μ = 0)
    (hmoment : Integrable (fun x : ℝ => |x| ^ p) μ)
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ∫ e : Fin n → ℝ,
      Real.exp (∑ i, a i * clip 1 (e i / τ)) ∂(Measure.pi (fun _ : Fin n => μ)) ≤
      Real.exp ((n : ℝ) * absMoment μ p * (τ⁻¹) ^ p) := by
  let F : Fin n → ℝ → ℝ := fun i x => Real.exp (a i * clip 1 (x / τ))
  have hFs : ∀ e : Fin n → ℝ, Real.exp (∑ i, a i * clip 1 (e i / τ)) = ∏ i, F i (e i) := by
    intro e
    simpa [F] using Real.exp_sum Finset.univ (fun i => a i * clip 1 (e i / τ))
  calc
    ∫ e : Fin n → ℝ, Real.exp (∑ i, a i * clip 1 (e i / τ)) ∂(Measure.pi (fun _ : Fin n => μ))
        = ∫ e : Fin n → ℝ, ∏ i, F i (e i) ∂(Measure.pi (fun _ : Fin n => μ)) := by
          simp_rw [hFs]
    _ = ∏ i : Fin n, ∫ x : ℝ, F i x ∂μ := by
          rw [MeasureTheory.integral_fintype_prod_eq_prod F]
    _ ≤ ∏ _i : Fin n, (1 + absMoment μ p * (τ⁻¹) ^ p) := by
          apply Finset.prod_le_prod
          · intro i _
            exact integral_nonneg (fun x => (Real.exp_pos _).le)
          · intro i _
            exact mgf_clip_le hp1 hp2 hτ (ha i) hmean hmoment
    _ = (1 + absMoment μ p * (τ⁻¹) ^ p) ^ n := by simp
    _ ≤ (Real.exp (absMoment μ p * (τ⁻¹) ^ p)) ^ n := by
          apply pow_le_pow_left₀
          · have hv := absMoment_nonneg μ p
            positivity
          · linarith [Real.add_one_le_exp (absMoment μ p * (τ⁻¹) ^ p)]
    _ = Real.exp ((n : ℝ) * absMoment μ p * (τ⁻¹) ^ p) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring

lemma pi_exp_integrable {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ : ℝ} (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    Integrable (fun e : Fin n → ℝ => Real.exp (∑ i, a i * clip 1 (e i / τ)))
      (Measure.pi (fun _ : Fin n => μ)) := by
  refine Integrable.of_bound ?_ (Real.exp (n : ℝ)) ?_
  · have hcont : Continuous (fun e : Fin n → ℝ => Real.exp (∑ i, a i * clip 1 (e i / τ))) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards with e
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc
      ∑ i, a i * clip 1 (e i / τ) ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hc := abs_clip_le (1 : ℝ) (e i / τ) (by norm_num)
        have hm : |a i * clip 1 (e i / τ)| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (ha i) hc (abs_nonneg _) (by norm_num)).trans_eq (mul_one 1)
        exact (le_abs_self _).trans hm
      _ = (n : ℝ) := by simp

lemma pi_sum_tail_ge {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p τ t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∫ x, x ∂μ = 0)
    (hmoment : Integrable (fun x : ℝ => |x| ^ p) μ)
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hscale : (n : ℝ) * absMoment μ p * (τ⁻¹) ^ p ≤ t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {e : Fin n → ℝ | 2 * t ≤ ∑ i, a i * clip 1 (e i / τ)} ≤ Real.exp (-t) := by
  let πμ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  let S : (Fin n → ℝ) → ℝ := fun e => ∑ i, a i * clip 1 (e i / τ)
  let f : (Fin n → ℝ) → ℝ := fun e => Real.exp (S e)
  have hf_nonneg : 0 ≤ᵐ[πμ] f := ae_of_all _ (fun _ => (Real.exp_pos _).le)
  have hf_int : Integrable f πμ := pi_exp_integrable (n := n) (μ := μ) a ha
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (Real.exp (2 * t))
  have hmeas : πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} = πμ.real {e | Real.exp (2 * t) ≤ f e} := by
    congr 1
    ext e
    simp only [Set.mem_setOf_eq, f]
    rw [Real.exp_le_exp]
  have hmgf := pi_mgf_bound (n := n) hp1 hp2 hτ hmean hmoment a ha
  have hexp_bound : ∫ e, f e ∂πμ ≤ Real.exp t := hmgf.trans (Real.exp_le_exp.mpr hscale)
  have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
  have hineq : Real.exp (2 * t) * πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} ≤ Real.exp t := by
    rw [hmeas]
    exact hmark.trans hexp_bound
  have hdiv : πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} ≤ Real.exp t / Real.exp (2 * t) :=
    (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hineq)
  calc
    πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} ≤ Real.exp t / Real.exp (2 * t) := hdiv
    _ = Real.exp (-t) := by
      rw [← Real.exp_sub]
      congr 1
      ring

lemma pi_sum_tail_abs {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p τ t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∫ x, x ∂μ = 0)
    (hmoment : Integrable (fun x : ℝ => |x| ^ p) μ)
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hscale : (n : ℝ) * absMoment μ p * (τ⁻¹) ^ p ≤ t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {e : Fin n → ℝ | 2 * t ≤ |∑ i, a i * clip 1 (e i / τ)|} ≤ 2 * Real.exp (-t) := by
  let πμ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  let S : (Fin n → ℝ) → ℝ := fun e => ∑ i, a i * clip 1 (e i / τ)
  let Sneg : (Fin n → ℝ) → ℝ := fun e => ∑ i, (-a i) * clip 1 (e i / τ)
  have ha' : ∀ i, |(-a i)| ≤ 1 := by simpa using ha
  have hge := pi_sum_tail_ge (n := n) hp1 hp2 hτ hmean hmoment a ha hscale
  have hle := pi_sum_tail_ge (n := n) hp1 hp2 hτ hmean hmoment (-a) ha' hscale
  have hneg : ∀ e : Fin n → ℝ, Sneg e = -S e := by
    intro e
    simp [Sneg, S, Finset.sum_neg_distrib]
  have hsub : {e : Fin n → ℝ | 2 * t ≤ |S e|} ⊆
      {e | 2 * t ≤ S e} ∪ {e | 2 * t ≤ Sneg e} := by
    intro e he
    simp only [Set.mem_setOf_eq, Set.mem_union] at he ⊢
    rw [hneg e]
    by_cases hpos : 0 ≤ S e
    · left
      rw [abs_of_nonneg hpos] at he
      exact he
    · right
      have hnegS : 0 ≤ -S e := by linarith
      rw [abs_of_nonpos (le_of_not_ge hpos)] at he
      linarith
  have hreal := measureReal_mono hsub (measure_ne_top πμ _)
  have hunion := measureReal_union_le (μ := πμ) {e : Fin n → ℝ | 2 * t ≤ S e}
    {e | 2 * t ≤ Sneg e}
  calc
    πμ.real {e : Fin n → ℝ | 2 * t ≤ |S e|} ≤
        πμ.real {e | 2 * t ≤ S e} + πμ.real {e | 2 * t ≤ Sneg e} := hreal.trans hunion
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hge hle
    _ = 2 * Real.exp (-t) := by ring

lemma pi_coord_union_tail {n d : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p τ t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∫ x, x ∂μ = 0)
    (hmoment : Integrable (fun x : ℝ => |x| ^ p) μ)
    (a : Fin d → Fin n → ℝ) (ha : ∀ j i, |a j i| ≤ 1)
    (hscale : (n : ℝ) * absMoment μ p * (τ⁻¹) ^ p ≤ t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {e : Fin n → ℝ | ∃ j : Fin d, 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|} ≤
      2 * (d : ℝ) * Real.exp (-t) := by
  let μπ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  let A : Fin d → Set (Fin n → ℝ) := fun j => {e | 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|}
  have hset : {e : Fin n → ℝ | ∃ j : Fin d, 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|} = ⋃ j, A j := by
    ext e
    simp [A]
  calc
    (Measure.pi (fun _ : Fin n => μ)).real
        {e : Fin n → ℝ | ∃ j : Fin d, 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|}
        = μπ.real (⋃ j, A j) := by rw [hset]
    _ ≤ ∑ j : Fin d, μπ.real (A j) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _j : Fin d, (2 * Real.exp (-t)) := by
      apply Finset.sum_le_sum
      intro j _
      exact pi_sum_tail_abs hp1 hp2 hτ hmean hmoment (a j) (ha j) hscale
    _ = 2 * (d : ℝ) * Real.exp (-t) := by
      simp
      ring

def missSet (τ : ℝ) : Set ℝ := {x : ℝ | τ / 2 < |x|}

noncomputable def missIndicator (τ : ℝ) (x : ℝ) : ℝ := (missSet τ).indicator (fun _ => (1 : ℝ)) x

lemma measurable_missIndicator (τ : ℝ) : Measurable (missIndicator τ) := by
  unfold missIndicator missSet
  exact measurable_const.indicator (measurableSet_lt measurable_const measurable_id.abs)

lemma hoeffding_miss_tail {n : ℕ} [NeZero n] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {e : Fin n → ℝ |
        μ.real (missSet τ) + Real.sqrt (t / (2 * (n : ℝ))) ≤
          (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i)} ≤ Real.exp (-t) := by
  let πμ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
  let p : ℝ := μ.real (missSet τ)
  let z : ℝ := Real.sqrt (t / (2 * (n : ℝ)))
  let c : NNReal := ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
  let f0 : ℝ → ℝ := fun x => missIndicator τ x - p
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i e => f0 (e i)
  have hmeas_ind : Measurable (missIndicator τ) := measurable_missIndicator τ
  have hm : ∀ i, AEMeasurable (missIndicator τ ∘ fun e : Fin n → ℝ => e i) πμ := by
    intro i
    exact (hmeas_ind.comp (measurable_pi_apply i)).aemeasurable
  have hind : iIndepFun Y πμ := by
    let f0' : ℝ → ℝ := fun x => missIndicator τ x - p
    have hmf0 : AEMeasurable f0' μ := (hmeas_ind.sub measurable_const).aemeasurable
    have h := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ : Fin n => f0') (fun _ => hmf0)
    simpa [Y, f0', πμ] using h
  have hintX : ∀ i, ∫ e, missIndicator τ (e i) ∂πμ = p := by
    intro i
    rw [MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hmeas_ind.aestronglyMeasurable]
    have hs : MeasurableSet (missSet τ) := measurableSet_lt measurable_const measurable_id.abs
    simpa [p, missIndicator] using (MeasureTheory.integral_indicator_one (μ := μ) hs)
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) c πμ := by
    intro i _
    have hbase := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := πμ)
      (X := fun e : Fin n → ℝ => missIndicator τ (e i)) (a := 0) (b := 1)
      (hm i) (ae_of_all _ (fun e => by
        unfold missIndicator
        by_cases he : e i ∈ missSet τ
        · simp [he]
        · simp [he]))
    have hbase' : HasSubgaussianMGF (fun e => missIndicator τ (e i) - p) c πμ := by
      simpa [c, hintX i] using hbase
    simpa [Y, f0] using hbase'
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hε0 : 0 ≤ (n : ℝ) * z := mul_nonneg (Nat.cast_nonneg n) hz0
  have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (μ := πμ) (X := Y) hind (c := fun _ : Fin n => c) (s := Finset.univ)
    hsub (ε := (n : ℝ) * z) hε0
  have hseteq : {e : Fin n → ℝ | p + z ≤ (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i)} =
      {e : Fin n → ℝ | (n : ℝ) * z ≤ ∑ i, Y i e} := by
    ext e
    simp only [Set.mem_setOf_eq, Y, f0]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hkey : (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i) =
        (∑ i, missIndicator τ (e i)) / (n : ℝ) := by ring
    rw [hkey]
    constructor
    · intro h
      have := (le_div_iff₀ hnpos).mp h
      nlinarith
    · intro h
      apply (le_div_iff₀ hnpos).mpr
      nlinarith
  have hexp : Real.exp (-(((n : ℝ) * z) ^ 2) / (2 * ((∑ i : Fin n, c : NNReal) : ℝ))) = Real.exp (-t) := by
    congr 1
    have hcsum : ((∑ i : Fin n, c : NNReal) : ℝ) = (n : ℝ) / 4 := by
      simp [c]
      norm_num
      ring
    rw [hcsum]
    have hzsq : z ^ 2 = t / (2 * (n : ℝ)) := by
      simp only [z]
      exact Real.sq_sqrt (by positivity)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [mul_pow, hzsq]
    field_simp [hnpos.ne']
    ring
  calc
    πμ.real {e : Fin n → ℝ | p + z ≤ (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i)}
        = πμ.real {e : Fin n → ℝ | (n : ℝ) * z ≤ ∑ i, Y i e} := by rw [hseteq]
    _ ≤ Real.exp (-(((n : ℝ) * z) ^ 2) / (2 * ((∑ i : Fin n, c : NNReal) : ℝ))) := htail
    _ = Real.exp (-t) := hexp

lemma miss_prob_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ)
    (hmoment : Integrable (fun x : ℝ => |x| ^ p) μ) :
    μ.real (missSet τ) ≤ absMoment μ p * (2 / τ) ^ p := by
  have hhalf : 0 < τ / 2 := by positivity
  have hεpos : 0 < (τ / 2) ^ p := Real.rpow_pos_of_pos hhalf p
  have hf_nonneg : 0 ≤ᵐ[μ] (fun x : ℝ => |x| ^ p) := ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg x) p)
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nonneg hmoment ((τ / 2) ^ p)
  have hset : missSet τ ⊆ {x : ℝ | (τ / 2) ^ p ≤ |x| ^ p} := by
    intro x hx
    simp only [missSet, Set.mem_setOf_eq] at hx ⊢
    exact Real.rpow_le_rpow (by positivity) hx.le hp.le
  have hmmono : μ.real (missSet τ) ≤ μ.real {x : ℝ | (τ / 2) ^ p ≤ |x| ^ p} :=
    measureReal_mono hset (measure_ne_top μ _)
  have hineq : (τ / 2) ^ p * μ.real (missSet τ) ≤ absMoment μ p := by
    exact (mul_le_mul_of_nonneg_left hmmono hεpos.le).trans hmark
  have hratio : μ.real (missSet τ) ≤ absMoment μ p / (τ / 2) ^ p :=
    (le_div_iff₀ hεpos).mpr (by simpa [mul_comm] using hineq)
  calc
    μ.real (missSet τ) ≤ absMoment μ p / (τ / 2) ^ p := hratio
    _ = absMoment μ p * (2 / τ) ^ p := by
      have h1 : (τ / 2) ^ p = τ ^ p / (2 : ℝ) ^ p := by
        rw [Real.div_rpow hτ.le (by norm_num)]
      have h2 : ((2 : ℝ) / τ) ^ p = (2 : ℝ) ^ p / τ ^ p := by
        rw [Real.div_rpow (by norm_num) hτ.le]
      rw [h1, h2]
      have hτp : τ ^ p ≠ 0 := (Real.rpow_pos_of_pos hτ p).ne'
      have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
      field_simp [hτp, h2p]

noncomputable def avgAbsMoment {n : ℕ} [NeZero n] (μs : Fin n → Measure ℝ) (p : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, absMoment (μs i) p

lemma avgAbsMoment_nonneg {n : ℕ} [NeZero n] (μs : Fin n → Measure ℝ) (p : ℝ) :
    0 ≤ avgAbsMoment μs p := by
  unfold avgAbsMoment
  have hsum : 0 ≤ ∑ i, absMoment (μs i) p :=
    Finset.sum_nonneg (fun i _ => absMoment_nonneg (μs i) p)
  positivity

lemma hoeffding_miss_tail_gen {n : ℕ} [NeZero n] {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] {τ t : ℝ} (ht : 0 ≤ t) :
    let πμ : Measure (Fin n → ℝ) := Measure.pi μs
    let pbar : ℝ := (1 / (n : ℝ)) * ∑ i, (μs i).real (missSet τ)
    πμ.real
      {e : Fin n → ℝ |
        pbar + Real.sqrt (t / (2 * (n : ℝ))) ≤
          (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i)} ≤ Real.exp (-t) := by
  intro πμ pbar
  let p : Fin n → ℝ := fun i => (μs i).real (missSet τ)
  let z : ℝ := Real.sqrt (t / (2 * (n : ℝ)))
  let c : NNReal := ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
  let f0 : Fin n → ℝ → ℝ := fun i x => missIndicator τ x - p i
  let Y : Fin n → (Fin n → ℝ) → ℝ := fun i e => f0 i (e i)
  have hmeas_ind : Measurable (missIndicator τ) := measurable_missIndicator τ
  have hm : ∀ i, AEMeasurable (missIndicator τ ∘ fun e : Fin n → ℝ => e i) πμ := by
    intro i
    exact (hmeas_ind.comp (measurable_pi_apply i)).aemeasurable
  have hind : iIndepFun Y πμ := by
    let X0 : Fin n → ℝ → ℝ := fun i x => missIndicator τ x - p i
    have hmf0 : ∀ i, AEMeasurable (f0 i) (μs i) := by
      intro i
      exact (hmeas_ind.sub measurable_const).aemeasurable
    have h := ProbabilityTheory.iIndepFun_pi (μ := μs)
      (X := X0) hmf0
    simpa [Y, f0, p, πμ] using h
  have hintX : ∀ i, ∫ e, missIndicator τ (e i) ∂πμ = p i := by
    intro i
    rw [MeasureTheory.integral_comp_eval (μ := μs) (i := i) hmeas_ind.aestronglyMeasurable]
    have hs : MeasurableSet (missSet τ) := measurableSet_lt measurable_const measurable_id.abs
    simpa [p, missIndicator] using (MeasureTheory.integral_indicator_one (μ := μs i) hs)
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) c πμ := by
    intro i _
    have hbase := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := πμ)
      (X := fun e : Fin n → ℝ => missIndicator τ (e i)) (a := 0) (b := 1)
      (hm i) (ae_of_all _ (fun e => by
        unfold missIndicator
        by_cases he : e i ∈ missSet τ
        · simp [he]
        · simp [he]))
    have hbase' : HasSubgaussianMGF (fun e => missIndicator τ (e i) - p i) c πμ := by
      simpa [c, hintX i] using hbase
    simpa [Y, f0] using hbase'
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hε0 : 0 ≤ (n : ℝ) * z := mul_nonneg (Nat.cast_nonneg n) hz0
  have htail := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (μ := πμ) (X := Y) hind (c := fun _ : Fin n => c) (s := Finset.univ)
    hsub (ε := (n : ℝ) * z) hε0
  have hseteq : {e : Fin n → ℝ | pbar + z ≤ (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i)} =
      {e : Fin n → ℝ | (n : ℝ) * z ≤ ∑ i, Y i e} := by
    ext e
    simp only [Set.mem_setOf_eq, Y, f0]
    rw [Finset.sum_sub_distrib]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hp_sum : (1 / (n : ℝ)) * ∑ i, p i = pbar := by
      simp [pbar, p]
    have hleft :
        (1 / (n : ℝ)) * ∑ i, p i + z =
          ((∑ i, p i) + (n : ℝ) * z) / (n : ℝ) := by
      field_simp [hnpos.ne']
    have hright :
        (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i) =
          (∑ i, missIndicator τ (e i)) / (n : ℝ) := by
      field_simp [hnpos.ne']
    rw [← hp_sum, hleft, hright, div_le_div_iff_of_pos_right hnpos]
    constructor <;> intro h <;> linarith
  have hexp : Real.exp (-(((n : ℝ) * z) ^ 2) / (2 * ((∑ i : Fin n, c : NNReal) : ℝ))) =
      Real.exp (-t) := by
    congr 1
    have hcsum : ((∑ i : Fin n, c : NNReal) : ℝ) = (n : ℝ) / 4 := by
      simp [c]
      norm_num
      ring
    rw [hcsum]
    have hzsq : z ^ 2 = t / (2 * (n : ℝ)) := by
      simp only [z]
      exact Real.sq_sqrt (by positivity)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    rw [mul_pow, hzsq]
    field_simp [hnpos.ne']
    ring
  calc
    πμ.real {e : Fin n → ℝ | pbar + z ≤ (1 / (n : ℝ)) * ∑ i, missIndicator τ (e i)}
        = πμ.real {e : Fin n → ℝ | (n : ℝ) * z ≤ ∑ i, Y i e} := by rw [hseteq]
    _ ≤ Real.exp (-(((n : ℝ) * z) ^ 2) / (2 * ((∑ i : Fin n, c : NNReal) : ℝ))) := htail
    _ = Real.exp (-t) := hexp

lemma pi_mgf_bound_gen {n : ℕ} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {p τ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∀ i, ∫ x, x ∂(μs i) = 0)
    (hmoment : ∀ i, Integrable (fun x : ℝ => |x| ^ p) (μs i))
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ∫ e : Fin n → ℝ,
      Real.exp (∑ i, a i * clip 1 (e i / τ)) ∂(Measure.pi μs) ≤
      Real.exp (∑ i : Fin n, absMoment (μs i) p * (τ⁻¹) ^ p) := by
  let F : Fin n → ℝ → ℝ := fun i x => Real.exp (a i * clip 1 (x / τ))
  have hFs : ∀ e : Fin n → ℝ, Real.exp (∑ i, a i * clip 1 (e i / τ)) = ∏ i, F i (e i) := by
    intro e
    simpa [F] using Real.exp_sum Finset.univ (fun i => a i * clip 1 (e i / τ))
  calc
    ∫ e : Fin n → ℝ, Real.exp (∑ i, a i * clip 1 (e i / τ)) ∂(Measure.pi μs)
        = ∫ e : Fin n → ℝ, ∏ i, F i (e i) ∂(Measure.pi μs) := by
          simp_rw [hFs]
    _ = ∏ i : Fin n, ∫ x : ℝ, F i x ∂(μs i) := by
          rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := μs) F]
    _ ≤ ∏ i : Fin n, (1 + absMoment (μs i) p * (τ⁻¹) ^ p) := by
          apply Finset.prod_le_prod
          · intro i _
            exact integral_nonneg (fun x => (Real.exp_pos _).le)
          · intro i _
            exact mgf_clip_le hp1 hp2 hτ (ha i) (hmean i) (hmoment i)
    _ ≤ ∏ i : Fin n, Real.exp (absMoment (μs i) p * (τ⁻¹) ^ p) := by
          apply Finset.prod_le_prod
          · intro i _
            have hv := absMoment_nonneg (μs i) p
            positivity
          · intro i _
            linarith [Real.add_one_le_exp (absMoment (μs i) p * (τ⁻¹) ^ p)]
    _ = Real.exp (∑ i : Fin n, absMoment (μs i) p * (τ⁻¹) ^ p) := by
          rw [← Real.exp_sum]

lemma pi_exp_integrable_gen {n : ℕ} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)] {τ : ℝ}
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    Integrable (fun e : Fin n → ℝ => Real.exp (∑ i, a i * clip 1 (e i / τ)))
      (Measure.pi μs) := by
  refine Integrable.of_bound ?_ (Real.exp (n : ℝ)) ?_
  · have hcont : Continuous (fun e : Fin n → ℝ => Real.exp (∑ i, a i * clip 1 (e i / τ))) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards with e
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc
      ∑ i, a i * clip 1 (e i / τ) ≤ ∑ _i : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hc := abs_clip_le (1 : ℝ) (e i / τ) (by norm_num)
        have hm : |a i * clip 1 (e i / τ)| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul (ha i) hc (abs_nonneg _) (by norm_num)).trans_eq (mul_one 1)
        exact (le_abs_self _).trans hm
      _ = (n : ℝ) := by simp

lemma pi_sum_tail_ge_gen {n : ℕ} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {p τ t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∀ i, ∫ x, x ∂(μs i) = 0)
    (hmoment : ∀ i, Integrable (fun x : ℝ => |x| ^ p) (μs i))
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hscale : (∑ i : Fin n, absMoment (μs i) p * (τ⁻¹) ^ p) ≤ t) :
    (Measure.pi μs).real
      {e : Fin n → ℝ | 2 * t ≤ ∑ i, a i * clip 1 (e i / τ)} ≤ Real.exp (-t) := by
  let πμ : Measure (Fin n → ℝ) := Measure.pi μs
  let S : (Fin n → ℝ) → ℝ := fun e => ∑ i, a i * clip 1 (e i / τ)
  let f : (Fin n → ℝ) → ℝ := fun e => Real.exp (S e)
  have hf_nonneg : 0 ≤ᵐ[πμ] f := ae_of_all _ (fun _ => (Real.exp_pos _).le)
  have hf_int : Integrable f πμ := pi_exp_integrable_gen (μs := μs) a ha
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (Real.exp (2 * t))
  have hmeas : πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} =
      πμ.real {e | Real.exp (2 * t) ≤ f e} := by
    congr 1
    ext e
    simp only [Set.mem_setOf_eq, f]
    rw [Real.exp_le_exp]
  have hmgf := pi_mgf_bound_gen (n := n) (μs := μs) hp1 hp2 hτ hmean hmoment a ha
  have hexp_bound : ∫ e, f e ∂πμ ≤ Real.exp t := hmgf.trans (Real.exp_le_exp.mpr hscale)
  have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
  have hineq : Real.exp (2 * t) * πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} ≤ Real.exp t := by
    rw [hmeas]
    exact hmark.trans hexp_bound
  have hdiv : πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} ≤ Real.exp t / Real.exp (2 * t) :=
    (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hineq)
  calc
    πμ.real {e : Fin n → ℝ | 2 * t ≤ S e} ≤ Real.exp t / Real.exp (2 * t) := hdiv
    _ = Real.exp (-t) := by
      rw [← Real.exp_sub]
      congr 1
      ring

lemma pi_sum_tail_abs_gen {n : ℕ} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {p τ t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∀ i, ∫ x, x ∂(μs i) = 0)
    (hmoment : ∀ i, Integrable (fun x : ℝ => |x| ^ p) (μs i))
    (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hscale : (∑ i : Fin n, absMoment (μs i) p * (τ⁻¹) ^ p) ≤ t) :
    (Measure.pi μs).real
      {e : Fin n → ℝ | 2 * t ≤ |∑ i, a i * clip 1 (e i / τ)|} ≤ 2 * Real.exp (-t) := by
  let πμ : Measure (Fin n → ℝ) := Measure.pi μs
  let S : (Fin n → ℝ) → ℝ := fun e => ∑ i, a i * clip 1 (e i / τ)
  let Sneg : (Fin n → ℝ) → ℝ := fun e => ∑ i, (-a i) * clip 1 (e i / τ)
  have ha' : ∀ i, |(-a i)| ≤ 1 := by simpa using ha
  have hge := pi_sum_tail_ge_gen (n := n) (μs := μs) hp1 hp2 hτ hmean hmoment a ha hscale
  have hle := pi_sum_tail_ge_gen (n := n) (μs := μs) hp1 hp2 hτ hmean hmoment (-a) ha' hscale
  have hneg : ∀ e : Fin n → ℝ, Sneg e = -S e := by
    intro e
    simp [Sneg, S, Finset.sum_neg_distrib]
  have hsub : {e : Fin n → ℝ | 2 * t ≤ |S e|} ⊆
      {e | 2 * t ≤ S e} ∪ {e | 2 * t ≤ Sneg e} := by
    intro e he
    simp only [Set.mem_setOf_eq, Set.mem_union] at he ⊢
    rw [hneg e]
    by_cases hpos : 0 ≤ S e
    · left
      rw [abs_of_nonneg hpos] at he
      exact he
    · right
      have hnegS : 0 ≤ -S e := by linarith
      rw [abs_of_nonpos (le_of_not_ge hpos)] at he
      linarith
  have hreal := measureReal_mono hsub (measure_ne_top πμ _)
  have hunion := measureReal_union_le (μ := πμ) {e : Fin n → ℝ | 2 * t ≤ S e}
    {e | 2 * t ≤ Sneg e}
  calc
    πμ.real {e : Fin n → ℝ | 2 * t ≤ |S e|} ≤
        πμ.real {e | 2 * t ≤ S e} + πμ.real {e | 2 * t ≤ Sneg e} := hreal.trans hunion
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hge hle
    _ = 2 * Real.exp (-t) := by ring

lemma pi_coord_union_tail_gen {n d : ℕ} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {p τ t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (hmean : ∀ i, ∫ x, x ∂(μs i) = 0)
    (hmoment : ∀ i, Integrable (fun x : ℝ => |x| ^ p) (μs i))
    (a : Fin d → Fin n → ℝ) (ha : ∀ j i, |a j i| ≤ 1)
    (hscale : (∑ i : Fin n, absMoment (μs i) p * (τ⁻¹) ^ p) ≤ t) :
    (Measure.pi μs).real
      {e : Fin n → ℝ | ∃ j : Fin d, 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|} ≤
      2 * (d : ℝ) * Real.exp (-t) := by
  let μπ : Measure (Fin n → ℝ) := Measure.pi μs
  let A : Fin d → Set (Fin n → ℝ) := fun j => {e | 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|}
  have hset : {e : Fin n → ℝ | ∃ j : Fin d, 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|} = ⋃ j, A j := by
    ext e
    simp [A]
  calc
    (Measure.pi μs).real
        {e : Fin n → ℝ | ∃ j : Fin d, 2 * t ≤ |∑ i, a j i * clip 1 (e i / τ)|}
        = μπ.real (⋃ j, A j) := by rw [hset]
    _ ≤ ∑ j : Fin d, μπ.real (A j) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _j : Fin d, (2 * Real.exp (-t)) := by
      apply Finset.sum_le_sum
      intro j _
      exact pi_sum_tail_abs_gen hp1 hp2 hτ hmean hmoment (a j) (ha j) hscale
    _ = 2 * (d : ℝ) * Real.exp (-t) := by
      simp
      ring

/-! ## Elementary Hessian and model identities -/

def yOf (x : Fin n → Vec d) (βstar : Vec d) (ε : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ⟪x i, βstar⟫_ℝ + ε i

def hessianForm (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ) (β u : Vec d) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, (⟪x i, u⟫_ℝ) ^ 2 *
    (if |y i - ⟪x i, β⟫_ℝ| ≤ τ then (1 : ℝ) else 0)

lemma gradientLoss_at_star (x : Fin n → Vec d) (βstar : Vec d) (ε : Fin n → ℝ) (τ : ℝ) :
    gradientLoss x (yOf x βstar ε) τ βstar =
      vecOf (fun j => -((1 / (n : ℝ)) * ∑ i, clip τ (ε i) * x i j)) := by
  unfold gradientLoss yOf
  have harg : ∀ i : Fin n, (⟪x i, βstar⟫_ℝ + ε i) - ⟪x i, βstar⟫_ℝ = ε i := by
    intro i
    ring
  simp_rw [harg]

lemma maxRowLinf_pos {x : Fin n → Vec d} {cl cu : ℝ} (hcond : Condition1 x cl cu) :
    0 < maxRowLinf x := by
  have hL2 := maxRowL2_pos hcond
  have hle := maxRowL2_le_sqrt_mul_linf x
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.mpr (NeZero.pos d))
  by_contra hnot
  have hnonpos : maxRowLinf x ≤ 0 := le_of_not_gt hnot
  have hmul : Real.sqrt d * maxRowLinf x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hnonpos
  linarith

lemma row_coeff_abs_le_one (x : Fin n → Vec d) (hL : 0 < maxRowLinf x) (i : Fin n) (j : Fin d) :
    |x i j / maxRowLinf x| ≤ 1 := by
  rw [abs_div, abs_of_pos hL, div_le_one hL]
  exact le_maxRowLinf x i j

lemma missIndicator_nonneg (τ x : ℝ) : 0 ≤ missIndicator τ x := by
  unfold missIndicator
  by_cases hx : x ∈ missSet τ
  · simp [hx]
  · simp [hx]

lemma missIndicator_eq_one {τ x : ℝ} (hx : x ∈ missSet τ) : missIndicator τ x = 1 := by
  simp [missIndicator, hx]

lemma missIndicator_eq_zero {τ x : ℝ} (hx : x ∉ missSet τ) : missIndicator τ x = 0 := by
  simp [missIndicator, hx]

lemma residual_indicator_ge (x : Fin n → Vec d) (βstar β : Vec d) (ε : Fin n → ℝ)
    (τ : ℝ) (i : Fin n) :
    (if |yOf x βstar ε i - ⟪x i, β⟫_ℝ| ≤ τ then (1 : ℝ) else 0) ≥
      1 - missIndicator τ (ε i) - missIndicator τ (⟪x i, β - βstar⟫_ℝ) := by
  let e : ℝ := ε i
  let b : ℝ := ⟪x i, β - βstar⟫_ℝ
  have hres : yOf x βstar ε i - ⟪x i, β⟫_ℝ = e - b := by
    simp [yOf, e, b, inner_sub_right]
    ring
  rw [hres]
  have hnonneg : 0 ≤ (if |e - b| ≤ τ then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases he : τ / 2 < |e|
  · have hme : missIndicator τ e = 1 := missIndicator_eq_one (by simpa [missSet] using he)
    have hmb' : 0 ≤ missIndicator τ b := missIndicator_nonneg τ b
    rw [hme]
    nlinarith
  · have hele : |e| ≤ τ / 2 := le_of_not_gt he
    by_cases hb : τ / 2 < |b|
    · have hmb : missIndicator τ b = 1 := missIndicator_eq_one (by simpa [missSet] using hb)
      have hme' : 0 ≤ missIndicator τ e := missIndicator_nonneg τ e
      rw [hmb]
      nlinarith
    · have hble : |b| ≤ τ / 2 := le_of_not_gt hb
      have hme : missIndicator τ e = 0 := missIndicator_eq_zero (by simpa [missSet] using he)
      have hmb : missIndicator τ b = 0 := missIndicator_eq_zero (by simpa [missSet] using hb)
      have hsub_abs : |e - b| ≤ τ := by
        calc
          |e - b| ≤ |e| + |b| := abs_sub e b
          _ ≤ τ := by linarith
      rw [hme, hmb]
      simp [hsub_abs]

lemma hessian_geom_lower (x : Fin n → Vec d) (βstar δ u : Vec d) (ε : Fin n → ℝ)
    (τ r : ℝ) (hτ : 0 < τ) (hr0 : 0 ≤ r) (hrmem : ‖δ‖ ≤ r) (hu : ‖u‖ = 1) :
    let M : ℝ := maxRowL2 x
    let f : ℝ := (2 * M * r / τ) ^ 2
    hessianForm x (yOf x βstar ε) τ (βstar + δ) u ≥
      (1 - f) * avgGramQuad x u - M ^ 2 * ((1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) := by
  intro M f
  let sq : Fin n → ℝ := fun i => (⟪x i, u⟫_ℝ) ^ 2
  let A : Fin n → ℝ := fun i => missIndicator τ (ε i)
  let B : Fin n → ℝ := fun i => missIndicator τ (⟪x i, δ⟫_ℝ)
  let I : Fin n → ℝ := fun i => if |yOf x βstar ε i - ⟪x i, βstar + δ⟫_ℝ| ≤ τ then (1 : ℝ) else 0
  have hMnonneg : 0 ≤ M := maxRowL2_nonneg x
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq_nonneg : ∀ i, 0 ≤ sq i := by
    intro i
    exact sq_nonneg _
  have hIpoint : ∀ i, sq i * I i ≥ sq i - sq i * A i - sq i * B i := by
    intro i
    have hres := residual_indicator_ge x βstar (βstar + δ) ε τ i
    have hb : ⟪x i, βstar + δ - βstar⟫_ℝ = ⟪x i, δ⟫_ℝ := by
      simp
    rw [hb] at hres
    have hmul := mul_le_mul_of_nonneg_left (show 1 - A i - B i ≤ I i from hres) (hsq_nonneg i)
    calc
      sq i - sq i * A i - sq i * B i = sq i * (1 - A i - B i) := by ring
      _ ≤ sq i * I i := hmul
  have hsumI : (∑ i, sq i) - (∑ i, sq i * A i) - (∑ i, sq i * B i) ≤ ∑ i, sq i * I i := by
    have h1 : ∑ i, (sq i - sq i * A i - sq i * B i) ≤ ∑ i, sq i * I i :=
      Finset.sum_le_sum (fun i _ => hIpoint i)
    simpa [Finset.sum_sub_distrib] using h1
  have hHlower : hessianForm x (yOf x βstar ε) τ (βstar + δ) u ≥
      (1 / (n : ℝ)) * ((∑ i, sq i) - (∑ i, sq i * A i) - (∑ i, sq i * B i)) := by
    unfold hessianForm
    exact mul_le_mul_of_nonneg_left hsumI (by positivity)
  have hinner_u : ∀ i, |⟪x i, u⟫_ℝ| ≤ M := by
    intro i
    have h := abs_real_inner_le_norm (x i) u
    rw [hu, mul_one] at h
    exact h.trans (le_maxRowL2 x i)
  have hsqM : ∀ i, sq i ≤ M ^ 2 := by
    intro i
    rw [show sq i = |⟪x i, u⟫_ℝ| ^ 2 by simp [sq, sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) (hinner_u i) 2
  have hSA : (1 / (n : ℝ)) * (∑ i, sq i * A i) ≤ M ^ 2 * ((1 / (n : ℝ)) * ∑ i, A i) := by
    have hsum : ∑ i, sq i * A i ≤ M ^ 2 * ∑ i, A i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hsqM i) (missIndicator_nonneg τ (ε i))
    calc
      (1 / (n : ℝ)) * (∑ i, sq i * A i) ≤ (1 / (n : ℝ)) * (M ^ 2 * ∑ i, A i) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M ^ 2 * ((1 / (n : ℝ)) * ∑ i, A i) := by ring
  have hBlef : ∀ i, B i ≤ f := by
    intro i
    by_cases hmem : ⟪x i, δ⟫_ℝ ∈ missSet τ
    · have hB : B i = 1 := missIndicator_eq_one hmem
      have hdgt : τ / 2 < |⟪x i, δ⟫_ℝ| := hmem
      have hd_le : |⟪x i, δ⟫_ℝ| ≤ M * r := by
        have h := abs_real_inner_le_norm (x i) δ
        calc
          |⟪x i, δ⟫_ℝ| ≤ ‖x i‖ * ‖δ‖ := h
          _ ≤ M * r := mul_le_mul (le_maxRowL2 x i) hrmem (norm_nonneg δ) hMnonneg
      have hMr : τ / 2 < M * r := hdgt.trans_le hd_le
      have hratio : 1 < 2 * M * r / τ := by
        rw [lt_div_iff₀ hτ]
        nlinarith
      have hratio_pos : 0 < 2 * M * r / τ := by linarith
      have hsq : (1 : ℝ) ^ 2 < (2 * M * r / τ) ^ 2 := by
        have hdiff : 0 < (2 * M * r / τ - 1) * (2 * M * r / τ + 1) :=
          mul_pos (by linarith) (by linarith)
        nlinarith
      have hf1 : 1 < f := by simpa [f, pow_two] using hsq
      rw [hB]
      exact hf1.le
    · have hB : B i = 0 := missIndicator_eq_zero hmem
      rw [hB]
      exact sq_nonneg _
  have hSB : (1 / (n : ℝ)) * (∑ i, sq i * B i) ≤ f * avgGramQuad x u := by
    have hsum : ∑ i, sq i * B i ≤ f * ∑ i, sq i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have := mul_le_mul_of_nonneg_left (hBlef i) (hsq_nonneg i)
      simpa [mul_comm] using this
    calc
      (1 / (n : ℝ)) * (∑ i, sq i * B i) ≤ (1 / (n : ℝ)) * (f * ∑ i, sq i) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = f * avgGramQuad x u := by
        unfold avgGramQuad sq
        ring
  have hZ : (1 / (n : ℝ)) * ∑ i, A i = (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i) := rfl
  have hG : avgGramQuad x u = (1 / (n : ℝ)) * ∑ i, sq i := rfl
  nlinarith [hHlower, hSA, hSB, hZ, hG]

/-! ## Adaptive exponent and uniform local strong convexity -/

/-- The exponent `p = min {1 + δ, 2}` used to unify the two moment regimes. -/
def adaptiveP (δ : ℝ) : ℝ := min (1 + δ) 2

/-- The paper's rate exponent `min {δ/(1+δ), 1/2}`. -/
def adaptiveZeta (δ : ℝ) : ℝ := min (δ / (1 + δ)) (1 / 2)

/-- An explicit sample-size constant depending only on `L` and `cl`. -/
def sampleScale (L cl : ℝ) : ℝ := 4096 * (L ^ 2 / cl + 1) ^ 2

lemma one_lt_adaptiveP {δ : ℝ} (hδ : 0 < δ) : 1 < adaptiveP δ := by
  unfold adaptiveP
  exact lt_min (by linarith) (by norm_num)

lemma adaptiveP_pos {δ : ℝ} (hδ : 0 < δ) : 0 < adaptiveP δ :=
  zero_lt_one.trans (one_lt_adaptiveP hδ)

lemma adaptiveP_le_two (δ : ℝ) : adaptiveP δ ≤ 2 := by
  unfold adaptiveP
  exact min_le_right _ _

lemma one_sub_inv_adaptiveP {δ : ℝ} (hδ : 0 < δ) :
    1 - 1 / adaptiveP δ = adaptiveZeta δ := by
  unfold adaptiveP adaptiveZeta
  by_cases hδ1 : δ ≤ 1
  · have hm1 : min (1 + δ) 2 = 1 + δ := min_eq_left (by linarith)
    have hm2 : min (δ / (1 + δ)) (1 / 2) = δ / (1 + δ) := by
      apply min_eq_left
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [hm1, hm2]
    field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]
    ring
  · have hδ1' : 1 < δ := lt_of_not_ge hδ1
    have hm1 : min (1 + δ) 2 = 2 := min_eq_right (by linarith)
    have hm2 : min (δ / (1 + δ)) (1 / 2) = 1 / 2 := by
      apply min_eq_right
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    rw [hm1, hm2]
    norm_num

lemma tau_power_eq {τ0 t p : ℝ} {n : ℕ} (hτ0 : 0 < τ0) (ht : 0 < t) (hp : 0 < p) :
    (τ0 * (((n : ℝ) / t) ^ (1 / p))) ^ p = τ0 ^ p * ((n : ℝ) / t) := by
  have hbase : 0 ≤ (n : ℝ) / t := by positivity
  rw [Real.mul_rpow hτ0.le (Real.rpow_nonneg hbase _)]
  congr 1
  rw [one_div, Real.rpow_inv_rpow hbase hp.ne']

lemma moment_scale_of_tau0_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ τ0 t : ℝ} {n : ℕ} [NeZero n]
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hν : (absMoment μ (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0) :
    (n : ℝ) * absMoment μ (adaptiveP δ) *
        (((τ0 * (((n : ℝ) / t) ^ (1 / adaptiveP δ)))⁻¹) ^ (adaptiveP δ)) ≤ t := by
  let p := adaptiveP δ
  let v := absMoment μ p
  let τ := τ0 * (((n : ℝ) / t) ^ (1 / p))
  have hp : 0 < p := adaptiveP_pos hδ
  have hvnonneg : 0 ≤ v := absMoment_nonneg μ p
  have hvp : v ≤ τ0 ^ p := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hvnonneg (1 / p)) hν hp.le
    rw [one_div, Real.rpow_inv_rpow hvnonneg hp.ne'] at hpow
    exact hpow
  have hτpow : τ ^ p = τ0 ^ p * ((n : ℝ) / t) := tau_power_eq hτ0 ht hp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hτpos : 0 < τ := by
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (div_pos hnpos ht) _)
  have hτinv : (τ⁻¹) ^ p = (τ ^ p)⁻¹ := by
    rw [Real.inv_rpow hτpos.le]
  have hτ0p_pos : 0 < τ0 ^ p := Real.rpow_pos_of_pos hτ0 p
  have htpos : 0 < t := ht
  calc
    (n : ℝ) * v * ((τ⁻¹) ^ p) = (n : ℝ) * v * (τ ^ p)⁻¹ := by rw [hτinv]
    _ = (n : ℝ) * v * (τ0 ^ p * ((n : ℝ) / t))⁻¹ := by rw [hτpow]
    _ = (v / τ0 ^ p) * t := by
      field_simp [hτ0p_pos.ne', hnpos.ne', htpos.ne']
    _ ≤ 1 * t := by
      have hdiv : v / τ0 ^ p ≤ 1 := (div_le_one hτ0p_pos).mpr hvp
      exact mul_le_mul_of_nonneg_right hdiv ht.le
    _ = t := one_mul t

lemma moment_scale_of_tau0_ge_gen {n : ℕ} [NeZero n] {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {δ τ0 t : ℝ} (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hν : (avgAbsMoment μs (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0) :
    (∑ i : Fin n, absMoment (μs i) (adaptiveP δ) *
        (((τ0 * (((n : ℝ) / t) ^ (1 / adaptiveP δ)))⁻¹) ^ (adaptiveP δ))) ≤ t := by
  let p := adaptiveP δ
  let S := ∑ i : Fin n, absMoment (μs i) p
  let τ := τ0 * (((n : ℝ) / t) ^ (1 / p))
  have hp : 0 < p := adaptiveP_pos hδ
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hvn : 0 ≤ avgAbsMoment μs p := avgAbsMoment_nonneg μs p
  have hvp : avgAbsMoment μs p ≤ τ0 ^ p := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hvn (1 / p)) hν hp.le
    rw [one_div, Real.rpow_inv_rpow hvn hp.ne'] at hpow
    exact hpow
  have hSle : S ≤ (n : ℝ) * τ0 ^ p := by
    have hnu : (1 / (n : ℝ)) * S ≤ τ0 ^ p := by
      simpa [avgAbsMoment, S, p] using hvp
    have hmul := mul_le_mul_of_nonneg_left hnu hnpos.le
    have hleft : (n : ℝ) * ((1 / (n : ℝ)) * S) = S := by
      field_simp [hnpos.ne']
    linarith
  have hτpow : τ ^ p = τ0 ^ p * ((n : ℝ) / t) := tau_power_eq hτ0 ht hp
  have hτpos : 0 < τ := by
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (by positivity) _)
  have hτinv : (τ⁻¹) ^ p = (τ ^ p)⁻¹ := by
    rw [Real.inv_rpow hτpos.le]
  have hτ0p_pos : 0 < τ0 ^ p := Real.rpow_pos_of_pos hτ0 p
  calc
    (∑ i : Fin n, absMoment (μs i) (adaptiveP δ) *
        (((τ0 * (((n : ℝ) / t) ^ (1 / adaptiveP δ)))⁻¹) ^ (adaptiveP δ)))
        = S * (τ⁻¹) ^ p := by
      dsimp [S, p, τ]
      rw [Finset.sum_mul]
    _ = S * (τ ^ p)⁻¹ := by rw [hτinv]
    _ = S * (τ0 ^ p * ((n : ℝ) / t))⁻¹ := by rw [hτpow]
    _ = (S / (n : ℝ)) * (t / τ0 ^ p) := by
      field_simp [hτ0p_pos.ne', hnpos.ne', ht.ne']
    _ ≤ τ0 ^ p * (t / τ0 ^ p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ hnpos).mpr (by simpa [mul_comm] using hSle)
    _ = t := by field_simp [hτ0p_pos.ne']

lemma hessian_remainder_small {x : Fin n → Vec d} {cl cu : ℝ}
    (hcond : Condition1 x cl cu) {t : ℝ} (ht : 0 < t)
    (hscale : sampleScale (maxRowLinf x) cl * (d : ℝ) ^ 2 * t ≤ (n : ℝ)) :
    maxRowL2 x ^ 2 *
        (4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ)))) ≤ 3 * cl / 8 := by
  let L : ℝ := maxRowLinf x
  let a : ℝ := L ^ 2 / cl
  have hcl : 0 < cl := hcond.1
  have hL : 0 < L := maxRowLinf_pos hcond
  have ha : 0 ≤ a := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hdpos : 0 < (d : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have ha1pos : 0 < a + 1 := by linarith
  have hscalepos : 0 < sampleScale L cl := by
    unfold sampleScale
    positivity
  have hM2 : maxRowL2 x ^ 2 ≤ (d : ℝ) * L ^ 2 := by
    have hle := maxRowL2_le_sqrt_mul_linf x
    have hsqrtL_nonneg : 0 ≤ Real.sqrt (d : ℝ) * L := by positivity
    have hpow := pow_le_pow_left₀ (maxRowL2_nonneg x) hle 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hpow
    exact hpow
  have htn : t / (n : ℝ) ≤ 1 / (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2) := by
    have hS : sampleScale L cl = 4096 * (a + 1) ^ 2 := by rfl
    rw [hS] at hscale
    have hKpos : 0 < 4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2 := by positivity
    rw [div_le_iff₀ hnpos]
    have hscaled : 4096 * (a + 1) ^ 2 * (d : ℝ) ^ 2 * t ≤ (n : ℝ) := by linarith
    calc
      t = (t * (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2)) /
          (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2) := by field_simp [hKpos.ne']
      _ ≤ (n : ℝ) / (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2) := by
        apply div_le_div_of_nonneg_right
        · nlinarith [hscaled]
        · exact hKpos.le
      _ = (1 / (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2)) * (n : ℝ) := by ring
  have hsqrt_nonneg : 0 ≤ (1 : ℝ) / (64 * (d : ℝ) * (a + 1)) := by positivity
  have hsqrt_bound : Real.sqrt (t / (2 * (n : ℝ))) ≤ 1 / (64 * (d : ℝ) * (a + 1)) := by
    have hsq_le : t / (2 * (n : ℝ)) ≤ (1 / (64 * (d : ℝ) * (a + 1))) ^ 2 := by
      have hhalf : t / (2 * (n : ℝ)) = (t / (n : ℝ)) / 2 := by ring
      have h1 : (t / (n : ℝ)) / 2 ≤
          1 / (8192 * (d : ℝ) ^ 2 * (a + 1) ^ 2) := by
        have := htn
        have hden : 0 < 8192 * (d : ℝ) ^ 2 * (a + 1) ^ 2 := by positivity
        calc
          (t / (n : ℝ)) / 2 ≤ (1 / (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2)) / 2 :=
            div_le_div_of_nonneg_right this (by norm_num)
          _ = 1 / (8192 * (d : ℝ) ^ 2 * (a + 1) ^ 2) := by
            field_simp
            norm_num
      have h2 : 1 / (8192 * (d : ℝ) ^ 2 * (a + 1) ^ 2) ≤
          (1 / (64 * (d : ℝ) * (a + 1))) ^ 2 := by
        have hsq : (1 / (64 * (d : ℝ) * (a + 1))) ^ 2 =
            1 / (64 * (d : ℝ) * (a + 1)) ^ 2 := by
          rw [div_pow]
          norm_num
        rw [hsq]
        have hnum : (64 * (d : ℝ) * (a + 1)) ^ 2 ≤
            8192 * (d : ℝ) ^ 2 * (a + 1) ^ 2 := by
          nlinarith [sq_nonneg ((d : ℝ) * (a + 1))]
        have hpos64 : 0 < (64 * (d : ℝ) * (a + 1)) ^ 2 := by positivity
        exact one_div_le_one_div_of_le hpos64 hnum
      linarith
    calc
      Real.sqrt (t / (2 * (n : ℝ))) ≤
          Real.sqrt ((1 / (64 * (d : ℝ) * (a + 1))) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = 1 / (64 * (d : ℝ) * (a + 1)) := Real.sqrt_sq hsqrt_nonneg
  have hterm1 : maxRowL2 x ^ 2 * Real.sqrt (t / (2 * (n : ℝ))) ≤ cl / 64 := by
    calc
      maxRowL2 x ^ 2 * Real.sqrt (t / (2 * (n : ℝ))) ≤
          ((d : ℝ) * L ^ 2) * (1 / (64 * (d : ℝ) * (a + 1))) := by
        exact mul_le_mul hM2 hsqrt_bound (Real.sqrt_nonneg _) (by positivity)
      _ = L ^ 2 / (64 * (a + 1)) := by field_simp
      _ = cl * (a / (a + 1)) / 64 := by
        dsimp [a]
        field_simp [hcl.ne', ha1pos.ne']
      _ ≤ cl / 64 := by
        have hratio : a / (a + 1) ≤ 1 := by
          rw [div_le_one ha1pos]
          linarith
        nlinarith
  have hterm2 : maxRowL2 x ^ 2 * (4 * (t / (n : ℝ))) ≤ cl / 64 := by
    calc
      maxRowL2 x ^ 2 * (4 * (t / (n : ℝ))) ≤
          ((d : ℝ) * L ^ 2) * (4 * (1 / (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2))) := by
        have ht0 := div_nonneg ht.le hnpos.le
        have htn' : 4 * (t / (n : ℝ)) ≤
            4 * (1 / (4096 * (d : ℝ) ^ 2 * (a + 1) ^ 2)) := by
          have hmul := mul_le_mul_of_nonneg_left htn (by norm_num : (0 : ℝ) ≤ 4)
          simpa [mul_assoc] using hmul
        exact mul_le_mul hM2 htn' (by positivity) (by positivity)
      _ = L ^ 2 / (1024 * (d : ℝ) * (a + 1) ^ 2) := by
        field_simp [hdpos.ne', ha1pos.ne']
        ring
      _ ≤ cl / 64 := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
        have hratio : a / (a + 1) ^ 2 ≤ 1 := by
          have hle1 : a / (a + 1) ≤ 1 := by
            rw [div_le_one ha1pos]
            linarith
          have hposden : 0 < (a + 1) ^ 2 := by positivity
          have hmul : a / (a + 1) ^ 2 = (a / (a + 1)) * (1 / (a + 1)) := by
            field_simp [ha1pos.ne']
          rw [hmul]
          exact (mul_le_mul hle1 (by rw [div_le_one ha1pos]; linarith) (by positivity) (by norm_num)).trans (by norm_num)
        have hcalc : L ^ 2 / (1024 * (d : ℝ) * (a + 1) ^ 2) =
            cl * (a / (a + 1) ^ 2) / (1024 * (d : ℝ)) := by
          dsimp [a]
          field_simp [hcl.ne', hdpos.ne', ha1pos.ne']
        rw [hcalc]
        have hden : 1024 * (d : ℝ) ≥ 1024 := by nlinarith
        have hdiv : cl * (a / (a + 1) ^ 2) / (1024 * (d : ℝ)) ≤
            cl * 1 / (1024 * (d : ℝ)) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hcl.le) (by positivity)
        simp only [mul_one] at hdiv
        have hlast : cl / (1024 * (d : ℝ)) ≤ cl / 64 := by
          have h64 : (64 : ℝ) ≤ 1024 * (d : ℝ) := by nlinarith
          exact div_le_div_of_nonneg_left hcl.le (by norm_num) h64
        linarith
  calc
    maxRowL2 x ^ 2 * (4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ)))) =
        maxRowL2 x ^ 2 * (4 * (t / (n : ℝ))) +
          maxRowL2 x ^ 2 * Real.sqrt (t / (2 * (n : ℝ))) := by ring
    _ ≤ cl / 64 + cl / 64 := add_le_add hterm2 hterm1
    _ = cl / 32 := by ring
    _ ≤ 3 * cl / 8 := by nlinarith

lemma uniform_hessian_event {x : Fin n → Vec d} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {cl cu δ τ0 t : ℝ} (hcond : Condition1 x cl cu)
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hmean : ∫ ε, ε ∂μ = 0)
    (hmoment : Integrable (fun ε : ℝ => |ε| ^ adaptiveP δ) μ)
    (hν : (absMoment μ (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0)
    (hscale : sampleScale (maxRowLinf x) cl * (d : ℝ) ^ 2 * t ≤ (n : ℝ))
    (βstar : Vec d) :
    let p : ℝ := adaptiveP δ
    let τ : ℝ := τ0 * (((n : ℝ) / t) ^ (1 / p))
    let M : ℝ := maxRowL2 x
    let r : ℝ := τ / (4 * Real.sqrt 2 * M)
    let B : Set (Fin n → ℝ) :=
      {ε | μ.real (missSet τ) + Real.sqrt (t / (2 * (n : ℝ))) ≤
        (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)}
    (Measure.pi (fun _ : Fin n => μ)).real B ≤ Real.exp (-t) ∧
      ∀ ε : Fin n → ℝ, ε ∉ B → ∀ Δ u : Vec d, ‖Δ‖ ≤ r → ‖u‖ = 1 →
        hessianForm x (yOf x βstar ε) τ (βstar + Δ) u ≥ cl / 2 := by
  intro p τ M r B
  have hp1 : 1 ≤ p := (one_lt_adaptiveP hδ).le
  have hp2 : p ≤ 2 := adaptiveP_le_two δ
  have hp0 : 0 < p := adaptiveP_pos hδ
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hτ : 0 < τ := by
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (div_pos hnpos ht) _)
  have hMpos : 0 < M := maxRowL2_pos hcond
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hscaleMoment : (n : ℝ) * absMoment μ p * ((τ⁻¹) ^ p) ≤ t :=
    moment_scale_of_tau0_ge (μ := μ) hδ hτ0 ht hν
  have hbad := hoeffding_miss_tail (n := n) (μ := μ) (τ := τ) (t := t) ht.le
  have hs := hessian_remainder_small (x := x) hcond ht hscale
  constructor
  · simpa [p, τ, B] using hbad
  · intro ε hεGood Δ u hΔ hu
    have hmiss_prob : μ.real (missSet τ) ≤ absMoment μ p * (2 / τ) ^ p :=
      miss_prob_le hp0 hτ hmoment
    have h2p_le : (2 : ℝ) ^ p ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp2
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h22] at h
      exact h
    have hinv_nonneg : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
    have hpow_eq : (2 / τ) ^ p = (2 : ℝ) ^ p * (τ⁻¹) ^ p := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) hinv_nonneg, Real.inv_rpow hτ.le]
    have hprob_le_scale : absMoment μ p * (2 / τ) ^ p ≤ 4 * (t / (n : ℝ)) := by
      rw [hpow_eq]
      have hvnonneg : 0 ≤ absMoment μ p := absMoment_nonneg μ p
      have h1 : absMoment μ p * ((2 : ℝ) ^ p * (τ⁻¹) ^ p) =
          (absMoment μ p * (τ⁻¹) ^ p) * (2 : ℝ) ^ p := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left h2p_le
        (mul_nonneg hvnonneg (Real.rpow_nonneg hinv_nonneg p))
      calc
        (absMoment μ p * (τ⁻¹) ^ p) * (2 : ℝ) ^ p ≤
            (absMoment μ p * (τ⁻¹) ^ p) * 4 := h2
        _ = 4 * (absMoment μ p * (τ⁻¹) ^ p) := by ring
        _ ≤ 4 * (t / (n : ℝ)) := by
          have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
          have hm : absMoment μ p * (τ⁻¹) ^ p ≤ t / (n : ℝ) := by
            rw [le_div_iff₀ hnpos]
            nlinarith
          exact mul_le_mul_of_nonneg_left hm (by norm_num)
    have hnotB : ¬ (μ.real (missSet τ) + Real.sqrt (t / (2 * (n : ℝ))) ≤
        (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) := by
      simpa [B] using hεGood
    have hmiss_le : (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i) ≤
        4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ))) := by
      have hlt : (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i) <
          μ.real (missSet τ) + Real.sqrt (t / (2 * (n : ℝ))) := lt_of_not_ge hnotB
      linarith [hmiss_prob.trans hprob_le_scale]
    have hgeom := hessian_geom_lower x βstar Δ u ε τ r hτ (by positivity) hΔ hu
    have hratio : (2 * M * r / τ) = 1 / (2 * Real.sqrt 2) := by
      dsimp [r]
      field_simp [hτ.ne', hMpos.ne', hsqrt2pos.ne']
      ring
    have hf_le : (2 * M * r / τ) ^ 2 ≤ 1 / 8 := by
      rw [hratio]
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hsqrt2pos.ne']
      nlinarith [hs2]
    have hgram : cl ≤ avgGramQuad x u := by
      have h := hcond.2.1 u
      simpa [hu] using h
    have hmain : (7 / 8) * cl ≤
        (1 - (2 * M * r / τ) ^ 2) * avgGramQuad x u := by
      have h1 : (1 / 8 : ℝ) ≥ (2 * M * r / τ) ^ 2 := hf_le
      have hcoef : (7 / 8 : ℝ) ≤ 1 - (2 * M * r / τ) ^ 2 := by linarith
      have hcoef0 : 0 ≤ 1 - (2 * M * r / τ) ^ 2 := by linarith [sq_nonneg (2 * M * r / τ)]
      have hmul : (7 / 8) * cl ≤ (1 - (2 * M * r / τ) ^ 2) * cl :=
        mul_le_mul_of_nonneg_right hcoef hcond.1.le
      have hmul2 : (1 - (2 * M * r / τ) ^ 2) * cl ≤
          (1 - (2 * M * r / τ) ^ 2) * avgGramQuad x u :=
        mul_le_mul_of_nonneg_left hgram hcoef0
      linarith
    have hrem := hs
    have hmiss_scaled : M ^ 2 * ((1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) ≤
        M ^ 2 * (4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hmiss_le (sq_nonneg M)
    have hremM : M ^ 2 * (4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ)))) ≤ 3 * cl / 8 := by
      simpa [M] using hs
    have hgoal : (7 / 8) * cl - M ^ 2 *
        ((1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) ≥ cl / 2 := by
      have hlow := hmiss_scaled.trans hremM
      nlinarith
    have hgeom' : hessianForm x (yOf x βstar ε) τ (βstar + Δ) u ≥
        (1 - (2 * M * r / τ) ^ 2) * avgGramQuad x u -
          M ^ 2 * ((1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) := by
      simpa [M, r, p, τ] using hgeom
    linarith

lemma clip_scale {τ x : ℝ} (hτ : 0 < τ) : clip τ x = τ * clip 1 (x / τ) := by
  by_cases hlow : x ≤ -τ
  · have hx : x / τ ≤ -1 := by
      rw [div_le_iff₀ hτ]
      linarith
    have hx' : x ≤ -(τ * 1) := by linarith
    rw [clip_eq_of_le hτ.le hlow]
    have hτ1 : τ * 1 = τ := mul_one τ
    have h2 : clip 1 (x / τ) = -1 := clip_eq_of_le (by norm_num) (by simpa using hx)
    rw [h2]
    ring
  · by_cases hhigh : τ ≤ x
    · have hx : 1 ≤ x / τ := by
        rw [le_div_iff₀ hτ]
        simpa [mul_comm] using hhigh
      rw [clip_eq_of_ge hτ.le hhigh]
      have h2 : clip 1 (x / τ) = 1 := clip_eq_of_ge (by norm_num) (by simpa using hx)
      rw [h2]
      ring
    · have hx1 : -τ ≤ x := le_of_not_ge hlow
      have hx2 : x ≤ τ := le_of_not_ge hhigh
      have hxabs : |x| ≤ τ := abs_le.2 ⟨hx1, hx2⟩
      have hq1 : -1 ≤ x / τ := by
        rw [le_div_iff₀ hτ]
        nlinarith
      have hq2 : x / τ ≤ 1 := by
        rw [div_le_iff₀ hτ]
        nlinarith
      have hqabs : |x / τ| ≤ 1 := abs_le.2 ⟨hq1, hq2⟩
      rw [clip_eq_self hxabs, clip_eq_self hqabs]
      field_simp [hτ.ne']

lemma uniform_gradient_event {x : Fin n → Vec d} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {cl cu δ τ0 t : ℝ} (hcond : Condition1 x cl cu)
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hmean : ∫ ε, ε ∂μ = 0)
    (hmoment : Integrable (fun ε : ℝ => |ε| ^ adaptiveP δ) μ)
    (hν : (absMoment μ (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0)
    (βstar : Vec d) :
    let p : ℝ := adaptiveP δ
    let τ : ℝ := τ0 * (((n : ℝ) / t) ^ (1 / p))
    let L : ℝ := maxRowLinf x
    let G : Set (Fin n → ℝ) :=
      {ε | ∃ j : Fin d,
        2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|}
    (Measure.pi (fun _ : Fin n => μ)).real G ≤ 2 * (d : ℝ) * Real.exp (-t) ∧
      ∀ ε : Fin n → ℝ, ε ∉ G →
        ‖gradientLoss x (yOf x βstar ε) τ βstar‖ ≤
          2 * L * Real.sqrt d * τ * t / (n : ℝ) := by
  intro p τ L G
  have hδp : 0 < p := adaptiveP_pos hδ
  have hp1 : 1 ≤ p := (one_lt_adaptiveP hδ).le
  have hp2 : p ≤ 2 := adaptiveP_le_two δ
  have hτ : 0 < τ := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (div_pos hnpos ht) _)
  have hL : 0 < L := maxRowLinf_pos hcond
  have hscaleMoment : (n : ℝ) * absMoment μ p * ((τ⁻¹) ^ p) ≤ t :=
    moment_scale_of_tau0_ge (μ := μ) hδ hτ0 ht hν
  let a : Fin d → Fin n → ℝ := fun j i => x i j / L
  have ha : ∀ j i, |a j i| ≤ 1 := by
    intro j i
    exact row_coeff_abs_le_one x hL i j
  have htail := pi_coord_union_tail (n := n) (d := d) (μ := μ)
    (p := p) (τ := τ) (t := t) hp1 hp2 hτ hmean hmoment a ha hscaleMoment
  constructor
  · simpa [p, τ, L, G, a] using htail
  · intro ε hεGood
    have hcoord_bound : ∀ j : Fin d, |gradientLoss x (yOf x βstar ε) τ βstar j| ≤
        2 * L * τ * t / (n : ℝ) := by
      intro j
      have hnot : ¬ (2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|) := by
        intro hle
        exact hεGood ⟨j, hle⟩
      have hsum_lt : |∑ i, (x i j / L) * clip 1 (ε i / τ)| < 2 * t :=
        lt_of_not_ge hnot
      have hcoord : gradientLoss x (yOf x βstar ε) τ βstar j =
          -((1 / (n : ℝ)) * ∑ i, clip τ (ε i) * x i j) := by
        have h := congrArg (fun v : Vec d => v j)
          (gradientLoss_at_star x βstar ε τ)
        simpa [vecOf, yOf] using h
      have hfactor : gradientLoss x (yOf x βstar ε) τ βstar j =
          -((τ * L / (n : ℝ)) *
            ∑ i, (x i j / L) * clip 1 (ε i / τ)) := by
        rw [hcoord]
        simp_rw [clip_scale hτ]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hL.ne']
      rw [hfactor, abs_neg, abs_mul]
      have hcoef_nonneg : 0 ≤ τ * L / (n : ℝ) := by positivity
      have hcoef_abs : |τ * L / (n : ℝ)| = τ * L / (n : ℝ) := abs_of_nonneg hcoef_nonneg
      rw [hcoef_abs]
      have hmul := mul_le_mul_of_nonneg_left hsum_lt.le hcoef_nonneg
      calc
        τ * L / (n : ℝ) * |∑ i, (x i j / L) * clip 1 (ε i / τ)| ≤
            τ * L / (n : ℝ) * (2 * t) := hmul
        _ = 2 * L * τ * t / (n : ℝ) := by ring
    have hc_nonneg : 0 ≤ 2 * L * τ * t / (n : ℝ) := by positivity
    have hnorm := norm_le_sqrt_mul_of_coord_bound
      (v := gradientLoss x (yOf x βstar ε) τ βstar) hc_nonneg hcoord_bound
    calc
      ‖gradientLoss x (yOf x βstar ε) τ βstar‖ ≤
          Real.sqrt d * (2 * L * τ * t / (n : ℝ)) := hnorm
      _ = 2 * L * Real.sqrt d * τ * t / (n : ℝ) := by ring

lemma uniform_hessian_event_gen {x : Fin n → Vec d} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {cl cu δ τ0 t : ℝ} (hcond : Condition1 x cl cu)
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hmean : ∀ i, ∫ ε, ε ∂(μs i) = 0)
    (hmoment : ∀ i, Integrable (fun ε : ℝ => |ε| ^ adaptiveP δ) (μs i))
    (hν : (avgAbsMoment μs (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0)
    (hscale : sampleScale (maxRowLinf x) cl * (d : ℝ) ^ 2 * t ≤ (n : ℝ))
    (βstar : Vec d) :
    let p : ℝ := adaptiveP δ
    let τ : ℝ := τ0 * (((n : ℝ) / t) ^ (1 / p))
    let M : ℝ := maxRowL2 x
    let r : ℝ := τ / (4 * Real.sqrt 2 * M)
    let B : Set (Fin n → ℝ) :=
      {ε | (1 / (n : ℝ)) * ∑ i, (μs i).real (missSet τ) +
          Real.sqrt (t / (2 * (n : ℝ))) ≤
        (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)}
    (Measure.pi μs).real B ≤ Real.exp (-t) ∧
      ∀ ε : Fin n → ℝ, ε ∉ B → ∀ Δ u : Vec d, ‖Δ‖ ≤ r → ‖u‖ = 1 →
        hessianForm x (yOf x βstar ε) τ (βstar + Δ) u ≥ cl / 2 := by
  intro p τ M r B
  have hp1 : 1 ≤ p := (one_lt_adaptiveP hδ).le
  have hp2 : p ≤ 2 := adaptiveP_le_two δ
  have hp0 : 0 < p := adaptiveP_pos hδ
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hτ : 0 < τ := by
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (div_pos hnpos ht) _)
  have hMpos : 0 < M := maxRowL2_pos hcond
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hscaleMoment := moment_scale_of_tau0_ge_gen (μs := μs) hδ hτ0 ht hν
  have hbad := hoeffding_miss_tail_gen (n := n) (μs := μs) (τ := τ) (t := t) ht.le
  have hs := hessian_remainder_small (x := x) hcond ht hscale
  constructor
  · simpa [p, τ, B] using hbad
  · intro ε hεGood Δ u hΔ hu
    have h2p_le : (2 : ℝ) ^ p ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp2
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h22] at h
      exact h
    have hinv_nonneg : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
    have hpow_eq : (2 / τ) ^ p = (2 : ℝ) ^ p * (τ⁻¹) ^ p := by
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) hinv_nonneg, Real.inv_rpow hτ.le]
    have hterm_le : ∀ i : Fin n,
        absMoment (μs i) p * (2 / τ) ^ p ≤
          4 * (absMoment (μs i) p * (τ⁻¹) ^ p) := by
      intro i
      rw [hpow_eq]
      have hvnonneg := absMoment_nonneg (μs i) p
      have hpow_nonneg : 0 ≤ (τ⁻¹) ^ p := Real.rpow_nonneg hinv_nonneg p
      have hrewrite : absMoment (μs i) p * ((2 : ℝ) ^ p * (τ⁻¹) ^ p) =
          (absMoment (μs i) p * (τ⁻¹) ^ p) * (2 : ℝ) ^ p := by ring
      rw [hrewrite]
      calc
        (absMoment (μs i) p * (τ⁻¹) ^ p) * (2 : ℝ) ^ p ≤
            (absMoment (μs i) p * (τ⁻¹) ^ p) * 4 :=
          mul_le_mul_of_nonneg_left h2p_le (mul_nonneg hvnonneg hpow_nonneg)
        _ = 4 * (absMoment (μs i) p * (τ⁻¹) ^ p) := by ring
    have hprob_sum_le :
        (1 / (n : ℝ)) * ∑ i, (μs i).real (missSet τ) ≤ 4 * (t / (n : ℝ)) := by
      have hsum_prob : ∑ i, (μs i).real (missSet τ) ≤
          ∑ i, absMoment (μs i) p * (2 / τ) ^ p := by
        apply Finset.sum_le_sum
        intro i _
        exact miss_prob_le hp0 hτ (hmoment i)
      have hsum_term : ∑ i, absMoment (μs i) p * (2 / τ) ^ p ≤
          4 * ∑ i, absMoment (μs i) p * (τ⁻¹) ^ p := by
        calc
          ∑ i, absMoment (μs i) p * (2 / τ) ^ p ≤
              ∑ i, 4 * (absMoment (μs i) p * (τ⁻¹) ^ p) :=
            Finset.sum_le_sum (fun i _ => hterm_le i)
          _ = 4 * ∑ i, absMoment (μs i) p * (τ⁻¹) ^ p := by
            rw [Finset.mul_sum]
      have hsum_all : ∑ i, (μs i).real (missSet τ) ≤
          4 * ∑ i, absMoment (μs i) p * (τ⁻¹) ^ p :=
        hsum_prob.trans hsum_term
      have hmul := mul_le_mul_of_nonneg_left hsum_all (by positivity : 0 ≤ 1 / (n : ℝ))
      have hscaleMoment' : ∑ i, absMoment (μs i) p * (τ⁻¹) ^ p ≤ t := by
        simpa [p, τ] using hscaleMoment
      calc
        (1 / (n : ℝ)) * ∑ i, (μs i).real (missSet τ) ≤
            (1 / (n : ℝ)) * (4 * ∑ i, absMoment (μs i) p * (τ⁻¹) ^ p) := hmul
        _ = 4 * ((1 / (n : ℝ)) * ∑ i, absMoment (μs i) p * (τ⁻¹) ^ p) := by ring
        _ ≤ 4 * ((1 / (n : ℝ)) * t) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hscaleMoment' (by positivity)) (by norm_num)
        _ = 4 * (t / (n : ℝ)) := by ring
    have hnotB : ¬ ((1 / (n : ℝ)) * ∑ i, (μs i).real (missSet τ) +
        Real.sqrt (t / (2 * (n : ℝ))) ≤
        (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) := by
      simpa [B] using hεGood
    have hmiss_le : (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i) ≤
        4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ))) := by
      have hlt : (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i) <
          (1 / (n : ℝ)) * ∑ i, (μs i).real (missSet τ) +
            Real.sqrt (t / (2 * (n : ℝ))) := lt_of_not_ge hnotB
      linarith
    have hgeom := hessian_geom_lower x βstar Δ u ε τ r hτ (by positivity) hΔ hu
    have hratio : (2 * M * r / τ) = 1 / (2 * Real.sqrt 2) := by
      dsimp [r]
      field_simp [hτ.ne', hMpos.ne', hsqrt2pos.ne']
      ring
    have hf_le : (2 * M * r / τ) ^ 2 ≤ 1 / 8 := by
      rw [hratio]
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hsqrt2pos.ne']
      nlinarith [hs2]
    have hgram : cl ≤ avgGramQuad x u := by
      have h := hcond.2.1 u
      simpa [hu] using h
    have hmain : (7 / 8) * cl ≤
        (1 - (2 * M * r / τ) ^ 2) * avgGramQuad x u := by
      have h1 : (1 / 8 : ℝ) ≥ (2 * M * r / τ) ^ 2 := hf_le
      have hcoef : (7 / 8 : ℝ) ≤ 1 - (2 * M * r / τ) ^ 2 := by linarith
      have hcoef0 : 0 ≤ 1 - (2 * M * r / τ) ^ 2 := by linarith [sq_nonneg (2 * M * r / τ)]
      have hmul : (7 / 8) * cl ≤ (1 - (2 * M * r / τ) ^ 2) * cl :=
        mul_le_mul_of_nonneg_right hcoef hcond.1.le
      have hmul2 : (1 - (2 * M * r / τ) ^ 2) * cl ≤
          (1 - (2 * M * r / τ) ^ 2) * avgGramQuad x u :=
        mul_le_mul_of_nonneg_left hgram hcoef0
      linarith
    have hmiss_scaled : M ^ 2 * ((1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) ≤
        M ^ 2 * (4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left hmiss_le (sq_nonneg M)
    have hremM : M ^ 2 * (4 * (t / (n : ℝ)) + Real.sqrt (t / (2 * (n : ℝ)))) ≤ 3 * cl / 8 := by
      simpa [M] using hs
    have hgoal : (7 / 8) * cl - M ^ 2 *
        ((1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) ≥ cl / 2 := by
      have hlow := hmiss_scaled.trans hremM
      nlinarith
    have hgeom' : hessianForm x (yOf x βstar ε) τ (βstar + Δ) u ≥
        (1 - (2 * M * r / τ) ^ 2) * avgGramQuad x u -
          M ^ 2 * ((1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) := by
      simpa [M, r, p, τ] using hgeom
    linarith

lemma uniform_gradient_event_gen {x : Fin n → Vec d} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {cl cu δ τ0 t : ℝ} (hcond : Condition1 x cl cu)
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hmean : ∀ i, ∫ ε, ε ∂(μs i) = 0)
    (hmoment : ∀ i, Integrable (fun ε : ℝ => |ε| ^ adaptiveP δ) (μs i))
    (hν : (avgAbsMoment μs (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0)
    (βstar : Vec d) :
    let p : ℝ := adaptiveP δ
    let τ : ℝ := τ0 * (((n : ℝ) / t) ^ (1 / p))
    let L : ℝ := maxRowLinf x
    let G : Set (Fin n → ℝ) :=
      {ε | ∃ j : Fin d,
        2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|}
    (Measure.pi μs).real G ≤ 2 * (d : ℝ) * Real.exp (-t) ∧
      ∀ ε : Fin n → ℝ, ε ∉ G →
        ‖gradientLoss x (yOf x βstar ε) τ βstar‖ ≤
          2 * L * Real.sqrt d * τ * t / (n : ℝ) := by
  intro p τ L G
  have hδp : 0 < p := adaptiveP_pos hδ
  have hp1 : 1 ≤ p := (one_lt_adaptiveP hδ).le
  have hp2 : p ≤ 2 := adaptiveP_le_two δ
  have hτ : 0 < τ := by
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (div_pos hnpos ht) _)
  have hL : 0 < L := maxRowLinf_pos hcond
  have hscaleMoment := moment_scale_of_tau0_ge_gen (μs := μs) hδ hτ0 ht hν
  let a : Fin d → Fin n → ℝ := fun j i => x i j / L
  have ha : ∀ j i, |a j i| ≤ 1 := by
    intro j i
    exact row_coeff_abs_le_one x hL i j
  have htail := pi_coord_union_tail_gen (n := n) (d := d) (μs := μs)
    (p := p) (τ := τ) (t := t) hp1 hp2 hτ hmean hmoment a ha
    (by simpa [p, τ] using hscaleMoment)
  constructor
  · simpa [p, τ, L, G, a] using htail
  · intro ε hεGood
    have hcoord_bound : ∀ j : Fin d, |gradientLoss x (yOf x βstar ε) τ βstar j| ≤
        2 * L * τ * t / (n : ℝ) := by
      intro j
      have hnot : ¬ (2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|) := by
        intro hle
        exact hεGood ⟨j, hle⟩
      have hsum_lt : |∑ i, (x i j / L) * clip 1 (ε i / τ)| < 2 * t :=
        lt_of_not_ge hnot
      have hcoord : gradientLoss x (yOf x βstar ε) τ βstar j =
          -((1 / (n : ℝ)) * ∑ i, clip τ (ε i) * x i j) := by
        have h := congrArg (fun v : Vec d => v j)
          (gradientLoss_at_star x βstar ε τ)
        simpa [vecOf, yOf] using h
      have hfactor : gradientLoss x (yOf x βstar ε) τ βstar j =
          -((τ * L / (n : ℝ)) *
            ∑ i, (x i j / L) * clip 1 (ε i / τ)) := by
        rw [hcoord]
        simp_rw [clip_scale hτ]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hL.ne']
      rw [hfactor, abs_neg, abs_mul]
      have hcoef_nonneg : 0 ≤ τ * L / (n : ℝ) := by positivity
      have hcoef_abs : |τ * L / (n : ℝ)| = τ * L / (n : ℝ) := abs_of_nonneg hcoef_nonneg
      rw [hcoef_abs]
      have hmul := mul_le_mul_of_nonneg_left hsum_lt.le hcoef_nonneg
      calc
        τ * L / (n : ℝ) * |∑ i, (x i j / L) * clip 1 (ε i / τ)| ≤
            τ * L / (n : ℝ) * (2 * t) := hmul
        _ = 2 * L * τ * t / (n : ℝ) := by ring
    have hc_nonneg : 0 ≤ 2 * L * τ * t / (n : ℝ) := by positivity
    have hnorm := norm_le_sqrt_mul_of_coord_bound
      (v := gradientLoss x (yOf x βstar ε) τ βstar) hc_nonneg hcoord_bound
    calc
      ‖gradientLoss x (yOf x βstar ε) τ βstar‖ ≤
          Real.sqrt d * (2 * L * τ * t / (n : ℝ)) := hnorm
      _ = 2 * L * Real.sqrt d * τ * t / (n : ℝ) := by ring

/-! ## One-dimensional integration of the Huber curvature -/

/-- The coefficient of the right derivative of `clip τ` at `x` along `v`. -/
def clipRightActive (τ x v : ℝ) : ℝ :=
  if |x| < τ then 1
  else if x = τ ∧ v < 0 then 1
  else if x = -τ ∧ 0 < v then 1
  else 0

lemma measurable_clipRightActive (τ v : ℝ) :
    Measurable (fun x : ℝ => clipRightActive τ x v) := by
  unfold clipRightActive
  have h1 : MeasurableSet {x : ℝ | |x| < τ} :=
    measurableSet_lt measurable_id.abs measurable_const
  have h2 : MeasurableSet {x : ℝ | x = τ ∧ v < 0} := by
    by_cases hv : v < 0 <;> simp [hv]
  have h3 : MeasurableSet {x : ℝ | x = -τ ∧ 0 < v} := by
    by_cases hv : 0 < v <;> simp [hv]
  exact Measurable.ite h1 measurable_const
    (Measurable.ite h2 measurable_const (Measurable.ite h3 measurable_const measurable_const))

lemma hasDerivWithinAt_clip_line_right {τ : ℝ} (hτ : 0 < τ) (x v : ℝ) :
    HasDerivWithinAt (fun s : ℝ => clip τ (x + s * v))
      (v * clipRightActive τ x v) (Set.Ioi 0) 0 := by
  have haffine : HasDerivAt (fun s : ℝ => x + s * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
  have hconstτ : HasDerivAt (fun _ : ℝ => τ) (0 : ℝ) 0 := hasDerivAt_const 0 τ
  have hconstmτ : HasDerivAt (fun _ : ℝ => -τ) (0 : ℝ) 0 := hasDerivAt_const 0 (-τ)
  have hvden_pos : 0 < |v| + 1 := by positivity
  by_cases hlt : |x| < τ
  · let δ : ℝ := (τ - |x|) / (|v| + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hvden_pos
    have heq : (fun s : ℝ => clip τ (x + s * v)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        (fun s : ℝ => x + s * v) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      have hsδ : s * (|v| + 1) < τ - |x| := by
        exact (lt_div_iff₀ hvden_pos).mp hs.2
      have hsv : s * |v| < τ - |x| := by
        have hs0 := hs.1
        nlinarith
      have hinside : |x + s * v| < τ := by
        calc
          |x + s * v| ≤ |x| + |s * v| := abs_add_le _ _
          _ = |x| + s * |v| := by rw [abs_mul, abs_of_pos hs.1]
          _ < τ := by linarith
      exact clip_eq_self hinside.le
    have hx0 : clip τ (x + 0 * v) = x + 0 * v := by
      simp [clip_eq_self hlt.le]
    have h := (haffine.hasDerivWithinAt).congr_of_eventuallyEq heq hx0
    simpa [clipRightActive, hlt] using h
  · have hge : τ ≤ |x| := le_of_not_gt hlt
    by_cases hgt : τ < x
    · let δ : ℝ := (x - τ) / (|v| + 1)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) hvden_pos
      have heq : (fun s : ℝ => clip τ (x + s * v)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
          (fun _ => τ) := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
        have hsδ : s * (|v| + 1) < x - τ := (lt_div_iff₀ hvden_pos).mp hs.2
        have hsv : s * |v| < x - τ := by
          have hs0 := hs.1
          nlinarith
        have hvlow : -|v| ≤ v := neg_abs_le v
        have hsv_ge : -(s * |v|) ≤ s * v := by
          simpa [neg_mul] using mul_le_mul_of_nonneg_left hvlow hs.1.le
        apply clip_eq_of_ge hτ.le
        linarith
      have hx0 : clip τ (x + 0 * v) = τ := by
        simpa using clip_eq_of_ge hτ.le hgt.le
      have h := (hconstτ.hasDerivWithinAt).congr_of_eventuallyEq heq ?_
      · have hact : clipRightActive τ x v = 0 := by
          have hxneq : x ≠ τ := by linarith
          have hxneqm : x ≠ -τ := by linarith
          simp [clipRightActive, hlt, hxneq, hxneqm]
        simpa [hact] using h
      · exact hx0
    · by_cases hltneg : x < -τ
      · let δ : ℝ := (-τ - x) / (|v| + 1)
        have hδ : 0 < δ := div_pos (by linarith) hvden_pos
        have heq : (fun s : ℝ => clip τ (x + s * v)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
            (fun _ => -τ) := by
          filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
          have hsδ : s * (|v| + 1) < -τ - x := (lt_div_iff₀ hvden_pos).mp hs.2
          have hsv : s * |v| < -τ - x := by
            have hs0 := hs.1
            nlinarith
          have hvhigh : v ≤ |v| := le_abs_self v
          have hsv_le : s * v ≤ s * |v| := mul_le_mul_of_nonneg_left hvhigh hs.1.le
          apply clip_eq_of_le hτ.le
          linarith
        have hx0 : clip τ (x + 0 * v) = -τ := by
          simpa using clip_eq_of_le hτ.le hltneg.le
        have h := (hconstmτ.hasDerivWithinAt).congr_of_eventuallyEq heq ?_
        · have hact : clipRightActive τ x v = 0 := by
            have hxneq : x ≠ τ := by linarith
            have hxneqm : x ≠ -τ := by linarith
            simp [clipRightActive, hlt, hxneq, hxneqm]
          simpa [hact] using h
        · exact hx0
      · have hxle : x ≤ τ := le_of_not_gt hgt
        have hxge : -τ ≤ x := le_of_not_gt hltneg
        have hxabs : |x| = τ := le_antisymm (abs_le.2 ⟨hxge, hxle⟩) hge
        by_cases hxτ : x = τ
        · subst x
          by_cases hvneg : v < 0
          · let δ : ℝ := τ / (-v)
            have hδ : 0 < δ := div_pos hτ (by linarith)
            have heq : (fun s : ℝ => clip τ (τ + s * v)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
                (fun s : ℝ => τ + s * v) := by
              filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
              have hsv_lt : s * (-v) < τ := by
                have hlt' : s < τ / (-v) := hs.2
                simpa [mul_comm] using (lt_div_iff₀ (by linarith : 0 < -v)).mp hlt'
              have hsv_neg : s * v < 0 := mul_neg_of_pos_of_neg hs.1 hvneg
              have hup : τ + s * v < τ := by linarith
              have hlow : -τ ≤ τ + s * v := by nlinarith
              exact clip_eq_self (abs_le.2 ⟨hlow, hup.le⟩)
            have hx0 : clip τ (τ + 0 * v) = τ + 0 * v := by
              simpa using clip_eq_of_ge hτ.le (le_refl τ)
            have h := (haffine.hasDerivWithinAt).congr_of_eventuallyEq heq hx0
            simpa [clipRightActive, hlt, hvneg] using h
          · have hvnonneg : 0 ≤ v := le_of_not_gt hvneg
            have heq : (fun s : ℝ => clip τ (τ + s * v)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
                (fun _ => τ) := by
              filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
              apply clip_eq_of_ge hτ.le
              have : 0 ≤ s * v := mul_nonneg hs.1.le hvnonneg
              linarith
            have hx0 : clip τ (τ + 0 * v) = τ := by
              simpa using clip_eq_of_ge hτ.le (le_refl τ)
            have h := (hconstτ.hasDerivWithinAt).congr_of_eventuallyEq heq ?_
            · have hact : clipRightActive τ τ v = 0 := by
                have hneq : (τ : ℝ) ≠ -τ := by linarith
                simp [clipRightActive, hlt, hvneg, hneq]
              simpa [hact] using h
            · exact hx0
        · have hxmτ : x = -τ := by
            rcases le_total 0 x with hxnonneg | hxnonpos
            · rw [abs_of_nonneg hxnonneg] at hxabs
              exact False.elim (hxτ hxabs)
            · rw [abs_of_nonpos hxnonpos] at hxabs
              linarith
          subst x
          by_cases hvpos : 0 < v
          · let δ : ℝ := τ / v
            have hδ : 0 < δ := div_pos hτ hvpos
            have heq : (fun s : ℝ => clip τ (-τ + s * v)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
                (fun s : ℝ => -τ + s * v) := by
              filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
              have hsv_lt : s * v < τ := by
                have hlt' : s < τ / v := hs.2
                simpa [mul_comm] using (lt_div_iff₀ hvpos).mp hlt'
              have hlow : -τ < -τ + s * v := by
                have : 0 < s * v := mul_pos hs.1 hvpos
                linarith
              have hup : -τ + s * v ≤ τ := by nlinarith
              exact clip_eq_self (abs_le.2 ⟨hlow.le, hup⟩)
            have hx0 : clip τ (-τ + 0 * v) = -τ + 0 * v := by
              simpa using clip_eq_of_le hτ.le (le_refl (-τ))
            have h := (haffine.hasDerivWithinAt).congr_of_eventuallyEq heq hx0
            simpa [clipRightActive, hlt, hvpos] using h
          · have hvnonpos : v ≤ 0 := le_of_not_gt hvpos
            have heq : (fun s : ℝ => clip τ (-τ + s * v)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
                (fun _ => -τ) := by
              filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
              apply clip_eq_of_le hτ.le
              have : s * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1.le hvnonpos
              linarith
            have hx0 : clip τ (-τ + 0 * v) = -τ := by
              simpa using clip_eq_of_le hτ.le (le_refl (-τ))
            have h := (hconstmτ.hasDerivWithinAt).congr_of_eventuallyEq heq ?_
            · have hact : clipRightActive τ (-τ) v = 0 := by
                have hneq : (-τ : ℝ) ≠ τ := by linarith
                unfold clipRightActive
                rw [if_neg (by rw [abs_neg, abs_of_pos hτ]; exact lt_irrefl τ)]
                rw [if_neg (by intro h; exact hneq h.1)]
                rw [if_neg (by intro h; exact hvpos h.2)]
              simpa [hact] using h
            · exact hx0

lemma hasDerivWithinAt_huberSlope_right {τ z r s : ℝ} (hτ : 0 < τ) :
    HasDerivWithinAt (fun t : ℝ => clip τ (r - t * z))
      ((-z) * clipRightActive τ (r - s * z) (-z)) (Set.Ioi s) s := by
  have hbase := hasDerivWithinAt_clip_line_right (τ := τ) hτ (r - s * z) (-z)
  have hline : HasDerivWithinAt (fun t : ℝ => t - s) (1 : ℝ) (Set.Ioi s) s := by
    simpa using ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ => t - s) (Set.Ioi s) (Set.Ioi 0) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht ⊢
    linarith
  have hcomp := HasDerivWithinAt.scomp_of_eq s hbase hline hmaps (by simp)
  convert hcomp using 1
  · ext t
    congr 1
    ring
  · simp

lemma AEStronglyMeasurable_huberSlope_deriv {τ r z : ℝ} :
    AEStronglyMeasurable (fun s : ℝ => (-z) * clipRightActive τ (r - s * z) (-z)) volume := by
  apply Measurable.aestronglyMeasurable
  exact measurable_const.mul
    ((measurable_clipRightActive τ (-z)).comp (measurable_const.sub (measurable_id.mul measurable_const)))

lemma intervalIntegrable_huberSlope_deriv {τ r z : ℝ} :
    IntervalIntegrable (fun s : ℝ => (-z) * clipRightActive τ (r - s * z) (-z)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.of_bound (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
    (by simpa using (measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)))
  · exact AEStronglyMeasurable_huberSlope_deriv.mono_measure Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    rw [Real.norm_eq_abs, abs_mul]
    have hact : |clipRightActive τ (r - s * z) (-z)| ≤ 1 := by
      unfold clipRightActive
      split_ifs <;> norm_num
    calc
      |(-z)| * |clipRightActive τ (r - s * z) (-z)| ≤ |(-z)| * 1 :=
        mul_le_mul_of_nonneg_left hact (abs_nonneg _)
      _ = |z| := by rw [abs_neg, mul_one]

lemma huberSlope_deriv_ae_eq {τ r z : ℝ} (hτ : 0 ≤ τ) :
    (fun s : ℝ => (-z) * clipRightActive τ (r - s * z) (-z)) =ᵐ[volume]
      (fun s : ℝ => (-z) * (if |r - s * z| ≤ τ then (1 : ℝ) else 0)) := by
  by_cases hz : z = 0
  · filter_upwards with s
    simp [hz]
  · let B : Set ℝ := {s : ℝ | |r - s * z| = τ}
    have hinj : Function.Injective (fun s : ℝ => r - s * z) := by
      intro a b hab
      have : a * z = b * z := by linarith
      exact mul_right_cancel₀ hz this
    have hBfinite : B.Finite := by
      have hsetfin : ({τ, -τ} : Set ℝ).Finite := by
        exact (Set.finite_singleton τ).union (Set.finite_singleton (-τ))
      have hpre : (fun s : ℝ => r - s * z) ⁻¹' ({τ, -τ} : Set ℝ) |>.Finite :=
        Set.Finite.preimage hinj.injOn hsetfin
      refine hpre.subset ?_
      intro s hs
      change |r - s * z| = τ at hs
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases le_total 0 (r - s * z) with hpos | hneg
      · left
        rw [abs_of_nonneg hpos] at hs
        exact hs
      · right
        rw [abs_of_nonpos hneg] at hs
        linarith
    filter_upwards [hBfinite.countable.ae_notMem volume] with s hs
    have hne : |r - s * z| ≠ τ := by simpa [B] using hs
    unfold clipRightActive
    by_cases hlt : |r - s * z| < τ
    · have hle : |r - s * z| ≤ τ := hlt.le
      simp [hlt, hle]
    · have hgt : τ < |r - s * z| := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
      have hle_false : ¬ |r - s * z| ≤ τ := by linarith
      have hneq1 : r - s * z ≠ τ := by
        intro h; apply hne; rw [h, abs_of_nonneg hτ]
      have hneq2 : r - s * z ≠ -τ := by
        intro h; apply hne; rw [h, abs_neg, abs_of_nonneg hτ]
      simp [hlt, hle_false, hneq1, hneq2]

lemma scalar_huber_integral {τ r z : ℝ} (hτ : 0 < τ) :
    z * (clip τ r - clip τ (r - z)) =
      ∫ s in (0 : ℝ)..1, z ^ 2 * (if |r - s * z| ≤ τ then (1 : ℝ) else 0) := by
  let f : ℝ → ℝ := fun t => clip τ (r - t * z)
  let f' : ℝ → ℝ := fun s => (-z) * clipRightActive τ (r - s * z) (-z)
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hlin : Continuous (fun t : ℝ => r - t * z) := by fun_prop
    exact (continuous_clip τ).comp hlin |>.continuousOn
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt f (f' s) (Set.Ioi s) s := by
    intro s _
    simpa [f, f'] using hasDerivWithinAt_huberSlope_right (τ := τ) (z := z) (r := r) (s := s) hτ
  have hint : IntervalIntegrable f' volume 0 1 := intervalIntegrable_huberSlope_deriv
  have hftc : ∫ s in (0 : ℝ)..1, f' s = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num) hcont hderiv hint
  have hcongr : ∫ s in (0 : ℝ)..1, z ^ 2 * (if |r - s * z| ≤ τ then (1 : ℝ) else 0) =
      ∫ s in (0 : ℝ)..1, (-z) * f' s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [huberSlope_deriv_ae_eq (τ := τ) (r := r) (z := z) hτ.le] with s hs _
    simp only [f']
    calc
      z ^ 2 * (if |r - s * z| ≤ τ then (1 : ℝ) else 0) =
          (-z) * ((-z) * (if |r - s * z| ≤ τ then (1 : ℝ) else 0)) := by ring
      _ = (-z) * ((-z) * clipRightActive τ (r - s * z) (-z)) := by rw [hs]
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hftc' : (∫ s in (0 : ℝ)..1, f' s) = clip τ (r - z) - clip τ r := by
    simpa [f] using hftc
  rw [hftc']
  ring

lemma intervalIntegrable_curvature_term {τ r z : ℝ} :
    IntervalIntegrable (fun s : ℝ => z ^ 2 * (if |r - s * z| ≤ τ then (1 : ℝ) else 0))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.of_bound (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
    (by simpa using (measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ)) (b := 1)))
  · have hmeas_set : MeasurableSet {s : ℝ | |r - s * z| ≤ τ} := by
      exact measurableSet_le
        (measurable_const.sub (measurable_id.mul measurable_const)).abs measurable_const
    have hmeas_ind : Measurable (fun s : ℝ => if |r - s * z| ≤ τ then (1 : ℝ) else 0) := by
      simpa [Set.indicator] using
        (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ))).indicator hmeas_set
    exact (measurable_const.mul hmeas_ind).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    rw [Real.norm_eq_abs, abs_mul]
    have hitem : |(if |r - s * z| ≤ τ then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc
      |z ^ 2| * |(if |r - s * z| ≤ τ then (1 : ℝ) else 0)| ≤ |z ^ 2| * 1 :=
        mul_le_mul_of_nonneg_left hitem (abs_nonneg _)
      _ = |z ^ 2| := mul_one _

lemma gradient_diff_inner_eq_integral (x : Fin n → Vec d) (βstar Δ : Vec d)
    (ε : Fin n → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    ⟪gradientLoss x (yOf x βstar ε) τ (βstar + Δ) -
        gradientLoss x (yOf x βstar ε) τ βstar, Δ⟫_ℝ =
      ∫ s in (0 : ℝ)..1, hessianForm x (yOf x βstar ε) τ (βstar + s • Δ) Δ := by
  let z : Fin n → ℝ := fun i => ⟪x i, Δ⟫_ℝ
  let y := yOf x βstar ε
  let term : Fin n → ℝ → ℝ := fun i s =>
    z i ^ 2 * (if |ε i - s * z i| ≤ τ then (1 : ℝ) else 0)
  have hg0 := inner_gradientLoss x y τ βstar Δ
  have hg1 := inner_gradientLoss x y τ (βstar + Δ) Δ
  have hres0 : ∀ i, y i - ⟪x i, βstar⟫_ℝ = ε i := by
    intro i; simp [y, yOf]
  have hres1 : ∀ i, y i - ⟪x i, βstar + Δ⟫_ℝ = ε i - z i := by
    intro i
    simp [y, yOf, z, inner_add_right]
  have hinner0 : ⟪gradientLoss x y τ βstar, Δ⟫_ℝ =
      -((1 / (n : ℝ)) * ∑ i, clip τ (ε i) * z i) := by
    simpa [hres0] using hg0
  have hinner1 : ⟪gradientLoss x y τ (βstar + Δ), Δ⟫_ℝ =
      -((1 / (n : ℝ)) * ∑ i, clip τ (ε i - z i) * z i) := by
    simpa [hres1] using hg1
  have hsum_scalar : ∑ i, z i * (clip τ (ε i) - clip τ (ε i - z i)) =
      ∑ i, ∫ s in (0 : ℝ)..1, term i s := by
    apply Finset.sum_congr rfl
    intro i _
    simpa [term, mul_comm, mul_left_comm, mul_assoc] using
      (scalar_huber_integral (τ := τ) (r := ε i) (z := z i) hτ)
  have hswap : ∑ i, ∫ s in (0 : ℝ)..1, term i s =
      ∫ s in (0 : ℝ)..1, ∑ i, term i s := by
    symm
    exact intervalIntegral.integral_finset_sum
      (fun i _ => intervalIntegrable_curvature_term (τ := τ) (r := ε i) (z := z i))
  have hhess : ∀ s : ℝ, hessianForm x y τ (βstar + s • Δ) Δ =
      (1 / (n : ℝ)) * ∑ i, term i s := by
    intro s
    unfold hessianForm
    apply congrArg (fun v => (1 / (n : ℝ)) * v)
    apply Finset.sum_congr rfl
    intro i _
    have harg : y i - ⟪x i, βstar + s • Δ⟫_ℝ = ε i - s * z i := by
      simp [y, yOf, z, inner_add_right, inner_smul_right]
    rw [harg]
  calc
    ⟪gradientLoss x y τ (βstar + Δ) - gradientLoss x y τ βstar, Δ⟫_ℝ =
        ⟪gradientLoss x y τ (βstar + Δ), Δ⟫_ℝ -
          ⟪gradientLoss x y τ βstar, Δ⟫_ℝ := by rw [inner_sub_left]
    _ = (1 / (n : ℝ)) * ∑ i, z i * (clip τ (ε i) - clip τ (ε i - z i)) := by
      rw [hinner1, hinner0]
      let S0 := ∑ i, clip τ (ε i) * z i
      let S1 := ∑ i, clip τ (ε i - z i) * z i
      have hsum_eq : S0 - S1 = ∑ i, z i * (clip τ (ε i) - clip τ (ε i - z i)) := by
        dsimp [S0, S1]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      calc
        -((1 / (n : ℝ)) * S1) - -((1 / (n : ℝ)) * S0) =
            (1 / (n : ℝ)) * (S0 - S1) := by ring
        _ = (1 / (n : ℝ)) * ∑ i, z i * (clip τ (ε i) - clip τ (ε i - z i)) := by rw [hsum_eq]
    _ = (1 / (n : ℝ)) * ∫ s in (0 : ℝ)..1, ∑ i, term i s := by
      rw [hsum_scalar, hswap]
    _ = ∫ s in (0 : ℝ)..1, (1 / (n : ℝ)) * ∑ i, term i s := by
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ s in (0 : ℝ)..1, hessianForm x y τ (βstar + s • Δ) Δ := by
      apply intervalIntegral.integral_congr
      intro s _
      change (1 / (n : ℝ)) * ∑ i, term i s =
        hessianForm x y τ (βstar + s • Δ) Δ
      exact (hhess s).symm

lemma hessianForm_smul_right (x : Fin n → Vec d) (y : Fin n → ℝ) (τ : ℝ)
    (β u : Vec d) (c : ℝ) :
    hessianForm x y τ β (c • u) = c ^ 2 * hessianForm x y τ β u := by
  unfold hessianForm
  simp_rw [inner_smul_right]
  have hterm : ∀ i : Fin n,
      (c * ⟪x i, u⟫_ℝ) ^ 2 * (if |y i - ⟪x i, β⟫_ℝ| ≤ τ then (1 : ℝ) else 0) =
        c ^ 2 * ((⟪x i, u⟫_ℝ) ^ 2 *
          (if |y i - ⟪x i, β⟫_ℝ| ≤ τ then (1 : ℝ) else 0)) := by
    intro i
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  ring

lemma hessianForm_lower_of_unit {x : Fin n → Vec d} {y : Fin n → ℝ} {τ a0 : ℝ}
    {β Δ : Vec d}
    (hunit : ∀ u : Vec d, ‖u‖ = 1 → a0 ≤ hessianForm x y τ β u) :
    a0 * ‖Δ‖ ^ 2 ≤ hessianForm x y τ β Δ := by
  by_cases hzero : Δ = 0
  · subst Δ
    simp [hessianForm]
  · have hpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hzero
    let u : Vec d := ‖Δ‖⁻¹ • Δ
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hΔeq : ‖Δ‖ • u = Δ := by
      simp only [u, smul_smul]
      rw [mul_inv_cancel₀ hpos.ne', one_smul]
    have hhom : ‖Δ‖ ^ 2 * hessianForm x y τ β u =
        hessianForm x y τ β (‖Δ‖ • u) :=
      (hessianForm_smul_right x y τ β u ‖Δ‖).symm
    calc
      a0 * ‖Δ‖ ^ 2 = ‖Δ‖ ^ 2 * a0 := by ring
      _ ≤ ‖Δ‖ ^ 2 * hessianForm x y τ β u :=
        mul_le_mul_of_nonneg_left (hunit u hu) (sq_nonneg _)
      _ = hessianForm x y τ β (‖Δ‖ • u) := hhom
      _ = hessianForm x y τ β Δ := by rw [hΔeq]

lemma intervalIntegrable_hessianForm_along (x : Fin n → Vec d) (βstar Δ : Vec d)
    (ε : Fin n → ℝ) (τ : ℝ) :
    IntervalIntegrable
      (fun s : ℝ => hessianForm x (yOf x βstar ε) τ (βstar + s • Δ) Δ) volume 0 1 := by
  let z : Fin n → ℝ := fun i => ⟪x i, Δ⟫_ℝ
  let term : Fin n → ℝ → ℝ := fun i s =>
    z i ^ 2 * (if |ε i - s * z i| ≤ τ then (1 : ℝ) else 0)
  have hfun : (fun s : ℝ => hessianForm x (yOf x βstar ε) τ (βstar + s • Δ) Δ) =
      (fun s : ℝ => (1 / (n : ℝ)) * ∑ i, term i s) := by
    funext s
    unfold hessianForm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have harg : yOf x βstar ε i - ⟪x i, βstar + s • Δ⟫_ℝ = ε i - s * z i := by
      unfold yOf
      simp [z, inner_add_right, inner_smul_right]
    rw [harg]
  rw [hfun]
  have hsum' := IntervalIntegrable.sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n => fun s : ℝ => term i s)
    (fun i _ => intervalIntegrable_curvature_term (τ := τ) (r := ε i) (z := z i))
  have hsum : IntervalIntegrable (fun s : ℝ => ∑ i, term i s) volume 0 1 := by
    convert hsum' using 1
    funext s
    simp [Finset.sum_apply]
  exact hsum.const_mul (1 / (n : ℝ))

lemma segment_hessian_lower {x : Fin n → Vec d} {βstar : Vec d} {ε : Fin n → ℝ}
    {τ a0 r : ℝ} {Δ : Vec d} (hΔr : ‖Δ‖ ≤ r)
    (hH : ∀ β : Vec d, ‖β - βstar‖ ≤ r → ∀ u : Vec d, ‖u‖ = 1 →
      a0 ≤ hessianForm x (yOf x βstar ε) τ β u) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      a0 * ‖Δ‖ ^ 2 ≤ hessianForm x (yOf x βstar ε) τ (βstar + s • Δ) Δ := by
  intro s hs
  by_cases hzero : Δ = 0
  · subst Δ
    simp [hessianForm]
  · have hnorm_eq : ‖(βstar + s • Δ) - βstar‖ = s * ‖Δ‖ := by
      have : (βstar + s • Δ) - βstar = s • Δ := by abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hβr : ‖(βstar + s • Δ) - βstar‖ ≤ r := by
      rw [hnorm_eq]
      have hΔnonneg : 0 ≤ ‖Δ‖ := norm_nonneg Δ
      nlinarith [hs.1, hs.2, hΔr]
    exact hessianForm_lower_of_unit
      (hunit := hH (βstar + s • Δ) hβr)

lemma segment_strong_convexity {x : Fin n → Vec d} {βstar : Vec d} {ε : Fin n → ℝ}
    {τ a0 r : ℝ} (hτ : 0 < τ) {Δ : Vec d} (hΔr : ‖Δ‖ ≤ r)
    (hH : ∀ β : Vec d, ‖β - βstar‖ ≤ r → ∀ u : Vec d, ‖u‖ = 1 →
      a0 ≤ hessianForm x (yOf x βstar ε) τ β u) :
    a0 * ‖Δ‖ ^ 2 ≤
      ⟪gradientLoss x (yOf x βstar ε) τ (βstar + Δ) -
        gradientLoss x (yOf x βstar ε) τ βstar, Δ⟫_ℝ := by
  rw [gradient_diff_inner_eq_integral x βstar Δ ε τ hτ]
  have hconst : IntervalIntegrable (fun _ : ℝ => a0 * ‖Δ‖ ^ 2) volume 0 1 :=
    intervalIntegrable_const
  have hhess : IntervalIntegrable
      (fun s : ℝ => hessianForm x (yOf x βstar ε) τ (βstar + s • Δ) Δ) volume 0 1 :=
    intervalIntegrable_hessianForm_along x βstar Δ ε τ
  have hmono := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1) hconst hhess (segment_hessian_lower hΔr hH)
  have hIntConst : (∫ _s in (0 : ℝ)..1, a0 * ‖Δ‖ ^ 2) = a0 * ‖Δ‖ ^ 2 := by
    simp
  rw [hIntConst] at hmono
  exact hmono

lemma kkt_radius_bound {x : Fin n → Vec d} {βstar : Vec d} {ε : Fin n → ℝ}
    {τ cl cu a0 r : ℝ} (hcond : Condition1 x cl cu) (hτ : 0 < τ)
    (ha0 : 0 < a0) (hr : 0 < r)
    (hH : ∀ β : Vec d, ‖β - βstar‖ ≤ r → ∀ u : Vec d, ‖u‖ = 1 →
      a0 ≤ hessianForm x (yOf x βstar ε) τ β u)
    (hξ : ‖gradientLoss x (yOf x βstar ε) τ βstar‖ < a0 * r) :
    ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
      a0⁻¹ * ‖gradientLoss x (yOf x βstar ε) τ βstar‖ := by
  classical
  let y : Fin n → ℝ := yOf x βstar ε
  let β : Vec d := huberEstimator x y τ
  let Δ : Vec d := β - βstar
  let g : Vec d := gradientLoss x y τ βstar
  have hβeq : βstar + Δ = β := by
    dsimp [Δ]
    abel
  have hgrad : gradientLoss x y τ β = 0 := huberEstimator_gradient_zero (y := y) hcond hτ
  by_cases hΔr : ‖Δ‖ ≤ r
  · have hsc := segment_strong_convexity (x := x) (βstar := βstar) (ε := ε)
      (τ := τ) (a0 := a0) (r := r) hτ hΔr hH
    have hsc' : a0 * ‖Δ‖ ^ 2 ≤ -⟪g, Δ⟫_ℝ := by
      have hsc1 := hsc
      rw [hβeq] at hsc1
      have hgrad0 : gradientLoss x (yOf x βstar ε) τ β = 0 := by
        simpa [y] using hgrad
      rw [hgrad0] at hsc1
      simpa [g] using hsc1
    have hinner : -⟪g, Δ⟫_ℝ ≤ ‖g‖ * ‖Δ‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm g Δ)
    have hmul : a0 * ‖Δ‖ * ‖Δ‖ ≤ ‖g‖ * ‖Δ‖ := by
      nlinarith [hsc', hinner]
    by_cases hΔzero : Δ = 0
    · have hnormzero : ‖Δ‖ = 0 := by rw [hΔzero]; simp
      rw [hnormzero]
      exact mul_nonneg (inv_nonneg.mpr ha0.le) (norm_nonneg g)
    · have hΔpos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔzero
      have hle : a0 * ‖Δ‖ ≤ ‖g‖ := (mul_le_mul_iff_of_pos_right hΔpos).mp hmul
      have hdiv : ‖Δ‖ ≤ ‖g‖ / a0 := by
        rw [le_div_iff₀ ha0]
        nlinarith
      simpa [Δ, g, y, div_eq_inv_mul] using hdiv
  · have hlt : r < ‖Δ‖ := lt_of_not_ge hΔr
    have hΔpos : 0 < ‖Δ‖ := hr.trans hlt
    let η : ℝ := r / ‖Δ‖
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η ≤ 1 := by
      dsimp [η]
      rw [div_le_one hΔpos]
      exact hlt.le
    let γ : Vec d := βstar + η • (β - βstar)
    have hγeq : βstar + (γ - βstar) = γ := by abel
    have hγnorm : ‖γ - βstar‖ = r := by
      have hγdiff : γ - βstar = (r / ‖Δ‖) • Δ := by
        dsimp [γ, η, Δ]
        rw [add_sub_cancel_left]
      rw [hγdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp [hΔpos.ne']
    have hscγ := segment_strong_convexity (x := x) (βstar := βstar) (ε := ε)
      (τ := τ) (a0 := a0) (r := r) hτ (by rw [hγnorm]) hH
    have hscγ' : a0 * ‖γ - βstar‖ ^ 2 ≤
        ⟪gradientLoss x y τ γ - gradientLoss x y τ βstar, γ - βstar⟫_ℝ := by
      simpa [y, hγeq] using hscγ
    have hbreg := lemma2_symmetric_bregman (x := x) (y := y) (τ := τ)
      β βstar hη0 hη1
    have hbreg' : ⟪gradientLoss x y τ γ - gradientLoss x y τ βstar, γ - βstar⟫_ℝ ≤
        η * ⟪gradientLoss x y τ β - gradientLoss x y τ βstar, β - βstar⟫_ℝ := by
      simpa [γ] using hbreg
    have hinnerβ : ⟪gradientLoss x y τ β - gradientLoss x y τ βstar, β - βstar⟫_ℝ =
        -⟪g, Δ⟫_ℝ := by
      dsimp [Δ, g]
      rw [hgrad]
      simp
    have hinnerβ_le : -⟪g, Δ⟫_ℝ ≤ ‖g‖ * ‖Δ‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm g Δ)
    have hchain : a0 * r ^ 2 ≤ η * (‖g‖ * ‖Δ‖) := by
      calc
        a0 * r ^ 2 = a0 * ‖γ - βstar‖ ^ 2 := by rw [hγnorm]
        _ ≤ ⟪gradientLoss x y τ γ - gradientLoss x y τ βstar, γ - βstar⟫_ℝ := hscγ'
        _ ≤ η * ⟪gradientLoss x y τ β - gradientLoss x y τ βstar, β - βstar⟫_ℝ := hbreg'
        _ = η * (-⟪g, Δ⟫_ℝ) := by rw [hinnerβ]
        _ ≤ η * (‖g‖ * ‖Δ‖) := mul_le_mul_of_nonneg_left hinnerβ_le hη0
    have hηΔ : η * ‖Δ‖ = r := by
      dsimp [η]
      field_simp [hΔpos.ne']
    have hchain' : a0 * r ^ 2 ≤ ‖g‖ * r := by
      calc
        a0 * r ^ 2 ≤ η * (‖g‖ * ‖Δ‖) := hchain
        _ = ‖g‖ * (η * ‖Δ‖) := by ring
        _ = ‖g‖ * r := by rw [hηΔ]
    have hcancel : a0 * r ≤ ‖g‖ := by
      have hchain'' : (a0 * r) * r ≤ ‖g‖ * r := by nlinarith [hchain']
      exact (mul_le_mul_iff_of_pos_right hr).mp hchain''
    exact False.elim ((not_lt_of_ge hcancel) hξ)

lemma sample_gradient_bound_lt_radius {x : Fin n → Vec d} {cl cu τ t : ℝ}
    (hcond : Condition1 x cl cu) (hτ : 0 < τ) (ht : 0 < t)
    (hscale : sampleScale (maxRowLinf x) cl * (d : ℝ) ^ 2 * t ≤ (n : ℝ)) :
    2 * maxRowLinf x * Real.sqrt d * τ * t / (n : ℝ) <
      (cl / 2) * (τ / (4 * Real.sqrt 2 * maxRowL2 x)) := by
  let L : ℝ := maxRowLinf x
  let M : ℝ := maxRowL2 x
  have hcl : 0 < cl := hcond.1
  have hL : 0 < L := maxRowLinf_pos hcond
  have hM : 0 < M := maxRowL2_pos hcond
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d)
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2_le_two : Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hMle : M ≤ Real.sqrt (d : ℝ) * L := by
    simpa [M, L] using maxRowL2_le_sqrt_mul_linf x
  have hsqd : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hprod : M * L * Real.sqrt (d : ℝ) ≤ (d : ℝ) * L ^ 2 := by
    calc
      M * L * Real.sqrt (d : ℝ) = M * (L * Real.sqrt (d : ℝ)) := by ring
      _ ≤ (Real.sqrt (d : ℝ) * L) * (L * Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = (d : ℝ) * L ^ 2 := by
        rw [show (Real.sqrt (d : ℝ) * L) * (L * Real.sqrt (d : ℝ)) =
            (Real.sqrt (d : ℝ)) ^ 2 * L ^ 2 by ring]
        rw [hsqd]
  have hprod16 : 16 * Real.sqrt 2 * M * L * Real.sqrt (d : ℝ) * t ≤
      16 * Real.sqrt 2 * (d : ℝ) * L ^ 2 * t := by
    have h16 : 0 ≤ 16 * Real.sqrt 2 * t := by positivity
    have hm := mul_le_mul_of_nonneg_left hprod h16
    nlinarith
  let a : ℝ := L ^ 2 / cl
  have hapos : 0 ≤ a := by dsimp [a]; positivity
  have hpow_ge : 2 * a ≤ (a + 1) ^ 2 := by
    have hsq : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  have hS : sampleScale L cl = 4096 * (a + 1) ^ 2 := by rfl
  have hscale_a : 8192 * a * (d : ℝ) ^ 2 * t ≤ (n : ℝ) := by
    rw [hS] at hscale
    have hcoeff : 8192 * a ≤ 4096 * (a + 1) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (d : ℝ) ^ 2 * t)
    nlinarith [hscale, hm]
  have hclscale : 8192 * L ^ 2 * (d : ℝ) ^ 2 * t ≤ cl * (n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hscale_a hcl.le
    have hcancel : cl * (8192 * a * (d : ℝ) ^ 2 * t) =
        8192 * L ^ 2 * (d : ℝ) ^ 2 * t := by
      dsimp [a]
      field_simp [hcl.ne']
    linarith
  have h32cmp : 32 * (d : ℝ) * L ^ 2 * t < 8192 * L ^ 2 * (d : ℝ) ^ 2 * t := by
    have h32lt : (32 : ℝ) < 8192 * (d : ℝ) := by nlinarith
    have hposprod : 0 < (d : ℝ) * L ^ 2 * t := by positivity
    have hm := mul_lt_mul_of_pos_right h32lt hposprod
    nlinarith [hm]
  have hsqrtcmp : 16 * Real.sqrt 2 * (d : ℝ) * L ^ 2 * t ≤
      32 * (d : ℝ) * L ^ 2 * t := by
    have hm := mul_le_mul_of_nonneg_right hsqrt2_le_two
      (by positivity : 0 ≤ 16 * (d : ℝ) * L ^ 2 * t)
    nlinarith [hm]
  have hcore : 16 * Real.sqrt 2 * M * L * Real.sqrt (d : ℝ) * t < cl * (n : ℝ) := by
    calc
      16 * Real.sqrt 2 * M * L * Real.sqrt (d : ℝ) * t ≤
          16 * Real.sqrt 2 * (d : ℝ) * L ^ 2 * t := hprod16
      _ ≤ 32 * (d : ℝ) * L ^ 2 * t := hsqrtcmp
      _ < 8192 * L ^ 2 * (d : ℝ) ^ 2 * t := h32cmp
      _ ≤ cl * (n : ℝ) := hclscale
  change 2 * L * Real.sqrt (d : ℝ) * τ * t / (n : ℝ) <
    (cl / 2) * (τ / (4 * Real.sqrt 2 * M))
  rw [div_lt_iff₀ hnpos]
  have hright : (cl / 2) * (τ / (4 * Real.sqrt 2 * M)) * (n : ℝ) =
      cl * τ * (n : ℝ) / (8 * Real.sqrt 2 * M) := by
    field_simp [hM.ne', hsqrt2pos.ne']
    ring
  rw [hright, lt_div_iff₀ (by positivity : 0 < 8 * Real.sqrt 2 * M)]
  calc
    (2 * L * Real.sqrt (d : ℝ) * τ * t) * (8 * Real.sqrt 2 * M) =
        τ * (16 * Real.sqrt 2 * M * L * Real.sqrt (d : ℝ) * t) := by ring
    _ < τ * (cl * (n : ℝ)) := mul_lt_mul_of_pos_left hcore hτ
    _ = cl * τ * (n : ℝ) := by ring

lemma adaptive_tau_rate {n : ℕ} [NeZero n] {δ τ0 t : ℝ}
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t) :
    let p : ℝ := adaptiveP δ
    let τ : ℝ := τ0 * (((n : ℝ) / t) ^ (1 / p))
    τ * t / (n : ℝ) = τ0 * (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
  intro p τ
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hntpos : 0 < (n : ℝ) / t := by positivity
  have htnpos : 0 < t / (n : ℝ) := by positivity
  let a : ℝ := (n : ℝ) / t
  have hapos : 0 < a := by simpa [a] using hntpos
  have htn_inv : t / (n : ℝ) = a⁻¹ := by
    dsimp [a]
    field_simp [hnpos.ne', ht.ne']
  have hleft : a ^ (1 / p) * (t / (n : ℝ)) = (t / (n : ℝ)) ^ (1 - 1 / p) := by
    rw [htn_inv]
    have hsub : a ^ (1 / p) * a⁻¹ = a ^ (1 / p - 1) := by
      have h := (Real.rpow_sub hapos (1 / p) 1).symm
      simpa [div_eq_mul_inv] using h
    rw [hsub]
    have hexp : (1 / p - 1) = -(1 - 1 / p) := by ring
    rw [hexp, Real.rpow_neg hapos.le, Real.inv_rpow hapos.le]
  calc
    τ * t / (n : ℝ) = τ0 * (a ^ (1 / p) * (t / (n : ℝ))) := by
      dsimp [τ, a]
      field_simp [hnpos.ne']
    _ = τ0 * (t / (n : ℝ)) ^ (1 - 1 / p) := by rw [hleft]
    _ = τ0 * (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
      rw [one_sub_inv_adaptiveP hδ]

theorem theorem1_iid {x : Fin n → Vec d} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ cl cu τ0 t : ℝ} (hcond : Condition1 x cl cu)
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hmean : ∫ ε, ε ∂μ = 0)
    (hmoment : Integrable (fun ε : ℝ => |ε| ^ adaptiveP δ) μ)
    (hν : (absMoment μ (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0)
    (hscale : sampleScale (maxRowLinf x) cl * (d : ℝ) ^ 2 * t ≤ (n : ℝ))
    (βstar : Vec d) :
    let p : ℝ := adaptiveP δ
    let τ : ℝ := τ0 * (((n : ℝ) / t) ^ (1 / p))
    let πμ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
    πμ.real
      {ε : Fin n → ℝ |
        ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
          4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
            (t / (n : ℝ)) ^ (adaptiveZeta δ)} ≥
      1 - (2 * (d : ℝ) + 1) * Real.exp (-t) := by
  classical
  intro p τ πμ
  let L : ℝ := maxRowLinf x
  let M : ℝ := maxRowL2 x
  let r : ℝ := τ / (4 * Real.sqrt 2 * M)
  let B : Set (Fin n → ℝ) :=
    {ε | μ.real (missSet τ) + Real.sqrt (t / (2 * (n : ℝ))) ≤
      (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)}
  let G : Set (Fin n → ℝ) :=
    {ε | ∃ j : Fin d,
      2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|}
  let C : Set (Fin n → ℝ) :=
    {ε : Fin n → ℝ |
      ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
        4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
          (t / (n : ℝ)) ^ (adaptiveZeta δ)}
  have hcl : 0 < cl := hcond.1
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < L := maxRowLinf_pos hcond
  have hM : 0 < M := maxRowL2_pos hcond
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hτ : 0 < τ := by
    dsimp [τ]
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (by positivity) _)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hH := uniform_hessian_event (x := x) (μ := μ)
    (cl := cl) (cu := cu) (δ := δ) (τ0 := τ0) (t := t)
    hcond hδ hτ0 ht hmean hmoment hν hscale βstar
  have hBmeas_le : πμ.real B ≤ Real.exp (-t) := by
    simpa [B, p, τ, M, r, πμ] using hH.1
  have hHgood : ∀ ε : Fin n → ℝ, ε ∉ B → ∀ Δ u : Vec d,
      ‖Δ‖ ≤ r → ‖u‖ = 1 →
      cl / 2 ≤ hessianForm x (yOf x βstar ε) τ (βstar + Δ) u := by
    intro ε hεB Δ u hΔ hu
    have h := hH.2 ε (by simpa [B, p, τ, M, r, πμ] using hεB) Δ u
      (by simpa [r, p, τ, M, πμ] using hΔ) hu
    simpa [p, τ, M, r, πμ] using h
  have hG := uniform_gradient_event (x := x) (μ := μ)
    (cl := cl) (cu := cu) (δ := δ) (τ0 := τ0) (t := t)
    hcond hδ hτ0 ht hmean hmoment hν βstar
  have hGmeas_le : πμ.real G ≤ 2 * (d : ℝ) * Real.exp (-t) := by
    simpa [G, L, p, τ, πμ] using hG.1
  have hGgood : ∀ ε : Fin n → ℝ, ε ∉ G →
      ‖gradientLoss x (yOf x βstar ε) τ βstar‖ ≤
        2 * L * Real.sqrt d * τ * t / (n : ℝ) := by
    intro ε hεG
    have h := hG.2 ε (by simpa [G, L, p, τ, πμ] using hεG)
    simpa [L, p, τ, πμ] using h
  have hBmeas : MeasurableSet B := by
    dsimp [B]
    have hmi : Measurable (missIndicator τ) := measurable_missIndicator τ
    have hraw : Measurable (fun ε : Fin n → ℝ => ∑ i, missIndicator τ (ε i)) := by
      exact Finset.measurable_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i (ε : Fin n → ℝ) => missIndicator τ (ε i))
        (fun i _ => hmi.comp (measurable_pi_apply i))
    have hsum : Measurable (fun ε : Fin n → ℝ =>
        (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) :=
      measurable_const.mul hraw
    exact measurableSet_le measurable_const hsum
  have hGmeas : MeasurableSet G := by
    let Aj : Fin d → Set (Fin n → ℝ) := fun j =>
      {ε | 2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|}
    have hAj : ∀ j : Fin d, MeasurableSet (Aj j) := by
      intro j
      dsimp [Aj]
      have hclip : Measurable (fun z : ℝ => clip 1 (z / τ)) := by
        exact (continuous_clip 1).measurable.comp
          (measurable_id.div measurable_const)
      have hterm : ∀ i : Fin n, Measurable
          (fun ε : Fin n → ℝ => (x i j / L) * clip 1 (ε i / τ)) := by
        intro i
        exact measurable_const.mul (hclip.comp (measurable_pi_apply i))
      have hsumraw : Measurable (fun ε : Fin n → ℝ =>
          ∑ i, (x i j / L) * clip 1 (ε i / τ)) := by
        exact Finset.measurable_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i (ε : Fin n → ℝ) => (x i j / L) * clip 1 (ε i / τ))
          (fun i _ => hterm i)
      exact measurableSet_le measurable_const hsumraw.abs
    have hset : G = ⋃ j : Fin d, Aj j := by
      ext ε
      constructor
      · rintro ⟨j, hj⟩
        exact Set.mem_iUnion.2 ⟨j, hj⟩
      · intro hε
        rw [Set.mem_iUnion] at hε
        exact hε
    rw [hset]
    exact MeasurableSet.iUnion hAj
  have hUnionMeas : MeasurableSet (B ∪ G) := hBmeas.union hGmeas
  have hsubset : (B ∪ G)ᶜ ⊆ C := by
    intro ε hε
    have hεB : ε ∉ B := fun h => hε (Or.inl h)
    have hεG : ε ∉ G := fun h => hε (Or.inr h)
    have hgrad_bound := hGgood ε hεG
    have hrad := sample_gradient_bound_lt_radius (x := x) (cl := cl) (cu := cu)
      (τ := τ) (t := t) hcond hτ ht hscale
    have hrad' : 2 * L * Real.sqrt d * τ * t / (n : ℝ) <
        (cl / 2) * r := by
      simpa [L, M, r] using hrad
    have hξlt : ‖gradientLoss x (yOf x βstar ε) τ βstar‖ < (cl / 2) * r :=
      lt_of_le_of_lt hgrad_bound hrad'
    have hHkkt : ∀ β : Vec d, ‖β - βstar‖ ≤ r →
        ∀ u : Vec d, ‖u‖ = 1 → cl / 2 ≤
          hessianForm x (yOf x βstar ε) τ β u := by
      intro β hβ u hu
      have h := hHgood ε hεB (β - βstar) u hβ hu
      simpa [add_sub_cancel] using h
    have hkkt := kkt_radius_bound (x := x) (βstar := βstar) (ε := ε)
      (τ := τ) (cl := cl) (cu := cu) (a0 := cl / 2) (r := r)
      hcond hτ (by positivity) hr hHkkt hξlt
    have hdet : ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
        4 * cl⁻¹ * L * Real.sqrt d * τ * t / (n : ℝ) := by
      calc
        ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
            (cl / 2)⁻¹ * ‖gradientLoss x (yOf x βstar ε) τ βstar‖ := hkkt
        _ ≤ (cl / 2)⁻¹ * (2 * L * Real.sqrt d * τ * t / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hgrad_bound (by positivity)
        _ = 4 * cl⁻¹ * L * Real.sqrt d * τ * t / (n : ℝ) := by
          field_simp [hcl.ne']
          ring
    have hrate := adaptive_tau_rate (n := n) (δ := δ) (τ0 := τ0) (t := t)
      hδ hτ0 ht
    have hrate' : τ * t / (n : ℝ) = τ0 * (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
      simpa [p, τ] using hrate
    have hfinal : ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
        4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
          (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
      calc
        ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
            4 * cl⁻¹ * L * Real.sqrt d * τ * t / (n : ℝ) := hdet
        _ = 4 * cl⁻¹ * L * Real.sqrt d * (τ * t / (n : ℝ)) := by ring
        _ = 4 * cl⁻¹ * L * Real.sqrt d * τ0 *
            (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
          rw [hrate']
          ring
        _ = 4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
            (t / (n : ℝ)) ^ (adaptiveZeta δ) := by dsimp [L]
    exact hfinal
  have hbad : πμ.real (B ∪ G) ≤
      (2 * (d : ℝ) + 1) * Real.exp (-t) := by
    calc
      πμ.real (B ∪ G) ≤ πμ.real B + πμ.real G := measureReal_union_le B G
      _ ≤ Real.exp (-t) + 2 * (d : ℝ) * Real.exp (-t) :=
        add_le_add hBmeas_le hGmeas_le
      _ = (2 * (d : ℝ) + 1) * Real.exp (-t) := by ring
  have hcomp : 1 - (2 * (d : ℝ) + 1) * Real.exp (-t) ≤
      πμ.real ((B ∪ G)ᶜ) := by
    rw [probReal_compl_eq_one_sub hUnionMeas]
    linarith
  exact hcomp.trans (measureReal_mono hsubset (measure_ne_top πμ C))

theorem theorem1 {x : Fin n → Vec d} {μs : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μs i)]
    {δ cl cu τ0 t : ℝ} (hcond : Condition1 x cl cu)
    (hδ : 0 < δ) (hτ0 : 0 < τ0) (ht : 0 < t)
    (hmean : ∀ i, ∫ ε, ε ∂(μs i) = 0)
    (hmoment : ∀ i, Integrable (fun ε : ℝ => |ε| ^ adaptiveP δ) (μs i))
    (hν : (avgAbsMoment μs (adaptiveP δ)) ^ (1 / adaptiveP δ) ≤ τ0)
    (hscale : sampleScale (maxRowLinf x) cl * (d : ℝ) ^ 2 * t ≤ (n : ℝ))
    (βstar : Vec d) :
    let p : ℝ := adaptiveP δ
    let τ : ℝ := τ0 * (((n : ℝ) / t) ^ (1 / p))
    let πμ : Measure (Fin n → ℝ) := Measure.pi μs
    πμ.real
      {ε : Fin n → ℝ |
        ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
          4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
            (t / (n : ℝ)) ^ (adaptiveZeta δ)} ≥
      1 - (2 * (d : ℝ) + 1) * Real.exp (-t) := by
  classical
  intro p τ πμ
  let L : ℝ := maxRowLinf x
  let M : ℝ := maxRowL2 x
  let r : ℝ := τ / (4 * Real.sqrt 2 * M)
  let B : Set (Fin n → ℝ) :=
    {ε | (1 / (n : ℝ)) * ∑ i, (μs i).real (missSet τ) +
        Real.sqrt (t / (2 * (n : ℝ))) ≤
      (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)}
  let G : Set (Fin n → ℝ) :=
    {ε | ∃ j : Fin d,
      2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|}
  let C : Set (Fin n → ℝ) :=
    {ε : Fin n → ℝ |
      ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
        4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
          (t / (n : ℝ)) ^ (adaptiveZeta δ)}
  have hcl : 0 < cl := hcond.1
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 < L := maxRowLinf_pos hcond
  have hM : 0 < M := maxRowL2_pos hcond
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hτ : 0 < τ := by
    dsimp [τ]
    exact mul_pos hτ0 (Real.rpow_pos_of_pos (by positivity) _)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hH := uniform_hessian_event_gen (x := x) (μs := μs)
    (cl := cl) (cu := cu) (δ := δ) (τ0 := τ0) (t := t)
    hcond hδ hτ0 ht hmean hmoment hν hscale βstar
  have hBmeas_le : πμ.real B ≤ Real.exp (-t) := by
    simpa [B, p, τ, M, r, πμ] using hH.1
  have hHgood : ∀ ε : Fin n → ℝ, ε ∉ B → ∀ Δ u : Vec d,
      ‖Δ‖ ≤ r → ‖u‖ = 1 →
      cl / 2 ≤ hessianForm x (yOf x βstar ε) τ (βstar + Δ) u := by
    intro ε hεB Δ u hΔ hu
    have h := hH.2 ε (by simpa [B, p, τ, M, r, πμ] using hεB) Δ u
      (by simpa [r, p, τ, M, πμ] using hΔ) hu
    simpa [p, τ, M, r, πμ] using h
  have hG := uniform_gradient_event_gen (x := x) (μs := μs)
    (cl := cl) (cu := cu) (δ := δ) (τ0 := τ0) (t := t)
    hcond hδ hτ0 ht hmean hmoment hν βstar
  have hGmeas_le : πμ.real G ≤ 2 * (d : ℝ) * Real.exp (-t) := by
    simpa [G, L, p, τ, πμ] using hG.1
  have hGgood : ∀ ε : Fin n → ℝ, ε ∉ G →
      ‖gradientLoss x (yOf x βstar ε) τ βstar‖ ≤
        2 * L * Real.sqrt d * τ * t / (n : ℝ) := by
    intro ε hεG
    have h := hG.2 ε (by simpa [G, L, p, τ, πμ] using hεG)
    simpa [L, p, τ, πμ] using h
  have hBmeas : MeasurableSet B := by
    dsimp [B]
    have hmi : Measurable (missIndicator τ) := measurable_missIndicator τ
    have hraw : Measurable (fun ε : Fin n → ℝ => ∑ i, missIndicator τ (ε i)) := by
      exact Finset.measurable_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i (ε : Fin n → ℝ) => missIndicator τ (ε i))
        (fun i _ => hmi.comp (measurable_pi_apply i))
    have hsum : Measurable (fun ε : Fin n → ℝ =>
        (1 / (n : ℝ)) * ∑ i, missIndicator τ (ε i)) :=
      measurable_const.mul hraw
    exact measurableSet_le measurable_const hsum
  have hGmeas : MeasurableSet G := by
    let Aj : Fin d → Set (Fin n → ℝ) := fun j =>
      {ε | 2 * t ≤ |∑ i, (x i j / L) * clip 1 (ε i / τ)|}
    have hAj : ∀ j : Fin d, MeasurableSet (Aj j) := by
      intro j
      dsimp [Aj]
      have hclip : Measurable (fun z : ℝ => clip 1 (z / τ)) := by
        exact (continuous_clip 1).measurable.comp
          (measurable_id.div measurable_const)
      have hterm : ∀ i : Fin n, Measurable
          (fun ε : Fin n → ℝ => (x i j / L) * clip 1 (ε i / τ)) := by
        intro i
        exact measurable_const.mul (hclip.comp (measurable_pi_apply i))
      have hsumraw : Measurable (fun ε : Fin n → ℝ =>
          ∑ i, (x i j / L) * clip 1 (ε i / τ)) := by
        exact Finset.measurable_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i (ε : Fin n → ℝ) => (x i j / L) * clip 1 (ε i / τ))
          (fun i _ => hterm i)
      exact measurableSet_le measurable_const hsumraw.abs
    have hset : G = ⋃ j : Fin d, Aj j := by
      ext ε
      constructor
      · rintro ⟨j, hj⟩
        exact Set.mem_iUnion.2 ⟨j, hj⟩
      · intro hε
        rw [Set.mem_iUnion] at hε
        exact hε
    rw [hset]
    exact MeasurableSet.iUnion hAj
  have hUnionMeas : MeasurableSet (B ∪ G) := hBmeas.union hGmeas
  have hsubset : (B ∪ G)ᶜ ⊆ C := by
    intro ε hε
    have hεB : ε ∉ B := fun h => hε (Or.inl h)
    have hεG : ε ∉ G := fun h => hε (Or.inr h)
    have hgrad_bound := hGgood ε hεG
    have hrad := sample_gradient_bound_lt_radius (x := x) (cl := cl) (cu := cu)
      (τ := τ) (t := t) hcond hτ ht hscale
    have hrad' : 2 * L * Real.sqrt d * τ * t / (n : ℝ) <
        (cl / 2) * r := by
      simpa [L, M, r] using hrad
    have hξlt : ‖gradientLoss x (yOf x βstar ε) τ βstar‖ < (cl / 2) * r :=
      lt_of_le_of_lt hgrad_bound hrad'
    have hHkkt : ∀ β : Vec d, ‖β - βstar‖ ≤ r →
        ∀ u : Vec d, ‖u‖ = 1 → cl / 2 ≤
          hessianForm x (yOf x βstar ε) τ β u := by
      intro β hβ u hu
      have h := hHgood ε hεB (β - βstar) u hβ hu
      simpa [add_sub_cancel] using h
    have hkkt := kkt_radius_bound (x := x) (βstar := βstar) (ε := ε)
      (τ := τ) (cl := cl) (cu := cu) (a0 := cl / 2) (r := r)
      hcond hτ (by positivity) hr hHkkt hξlt
    have hdet : ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
        4 * cl⁻¹ * L * Real.sqrt d * τ * t / (n : ℝ) := by
      calc
        ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
            (cl / 2)⁻¹ * ‖gradientLoss x (yOf x βstar ε) τ βstar‖ := hkkt
        _ ≤ (cl / 2)⁻¹ * (2 * L * Real.sqrt d * τ * t / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hgrad_bound (by positivity)
        _ = 4 * cl⁻¹ * L * Real.sqrt d * τ * t / (n : ℝ) := by
          field_simp [hcl.ne']
          ring
    have hrate := adaptive_tau_rate (n := n) (δ := δ) (τ0 := τ0) (t := t)
      hδ hτ0 ht
    have hrate' : τ * t / (n : ℝ) = τ0 * (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
      simpa [p, τ] using hrate
    have hfinal : ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
        4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
          (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
      calc
        ‖huberEstimator x (yOf x βstar ε) τ - βstar‖ ≤
            4 * cl⁻¹ * L * Real.sqrt d * τ * t / (n : ℝ) := hdet
        _ = 4 * cl⁻¹ * L * Real.sqrt d * (τ * t / (n : ℝ)) := by ring
        _ = 4 * cl⁻¹ * L * Real.sqrt d * τ0 *
            (t / (n : ℝ)) ^ (adaptiveZeta δ) := by
          rw [hrate']
          ring
        _ = 4 * cl⁻¹ * maxRowLinf x * Real.sqrt d * τ0 *
            (t / (n : ℝ)) ^ (adaptiveZeta δ) := by dsimp [L]
    exact hfinal
  have hbad : πμ.real (B ∪ G) ≤
      (2 * (d : ℝ) + 1) * Real.exp (-t) := by
    calc
      πμ.real (B ∪ G) ≤ πμ.real B + πμ.real G := measureReal_union_le B G
      _ ≤ Real.exp (-t) + 2 * (d : ℝ) * Real.exp (-t) :=
        add_le_add hBmeas_le hGmeas_le
      _ = (2 * (d : ℝ) + 1) * Real.exp (-t) := by ring
  have hcomp : 1 - (2 * (d : ℝ) + 1) * Real.exp (-t) ≤
      πμ.real ((B ∪ G)ᶜ) := by
    rw [probReal_compl_eq_one_sub hUnionMeas]
    linarith
  exact hcomp.trans (measureReal_mono hsubset (measure_ne_top πμ C))


end AdaptiveHuber

#print axioms AdaptiveHuber.theorem1
