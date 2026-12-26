import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal RealInnerProductSpace Topology

noncomputable section

namespace AdaptiveHuber

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def avg {n : ℕ} (f : Fin n → ℝ) : ℝ := (∑ i, f i) / n

def huber (τ z : ℝ) : ℝ :=
  if |z| ≤ τ then z ^ 2 / 2 else τ * |z| - τ ^ 2 / 2

def clip (τ z : ℝ) : ℝ := max (-τ) (min τ z)

theorem clip_monotone (τ : ℝ) : Monotone (clip τ) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)

theorem clip_eq_self {τ z : ℝ} (h : |z| ≤ τ) : clip τ z = z := by
  rw [abs_le] at h
  simp [clip, min_eq_right h.2, max_eq_right h.1]

theorem continuous_clip (τ : ℝ) : Continuous (clip τ) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem hasDerivAt_posSq (z : ℝ) :
    HasDerivAt (fun v : ℝ => (max 0 v) ^ 2) (2 * max 0 z) z := by
  have away : ∀ v : ℝ, v ≠ 0 →
      HasDerivAt (fun w : ℝ => (max 0 w) ^ 2) (2 * max 0 v) v := by
    intro v hv
    rcases lt_or_gt_of_ne hv with h | h
    · rw [max_eq_left h.le, mul_zero]
      refine (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with w hw
      simp [max_eq_left (le_of_lt hw)]
    · rw [max_eq_right h.le]
      refine (by simpa using (hasDerivAt_id v).pow 2 :
          HasDerivAt (fun w : ℝ => w ^ 2) (2 * v) v).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with w hw
      simp [max_eq_right (le_of_lt hw)]
  by_cases hz : z = 0
  · subst z
    exact hasDerivAt_of_hasDerivAt_of_ne away
      ((continuous_const.max continuous_id).pow 2).continuousAt
      (continuous_const.mul (continuous_const.max continuous_id)).continuousAt
  · exact away z hz

theorem hasDerivAt_huber {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) :
    HasDerivAt (huber τ) (clip τ z) z := by
  have loss_eq : huber τ = fun w =>
      (w ^ 2 - (max 0 (w - τ)) ^ 2 - (max 0 (-w - τ)) ^ 2) / 2 := by
    funext w
    by_cases hw : |w| ≤ τ
    · have hw' := abs_le.mp hw
      simp [huber, hw, max_eq_left (sub_nonpos.mpr hw'.2),
        max_eq_left (show -w - τ ≤ 0 by linarith [hw'.1])]
    · rw [not_le] at hw
      rcases lt_or_ge w 0 with hw' | hw'
      · rw [abs_of_neg hw'] at hw
        simp only [huber, abs_of_neg hw', if_neg (not_le.mpr hw),
          max_eq_left (show w - τ ≤ 0 by linarith),
          max_eq_right (show 0 ≤ -w - τ by linarith)]
        ring
      · rw [abs_of_nonneg hw'] at hw
        simp only [huber, abs_of_nonneg hw', if_neg (not_le.mpr hw),
          max_eq_left (show -w - τ ≤ 0 by linarith),
          max_eq_right (show 0 ≤ w - τ by linarith)]
        ring
  have deriv_eq : (2 * z - (2 * max 0 (z - τ)) * 1 -
      (2 * max 0 (-z - τ)) * (-1)) / 2 = clip τ z := by
    rcases lt_or_ge z (-τ) with hz | hz
    · rw [max_eq_left (show z - τ ≤ 0 by linarith),
        max_eq_right (show 0 ≤ -z - τ by linarith)]
      simp only [clip, min_eq_right (show z ≤ τ by linarith), max_eq_left hz.le]
      ring
    · rcases le_or_gt z τ with hz' | hz'
      · rw [max_eq_left (sub_nonpos.mpr hz'),
          max_eq_left (show -z - τ ≤ 0 by linarith), clip_eq_self (abs_le.mpr ⟨hz, hz'⟩)]
        ring
      · rw [max_eq_right (sub_nonneg.mpr hz'.le),
          max_eq_left (show -z - τ ≤ 0 by linarith)]
        simp only [clip, min_eq_left hz'.le, max_eq_right (show -τ ≤ τ by linarith)]
        ring
  rw [loss_eq, ← deriv_eq]
  have h₁ := (hasDerivAt_posSq (z - τ)).comp z ((hasDerivAt_id z).sub_const τ)
  have h₂ := (hasDerivAt_posSq (-z - τ)).comp z ((hasDerivAt_id z).neg.sub_const τ)
  convert (((hasDerivAt_id z).pow 2).sub h₁ |>.sub h₂).div_const 2 using 1; simp

def loss {n d : ℕ} (τ : ℝ) (x : Fin n → Vec d) (y : Fin n → ℝ) (b : Vec d) : ℝ :=
  avg fun i => huber τ (y i - ⟪x i, b⟫)

def IsHuberEstimate {n d : ℕ} (τ : ℝ) (x : Fin n → Vec d) (y : Fin n → ℝ)
    (b : Vec d) : Prop :=
  ∀ v, loss τ x y b ≤ loss τ x y v

/-- Extending the displayed loss formula to τ = 0 makes every vector minimize it. -/
theorem zero_tuning_degenerate {n d : ℕ} (x : Fin n → Vec d) (y : Fin n → ℝ)
    (b : Vec d) : IsHuberEstimate 0 x y b := by
  have hz (u : ℝ) : huber 0 u = 0 := by
    unfold huber
    split
    · have hu : u = 0 := abs_eq_zero.mp (le_antisymm ‹_› (abs_nonneg u))
      simp [hu]
    · simp
  intro v
  simp [loss, avg, hz]

def gradient {n d : ℕ} (τ : ℝ) (x : Fin n → Vec d) (y : Fin n → ℝ) (b : Vec d) : Vec d :=
  (n : ℝ)⁻¹ • ∑ i, (-clip τ (y i - ⟪x i, b⟫)) • x i

theorem gradient_inner {n d : ℕ} (τ : ℝ) (x : Fin n → Vec d) (y : Fin n → ℝ)
    (b u : Vec d) :
    ⟪gradient τ x y b, u⟫ =
      avg (fun i => -clip τ (y i - ⟪x i, b⟫) * ⟪x i, u⟫) := by
  simp [gradient, avg, real_inner_smul_left, sum_inner, div_eq_inv_mul]

theorem loss_line_derivative {n d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (x : Fin n → Vec d) (y : Fin n → ℝ) (b u : Vec d) (s : ℝ) :
    HasDerivAt (fun z : ℝ => loss τ x y (b + z • u))
      ⟪gradient τ x y (b + s • u), u⟫ s := by
  rw [gradient_inner]
  unfold loss avg
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  have hres : HasDerivAt (fun z : ℝ => y i - (⟪x i, b⟫ + z * ⟪x i, u⟫))
      (-⟪x i, u⟫) s := by
    simpa using (hasDerivAt_const s (y i)).sub
      (((hasDerivAt_id s).mul_const ⟪x i, u⟫).const_add ⟪x i, b⟫)
  simpa [Function.comp_def, inner_add_right, real_inner_smul_right, neg_mul, mul_neg] using
    (hasDerivAt_huber hτ _).comp s hres

theorem gradient_at_estimate {n d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : Fin n → Vec d} {y : Fin n → ℝ} {b : Vec d}
    (hb : IsHuberEstimate τ x y b) : gradient τ x y b = 0 := by
  let u := gradient τ x y b
  have hm : IsLocalMin (fun z : ℝ => loss τ x y (b + z • u)) 0 :=
    Filter.Eventually.of_forall (fun z => by simpa using hb (b + z • u))
  have hz := hm.hasDerivAt_eq_zero (loss_line_derivative hτ x y b u 0)
  simp only [zero_smul, add_zero] at hz
  change ⟪u, u⟫ = 0 at hz
  have heq : ‖u‖ ^ 2 = 0 := by simpa only [real_inner_self_eq_norm_sq] using hz
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u‖])

def bregman {n d : ℕ} (τ : ℝ) (x : Fin n → Vec d) (y : Fin n → ℝ)
    (b a : Vec d) : ℝ :=
  loss τ x y b - loss τ x y a - ⟪gradient τ x y a, b - a⟫

/-- Symmetric Bregman divergence, in its equivalent gradient form. -/
def symBregman {n d : ℕ} (τ : ℝ) (x : Fin n → Vec d) (y : Fin n → ℝ)
    (b a : Vec d) : ℝ :=
  ⟪gradient τ x y b - gradient τ x y a, b - a⟫

theorem symBregman_eq_sum {n d : ℕ} (τ : ℝ) (x : Fin n → Vec d)
    (y : Fin n → ℝ) (b a : Vec d) :
    symBregman τ x y b a = bregman τ x y b a + bregman τ x y a b := by
  rw [symBregman, inner_sub_left, bregman, bregman,
    show a - b = -(b - a) by abel, inner_neg_right]
  ring

/-- The derivative along a line is monotone, the mechanism in Supplement Lemma 2. -/
theorem loss_line_score_monotone {n d : ℕ} (τ : ℝ)
    (x : Fin n → Vec d) (y : Fin n → ℝ) (b u : Vec d) :
    Monotone (fun z : ℝ => ⟪gradient τ x y (b + z • u), u⟫) := by
  intro s t hst
  simp only [gradient_inner, avg, inner_add_right, real_inner_smul_right]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  by_cases hi : 0 ≤ ⟪x i, u⟫
  · apply mul_le_mul_of_nonneg_right _ hi
    apply neg_le_neg
    apply clip_monotone
    linarith [mul_le_mul_of_nonneg_right hst hi]
  · apply mul_le_mul_of_nonpos_right _ (le_of_not_ge hi)
    apply neg_le_neg
    apply clip_monotone
    linarith [mul_le_mul_of_nonpos_right hst (le_of_not_ge hi)]

theorem lemma2_symmetricBregman {n d : ℕ} (τ : ℝ)
    (x : Fin n → Vec d) (y : Fin n → ℝ) (a b : Vec d)
    {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    symBregman τ x y (a + η • (b - a)) a ≤ η * symBregman τ x y b a := by
  have hm := loss_line_score_monotone τ x y a (b - a) hη₁
  simp only [one_smul] at hm
  unfold symBregman
  rw [show a + η • (b - a) - a = η • (b - a) by abel, real_inner_smul_right]
  simp only [inner_sub_left]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right (sub_le_sub_right hm _) hη

/-- The Gram condition in quadratic-form coordinates. -/
def GramBounds {n d : ℕ} (x : Fin n → Vec d) (cl cu : ℝ) : Prop :=
  ∀ u, cl * ‖u‖ ^ 2 ≤ avg (fun i => ⟪x i, u⟫ ^ 2) ∧
    avg (fun i => ⟪x i, u⟫ ^ 2) ≤ cu * ‖u‖ ^ 2

theorem huber_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (z : ℝ) : 0 ≤ huber τ z := by
  unfold huber
  split
  · positivity
  · have h := mul_le_mul_of_nonneg_left (le_of_not_ge ‹_›) hτ
    nlinarith only [h, sq_nonneg τ]

theorem huber_linear_lower (τ z : ℝ) : τ * |z| ≤ huber τ z + τ ^ 2 / 2 := by
  unfold huber
  split
  · nlinarith only [sq_nonneg (|z| - τ), sq_abs z]
  · ring_nf
    exact le_rfl

theorem continuous_loss {n d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (x : Fin n → Vec d) (y : Fin n → ℝ) : Continuous (loss τ x y) := by
  have hhub : Continuous (huber τ) :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_huber hτ z).continuousAt
  unfold loss avg
  exact (continuous_finset_sum _ fun i _ =>
    hhub.comp (continuous_const.sub (continuous_const.inner continuous_id))).div_const _

/-- The argmin in (3) exists for every response vector under Condition 1. -/
theorem exists_huber_estimate {n d : ℕ} (hn : 0 < n) {τ cl cu : ℝ}
    (hτ : 0 < τ) (hcl : 0 < cl) (x : Fin n → Vec d) (y : Fin n → ℝ)
    (hgram : GramBounds x cl cu) : ∃ b, IsHuberEstimate τ x y b := by
  let S : Set (Vec d) := {b | loss τ x y b ≤ loss τ x y 0}
  let K := ((n : ℝ) * loss τ x y 0 + τ ^ 2 / 2) / τ
  let B := (∑ i, |y i|) + K
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk : 0 ≤ K := by
    have hzero : 0 ≤ loss τ x y 0 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => huber_nonneg hτ.le _) hn'.le
    dsimp [K]
    positivity
  have hB : 0 ≤ B := by positivity
  have hclosed : IsClosed S := isClosed_le (continuous_loss hτ.le x y) continuous_const
  have hs : S ⊆ Metric.closedBall 0 (B / Real.sqrt cl) := by
    intro b hb
    have hsum : (∑ i, huber τ (y i - ⟪x i, b⟫)) ≤ n * loss τ x y 0 := by
      simpa only [S, mem_setOf_eq, loss, avg, mul_comm (n : ℝ)] using
        (div_le_iff₀ hn').mp (show avg (fun i => huber τ (y i - ⟪x i, b⟫)) ≤ _ from hb)
    have hcoord (i : Fin n) : |⟪x i, b⟫| ≤ B := by
      have hsingle : huber τ (y i - ⟪x i, b⟫) ≤ n * loss τ x y 0 :=
        (Finset.single_le_sum (f := fun i => huber τ (y i - ⟪x i, b⟫))
          (fun _ _ => huber_nonneg hτ.le _) (Finset.mem_univ i)).trans hsum
      have hres : |y i - ⟪x i, b⟫| ≤ K := by
        apply (le_div_iff₀ hτ).mpr
        linarith only [hsingle, huber_linear_lower τ (y i - ⟪x i, b⟫)]
      have hy : |y i| ≤ ∑ j, |y j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
      calc
        |⟪x i, b⟫| = |y i - (y i - ⟪x i, b⟫)| := by ring_nf
        _ ≤ |y i| + |y i - ⟪x i, b⟫| := abs_sub _ _
        _ ≤ B := add_le_add hy hres
    have hbound : cl * ‖b‖ ^ 2 ≤ B ^ 2 := by
      refine (hgram b).1.trans ?_
      unfold avg
      apply (div_le_iff₀ hn').mpr
      calc
        (∑ i, ⟪x i, b⟫ ^ 2) ≤ ∑ _ : Fin n, B ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq_abs ⟪x i, b⟫]
          exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hcoord i)
        _ = _ := by simp [mul_comm]
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (Real.sqrt_pos.2 hcl)]
    apply (sq_le_sq₀ (by positivity) hB).mp
    rwa [mul_pow, Real.sq_sqrt hcl.le, mul_comm]
  have hcompact : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hclosed hs
  have h0 : (0 : Vec d) ∈ S := by
    change loss τ x y 0 ≤ loss τ x y 0
    exact le_rfl
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn ⟨0, h0⟩
    (continuous_loss hτ.le x y).continuousOn
  refine ⟨b, fun v => ?_⟩
  by_cases hv : v ∈ S
  · exact hmin hv
  · exact (show loss τ x y b ≤ loss τ x y 0 from hb).trans (le_of_not_ge hv)

def outlier (τ z : ℝ) : ℝ := if τ / 2 < |z| then 1 else 0

/-- The local curvature bound of Lemma 3, in score-increment form.
A row with |error| ≤ τ/2 is quadratic along the entire local segment.
Each other row has a nonnegative score increment by monotonicity. -/
theorem lemma3_local_curvature {n d : ℕ} {τ M cl cu r : ℝ}
    {x : Fin n → Vec d} {y : Fin n → ℝ} {a b : Vec d}
    (hgram : GramBounds x cl cu) (hM : ∀ i, ‖x i‖ ≤ M)
    (hM₀ : 0 ≤ M) (hlocal : ‖b - a‖ ≤ r) (hr : M * r ≤ τ / 2) :
    (cl - M ^ 2 * avg (fun i => outlier τ (y i - ⟪x i, a⟫))) * ‖b - a‖ ^ 2
      ≤ symBregman τ x y b a := by
  let u := b - a
  let e : Fin n → ℝ := fun i => y i - ⟪x i, a⟫
  let q : Fin n → ℝ := fun i => ⟪x i, u⟫
  have residual (i : Fin n) : y i - ⟪x i, b⟫ = e i - q i := by
    simp only [e, q, u, inner_sub_right]
    ring
  have hq (i : Fin n) : |q i| ≤ M * ‖u‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
  have hrow (i : Fin n) :
      q i ^ 2 - M ^ 2 * ‖u‖ ^ 2 * outlier τ (e i) ≤
        (clip τ (e i) - clip τ (e i - q i)) * q i := by
    by_cases hi : τ / 2 < |e i|
    · have hsq : q i ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs (q i)]
        exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM₀ (norm_nonneg _))).mpr (hq i)
      have hn : 0 ≤ (clip τ (e i) - clip τ (e i - q i)) * q i := by
        by_cases hq' : 0 ≤ q i
        · exact mul_nonneg (sub_nonneg.mpr (clip_monotone τ (by linarith))) hq'
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (clip_monotone τ (by linarith))) (le_of_not_ge hq')
      simp [outlier, hi]
      linarith
    · have he : |e i| ≤ τ / 2 := le_of_not_gt hi
      have hq' := (hq i).trans ((mul_le_mul_of_nonneg_left hlocal hM₀).trans hr)
      have h₁ : |e i| ≤ τ := by linarith [abs_nonneg (e i)]
      have h₂ : |e i - q i| ≤ τ := (abs_sub _ _).trans (by linarith)
      rw [clip_eq_self h₁, clip_eq_self h₂]
      simp [outlier, hi]
      ring_nf
      exact le_rfl
  have hs := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)) (show 0 ≤ (n : ℝ) by positivity)
  have hg := (hgram u).1
  unfold symBregman
  change _ ≤ ⟪gradient τ x y b - gradient τ x y a, u⟫
  simp only [inner_sub_left, gradient_inner, residual]
  change _ ≤ avg (fun i => -clip τ (e i - q i) * q i) -
    avg (fun i => -clip τ (e i) * q i)
  simp only [avg, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, sub_mul, neg_mul] at hs ⊢ hg
  simp only [Finset.sum_neg_distrib, neg_div] at ⊢
  change cl * ‖u‖ ^ 2 - M ^ 2 * ((∑ i, outlier τ (e i)) / n) * ‖u‖ ^ 2 ≤ _
  change cl * ‖u‖ ^ 2 ≤ (∑ i, q i ^ 2) / n at hg
  have heq : M ^ 2 * ((∑ i, outlier τ (e i)) / n) * ‖u‖ ^ 2 =
      (M ^ 2 * ‖u‖ ^ 2 * ∑ i, outlier τ (e i)) / n := by ring
  rw [heq]
  linarith only [hs, hg]

/-- The interpolation step (47)–(49), including the strict interior argument. -/
theorem localized_estimate_bound {n d : ℕ} {τ a₀ r : ℝ}
    {x : Fin n → Vec d} {y : Fin n → ℝ} {a b : Vec d}
    (hτ : 0 ≤ τ) (ha₀ : 0 < a₀) (hr : 0 < r)
    (hb : IsHuberEstimate τ x y b)
    (hcurv : ∀ v, ‖v - a‖ ≤ r → a₀ * ‖v - a‖ ^ 2 ≤ symBregman τ x y v a)
    (hscore : ‖gradient τ x y a‖ / a₀ < r) :
    ‖b - a‖ ≤ ‖gradient τ x y a‖ / a₀ := by
  let η := if ‖b - a‖ ≤ r then 1 else r / ‖b - a‖
  let v := a + η • (b - a)
  have hη : 0 ≤ η := by
    dsimp [η]
    split <;> positivity
  have hη₁ : η ≤ 1 := by
    dsimp [η]
    split
    · exact le_rfl
    · exact (div_le_one (lt_trans hr (lt_of_not_ge ‹_›))).mpr (le_of_not_ge ‹_›)
  have hv_norm : ‖v - a‖ = η * ‖b - a‖ := by
    rw [show v - a = η • (b - a) by dsimp [v]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hη]
  have hv_bound : ‖v - a‖ ≤ r := by
    rw [hv_norm]
    dsimp [η]
    split
    · simpa
    · rw [div_mul_cancel₀ _ (ne_of_gt (lt_trans hr (lt_of_not_ge ‹_›)))]
  have hcap := lemma2_symmetricBregman τ x y a b hη hη₁
  have hz := gradient_at_estimate hτ hb
  have hinner : η * symBregman τ x y b a = ⟪-gradient τ x y a, v - a⟫ := by
    rw [symBregman, hz, zero_sub, show v - a = η • (b - a) by dsimp [v]; abel,
      real_inner_smul_right]
  have hprod : a₀ * ‖v - a‖ ^ 2 ≤ ‖gradient τ x y a‖ * ‖v - a‖ := by
    rw [hinner] at hcap
    have hh := real_inner_le_norm (-(gradient τ x y a)) (v - a)
    rw [norm_neg] at hh
    exact (hcurv v hv_bound).trans (hcap.trans hh)
  have hv_final : ‖v - a‖ ≤ ‖gradient τ x y a‖ / a₀ := by
    rw [le_div_iff₀ ha₀]
    by_contra! hn
    have hp : 0 < ‖v - a‖ := by
      by_contra! hn'
      have hh : ‖v - a‖ = 0 := le_antisymm hn' (norm_nonneg _)
      have hnn := norm_nonneg (gradient τ x y a)
      rw [hh, zero_mul] at hn
      linarith
    nlinarith [mul_lt_mul_of_pos_right hn hp]
  have hb_ball : ‖b - a‖ ≤ r := by
    by_contra! h
    have heq : ‖v - a‖ = r := by
      rw [hv_norm, show η = r / ‖b - a‖ by simp [η, not_le.mpr h],
        div_mul_cancel₀ _ (ne_of_gt (hr.trans h))]
    linarith
  simpa [hv_norm, η, hb_ball] using hv_final


section Concentration

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {n : ℕ}

def absMoment (p z : ℝ) : ℝ := |z| ^ p

def moment (ε : Fin n → Ω → ℝ) (p : ℝ) : ℝ :=
  avg fun i => ∫ ω, absMoment p (ε i ω) ∂μ

def FiniteMoment (ε : Fin n → Ω → ℝ) (p : ℝ) : Prop :=
  ∀ i, Integrable (fun ω => absMoment p (ε i ω)) μ

omit [IsProbabilityMeasure μ] in
theorem moment_nonneg (ε : Fin n → Ω → ℝ) (p : ℝ) : 0 ≤ moment μ ε p := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _

private theorem measurable_absMoment (p : ℝ) : Measurable (absMoment p) :=
  measurable_id.abs.pow_const p

theorem lower_moment {ε : Fin n → Ω → ℝ} (hε : ∀ i, Measurable (ε i))
    {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : FiniteMoment μ ε p) :
    FiniteMoment μ ε q := by
  intro i
  apply ((integrable_const (1 : ℝ)).add (hp i)).mono'
    ((measurable_absMoment q).comp (hε i)).aestronglyMeasurable
  apply ae_of_all
  intro ω
  simp only [Function.comp_apply, Real.norm_eq_abs, absMoment, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Pi.add_apply]
  by_cases hz : |ε i ω| ≤ 1
  · have h := Real.rpow_le_rpow (abs_nonneg (ε i ω)) hz hq.le
    rw [Real.one_rpow] at h
    linarith [Real.rpow_nonneg (abs_nonneg (ε i ω)) p]
  · linarith [Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz) hqp]

/-- Lyapunov's moment comparison on the uniform mixture of the error laws. -/
theorem moment_lyapunov {ε : Fin n → Ω → ℝ} (hn : 0 < n)
    (hε : ∀ i, Measurable (ε i)) {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    (hp : FiniteMoment μ ε p) :
    moment μ ε q ≤ (moment μ ε p) ^ (q / p) := by
  have hp₀ : 0 < p := hq.trans_le hqp
  have ha₀ : 0 ≤ q / p := by positivity
  have ha₁ : q / p ≤ 1 := (div_le_one hp₀).mpr hqp
  have hf := Real.concaveOn_rpow ha₀ ha₁
  have heq (v : ℝ) : (absMoment p v) ^ (q / p) = absMoment q v := by
    rw [absMoment, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp₀.ne']
    rfl
  have hqint := lower_moment μ hε hq hqp hp
  have hrow (i : Fin n) : (∫ ω, absMoment q (ε i ω) ∂μ) ≤
      (∫ ω, absMoment p (ε i ω) ∂μ) ^ (q / p) := by
    have heq_fun : (fun v : ℝ => v ^ (q / p)) ∘ (fun ω => absMoment p (ε i ω)) =
        fun ω => absMoment q (ε i ω) := funext fun ω => heq (ε i ω)
    have hj := hf.le_map_integral (Real.continuous_rpow_const ha₀).continuousOn
      isClosed_Ici (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg (ε i ω)) p)
      (hp i) (heq_fun.symm ▸ hqint i)
    change (∫ ω, (absMoment p (ε i ω)) ^ (q / p) ∂μ) ≤ _ at hj
    simpa only [heq] using hj
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hJ := hf.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin n => (n : ℝ)⁻¹)
    (p := fun i => ∫ ω, absMoment p (ε i ω) ∂μ)
    (fun _ _ => by positivity)
    (by simp [hn'.ne'])
    (fun i _ => mem_Ici.mpr (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _))
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hrow i) hn'.le).trans
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hJ
  exact hJ

private theorem outlier_measurable (τ : ℝ) : Measurable (outlier τ) := by
  exact measurable_const.ite (measurableSet_lt measurable_const measurable_id.abs)
    measurable_const

private theorem outlier_mem_Icc (τ z : ℝ) : outlier τ z ∈ Icc (0 : ℝ) 1 := by
  unfold outlier
  split <;> norm_num

/-- The scalar Markov step for the fraction of clipped observations. -/
theorem expected_outlier_bound {ε : Fin n → Ω → ℝ} (hε : ∀ i, Measurable (ε i))
    {τ p : ℝ} (hτ : 0 < τ) (hp : 0 ≤ p) (hv : FiniteMoment μ ε p) :
    avg (fun i => ∫ ω, outlier τ (ε i ω) ∂μ) ≤ (2 / τ) ^ p * moment μ ε p := by
  have hrow (i : Fin n) : (∫ ω, outlier τ (ε i ω) ∂μ) ≤
      (2 / τ) ^ p * ∫ ω, absMoment p (ε i ω) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono
    · exact Integrable.of_mem_Icc _ _ ((outlier_measurable τ).comp (hε i)).aemeasurable
        (ae_of_all _ fun ω => outlier_mem_Icc τ (ε i ω))
    · exact (hv i).const_mul _
    · intro ω
      change (if τ / 2 < |ε i ω| then 1 else 0) ≤ _
      split
      · have hpow := Real.rpow_le_rpow (show 0 ≤ τ / 2 by positivity) (le_of_lt ‹_›) hp
        have heq : (2 / τ) ^ p * (τ / 2) ^ p = 1 := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          rw [show (2 / τ) * (τ / 2) = 1 by field_simp, Real.one_rpow]
        rw [← heq]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
  simp only [moment, avg, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hrow i) (by positivity)

/-- The Hoeffding step of Supplement Lemma 3 for the empirical outlier fraction. -/
theorem outlier_fraction_tail {ε : Fin n → Ω → ℝ} (hn : 0 < n)
    (hε : ∀ i, Measurable (ε i)) (hi : iIndepFun ε μ)
    {τ p t : ℝ} (hτ : 0 < τ) (hp : 0 ≤ p) (ht : 0 < t)
    (hv : FiniteMoment μ ε p) :
    μ.real {ω | (2 / τ) ^ p * moment μ ε p + Real.sqrt (t / (2 * n)) <
      avg (fun i => outlier τ (ε i ω))} ≤ Real.exp (-t) := by
  let X : Fin n → Ω → ℝ := fun i ω => outlier τ (ε i ω)
  let Z : Fin n → Ω → ℝ := fun i ω => X i ω - ∫ v, X i v ∂μ
  let z : ℝ := Real.sqrt (t / (2 * n))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hZ : iIndepFun Z μ := hi.comp (fun i a => outlier τ a - ∫ v, X i v ∂μ)
    (fun _ => (outlier_measurable τ).sub_const _)
  have hsub (i : Fin n) : HasSubgaussianMGF (Z i) (1 / 4) μ := by
    convert hasSubgaussianMGF_of_mem_Icc
      (((outlier_measurable τ).comp (hε i)).aemeasurable)
      (ae_of_all μ fun ω => outlier_mem_Icc τ (ε i ω)) using 1; norm_num
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ
    (s := Finset.univ) (fun i _ => hsub i) (ε := (n : ℝ) * z) (mul_nonneg hn'.le hz)
  have hexp : -((n : ℝ) * z) ^ 2 / (2 * ↑(∑ _ : Fin n, (1 / 4 : ℝ≥0))) = -t := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [mul_pow, show z ^ 2 = t / (2 * n) from Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hexp] at htail
  refine (measureReal_mono ?_).trans htail
  intro ω hω
  have he := expected_outlier_bound μ hε hτ hp hv
  change _ + z < avg (fun i => X i ω) at hω
  change avg (fun i => ∫ v, X i v ∂μ) ≤ _ at he
  have hh : avg (fun i => ∫ v, X i v ∂μ) + z < avg (fun i => X i ω) := by
    linarith only [he, hω]
  simp only [avg] at hh
  have hmul := (lt_div_iff₀ hn').mp hh
  change _ ≤ ∑ i, (X i ω - ∫ v, X i v ∂μ)
  rw [Finset.sum_sub_distrib]
  rw [add_mul, div_mul_cancel₀ _ hn'.ne'] at hmul
  linarith

private theorem clip_odd {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) : clip τ (-u) = -clip τ u := by
  rcases lt_or_ge u (-τ) with h | h
  · have h' : τ ≤ -u := by linarith
    simp [clip, min_eq_left h', min_eq_right (show u ≤ τ by linarith),
      max_eq_left h.le, max_eq_right (show -τ ≤ τ by linarith)]
  · rcases le_or_gt u τ with h' | h'
    · have hz : |u| ≤ τ := abs_le.mpr ⟨h, h'⟩
      rw [clip_eq_self hz, clip_eq_self (by simpa only [abs_neg] using hz)]
    · have h'' : -u ≤ -τ := by linarith
      simp [clip, min_eq_left h'.le, min_eq_right (show -u ≤ τ by linarith),
        max_eq_left h'', max_eq_right (show -τ ≤ τ by linarith)]

private theorem clip_one_exp {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (u : ℝ) :
    Real.exp (clip 1 u) ≤ 1 + u + absMoment p u := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · by_cases hs : -1 ≤ u
    · have ha : |u| ≤ 1 := abs_le.mpr ⟨hs, by linarith⟩
      have ht := (le_abs_self (Real.exp u - 1 - u)).trans (Real.abs_exp_sub_one_sub_id_le ha)
      have hp := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu.ne) ha hp₂
      rw [Real.rpow_two, sq_abs] at hp
      rw [clip_eq_self ha]
      unfold absMoment
      linarith
    · have hs' : 1 ≤ |u| := by rw [abs_of_neg hu]; linarith
      have hp := Real.rpow_le_rpow_of_exponent_le hs' hp₁
      rw [Real.rpow_one, abs_of_neg hu] at hp
      have he := Real.exp_le_one_iff.mpr (show clip 1 u ≤ 0 from
        max_le (by norm_num) ((min_le_right _ _).trans hu.le))
      unfold absMoment
      rw [abs_of_neg hu]
      linarith
  · subst u
    simp [clip, absMoment, Real.zero_rpow (show p ≠ 0 by linarith)]
  · by_cases hs : u ≤ 1
    · have ha : |u| ≤ 1 := abs_le.mpr ⟨by linarith, hs⟩
      have ht := (le_abs_self (Real.exp u - 1 - u)).trans (Real.abs_exp_sub_one_sub_id_le ha)
      have hp := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu.ne') ha hp₂
      rw [Real.rpow_two, sq_abs] at hp
      rw [clip_eq_self ha]
      unfold absMoment
      linarith
    · have hu' : 1 ≤ u := le_of_not_ge hs
      have ht := (le_abs_self (Real.exp 1 - 1 - 1)).trans
        (Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))
      have hp := Real.rpow_le_rpow (show 0 ≤ (1 : ℝ) by norm_num)
        (show 1 ≤ |u| by simpa [abs_of_pos hu] using hu') (by linarith : 0 ≤ p)
      rw [Real.one_rpow] at hp
      simp only [clip, min_eq_left hu',
        max_eq_right (show (-1 : ℝ) ≤ 1 by norm_num), absMoment]
      norm_num at ht
      linarith

/-- Equation (50) in its logarithmic form. -/
theorem clip_log_bounds {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (u : ℝ) :
    -Real.log (1 - u + absMoment p u) ≤ clip 1 u ∧
      clip 1 u ≤ Real.log (1 + u + absMoment p u) := by
  have hpos := clip_one_exp hp₁ hp₂ u
  have hneg := clip_one_exp hp₁ hp₂ (-u)
  rw [clip_odd (by norm_num : (0 : ℝ) ≤ 1), absMoment, abs_neg, ← absMoment,
    ← sub_eq_add_neg] at hneg
  exact ⟨neg_le.mp ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hneg)).mpr hneg),
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hpos)).mpr hpos⟩

/-- The exponential bound following (50), with the coordinate weight included. -/
theorem weighted_clip_exp {p a : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (ha : |a| ≤ 1)
    (u : ℝ) : Real.exp (a * clip 1 u) ≤ 1 + a * u + absMoment p u := by
  have nonneg_weight (b z : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
      Real.exp (b * clip 1 z) ≤ 1 + b * z + absMoment p z := by
    have hc := convexOn_exp.2 (mem_univ (clip 1 z)) (mem_univ (0 : ℝ))
      hb₀ (sub_nonneg.mpr hb₁) (show b + (1 - b) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    have hm := mul_le_mul_of_nonneg_left (clip_one_exp hp₁ hp₂ z) hb₀
    have hs := mul_nonneg (sub_nonneg.mpr hb₁) (Real.rpow_nonneg (abs_nonneg z) p)
    change 0 ≤ (1 - b) * absMoment p z at hs
    nlinarith only [hc, hm, hs]
  by_cases ha₀ : 0 ≤ a
  · exact nonneg_weight a u ha₀ (le_trans (le_abs_self a) ha)
  · have h := nonneg_weight (-a) (-u) (by linarith)
      ((neg_le_abs a).trans ha)
    simpa [clip_odd (by norm_num : (0 : ℝ) ≤ 1), absMoment] using h

private theorem clip_rescale {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    clip τ z = τ * clip 1 (z / τ) := by
  simp [clip, mul_max_of_nonneg, mul_min_of_nonneg, hτ.le, hτ.ne', mul_div_cancel₀]

/-- The upper-tail MGF argument of (51). The lower tail uses the negated weights. -/
theorem score_weighted_tail {ε : Fin n → Ω → ℝ} (hε : ∀ i, Measurable (ε i))
    (hi : iIndepFun ε μ) (hmean : ∀ i, Integrable (ε i) μ ∧ ∫ ω, ε i ω ∂μ = 0)
    {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1) {τ p t : ℝ} (hτ : 0 < τ)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hv : FiniteMoment μ ε p)
    (hcal : moment μ ε p * n / τ ^ p ≤ t) :
    μ.real {ω | 2 * t ≤ ∑ i, a i * clip 1 (ε i ω / τ)} ≤ Real.exp (-t) := by
  let X : Fin n → Ω → ℝ := fun i ω => a i * clip 1 (ε i ω / τ)
  have hXm (i : Fin n) : Measurable (X i) :=
    ((continuous_clip 1).measurable.comp ((hε i).div_const τ)).const_mul _
  have hiX : iIndepFun X μ := hi.comp (fun i v => a i * clip 1 (v / τ))
    (fun _ => ((continuous_clip 1).measurable.comp (measurable_id.div_const τ)).const_mul _)
  let m : Fin n → ℝ := fun i => (∫ ω, absMoment p (ε i ω) ∂μ) / τ ^ p
  have hpowe (i : Fin n) (ω : Ω) : absMoment p (ε i ω / τ) =
      (τ ^ p)⁻¹ * absMoment p (ε i ω) := by
    rw [absMoment, abs_div, abs_of_pos hτ, Real.div_rpow (abs_nonneg _) hτ.le, div_eq_inv_mul]
    rfl
  have hl (i : Fin n) : Integrable (fun ω => a i * (ε i ω / τ)) μ :=
    ((hmean i).1.div_const _).const_mul _
  have hr (i : Fin n) : Integrable (fun ω => absMoment p (ε i ω / τ)) μ := by
    simp only [hpowe]
    exact (hv i).const_mul _
  have hmajor (i : Fin n) : Integrable
      (fun ω => 1 + a i * (ε i ω / τ) + absMoment p (ε i ω / τ)) μ :=
    ((integrable_const _).add (hl i)).add (hr i)
  have hXi (i : Fin n) : Integrable (fun ω => Real.exp (1 * X i ω)) μ := by
    refine (hmajor i).mono' ((hXm i).const_mul (1 : ℝ)).exp.aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      simpa [X, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
        weighted_clip_exp hp₁ hp₂ (ha i) (ε i ω / τ)
  have hmgf (i : Fin n) : mgf (X i) μ 1 ≤ Real.exp (m i) := by
    unfold mgf
    apply le_trans (integral_mono (hXi i) (hmajor i) ?_)
    · have hleft : Integrable (fun ω => 1 + a i * (ε i ω / τ)) μ :=
        (integrable_const _).add (hl i)
      rw [integral_add hleft (hr i),
        integral_add (integrable_const _) (hl i), integral_const,
        integral_const_mul, integral_div, (hmean i).2, zero_div, mul_zero, add_zero]
      simp only [hpowe, integral_const_mul, probReal_univ, smul_eq_mul, mul_one]
      simpa only [m, div_eq_inv_mul, add_comm] using Real.add_one_le_exp (m i)
    · intro ω
      simpa [X] using weighted_clip_exp hp₁ hp₂ (ha i) (ε i ω / τ)
  have hmgf_sum :
      mgf (∑ i, X i) μ 1 ≤ Real.exp (∑ i, m i) := by
    rw [hiX.mgf_sum hXm Finset.univ, Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => Real.exp_nonneg _) (fun i _ => hmgf i)
  have hmarkov := measure_ge_le_exp_mul_mgf (X := ∑ i, X i) (μ := μ)
    (2 * t) (show (0 : ℝ) ≤ 1 by norm_num)
    (hiX.integrable_exp_mul_sum hXm (fun i _ => hXi i))
  have hsum : (∑ i, m i) = moment μ ε p * n / τ ^ p := by
    by_cases hn : n = 0
    · subst n
      simp [m, moment, avg]
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      simp only [m, ← Finset.sum_div, moment, avg, div_mul_cancel₀ _ hn']
  simp only [Finset.sum_apply, X, neg_one_mul] at hmarkov
  refine hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, hsum]
  exact Real.exp_le_exp.mpr (by linarith)

end Concentration


section FixedDesign

variable {n d : ℕ}

def response (x : Fin n → Vec d) (b : Vec d) {Ω : Type*}
    (ε : Fin n → Ω → ℝ) (ω : Ω) (i : Fin n) : ℝ :=
  ⟪x i, b⟫ + ε i ω

def designMax (hn : 0 < n) (hd : 0 < d) (x : Fin n → Vec d) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin d)).sup'
    ⟨(⟨0, hn⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
    (fun ij => |(x ij.1).ofLp ij.2|)

theorem designMax_bounds (hn : 0 < n) (hd : 0 < d) (x : Fin n → Vec d)
    (i : Fin n) (j : Fin d) : |(x i).ofLp j| ≤ designMax hn hd x :=
  Finset.le_sup' (f := fun ij => |(x ij.1).ofLp ij.2|) (Finset.mem_univ (i, j))

theorem norm_le_sqrt_dim {K : ℝ} (hK : 0 ≤ K) {u : Vec d}
    (hu : ∀ j, |u.ofLp j| ≤ K) : ‖u‖ ≤ Real.sqrt d * K := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, mul_pow,
    Real.sq_sqrt (by positivity)]
  calc
    (∑ j, ‖u.ofLp j‖ ^ 2) ≤ ∑ _ : Fin d, K ^ 2 :=
      Finset.sum_le_sum fun j _ => (sq_le_sq₀ (abs_nonneg _) hK).mpr (hu j)
    _ = (d : ℝ) * K ^ 2 := by simp

theorem designMax_pos (hn : 0 < n) (hd : 0 < d) {x : Fin n → Vec d} {cl cu : ℝ}
    (hcl : 0 < cl) (hgram : GramBounds x cl cu) : 0 < designMax hn hd x := by
  by_contra! hL
  have hx (i : Fin n) : x i = 0 := by
    apply norm_eq_zero.mp
    have h := norm_le_sqrt_dim (d := d) (K := 0) le_rfl
      (fun j => (designMax_bounds hn hd x i j).trans hL)
    simpa using h
  have h := (hgram (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))).1
  simp only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one, hx, inner_zero_left,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, avg, Finset.sum_const_zero,
    zero_div] at h
  exact (not_le_of_gt hcl) h

private theorem gradient_coordinate (τ : ℝ) (x : Fin n → Vec d) (y : Fin n → ℝ)
    (b : Vec d) (j : Fin d) :
    (gradient τ x y b).ofLp j =
      -avg (fun i => (x i).ofLp j * clip τ (y i - ⟪x i, b⟫)) := by
  have h := gradient_inner τ x y b (EuclideanSpace.single j (1 : ℝ))
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] at h
  rw [h]
  simp_rw [avg, neg_mul, Finset.sum_neg_distrib, neg_div]
  simp only [mul_comm]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The normalized coordinate sum n Ψ_j in C.3. -/
def scoreSum (τ L : ℝ) (x : Fin n → Vec d) (ε : Fin n → Ω → ℝ)
    (j : Fin d) (ω : Ω) : ℝ :=
  ∑ i, ((x i).ofLp j / L) * clip 1 (ε i ω / τ)

theorem measurable_scoreSum (τ L : ℝ) (x : Fin n → Vec d)
    {ε : Fin n → Ω → ℝ} (hε : ∀ i, Measurable (ε i)) (j : Fin d) :
    Measurable (scoreSum τ L x ε j) := by
  unfold scoreSum
  exact Finset.measurable_sum _ fun i _ =>
    ((continuous_clip 1).measurable.comp ((hε i).div_const τ)).const_mul _

omit [MeasurableSpace Ω] in
theorem score_coordinate {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L) (x : Fin n → Vec d)
    (ε : Fin n → Ω → ℝ) (b : Vec d) (ω : Ω) (j : Fin d) :
    (gradient τ x (response x b ε ω) b).ofLp j =
      -(L * τ * scoreSum τ L x ε j ω / n) := by
  rw [gradient_coordinate]
  simp only [response, add_sub_cancel_left, clip_rescale hτ, avg, scoreSum]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by field_simp)

omit [MeasurableSpace Ω] in
theorem score_norm_bound {τ L t : ℝ} (hτ : 0 < τ) (hL : 0 < L) (ht : 0 < t)
    (x : Fin n → Vec d) (ε : Fin n → Ω → ℝ) (b : Vec d) (ω : Ω)
    (hs : ∀ j, |scoreSum τ L x ε j ω| ≤ 2 * t) :
    ‖gradient τ x (response x b ε ω) b‖ ≤ 2 * L * Real.sqrt d * τ * (t / n) := by
  have h := norm_le_sqrt_dim (K := L * τ * (2 * t) / n) (by positivity)
    (u := gradient τ x (response x b ε ω) b)
    (fun j => by
      rw [score_coordinate hτ hL, abs_neg, abs_div, abs_mul, abs_of_nonneg (mul_nonneg hL.le hτ.le),
        abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)]
      gcongr
      exact hs j)
  convert h using 1; ring

/-- The finite coordinate union bound of (51). -/
theorem score_union_tail {τ L p t : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    {x : Fin n → Vec d} (hx : ∀ i j, |(x i).ofLp j| ≤ L)
    {ε : Fin n → Ω → ℝ} (hε : ∀ i, Measurable (ε i)) (hi : iIndepFun ε μ)
    (hmean : ∀ i, Integrable (ε i) μ ∧ ∫ ω, ε i ω ∂μ = 0)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hv : FiniteMoment μ ε p)
    (hcal : moment μ ε p * n / τ ^ p ≤ t) :
    μ.real (⋃ j : Fin d, {ω | 2 * t < |scoreSum τ L x ε j ω|}) ≤
      2 * d * Real.exp (-t) := by
  have ht (j : Fin d) : μ.real {ω | 2 * t < |scoreSum τ L x ε j ω|} ≤
      2 * Real.exp (-t) := by
    let a : Fin n → ℝ := fun i => (x i).ofLp j / L
    have ha (i : Fin n) : |a i| ≤ 1 := by
      dsimp [a]
      rw [abs_div, abs_of_pos hL, div_le_one hL]
      exact hx i j
    have hpos := score_weighted_tail μ hε hi hmean ha hτ hp₁ hp₂ hv hcal
    have hneg := score_weighted_tail μ hε hi hmean
      (a := fun i => -a i) (fun i => by simpa only [abs_neg] using ha i)
      hτ hp₁ hp₂ hv hcal
    simp only [neg_mul, Finset.sum_neg_distrib] at hneg
    calc
      _ ≤ μ.real ({ω | 2 * t ≤ scoreSum τ L x ε j ω} ∪
          {ω | 2 * t ≤ -scoreSum τ L x ε j ω}) := by
        refine measureReal_mono ?_ (measure_ne_top μ _)
        intro ω hω
        change 2 * t < |scoreSum τ L x ε j ω| at hω
        rcases le_total 0 (scoreSum τ L x ε j ω) with hr | hr
        · left
          simpa only [abs_of_nonneg hr] using hω.le
        · right
          simpa only [abs_of_nonpos hr] using hω.le
      _ ≤ _ := (measureReal_union_le _ _).trans (by
        change μ.real {ω | 2 * t ≤ ∑ i, a i * clip 1 (ε i ω / τ)} +
          μ.real {ω | 2 * t ≤ -(∑ i, a i * clip 1 (ε i ω / τ))} ≤ _
        linarith only [hpos, hneg])
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    (∑ j : Fin d, μ.real {ω | 2 * t < |scoreSum τ L x ε j ω|}) ≤
        ∑ _ : Fin d, (2 * Real.exp (-t)) := Finset.sum_le_sum fun j _ => ht j
    _ = _ := by simp; ring

end Probability

end FixedDesign


/-- The power used in the robustification parameter. -/
def tuningPower (δ : ℝ) : ℝ := max (1 / (1 + δ)) (1 / 2)

def ratePower (δ : ℝ) : ℝ := min (δ / (1 + δ)) (1 / 2)

theorem powers_complement {δ : ℝ} (hδ : 0 < δ) :
    ratePower δ = 1 - tuningPower δ := by
  have hδ₁ : 0 < 1 + δ := by positivity
  have he : δ / (1 + δ) = 1 - 1 / (1 + δ) := by field_simp; ring
  unfold ratePower tuningPower
  rw [he]
  rcases le_total (1 / (1 + δ)) (1 / 2 : ℝ) with h | h
  · have hr : (1 / 2 : ℝ) ≤ 1 - 1 / (1 + δ) := by linarith
    rw [max_eq_right h, min_eq_right hr]
    norm_num
  · have hr : 1 - 1 / (1 + δ) ≤ (1 / 2 : ℝ) := by linarith
    rw [max_eq_left h, min_eq_left hr]

/-- An explicit choice of the constant C(L,c_l) in Theorem 1. -/
def sampleConstant (L cl : ℝ) : ℝ :=
  1 + 8 * L ^ 4 / cl ^ 2 + 32 * L ^ 2 / cl

theorem sampleConstant_pos (L : ℝ) {cl : ℝ} (hcl : 0 < cl) :
    0 < sampleConstant L cl := by
  unfold sampleConstant
  positivity

private theorem sample_calibration {n d : ℕ} {L cl t : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hcl : 0 < cl) (ht : 0 < t) (hs : sampleConstant L cl * (d : ℝ) ^ 2 * t ≤ n) :
    t ≤ n ∧ 8 * (L * Real.sqrt d) ^ 4 * (t / n) ≤ cl ^ 2 ∧
      32 * (L * Real.sqrt d) ^ 2 * (t / n) ≤ cl := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLd : 0 ≤ 8 * L ^ 4 / cl ^ 2 := by positivity
  have hLs : 0 ≤ 32 * L ^ 2 / cl := by positivity
  have h_one : 1 ≤ sampleConstant L cl := by unfold sampleConstant; linarith
  have h_four : 8 * L ^ 4 / cl ^ 2 ≤ sampleConstant L cl := by unfold sampleConstant; linarith
  have h_two : 32 * L ^ 2 / cl ≤ sampleConstant L cl := by unfold sampleConstant; linarith
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd']
  have hM_sq : (L * Real.sqrt d) ^ 2 = L ^ 2 * d := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hM_four : (L * Real.sqrt d) ^ 4 = L ^ 4 * (d : ℝ) ^ 2 := by
    rw [show (L * Real.sqrt d) ^ 4 = ((L * Real.sqrt d) ^ 2) ^ 2 by ring, hM_sq]
    ring
  have ht' : t ≤ n := calc
    t ≤ sampleConstant L cl * (d : ℝ) ^ 2 * t := by
      nth_rw 1 [← one_mul t]
      exact mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le h_one (by nlinarith only [hd', hd_sq])) ht.le
    _ ≤ n := hs
  have hs4 : (8 * L ^ 4 * (d : ℝ) ^ 2 * t) / cl ^ 2 ≤ n := by
    calc
      _ = (8 * L ^ 4 / cl ^ 2) * (d : ℝ) ^ 2 * t := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h_four (sq_nonneg _)) ht.le).trans hs
  have hs2 : (32 * L ^ 2 * d * t) / cl ≤ n := by
    calc
      _ = (32 * L ^ 2 / cl) * (d : ℝ) * t := by ring
      _ ≤ (32 * L ^ 2 / cl) * (d : ℝ) ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_sq hLs) ht.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h_two (sq_nonneg _)) ht.le).trans hs
  refine ⟨ht', ?_, ?_⟩
  · rw [hM_four, ← mul_div_assoc, div_le_iff₀ hn']
    nlinarith only [(div_le_iff₀ (sq_pos_of_pos hcl)).mp hs4]
  · rw [hM_sq, ← mul_div_assoc, div_le_iff₀ hn']
    nlinarith only [(div_le_iff₀ hcl).mp hs2]

section Calibration

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {n : ℕ}

/-- The paper's minimum of moment scales. An infinite second moment is ignored. -/
def nu (ε : Fin n → Ω → ℝ) (δ : ℝ) : ℝ := by
  classical
  exact if FiniteMoment μ ε 2 then
    min ((moment μ ε (1 + δ)) ^ (1 / (1 + δ))) ((moment μ ε 2) ^ (1 / 2 : ℝ))
  else (moment μ ε (1 + δ)) ^ (1 / (1 + δ))

/-- Choose an available exponent in [1,2] and verify the calibration for (51). -/
theorem moment_calibration {ε : Fin n → Ω → ℝ} (hn : 0 < n)
    (hε : ∀ i, Measurable (ε i)) {δ t τ₀ : ℝ}
    (hδ : 0 < δ) (hv : FiniteMoment μ ε (1 + δ))
    (ht : 0 < t) (htn : t ≤ n) (hτ₀ : 0 < τ₀) (hν : nu μ ε δ ≤ τ₀) :
    let τ := τ₀ * ((n : ℝ) / t) ^ tuningPower δ
    ∃ p, 1 ≤ p ∧ p ≤ 2 ∧ FiniteMoment μ ε p ∧ moment μ ε p * n / τ ^ p ≤ t := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbase : (1 : ℝ) ≤ (n : ℝ) / t := (le_div_iff₀ ht).mpr (by simpa using htn)
  have hδ' : 0 < 1 + δ := by positivity
  have hselect : ∃ p : ℝ, 1 ≤ p ∧ p ≤ 2 ∧ FiniteMoment μ ε p ∧
      moment μ ε p ^ (1 / p) ≤ τ₀ ∧ 1 / p ≤ tuningPower δ := by
    by_cases hδ₁ : δ ≤ 1
    · by_cases hv₂ : FiniteMoment μ ε 2
      · rw [nu, if_pos hv₂] at hν
        rcases min_le_iff.mp hν with h | h
        · exact ⟨1 + δ, by linarith, by linarith, hv, h, le_max_left _ _⟩
        · exact ⟨2, by norm_num, le_rfl, hv₂, h, le_max_right _ _⟩
      · rw [nu, if_neg hv₂] at hν
        exact ⟨1 + δ, by linarith, by linarith, hv, hν, le_max_left _ _⟩
    · have hδ₂ : (2 : ℝ) ≤ 1 + δ := by linarith
      have hv₂ := lower_moment μ hε (by norm_num : (0 : ℝ) < 2) hδ₂ hv
      have hcomp := moment_lyapunov μ hn hε (by norm_num : (0 : ℝ) < 2) hδ₂ hv
      have hscale : moment μ ε 2 ^ (1 / 2 : ℝ) ≤
          moment μ ε (1 + δ) ^ (1 / (1 + δ)) := by
        have h := Real.rpow_le_rpow (moment_nonneg μ ε 2) hcomp
          (by norm_num : 0 ≤ (1 / 2 : ℝ))
        rw [← Real.rpow_mul (moment_nonneg μ ε (1 + δ)),
          show 2 / (1 + δ) * (1 / 2 : ℝ) = 1 / (1 + δ) by ring] at h
        exact h
      rw [nu, if_pos hv₂, min_eq_right hscale] at hν
      exact ⟨2, by norm_num, le_rfl, hv₂, hν, le_max_right _ _⟩
  obtain ⟨p, hp₁, hp₂, hfin, hscale, hpower⟩ := hselect
  have hp : 0 < p := by linarith
  refine ⟨p, hp₁, hp₂, hfin, ?_⟩
  have hbasepos : 0 < (n : ℝ) / t := by positivity
  have hτp : 0 < (τ₀ * ((n : ℝ) / t) ^ tuningPower δ) ^ p := by positivity
  change moment μ ε p * n / (τ₀ * ((n : ℝ) / t) ^ tuningPower δ) ^ p ≤ t
  have hpow₁ : moment μ ε p ≤ τ₀ ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (moment_nonneg μ ε p) _) hscale hp.le
    rw [← Real.rpow_mul (moment_nonneg μ ε p), one_div_mul_cancel hp.ne', Real.rpow_one] at h
    exact h
  have hpow₂ : (n : ℝ) / t ≤ (((n : ℝ) / t) ^ tuningPower δ) ^ p := by
    rw [← Real.rpow_mul hbasepos.le, ← Real.rpow_one ((n : ℝ) / t)]
    have hp' : 1 ≤ tuningPower δ * p := (div_le_iff₀ hp).mp hpower
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hp'
  have hprod : moment μ ε p * ((n : ℝ) / t) ≤
      (τ₀ * ((n : ℝ) / t) ^ tuningPower δ) ^ p := by
    rw [Real.mul_rpow hτ₀.le (Real.rpow_nonneg hbasepos.le _)]
    exact mul_le_mul hpow₁ hpow₂ hbasepos.le (Real.rpow_nonneg hτ₀.le _)
  rw [← mul_div_assoc, div_le_iff₀ ht] at hprod
  rw [div_le_iff₀ hτp, mul_comm t]
  exact hprod

end Calibration


section Main

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Theorem 1 of Sun, Zhou and Fan, Adaptive Huber Regression, equation (8).
The measurable event is uniform over the empirical minimizers. -/
theorem theorem1 (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → Vec d) (βstar : Vec d) {cl cu : ℝ} (hcl : 0 < cl)
    (hgram : GramBounds x cl cu)
    (ε : Fin n → Ω → ℝ) (hε : ∀ i, Measurable (ε i)) (hi : iIndepFun ε μ)
    (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0)
    {δ t τ₀ : ℝ} (hδ : 0 < δ) (hv : FiniteMoment μ ε (1 + δ))
    (ht : 0 < t) (hτ₀ : 0 < τ₀) (hν : nu μ ε δ ≤ τ₀)
    (hs : sampleConstant (designMax hn hd x) cl * (d : ℝ) ^ 2 * t ≤ n) :
    let L := designMax hn hd x
    let τ := τ₀ * ((n : ℝ) / t) ^ tuningPower δ
    ∃ G : Set Ω, MeasurableSet G ∧
      1 - (2 * d + 1) * Real.exp (-t) ≤ μ.real G ∧
      ∀ ω ∈ G, ∀ b : Vec d, IsHuberEstimate τ x (response x βstar ε ω) b →
        ‖b - βstar‖ ≤ 4 * cl⁻¹ * L * τ₀ * Real.sqrt d * (t / n) ^ ratePower δ := by
  let L := designMax hn hd x
  let τ := τ₀ * ((n : ℝ) / t) ^ tuningPower δ
  let M := L * Real.sqrt d
  let R : ℝ := t / n
  let z : ℝ := Real.sqrt (t / (2 * n))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL : 0 < L := designMax_pos hn hd hcl hgram
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hM : 0 < M := mul_pos hL (Real.sqrt_pos.2 hd')
  have hR : 0 < R := div_pos ht hn'
  obtain ⟨htn, hs4, hs2⟩ := sample_calibration hn hd hcl ht hs
  change 8 * M ^ 4 * R ≤ cl ^ 2 at hs4
  change 32 * M ^ 2 * R ≤ cl at hs2
  obtain ⟨p, hp₁, hp₂, hf, hc⟩ := moment_calibration μ hn hε hδ hv ht htn hτ₀ hν
  change moment μ ε p * (n : ℝ) / τ ^ p ≤ t at hc
  have hp : 0 ≤ p := by linarith
  have h2p : (2 : ℝ) ^ p ≤ 4 := by
    simpa only [Real.rpow_two, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp₂
  have hmom : (2 / τ) ^ p * moment μ ε p ≤ 4 * R := by
    have hnorm : moment μ ε p / τ ^ p ≤ R := by
      apply (le_div_iff₀ hn').mpr
      rw [div_mul_eq_mul_div]
      exact hc
    calc
      _ = (2 : ℝ) ^ p * (moment μ ε p / τ ^ p) := by
        rw [Real.div_rpow (by norm_num) hτ.le]
        ring
      _ ≤ _ := mul_le_mul h2p hnorm
        (div_nonneg (moment_nonneg μ ε p) (Real.rpow_nonneg hτ.le _)) (by norm_num)
  have hzsq : z ^ 2 = R / 2 := by
    dsimp [z, R]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hsmall : M ^ 2 * z ≤ cl / 4 := by
    apply (sq_le_sq₀ (by dsimp [z]; positivity) (by positivity)).mp
    rw [mul_pow, ← pow_mul, hzsq]
    norm_num
    nlinarith only [hs4]
  have hcurvature_magnitude : M ^ 2 * ((2 / τ) ^ p * moment μ ε p + z) ≤ cl / 2 := by
    rw [mul_add]
    have h := mul_le_mul_of_nonneg_left hmom (sq_nonneg M)
    nlinarith only [h, hsmall, hs2, hcl]
  have hrows (i : Fin n) : ‖x i‖ ≤ M := by
    simpa only [M, mul_comm] using
      norm_le_sqrt_dim hL.le (fun j => designMax_bounds hn hd x i j)
  let r := τ / (4 * Real.sqrt 2 * M)
  have hden : 0 < 4 * Real.sqrt 2 * M := by positivity
  have hr : 0 < r := div_pos hτ hden
  have hroot : Real.sqrt (2 : ℝ) < 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    norm_num
  have hrsmall : M * r ≤ τ / 2 := by
    have hroot' : 1 ≤ Real.sqrt (2 : ℝ) := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      norm_num
    have he : M * r = τ / (4 * Real.sqrt 2) := by
      dsimp [r]
      field_simp [hM.ne', (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
    rw [he]
    apply div_le_div_of_nonneg_left hτ.le (by norm_num)
    linarith
  have hstrict : (2 * L * Real.sqrt d * τ * R) / (cl / 2) < r := by
    have hc' : 0 < cl / 2 := by positivity
    have hh := mul_lt_mul_of_pos_right
      (show 16 * Real.sqrt (2 : ℝ) < 32 by linarith) (show 0 < M ^ 2 * R by positivity)
    have hh' : 16 * Real.sqrt 2 * M ^ 2 * R < cl := by nlinarith only [hh, hs2]
    rw [show 2 * L * Real.sqrt d = 2 * M by dsimp [M]; ring]
    change (2 * M * τ * R) / (cl / 2) < τ / (4 * Real.sqrt 2 * M)
    rw [lt_div_iff₀ hden, div_mul_eq_mul_div, div_lt_iff₀ hc']
    nlinarith only [mul_lt_mul_of_pos_right hh' hτ]
  let A : Set Ω := {ω | (2 / τ) ^ p * moment μ ε p + z <
    avg (fun i => outlier τ (ε i ω))}
  let B : Set Ω := ⋃ j : Fin d, {ω | 2 * t < |scoreSum τ L x ε j ω|}
  have hA : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    exact (Finset.measurable_sum _ fun i _ =>
      (outlier_measurable τ).comp (hε i)).div_const _
  have hB : MeasurableSet B := by
    apply MeasurableSet.iUnion
    intro j
    exact measurableSet_lt measurable_const (measurable_scoreSum τ L x hε j).abs
  have hAt : μ.real A ≤ Real.exp (-t) := outlier_fraction_tail μ hn hε hi hτ hp ht hf
  have hfirst := lower_moment μ hε (by norm_num : (0 : ℝ) < 1) hp₁ hf
  have hint (i : Fin n) : Integrable (ε i) μ := by
    apply (integrable_norm_iff (hε i).aestronglyMeasurable).mp
    simpa only [absMoment, Real.rpow_one, Real.norm_eq_abs] using hfirst i
  have hBt : μ.real B ≤ 2 * d * Real.exp (-t) :=
    score_union_tail μ hτ hL (designMax_bounds hn hd x) hε hi
      (fun i => ⟨hint i, hmean i⟩) hp₁ hp₂ hf hc
  refine ⟨(A ∪ B)ᶜ, (hA.union hB).compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (hA.union hB)]
    have h := (measureReal_union_le (μ := μ) A B).trans (add_le_add hAt hBt)
    nlinarith only [h]
  · intro ω hG b hb
    have hNA : ω ∉ A := fun h => hG (Or.inl h)
    have hNB : ω ∉ B := fun h => hG (Or.inr h)
    have hout : avg (fun i => outlier τ (ε i ω)) ≤
        (2 / τ) ^ p * moment μ ε p + z := le_of_not_gt hNA
    have hcoord (j : Fin d) : |scoreSum τ L x ε j ω| ≤ 2 * t := by
      apply le_of_not_gt
      intro hh
      exact hNB (mem_iUnion_of_mem j hh)
    have hg := score_norm_bound hτ hL ht x ε βstar ω hcoord
    have hcurv (v : Vec d) (hv : ‖v - βstar‖ ≤ r) :
        (cl / 2) * ‖v - βstar‖ ^ 2 ≤ symBregman τ x (response x βstar ε ω) v βstar := by
      have h := lemma3_local_curvature hgram hrows hM.le hv hrsmall
        (y := response x βstar ε ω)
      simp only [response, add_sub_cancel_left] at h
      have hh := (mul_le_mul_of_nonneg_left hout (sq_nonneg M)).trans hcurvature_magnitude
      exact (mul_le_mul_of_nonneg_right (by linarith only [hh]) (sq_nonneg _)).trans h
    have ha : 0 < cl / 2 := by positivity
    have he := localized_estimate_bound hτ.le ha hr hb hcurv
      ((div_le_div_of_nonneg_right hg ha.le).trans_lt hstrict)
    have hrate : τ * R = τ₀ * R ^ ratePower δ := by
      have hbase : (n : ℝ) / t = R⁻¹ := by simp [R, inv_div]
      rw [powers_complement hδ]
      dsimp only [τ]
      rw [hbase, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
        show 1 - tuningPower δ = -tuningPower δ + 1 by ring,
        Real.rpow_add hR, Real.rpow_one]
      ring
    calc
      ‖b - βstar‖ ≤ ‖gradient τ x (response x βstar ε ω) βstar‖ / (cl / 2) := he
      _ ≤ (2 * L * Real.sqrt d * τ * R) / (cl / 2) :=
        div_le_div_of_nonneg_right hg ha.le
      _ = 4 * cl⁻¹ * L * τ₀ * Real.sqrt d * (t / n) ^ ratePower δ := by
        change (2 * L * Real.sqrt d * τ * R) / (cl / 2) =
          4 * cl⁻¹ * L * τ₀ * Real.sqrt d * R ^ ratePower δ
        calc
          _ = 4 * cl⁻¹ * L * Real.sqrt d * (τ * R) := by ring
          _ = _ := by rw [hrate]; ring

/-- Equation (8) as a probability bound for any measurable Huber estimator. -/
theorem theorem1_probability (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → Vec d) (βstar : Vec d) {cl cu : ℝ} (hcl : 0 < cl)
    (hgram : GramBounds x cl cu)
    (ε : Fin n → Ω → ℝ) (hε : ∀ i, Measurable (ε i)) (hi : iIndepFun ε μ)
    (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0)
    {δ t τ₀ : ℝ} (hδ : 0 < δ) (hv : FiniteMoment μ ε (1 + δ))
    (ht : 0 < t) (hτ₀ : 0 < τ₀) (hν : nu μ ε δ ≤ τ₀)
    (hs : sampleConstant (designMax hn hd x) cl * (d : ℝ) ^ 2 * t ≤ n)
    (βhat : Ω → Vec d) (hβ : Measurable βhat)
    (hest : ∀ ω, IsHuberEstimate (τ₀ * ((n : ℝ) / t) ^ tuningPower δ)
      x (response x βstar ε ω) (βhat ω)) :
    let E := {ω | ‖βhat ω - βstar‖ ≤
      4 * cl⁻¹ * designMax hn hd x * τ₀ * Real.sqrt d * (t / n) ^ ratePower δ}
    MeasurableSet E ∧ 1 - (2 * d + 1) * Real.exp (-t) ≤ μ.real E := by
  obtain ⟨G, _, hG, hgood⟩ :=
    theorem1 μ hn hd x βstar hcl hgram ε hε hi hmean hδ hv ht hτ₀ hν hs
  refine ⟨measurableSet_le (hβ.sub measurable_const).norm measurable_const, ?_⟩
  exact hG.trans (measureReal_mono
    (fun ω hω => hgood ω hω (βhat ω) (hest ω)) (measure_ne_top _ _))


end Main

end AdaptiveHuber

#print axioms AdaptiveHuber.theorem1
#print axioms AdaptiveHuber.theorem1_probability
#print axioms AdaptiveHuber.exists_huber_estimate
