import Curve

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Gaussian Mills ratio bounds -/

def mills (t : ℝ) : ℝ := Phi (-t) / phi t

def aPi : ℝ := Real.sqrt (Real.pi / 2)

lemma aPi_pos : 0 < aPi := by
  unfold aPi
  positivity

lemma aPi_sq : aPi ^ 2 = Real.pi / 2 := by
  unfold aPi
  rw [Real.sq_sqrt (by positivity)]

lemma aPi_gt : 5 / 4 < aPi := by
  unfold aPi
  rw [← show Real.sqrt ((5 / 4 : ℝ) ^ 2) = 5 / 4 by
    rw [Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_lt_sqrt
  · norm_num
  · have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    nlinarith

lemma aPi_lt : aPi < 4 / 3 := by
  unfold aPi
  rw [← show Real.sqrt ((4 / 3 : ℝ) ^ 2) = 4 / 3 by
    rw [Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_lt_sqrt
  · positivity
  · have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith

lemma phi_zero_eq : phi 0 = 1 / (2 * aPi) := by
  rw [phi_eq]
  have hphi0 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(0 : ℝ) ^ 2 / 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ := by norm_num
  rw [hphi0]
  unfold aPi
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hp : Real.sqrt (2 * Real.pi) * Real.sqrt (Real.pi / 2) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity)]
    have h : (2 * Real.pi) * (Real.pi / 2) = Real.pi ^ 2 := by ring
    rw [h, Real.sqrt_sq (le_of_lt Real.pi_pos)]
  have hsqrtpi2 : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (Real.pi / 2) ^ 2 = Real.pi / 2 :=
    Real.sq_sqrt (by positivity)
  have heq : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
    apply mul_right_cancel₀ hsqrtpi2.ne'
    nlinarith [hp, hsq]
  rw [heq]
  field_simp [hsqrtpi2.ne']

lemma phi_zero_lt_fifth : phi 0 < 2 / 5 := by
  rw [phi_zero_eq]
  have hden : 0 < 2 * aPi := by linarith [aPi_pos]
  rw [div_lt_iff₀ hden]
  have ha : 5 / 4 < aPi := aPi_gt
  nlinarith

lemma Phi_neg_pos (t : ℝ) : 0 < Phi (-t) := Phi_pos (-t)

lemma mills_pos (t : ℝ) : 0 < mills t := by
  unfold mills
  exact div_pos (Phi_pos (-t)) (phi_pos t)

lemma mills_zero : mills 0 = aPi := by
  unfold mills
  simp only [neg_zero]
  rw [Phi_zero, phi_zero_eq]
  field_simp [aPi_pos.ne']

lemma mills_hasDerivAt (t : ℝ) :
    HasDerivAt mills (t * mills t - 1) t := by
  have hnum : HasDerivAt (fun s : ℝ => Phi (-s)) (-phi t) t := by
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have hc := (Phi_hasDerivAt (-t)).comp t hneg
    simpa [Function.comp_def, phi_even] using hc
  have hden : HasDerivAt phi (-(t * phi t)) t := phi_hasDerivAt t
  have hdiv := hnum.div hden (phi_pos t).ne'
  have hfun : mills = fun s : ℝ => Phi (-s) / phi s := rfl
  rw [hfun]
  convert hdiv using 1
  simp only
  field_simp [(phi_pos t).ne']
  ring

lemma mills_continuous : Continuous mills :=
  continuous_iff_continuousAt.mpr fun t => (mills_hasDerivAt t).continuousAt

lemma mills_le_inv {t : ℝ} (ht : 0 < t) : mills t ≤ 1 / t := by
  have h := Phi_neg_le_phi_div ht
  unfold mills
  rw [div_le_iff₀ (phi_pos t)]
  simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

lemma mills_tendsto_zero : Tendsto mills atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (mills_pos t)]
  exact mills_le_inv ht

lemma millsComparison_hasDerivAt (a : ℝ → ℝ) (a' : ℝ) {t : ℝ}
    (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => Real.exp (-(s ^ 2) / 2) * (a s - mills s))
      (Real.exp (-(t ^ 2) / 2) * (a' - t * a t + 1)) t := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2))
      (Real.exp (-(t ^ 2) / 2) * (-t)) t := by
    have harg : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hsq.neg.div_const 2 using 1
      ring
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(t ^ 2) / 2)).comp t harg
  have hdiff : HasDerivAt (fun s => a s - mills s) (a' - (t * mills t - 1)) t :=
    ha.sub (mills_hasDerivAt t)
  have hmul := hexp.mul hdiff
  convert hmul using 1
  ring

lemma exp_neg_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ s, HasDerivAt g (-1 + s + Real.exp (-s)) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + s) s := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) s s := by
        convert hsq.div_const 2 using 1
        ring
      simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) |>.add h2
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-s)) s := by
      have hneg : HasDerivAt (fun y : ℝ => -y) (-1) s := (hasDerivAt_id s).neg
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s hneg
    have h := h1.sub hexp
    convert h using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact continuous_iff_continuousAt.mpr (fun s => (hderiv s).continuousAt) |>.continuousOn
    · intro s _
      exact (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      have hopen := Real.one_sub_le_exp_neg s
      linarith
  have h0 : g 0 ≤ g x := hmono (by simp) hx hx
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let g : ℝ → ℝ := fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ s, HasDerivAt g (s ^ 2 / 2 - (Real.exp (-s) - (1 - s))) s := by
    intro s
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-s)) s := by
      have hneg : HasDerivAt (fun y : ℝ => -y) (-1) s := (hasDerivAt_id s).neg
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s hneg
    have hpoly : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - y ^ 3 / 6)
        (-1 + s - s ^ 2 / 2) s := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) s s := by
        have hp := (hasDerivAt_pow 2 s)
        simpa using hp.div_const 2
      have hcube : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (s ^ 2 / 2) s := by
        have hp := (hasDerivAt_pow 3 s)
        convert hp.div_const 6 using 1
        ring
      have hmain : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      have h := (hmain.add hsq).sub hcube
      convert h using 1
    have h := hexp.sub hpoly
    convert h using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact continuous_iff_continuousAt.mpr (fun s => (hderiv s).continuousAt) |>.continuousOn
    · intro s _
      exact (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      have hup := exp_neg_le_quad (x := s) (le_of_lt hs)
      linarith
  have h0 : g 0 ≤ g x := hmono (by simp) hx hx
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

lemma mills_le_P_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    mills t ≤ aPi - t + aPi * t ^ 2 / 2 := by
  let a : ℝ → ℝ := fun s => aPi - s + aPi * s ^ 2 / 2
  let H : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2) * (a s - mills s)
  have haderiv : ∀ s, HasDerivAt a (-1 + aPi * s) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => aPi - y) (-1) s := by
      simpa using (hasDerivAt_const s aPi).sub (hasDerivAt_id s)
    have h2 : HasDerivAt (fun y : ℝ => aPi * y ^ 2 / 2) (aPi * s) s := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      convert (hsq.const_mul aPi).div_const 2 using 1
      ring
    convert h1.add h2 using 1
  have hHderiv : ∀ s, HasDerivAt H
      (Real.exp (-(s ^ 2) / 2) * ((-1 + aPi * s) - s * a s + 1)) s := by
    intro s
    exact millsComparison_hasDerivAt a (-1 + aPi * s) (haderiv s)
  have hmono : MonotoneOn H (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact continuous_iff_continuousAt.mpr (fun s => (hHderiv s).continuousAt) |>.continuousOn
    · intro s hs
      exact (hHderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hHderiv s).deriv]
      have hexp : 0 < Real.exp (-(s ^ 2) / 2) := Real.exp_pos _
      have hfactor : 0 ≤ (-1 + aPi * s) - s * a s + 1 := by
        have hiden : (-1 + aPi * s) - s * a s + 1 = s ^ 2 * (1 - aPi * s / 2) := by
          dsimp [a]
          ring
        rw [hiden]
        have hs2 : s ≤ 1 / 2 := le_of_lt hs.2
        have ha : aPi < 4 / 3 := aPi_lt
        have hlt : aPi * s / 2 ≤ 1 / 3 := by nlinarith [le_of_lt hs.1]
        exact mul_nonneg (sq_nonneg s) (by linarith)
      exact mul_nonneg hexp.le hfactor
  have h0 : H 0 ≤ H t := hmono (by constructor <;> norm_num) ⟨ht0, ht⟩ ht0
  have hH0 : H 0 = 0 := by
    dsimp [H, a]
    rw [mills_zero]
    ring
  rw [hH0] at h0
  have hexp : 0 < Real.exp (-(t ^ 2) / 2) := Real.exp_pos _
  have hsub : 0 ≤ a t - mills t := by
    by_contra hneg
    push_neg at hneg
    have : H t < 0 := mul_neg_of_pos_of_neg hexp hneg
    linarith
  dsimp [a] at hsub
  linarith

lemma mills_ge_sqrt_3_2 (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt (t ^ 2 + 3 / 2) - t ≤ mills t := by
  let a : ℝ → ℝ := fun s => Real.sqrt (s ^ 2 + 3 / 2) - s
  let H : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2) * (a s - mills s)
  let s0 : ℝ := 1 / Real.sqrt 2
  have hsqpos : ∀ s : ℝ, 0 < s ^ 2 + 3 / 2 := fun s => by positivity
  have hs0pos : 0 < s0 := by dsimp [s0]; positivity
  have hs0sq : s0 ^ 2 = 1 / 2 := by
    dsimp [s0]
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have haderiv : ∀ s, HasDerivAt a (s / Real.sqrt (s ^ 2 + 3 / 2) - 1) s := by
    intro s
    have hinner : HasDerivAt (fun y : ℝ => y ^ 2 + 3 / 2) (2 * s) s := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      simpa using hsq.add_const (3 / 2)
    have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 3 / 2))
        ((1 / (2 * Real.sqrt (s ^ 2 + 3 / 2))) * (2 * s)) s := by
      exact (Real.hasDerivAt_sqrt (hsqpos s).ne').comp s hinner
    have h2 : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 3 / 2))
        (s / Real.sqrt (s ^ 2 + 3 / 2)) s := by
      convert hsqrt using 1
      field_simp [(Real.sqrt_pos.mpr (hsqpos s)).ne']
    simpa [a] using h2.sub (hasDerivAt_id s)
  have hHderiv : ∀ s, HasDerivAt H
      (Real.exp (-(s ^ 2) / 2) *
        ((s / Real.sqrt (s ^ 2 + 3 / 2) - 1) - s * a s + 1)) s := by
    intro s
    exact millsComparison_hasDerivAt a (s / Real.sqrt (s ^ 2 + 3 / 2) - 1) (haderiv s)
  have hderiv_sign : ∀ s > 0,
      (s / Real.sqrt (s ^ 2 + 3 / 2) - 1) - s * a s + 1 ≤ 0 ↔ s ^ 2 ≤ 1 / 2 := by
    intro s hs
    let r := Real.sqrt (s ^ 2 + 3 / 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr (hsqpos s)
    have hsqr : r ^ 2 = s ^ 2 + 3 / 2 := by
      dsimp [r]
      rw [Real.sq_sqrt (by positivity)]
    have hiden : (s / r - 1) - s * (r - s) + 1 = s * (s * r - s ^ 2 - 1 / 2) / r := by
      calc
        (s / r - 1) - s * (r - s) + 1 = s / r - s * r + s ^ 2 := by ring
        _ = s * (1 / r - r + s) := by ring
        _ = s * ((1 - r ^ 2 + s * r) / r) := by
          have : 1 / r - r + s = (1 - r ^ 2 + s * r) / r := by
            field_simp [hrpos.ne']
          rw [this]
        _ = s * (s * r - s ^ 2 - 1 / 2) / r := by
          rw [hsqr]
          ring
    rw [show a s = r - s by rfl, hiden]
    have hposden : 0 < r := hrpos
    have hspos : 0 < s := hs
    have hdiviff : s * (s * r - s ^ 2 - 1 / 2) / r ≤ 0 ↔
        s * (s * r - s ^ 2 - 1 / 2) ≤ 0 := by
      rw [div_le_iff₀ hrpos]
      simp
    rw [hdiviff]
    constructor
    · intro hprod
      have hbr : s * r - s ^ 2 - 1 / 2 ≤ 0 := by
        by_contra hnot
        push_neg at hnot
        have := mul_pos hspos hnot
        linarith
      have hrhs : 0 ≤ s ^ 2 + 1 / 2 := by positivity
      have hsq : (s * r) ^ 2 ≤ (s ^ 2 + 1 / 2) ^ 2 := by
        have hleft : s * r ≤ s ^ 2 + 1 / 2 := by linarith
        have hleft0 : 0 ≤ s * r := mul_nonneg hspos.le hrpos.le
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg hleft0, abs_of_nonneg hrhs]
          exact hleft)
      have hr2 : r ^ 2 = s ^ 2 + 3 / 2 := by
        dsimp [r]
        rw [Real.sq_sqrt (by positivity)]
      nlinarith [hr2]
    · intro hs2
      have hsq : (s * r) ^ 2 ≤ (s ^ 2 + 1 / 2) ^ 2 := by
        have hr2 : r ^ 2 = s ^ 2 + 3 / 2 := by
          dsimp [r]
          rw [Real.sq_sqrt (by positivity)]
        nlinarith [hr2]
      have hleft0 : 0 ≤ s * r := mul_nonneg hspos.le hrpos.le
      have hrhs : 0 ≤ s ^ 2 + 1 / 2 := by positivity
      have hle : s * r ≤ s ^ 2 + 1 / 2 := by
        have := sq_le_sq.mp hsq
        rwa [abs_of_nonneg hleft0, abs_of_nonneg hrhs] at this
      have hX : s * r - s ^ 2 - 1 / 2 ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hspos.le hX
  have hleft_mono : AntitoneOn H (Set.Icc 0 s0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s0)
    · exact continuous_iff_continuousAt.mpr (fun s => (hHderiv s).continuousAt) |>.continuousOn
    · intro s hs
      exact (hHderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hHderiv s).deriv]
      have hs2 : s ^ 2 ≤ 1 / 2 := by
        have hsle : s ≤ s0 := le_of_lt hs.2
        have hnonneg : 0 ≤ s := le_of_lt hs.1
        have hss : s ^ 2 ≤ s0 ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg hnonneg, abs_of_pos hs0pos]
          exact hsle)
        linarith
      have hsign := (hderiv_sign s hs.1).mpr hs2
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsign
  have hright_mono : MonotoneOn H (Set.Ici s0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s0)
    · exact continuous_iff_continuousAt.mpr (fun s => (hHderiv s).continuousAt) |>.continuousOn
    · intro s hs
      exact (hHderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hHderiv s).deriv]
      have hs1 : 0 < s := lt_trans hs0pos hs
      have hnot : ¬ s ^ 2 ≤ 1 / 2 := by
        have hsle : s0 < s := hs
        have hposdiff : 0 < (s - s0) * (s + s0) := by
          exact mul_pos (sub_pos.mpr hsle) (by linarith [hs0pos, hs1])
        have hlt : s0 ^ 2 < s ^ 2 := by nlinarith
        linarith
      have hsign : 0 ≤ (s / Real.sqrt (s ^ 2 + 3 / 2) - 1) - s * a s + 1 := by
        by_contra hneg
        push_neg at hneg
        have := (hderiv_sign s hs1).mp hneg.le
        exact hnot this
      exact mul_nonneg (Real.exp_pos _).le hsign
  have hH0_neg : H 0 < 0 := by
    dsimp [H, a]
    rw [mills_zero]
    have hsq : Real.sqrt (0 ^ 2 + 3 / 2) = Real.sqrt (3 / 2) := by ring_nf
    rw [hsq]
    have hlt : Real.sqrt (3 / 2) < aPi := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2), aPi]
      apply Real.sqrt_lt_sqrt
      · norm_num
      · have hpi : 3 < Real.pi := Real.pi_gt_three
        nlinarith
    have hsub : Real.sqrt (3 / 2) - 0 < aPi := by linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hsub)
  have hH_tend : Tendsto H atTop (𝓝 0) := by
    have hexp : Tendsto (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun s : ℝ => s ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
      have hq : Tendsto (fun s : ℝ => s ^ 2 / 2) atTop atTop := by
        simpa [div_eq_mul_inv, mul_comm] using hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      have hneg : Tendsto (fun s : ℝ => -(s ^ 2 / 2)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hq
      simpa [Function.comp_def, neg_div] using (Real.tendsto_exp_atBot.comp hneg)
    have ha_tend : Tendsto (fun s : ℝ => Real.sqrt (s ^ 2 + 3 / 2) - s) atTop (𝓝 0) := by
      have hform : ∀ s : ℝ, Real.sqrt (s ^ 2 + 3 / 2) - s
          = (3 / 2) / (Real.sqrt (s ^ 2 + 3 / 2) + s) := by
        intro s
        have hsq : Real.sqrt (s ^ 2 + 3 / 2) ^ 2 = s ^ 2 + 3 / 2 :=
          Real.sq_sqrt (le_of_lt (hsqpos s))
        have hden : Real.sqrt (s ^ 2 + 3 / 2) + s ≠ 0 := by
          have : 0 < Real.sqrt (s ^ 2 + 3 / 2) + s := by
            by_cases hs : 0 ≤ s
            · positivity
            · push_neg at hs
              have hlt : Real.sqrt (s ^ 2) < Real.sqrt (s ^ 2 + 3 / 2) := by
                apply Real.sqrt_lt_sqrt (sq_nonneg s)
                norm_num
              rw [Real.sqrt_sq_eq_abs, abs_of_neg hs] at hlt
              linarith
          exact ne_of_gt this
        rw [eq_div_iff hden]
        nlinarith [hsq]
      rw [show (fun s : ℝ => Real.sqrt (s ^ 2 + 3 / 2) - s) =
          fun s => (3 / 2) / (Real.sqrt (s ^ 2 + 3 / 2) + s) by
        funext s
        exact hform s]
      refine tendsto_const_nhds.div_atTop ?_
      have hsqrt_top : Tendsto (fun s : ℝ => Real.sqrt (s ^ 2 + 3 / 2)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (Tendsto.comp Real.tendsto_sqrt_atTop
          (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
        filter_upwards with s
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg s])
      exact Filter.tendsto_atTop_mono (fun s => by
        have hsq_nonneg : 0 ≤ Real.sqrt (s ^ 2 + 3 / 2) := Real.sqrt_nonneg _
        simp [id, hsq_nonneg]) tendsto_id
    have hmul := hexp.mul (ha_tend.sub mills_tendsto_zero)
    simpa [H, a] using hmul
  have hH_nonpos : ∀ s ≥ 0, H s ≤ 0 := by
    intro s hs
    by_cases hsm : s ≤ s0
    · have hle : H s ≤ H 0 := hleft_mono (by constructor <;> norm_num [hs0pos.le])
        ⟨hs, hsm⟩ hs
      linarith
    · push_neg at hsm
      have hle : H s ≤ 0 := by
        by_contra hpos
        push_neg at hpos
        have hev2 : ∀ᶠ x in atTop, H x < H s :=
          hH_tend.eventually (Iio_mem_nhds hpos)
        rcases Filter.eventually_atTop.mp hev2 with ⟨T, hT⟩
        let x := max s T
        have hx0 : s ≤ x := le_max_left _ _
        have hxT : T ≤ x := le_max_right _ _
        have h1 : H x < H s := hT x hxT
        have h2 : H s ≤ H x := hright_mono
          (Set.mem_Ici.mpr (le_of_lt hsm))
          (Set.mem_Ici.mpr (by linarith [le_of_lt hsm, hx0])) hx0
        linarith
      exact hle
  have hsub : a t - mills t ≤ 0 := by
    have h := hH_nonpos t ht
    dsimp [H] at h
    have hexp : 0 < Real.exp (-(t ^ 2) / 2) := Real.exp_pos _
    by_contra hgt
    push_neg at hgt
    have : 0 < Real.exp (-(t ^ 2) / 2) * (a t - mills t) := mul_pos hexp hgt
    linarith
  dsimp [a] at hsub
  linarith

end
end LassoFDR
