import Mills

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Strong numerical bounds for `aPi`, `phi 0`, and the CDF width `w` -/

def f0 : ℝ := 1 / (2 * aPi)

def wFun (t : ℝ) : ℝ := 1 - 2 * Phi (-t)

lemma aPi_gt_12533 : (12533 / 10000 : ℝ) < aPi := by
  unfold aPi
  rw [← show Real.sqrt ((12533 / 10000 : ℝ) ^ 2) = 12533 / 10000 by
    rw [Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_lt_sqrt
  · norm_num
  · have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    norm_num
    linarith

lemma aPi_lt_12534 : aPi < (12534 / 10000 : ℝ) := by
  unfold aPi
  rw [← show Real.sqrt ((12534 / 10000 : ℝ) ^ 2) = 12534 / 10000 by
    rw [Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_lt_sqrt
  · positivity
  · have hpi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
    norm_num
    linarith

lemma f0_nonneg : 0 ≤ f0 := by
  unfold f0
  exact div_nonneg zero_le_one (by linarith [aPi_pos])

lemma f0_pos : 0 < f0 := by
  unfold f0
  exact div_pos one_pos (by linarith [aPi_pos])

lemma f0_ge : (3989 / 10000 : ℝ) ≤ f0 := by
  unfold f0
  have hpos : 0 < 2 * aPi := by linarith [aPi_pos]
  rw [le_div_iff₀ hpos]
  have hlt := aPi_lt_12534
  nlinarith

lemma f0_le : f0 ≤ (399 / 1000 : ℝ) := by
  unfold f0
  have hpos : 0 < 2 * aPi := by linarith [aPi_pos]
  rw [div_le_iff₀ hpos]
  have hgt := aPi_gt_12533
  nlinarith

lemma f0_eq_phi_zero : f0 = phi 0 := by
  rw [phi_zero_eq]
  rfl

lemma phi_eq_f0_mul (t : ℝ) : phi t = f0 * Real.exp (-(t ^ 2) / 2) := by
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ = f0 := by
    have h0 := phi_eq 0
    simp only [neg_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at h0
    rw [phi_zero_eq] at h0
    rw [f0_eq_phi_zero, phi_zero_eq]
    exact h0.symm
  rw [phi_eq, hsqrt]

lemma wFun_eq_two_Phi_sub_one (t : ℝ) : wFun t = 2 * Phi t - 1 := by
  have h := Phi_neg_add_Phi t
  unfold wFun
  linarith

lemma wFun_hasDerivAt (t : ℝ) : HasDerivAt wFun (2 * phi t) t := by
  have hfun : wFun = fun s => 2 * Phi s - 1 := by
    funext s
    exact wFun_eq_two_Phi_sub_one s
  rw [hfun]
  simpa using ((Phi_hasDerivAt t).const_mul 2).sub_const 1

lemma continuous_wFun : Continuous wFun :=
  continuous_iff_continuousAt.mpr fun t => (wFun_hasDerivAt t).continuousAt

lemma wFun_zero : wFun 0 = 0 := by
  simp [wFun, Phi_zero]

lemma wFun_pos {t : ℝ} (ht : 0 < t) : 0 < wFun t := by
  rw [wFun_eq_two_Phi_sub_one]
  have h1 : Phi 0 < Phi t := Phi_strictMono ht
  rw [Phi_zero] at h1
  linarith

lemma wFun_lt_one (t : ℝ) : wFun t < 1 := by
  rw [wFun_eq_two_Phi_sub_one]
  have h := Phi_lt_one t
  linarith

lemma wFun_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ wFun t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [wFun_zero]
  · exact (wFun_pos hpos).le

lemma wFun_eq_integral {t : ℝ} (_ht : 0 ≤ t) :
    wFun t = ∫ s in (0 : ℝ)..t, 2 * phi s := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt wFun (2 * phi x) x := by
    intro x _
    exact wFun_hasDerivAt x
  have hint : IntervalIntegrable (fun s => 2 * phi s) volume 0 t :=
    (continuous_const.mul continuous_phi).intervalIntegrable 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [wFun_zero] at h
  linarith

lemma phi_le_f0 (t : ℝ) : phi t ≤ f0 := by
  rw [phi_eq_f0_mul]
  have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ t ^ 2 := sq_nonneg t
    linarith
  have := mul_le_mul_of_nonneg_left hexp f0_nonneg
  simpa using this

lemma wFun_le_two_f0_mul {t : ℝ} (ht : 0 ≤ t) : wFun t ≤ 2 * f0 * t := by
  let g : ℝ → ℝ := fun s => 2 * f0 * s - wFun s
  have hg0 : g 0 = 0 := by simp [g, wFun_zero]
  have hderiv : ∀ s, HasDerivAt g (2 * f0 - 2 * phi s) s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => 2 * f0 * y) (2 * f0) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * f0))
    exact h1.sub (wFun_hasDerivAt s)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact continuous_iff_continuousAt.mpr (fun s => (hderiv s).continuousAt) |>.continuousOn
    · intro s _
      exact (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hderiv s).deriv]
      have hp := phi_le_f0 s
      linarith
  have h := hmono (by simp) ht ht
  rw [hg0] at h
  dsimp [g] at h
  linarith

lemma wFun_ge_two_mul_phi_mul {t : ℝ} (ht : 0 ≤ t) : 2 * t * phi t ≤ wFun t := by
  let g : ℝ → ℝ := fun s => wFun s - 2 * s * phi s
  have hg0 : g 0 = 0 := by simp [g, wFun_zero]
  have hderiv : ∀ s, HasDerivAt g (2 * s ^ 2 * phi s) s := by
    intro s
    have hprod : HasDerivAt (fun y : ℝ => 2 * y * phi y)
        (2 * phi s + 2 * s * (-(s * phi s))) s := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have h2 := (phi_hasDerivAt s)
      convert h1.mul h2 using 1 <;> ring
    have h := (wFun_hasDerivAt s).sub hprod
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
      have hphi : 0 < phi s := phi_pos s
      have : 0 ≤ 2 * s ^ 2 * phi s := by positivity
      exact this
  have h := hmono (by simp) ht ht
  rw [hg0] at h
  dsimp [g] at h
  linarith

/-! ### Alternating Taylor bounds for `exp (-x)` -/

lemma exp_neg_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  let g : ℝ → ℝ := fun s =>
    1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - Real.exp (-s)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ s, HasDerivAt g
      (Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) s := by
    intro s
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-s)) s := by
      have hneg : HasDerivAt (fun y : ℝ => -y) (-1) s := (hasDerivAt_id s).neg
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s hneg
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) s s := by
      simpa using (hasDerivAt_pow 2 s).div_const 2
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (s ^ 2 / 2) s := by
      have h := (hasDerivAt_pow 3 s).div_const 6
      convert h using 1
      ring
    have h4 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (s ^ 3 / 6) s := by
      have h := (hasDerivAt_pow 4 s).div_const 24
      convert h using 1
      ring
    have hpoly := ((h1.add h2).sub h3).add h4
    have h := hpoly.sub hexp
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
      have hlow := exp_neg_ge_cubic (le_of_lt hs)
      linarith
  have h0 : g 0 ≤ g x := hmono (by simp) hx hx
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-! ### Taylor enclosures for `phi` and `w` -/

def phiTay3 (x : ℝ) : ℝ := 1 - x + x ^ 2 / 2 - x ^ 3 / 6
def phiTay4 (x : ℝ) : ℝ := phiTay3 x + x ^ 4 / 24

def pWlow (s : ℝ) : ℝ := s - s ^ 3 / 6 + s ^ 5 / 40 - s ^ 7 / 336
def pWhigh (s : ℝ) : ℝ := pWlow s + s ^ 9 / 3456

lemma phi_ge_taylor3 {t : ℝ} (ht0 : 0 ≤ t) :
    (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) ≤ phi t := by
  have hx : 0 ≤ t ^ 2 / 2 := by positivity
  calc
    (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)
        ≤ (3989 / 10000 : ℝ) * Real.exp (-(t ^ 2) / 2) := by
          apply mul_le_mul_of_nonneg_left
          · simpa [phiTay3, neg_div] using exp_neg_ge_cubic hx
          · norm_num
    _ ≤ f0 * Real.exp (-(t ^ 2) / 2) := by
          apply mul_le_mul_of_nonneg_right f0_ge
          exact (Real.exp_pos _).le
    _ = phi t := (phi_eq_f0_mul t).symm

lemma phi_le_taylor4 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    phi t ≤ (399 / 1000 : ℝ) * phiTay4 (t ^ 2 / 2) := by
  have hx : 0 ≤ t ^ 2 / 2 := by positivity
  have hxle : t ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg t]
  have hp4_nonneg : 0 ≤ phiTay4 (t ^ 2 / 2) := by
    unfold phiTay4 phiTay3
    nlinarith [sq_nonneg (t ^ 2 / 2 - 1), pow_nonneg hx 2, pow_nonneg hx 4]
  calc
    phi t = f0 * Real.exp (-(t ^ 2) / 2) := phi_eq_f0_mul t
    _ ≤ (399 / 1000 : ℝ) * Real.exp (-(t ^ 2) / 2) := by
          apply mul_le_mul_of_nonneg_right f0_le
          exact (Real.exp_pos _).le
    _ ≤ (399 / 1000 : ℝ) * phiTay4 (t ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          simpa [phiTay4, phiTay3, neg_div] using exp_neg_le_quartic hx
    _ = (399 / 1000 : ℝ) * phiTay4 (t ^ 2 / 2) := rfl

lemma hasDerivAt_pWlow (s : ℝ) :
    HasDerivAt pWlow (phiTay3 (s ^ 2 / 2)) s := by
  unfold pWlow phiTay3
  have h1 : HasDerivAt (fun y : ℝ => y) 1 s := by simpa using hasDerivAt_id s
  have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (s ^ 2 / 2) s := by
    have h := (hasDerivAt_pow 3 s).div_const 6
    convert h using 1
    ring
  have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 40) (s ^ 4 / 8) s := by
    have h := (hasDerivAt_pow 5 s).div_const 40
    convert h using 1
    ring
  have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 336) (s ^ 6 / 48) s := by
    have h := (hasDerivAt_pow 7 s).div_const 336
    convert h using 1
    ring
  have h := ((h1.sub h3).add h5).sub h7
  convert h using 1
  ring

lemma hasDerivAt_pWhigh (s : ℝ) :
    HasDerivAt pWhigh (phiTay4 (s ^ 2 / 2)) s := by
  unfold pWhigh phiTay4
  have hlow := hasDerivAt_pWlow s
  have h9 : HasDerivAt (fun y : ℝ => y ^ 9 / 3456) (s ^ 8 / 384) s := by
    have h := (hasDerivAt_pow 9 s).div_const 3456
    convert h using 1
    ring
  have h := hlow.add h9
  convert h using 1
  ring

lemma wFun_ge_taylor7 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * (3989 / 10000 : ℝ) * pWlow t ≤ wFun t := by
  let g : ℝ → ℝ := fun s => wFun s - 2 * (3989 / 10000 : ℝ) * pWlow s
  have hg0 : g 0 = 0 := by simp [g, wFun_zero, pWlow]
  have hderiv : ∀ s, HasDerivAt g
      (2 * phi s - 2 * (3989 / 10000 : ℝ) * phiTay3 (s ^ 2 / 2)) s := by
    intro s
    have h1 := wFun_hasDerivAt s
    have h2 := (hasDerivAt_pWlow s).const_mul (2 * (3989 / 10000 : ℝ))
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact continuous_iff_continuousAt.mpr (fun s => (hderiv s).continuousAt) |>.continuousOn
    · intro s _
      exact (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s).deriv]
      have hphi := phi_ge_taylor3 (le_of_lt hs.1)
      linarith
  have h := hmono ⟨by linarith, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hg0] at h
  dsimp [g] at h
  linarith

lemma wFun_le_taylor9 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    wFun t ≤ 2 * (399 / 1000 : ℝ) * pWhigh t := by
  let g : ℝ → ℝ := fun s => 2 * (399 / 1000 : ℝ) * pWhigh s - wFun s
  have hg0 : g 0 = 0 := by simp [g, wFun_zero, pWhigh, pWlow]
  have hderiv : ∀ s, HasDerivAt g
      (2 * (399 / 1000 : ℝ) * phiTay4 (s ^ 2 / 2) - 2 * phi s) s := by
    intro s
    have h1 := (hasDerivAt_pWhigh s).const_mul (2 * (399 / 1000 : ℝ))
    have h2 := wFun_hasDerivAt s
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact continuous_iff_continuousAt.mpr (fun s => (hderiv s).continuousAt) |>.continuousOn
    · intro s _
      exact (hderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s).deriv]
      have hphi := phi_le_taylor4 (le_of_lt hs.1) (le_of_lt hs.2)
      linarith
  have h := hmono ⟨by linarith, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  rw [hg0] at h
  dsimp [g] at h
  linarith

lemma phi_antitoneOn : AntitoneOn phi (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact continuous_phi.continuousOn
  · intro x _
    exact (phi_hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(phi_hasDerivAt x).deriv]
    have hphi : 0 < phi x := phi_pos x
    have hxpos : 0 < x := hx
    have hprod : 0 < x * phi x := mul_pos hxpos hphi
    have : -(x * phi x) ≤ 0 := by linarith
    exact this

def deltaFun (t : ℝ) : ℝ := wFun t - 2 * t * phi t

lemma deltaFun_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ deltaFun t := by
  unfold deltaFun
  have h := wFun_ge_two_mul_phi_mul ht
  linarith

lemma deltaFun_hasDerivAt (t : ℝ) :
    HasDerivAt deltaFun (2 * t ^ 2 * phi t) t := by
  unfold deltaFun
  have h1 : HasDerivAt (fun s : ℝ => 2 * s * phi s)
      (2 * phi t + 2 * t * (-(t * phi t))) t := by
    have hleft : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h := hleft.mul (phi_hasDerivAt t)
    exact h
  have h := (wFun_hasDerivAt t).sub h1
  convert h using 1
  ring

lemma deltaFun_eq_integral {t : ℝ} (ht : 0 ≤ t) :
    deltaFun t = ∫ s in (0 : ℝ)..t, 2 * s ^ 2 * phi s := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt deltaFun (2 * x ^ 2 * phi x) x := by
    intro x _
    exact deltaFun_hasDerivAt x
  have hint : IntervalIntegrable (fun s => 2 * s ^ 2 * phi s) volume 0 t := by
    have hcont : Continuous (fun s : ℝ => 2 * s ^ 2 * phi s) :=
      (continuous_const.mul (continuous_pow 2)).mul continuous_phi
    exact hcont.intervalIntegrable 0 t
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : deltaFun 0 = 0 := by simp [deltaFun, wFun_zero]
  rw [h0] at h
  linarith

lemma deltaFun_le {t : ℝ} (ht0 : 0 ≤ t) :
    deltaFun t ≤ (2 / 3 : ℝ) * (399 / 1000 : ℝ) * t ^ 3 := by
  rw [deltaFun_eq_integral ht0]
  have hle : (∫ s in (0 : ℝ)..t, 2 * s ^ 2 * phi s)
      ≤ ∫ s in (0 : ℝ)..t, 2 * s ^ 2 * (399 / 1000 : ℝ) := by
    apply intervalIntegral.integral_mono_on ht0
    · have hcont : Continuous (fun s : ℝ => 2 * s ^ 2 * phi s) :=
        (continuous_const.mul (continuous_pow 2)).mul continuous_phi
      exact hcont.intervalIntegrable 0 t
    · have hcont2 : Continuous (fun s : ℝ => 2 * s ^ 2 * (399 / 1000 : ℝ)) := by fun_prop
      exact hcont2.intervalIntegrable 0 t
    · intro s hs
      have hphi := phi_le_f0 s
      have hf0 := f0_le
      have hphi' : phi s ≤ (399 / 1000 : ℝ) := le_trans hphi hf0
      have hs2 : 0 ≤ 2 * s ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hphi' hs2
  have heval : (∫ s in (0 : ℝ)..t, 2 * s ^ 2 * (399 / 1000 : ℝ))
      = (2 / 3 : ℝ) * (399 / 1000 : ℝ) * t ^ 3 := by
    have hderiv : ∀ s, HasDerivAt (fun y : ℝ => (2 / 3 : ℝ) * (399 / 1000 : ℝ) * y ^ 3)
        (2 * s ^ 2 * (399 / 1000 : ℝ)) s := by
      intro s
      have h := (hasDerivAt_pow 3 s).const_mul ((2 / 3 : ℝ) * (399 / 1000 : ℝ))
      convert h using 1
      ring
    have hint2 : IntervalIntegrable (fun s : ℝ => 2 * s ^ 2 * (399 / 1000 : ℝ)) volume 0 t := by
      have hcont2 : Continuous (fun s : ℝ => 2 * s ^ 2 * (399 / 1000 : ℝ)) := by fun_prop
      exact hcont2.intervalIntegrable 0 t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (f := fun y : ℝ => (2 / 3 : ℝ) * (399 / 1000 : ℝ) * y ^ 3)
      (f' := fun s => 2 * s ^ 2 * (399 / 1000 : ℝ))
      (fun x _ => hderiv x)
      hint2
    simpa using h
  linarith

lemma phiTay3_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ phiTay3 (t ^ 2 / 2) := by
  unfold phiTay3
  have hx : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have h1 : 0 ≤ 1 - t ^ 2 / 2 := by linarith
  have h2 : 0 ≤ (t ^ 2 / 2) ^ 2 * (3 - t ^ 2 / 2) / 6 := by
    have : 0 ≤ 3 - t ^ 2 / 2 := by linarith
    positivity
  have heq : 1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6
      = (1 - t ^ 2 / 2) + (t ^ 2 / 2) ^ 2 * (3 - t ^ 2 / 2) / 6 := by ring
  linarith

lemma deltaFun_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 / 3 : ℝ) * (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) * t ^ 3 ≤ deltaFun t := by
  rw [deltaFun_eq_integral ht0]
  have hlo0 := phi_ge_taylor3 ht0
  have hlo : (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) ≤ phi t := hlo0
  have hnonneg : 0 ≤ (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) := by
    have := phiTay3_nonneg ht0 ht1
    positivity
  have hmono : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) ≤ phi s := by
    intro s hs
    have hst : s ≤ t := hs.2
    have hs0 : 0 ≤ s := hs.1
    have hphi : phi t ≤ phi s := phi_antitoneOn hs0 ht0 hst
    linarith
  have hle : (∫ s in (0 : ℝ)..t,
        2 * s ^ 2 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)))
      ≤ ∫ s in (0 : ℝ)..t, 2 * s ^ 2 * phi s := by
    apply intervalIntegral.integral_mono_on ht0
    · have hcont2 : Continuous
          (fun s : ℝ => 2 * s ^ 2 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2))) := by fun_prop
      exact hcont2.intervalIntegrable 0 t
    · have hcont : Continuous (fun s : ℝ => 2 * s ^ 2 * phi s) :=
        (continuous_const.mul (continuous_pow 2)).mul continuous_phi
      exact hcont.intervalIntegrable 0 t
    · intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hs2 : 0 ≤ 2 * s ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (hmono s hs) hs2
  have heval : (∫ s in (0 : ℝ)..t,
        2 * s ^ 2 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)))
      = (2 / 3 : ℝ) * (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) * t ^ 3 := by
    have hderiv : ∀ s, HasDerivAt
        (fun y : ℝ => (2 / 3 : ℝ) * (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) * y ^ 3)
        (2 * s ^ 2 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2))) s := by
      intro s
      have h := (hasDerivAt_pow 3 s).const_mul
        ((2 / 3 : ℝ) * (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2))
      convert h using 1
      ring
    have hint2 : IntervalIntegrable
        (fun s : ℝ => 2 * s ^ 2 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2))) volume 0 t := by
      have hcont2 : Continuous
          (fun s : ℝ => 2 * s ^ 2 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2))) := by fun_prop
      exact hcont2.intervalIntegrable 0 t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t)
      (f := fun y : ℝ => (2 / 3 : ℝ) * (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2) * y ^ 3)
      (f' := fun s => 2 * s ^ 2 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)))
      (fun x _ => hderiv x)
      hint2
    simpa using h
  linarith

/-! ### Continued-fraction Mills bounds `L4` and `U3` -/

def L4 (t : ℝ) : ℝ := t * (t ^ 2 + 5) / (t ^ 4 + 6 * t ^ 2 + 3)
def U3 (t : ℝ) : ℝ := (t ^ 2 + 2) / (t * (t ^ 2 + 3))

lemma L4_den_pos (t : ℝ) : 0 < t ^ 4 + 6 * t ^ 2 + 3 := by positivity

lemma L4_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ L4 t := by
  unfold L4
  have hnum : 0 ≤ t * (t ^ 2 + 5) := by positivity
  exact div_nonneg hnum (L4_den_pos t).le

lemma U3_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ U3 t := by
  unfold U3
  have hden : 0 < t * (t ^ 2 + 3) := by positivity
  positivity

lemma L4_hasDerivAt (t : ℝ) :
    HasDerivAt L4 (-(t ^ 6 + 9 * t ^ 4 + 21 * t ^ 2 - 15) /
      (t ^ 4 + 6 * t ^ 2 + 3) ^ 2) t := by
  unfold L4
  have hN : HasDerivAt (fun s : ℝ => s * (s ^ 2 + 5)) (3 * t ^ 2 + 5) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + 5) (2 * t) t := by
      have h := (hasDerivAt_pow 2 t).add_const 5
      convert h using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := by simpa using hasDerivAt_id t
    have h := h2.mul h1
    convert h using 1
    ring
  have hD : HasDerivAt (fun s : ℝ => s ^ 4 + 6 * s ^ 2 + 3) (4 * t ^ 3 + 12 * t) t := by
    have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by
      simpa using hasDerivAt_pow 4 t
    have h2 : HasDerivAt (fun s : ℝ => 6 * s ^ 2) (12 * t) t := by
      have h := (hasDerivAt_pow 2 t).const_mul 6
      convert h using 1
      ring
    have h := (h4.add h2).add_const 3
    simpa using h
  have hden := L4_den_pos t
  have hdiv := hN.div hD hden.ne'
  convert hdiv using 1
  field_simp [hden.ne']
  ring

lemma U3_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt U3 (-(t ^ 4 + 3 * t ^ 2 + 6) / (t ^ 2 * (t ^ 2 + 3) ^ 2)) t := by
  unfold U3
  have hN : HasDerivAt (fun s : ℝ => s ^ 2 + 2) (2 * t) t := by
    have h := (hasDerivAt_pow 2 t).add_const 2
    convert h using 1
    ring
  have hD : HasDerivAt (fun s : ℝ => s * (s ^ 2 + 3)) (3 * t ^ 2 + 3) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + 3) (2 * t) t := by
      have h := (hasDerivAt_pow 2 t).add_const 3
      convert h using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := by simpa using hasDerivAt_id t
    have h := h2.mul h1
    convert h using 1
    ring
  have hden : 0 < t * (t ^ 2 + 3) := by positivity
  have hdiv := hN.div hD hden.ne'
  convert hdiv using 1
  field_simp [hden.ne']
  ring

lemma L4_le_six_div {t : ℝ} (ht : 1 ≤ t) : L4 t ≤ 6 / t := by
  unfold L4
  have htpos : 0 < t := by linarith
  have hden : 0 < t ^ 4 + 6 * t ^ 2 + 3 := L4_den_pos t
  rw [div_le_div_iff₀ hden htpos]
  have hdenge : t ^ 4 ≤ t ^ 4 + 6 * t ^ 2 + 3 := by nlinarith [sq_nonneg t]
  have hnumle : t * (t ^ 2 + 5) ≤ 6 * t ^ 3 := by
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have : t ^ 3 + 5 * t ≤ 6 * t ^ 3 := by nlinarith [sq_nonneg t]
    nlinarith
  calc
    t * (t ^ 2 + 5) * t ≤ 6 * t ^ 3 * t := by
      exact mul_le_mul_of_nonneg_right hnumle htpos.le
    _ = 6 * t ^ 4 := by ring
    _ ≤ 6 * (t ^ 4 + 6 * t ^ 2 + 3) := by nlinarith [sq_nonneg t]

lemma U3_le_inv {t : ℝ} (ht : 0 < t) : U3 t ≤ 1 / t := by
  unfold U3
  have hden : 0 < t * (t ^ 2 + 3) := by positivity
  rw [div_le_div_iff₀ hden ht]
  nlinarith

lemma L4_tendsto_zero : Tendsto L4 atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => 6 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact L4_nonneg (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact L4_le_six_div ht

lemma U3_tendsto_zero : Tendsto U3 atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact U3_nonneg ht
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact U3_le_inv ht

lemma exp_neg_sq_tendsto_zero :
    Tendsto (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
  let c : ℝ := Real.sqrt (2 * Real.pi)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have h := phi_tendsto_atTop_zero.const_mul c
  have hfun : (fun t : ℝ => c * phi t) = fun t : ℝ => Real.exp (-(t ^ 2) / 2) := by
    funext t
    rw [phi_eq]
    have hc' : c * (Real.sqrt (2 * Real.pi))⁻¹ = 1 := by
      dsimp [c]
      field_simp [hc]
    rw [← mul_assoc, hc']
    ring
  rw [hfun] at h
  simpa using h

lemma mills_ge_L4 {t : ℝ} (ht : 0 ≤ t) : L4 t ≤ mills t := by
  let H : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2) * (L4 s - mills s)
  have hHderiv : ∀ s, HasDerivAt H
      (Real.exp (-(s ^ 2) / 2) * (24 / (s ^ 4 + 6 * s ^ 2 + 3) ^ 2)) s := by
    intro s
    have hL4 := L4_hasDerivAt s
    have hcomp := millsComparison_hasDerivAt L4 _ hL4
    have hcond : -(s ^ 6 + 9 * s ^ 4 + 21 * s ^ 2 - 15) /
          (s ^ 4 + 6 * s ^ 2 + 3) ^ 2 - s * L4 s + 1
        = 24 / (s ^ 4 + 6 * s ^ 2 + 3) ^ 2 := by
      unfold L4
      have hden := (L4_den_pos s).ne'
      field_simp [hden]
      ring
    convert hcomp using 1
    rw [hcond]
  have hmono : MonotoneOn H (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact continuous_iff_continuousAt.mpr (fun s => (hHderiv s).continuousAt) |>.continuousOn
    · intro s _
      exact (hHderiv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hHderiv s).deriv]
      have hden := L4_den_pos s
      have hexp := (Real.exp_pos (-(s ^ 2) / 2))
      have : 0 ≤ 24 / (s ^ 4 + 6 * s ^ 2 + 3) ^ 2 := by positivity
      positivity
  have hHlim : Tendsto H atTop (𝓝 0) := by
    have hdiff : Tendsto (fun s : ℝ => L4 s - mills s) atTop (𝓝 0) := by
      simpa using L4_tendsto_zero.sub mills_tendsto_zero
    simpa [H] using exp_neg_sq_tendsto_zero.mul hdiff
  have hle0 : H t ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hHlim ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hmono ht (le_trans ht hs) hs
  dsimp [H] at hle0
  have hexp : 0 < Real.exp (-(t ^ 2) / 2) := Real.exp_pos _
  by_contra hnot
  push_neg at hnot
  have hpos : 0 < Real.exp (-(t ^ 2) / 2) * (L4 t - mills t) :=
    mul_pos hexp (sub_pos.mpr hnot)
  linarith

lemma mills_le_U3 {t : ℝ} (ht : 0 < t) : mills t ≤ U3 t := by
  let H : ℝ → ℝ := fun s => Real.exp (-(s ^ 2) / 2) * (U3 s - mills s)
  have hHderiv : ∀ s, 0 < s → HasDerivAt H
      (Real.exp (-(s ^ 2) / 2) * (-(6 / (s ^ 2 * (s ^ 2 + 3) ^ 2)))) s := by
    intro s hs
    have hU3 := U3_hasDerivAt hs
    have hcomp := millsComparison_hasDerivAt U3 _ hU3
    have hcond : -(s ^ 4 + 3 * s ^ 2 + 6) / (s ^ 2 * (s ^ 2 + 3) ^ 2)
          - s * U3 s + 1 = -(6 / (s ^ 2 * (s ^ 2 + 3) ^ 2)) := by
      unfold U3
      have hden : s ^ 2 * (s ^ 2 + 3) ^ 2 ≠ 0 := by positivity
      field_simp [hden]
      ring
    convert hcomp using 1
    rw [hcond]
  have hcont : ContinuousOn H (Set.Ioi 0) := by
    intro x hx
    exact (hHderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ H (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]
    intro x hx
    exact (hHderiv x (Set.mem_Ioi.mp hx)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn H (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx
      exact (hHderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hHderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hHderiv x hx).deriv]
      have hexp := Real.exp_pos (-(x ^ 2) / 2)
      have hterm : -(6 / (x ^ 2 * (x ^ 2 + 3) ^ 2)) ≤ 0 := by
        have : 0 ≤ 6 / (x ^ 2 * (x ^ 2 + 3) ^ 2) := by positivity
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hexp.le hterm
  have hHlim : Tendsto H atTop (𝓝 0) := by
    have hdiff : Tendsto (fun s : ℝ => U3 s - mills s) atTop (𝓝 0) := by
      simpa using U3_tendsto_zero.sub mills_tendsto_zero
    simpa [H] using exp_neg_sq_tendsto_zero.mul hdiff
  have hge0 : 0 ≤ H t := by
    refine le_of_tendsto_of_tendsto hHlim tendsto_const_nhds ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop t] with s hs hsle
    exact hanti (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr hs) hsle
  dsimp [H] at hge0
  have hexp : 0 < Real.exp (-(t ^ 2) / 2) := Real.exp_pos _
  have : 0 ≤ U3 t - mills t := (mul_nonneg_iff_of_pos_left hexp).mp hge0
  linarith

/-! ### Derivatives of the two scalar factors in Lemma C.5 -/

def Q1Fun (t f w : ℝ) : ℝ :=
  2 * f ^ 2 * t + f * t ^ 2 * w + 2 * f * w ^ 2 - f * w + t * w ^ 3 - t * w ^ 2

def Q2Fun (t f w : ℝ) : ℝ :=
  4 * f ^ 2 * t ^ 2 + 4 * f * t ^ 3 * w - 2 * f * t ^ 3 + 4 * f * t * w - 2 * f * t
    + t ^ 4 * w ^ 2 - t ^ 4 * w + 2 * t ^ 2 * w ^ 2 - 2 * t ^ 2 * w - w ^ 2 + w

lemma phiTay3_ge_three_fifths {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (3 / 5 : ℝ) ≤ phiTay3 (t ^ 2 / 2) := by
  unfold phiTay3
  have hx1 : t ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hy : 0 ≤ 1 / 2 - t ^ 2 / 2 := by linarith
  have hpoly : 0 ≤ 40 * (1 / 2 - t ^ 2 / 2) ^ 3
      + 60 * (1 / 2 - t ^ 2 / 2) ^ 2 + 150 * (1 / 2 - t ^ 2 / 2) + 1 := by positivity
  nlinarith

lemma phi_ge_one_fifth {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 5 : ℝ) ≤ phi t := by
  have h := phi_ge_taylor3 ht0
  have htay := phiTay3_ge_three_fifths ht0 ht1
  have hc : (1 / 5 : ℝ) ≤ (3989 / 10000 : ℝ) * (3 / 5) := by norm_num
  nlinarith

lemma Q1_identity (t f w : ℝ) :
    Q1Fun t f w = f * (t ^ 2 * w - (w - 2 * f * t)) + w ^ 2 * (2 * f - t * (1 - w)) := by
  unfold Q1Fun
  ring

lemma Q1_pos {t : ℝ} (ht : 0 < t) : 0 < Q1Fun t (phi t) (wFun t) := by
  let f : ℝ := phi t
  let w : ℝ := wFun t
  let d : ℝ := w - 2 * f * t
  have hf : 0 < f := phi_pos t
  have hwpos : 0 < w := wFun_pos ht
  have hnonneg : 0 ≤ 2 * f - t * (1 - w) := by
    have hp : Phi (-t) ≤ phi t / t := Phi_neg_le_phi_div ht
    have h1w : 1 - w = 2 * Phi (-t) := by
      dsimp [w, wFun]
      ring
    rw [h1w]
    have h2 : t * (2 * Phi (-t)) ≤ 2 * f := by
      have h := mul_le_mul_of_nonneg_left hp ht.le
      have hcalc : t * (phi t / t) = f := by
        dsimp [f]
        field_simp [ht.ne']
      nlinarith
    linarith
  have hfirst : 0 < t ^ 2 * w - d := by
    by_cases ht1 : 1 ≤ t
    · have hd : d = w - 2 * f * t := rfl
      have hw_nonneg : 0 ≤ w := hwpos.le
      have hfac : 0 ≤ (t ^ 2 - 1) * w := mul_nonneg (by nlinarith) hw_nonneg
      have h2ft : 0 < 2 * f * t := by positivity
      have : t ^ 2 * w - d = (t ^ 2 - 1) * w + 2 * f * t := by
        dsimp [d]
        ring
      linarith
    · have htlt : t < 1 := lt_of_not_ge ht1
      have hwge : 2 * f * t ≤ w := by
        dsimp [f, w]
        nlinarith [wFun_ge_two_mul_phi_mul ht.le]
      have hdl : d = w - 2 * f * t := rfl
      have hd_nonneg : 0 ≤ d := by
        rw [hdl]
        linarith
      have hdle : d ≤ (2 / 3 : ℝ) * (399 / 1000 : ℝ) * t ^ 3 := by
        dsimp [d, f, w]
        simpa [deltaFun, mul_comm, mul_left_comm, mul_assoc] using deltaFun_le ht.le
      have hfifth : (1 / 5 : ℝ) ≤ f := by
        dsimp [f]
        exact phi_ge_one_fifth ht.le htlt.le
      have ht3pos : 0 < t ^ 3 := by positivity
      have htw : 2 * f * t ^ 3 ≤ t ^ 2 * w := by
        have h := mul_le_mul_of_nonneg_left hwge (by positivity : 0 ≤ t ^ 2)
        nlinarith
      have hbound : (2 * f - (2 / 3 : ℝ) * (399 / 1000 : ℝ)) * t ^ 3 ≤
          t ^ 2 * w - d := by
        nlinarith
      have hcoef : 0 < 2 * f - (2 / 3 : ℝ) * (399 / 1000 : ℝ) := by
        nlinarith
      have : 0 < (2 * f - (2 / 3 : ℝ) * (399 / 1000 : ℝ)) * t ^ 3 :=
        mul_pos hcoef ht3pos
      linarith
  have hprod1 : 0 < f * (t ^ 2 * w - d) := mul_pos hf hfirst
  have hprod2 : 0 ≤ w ^ 2 * (2 * f - t * (1 - w)) := by
    exact mul_nonneg (sq_nonneg w) hnonneg
  change 0 < Q1Fun t f w
  rw [Q1_identity t f w]
  dsimp [d] at hprod1 hprod2
  exact add_pos_of_pos_of_nonneg hprod1 hprod2

/-! ### Positivity of `Q2` in the large-`t` regime -/

def S3den (t : ℝ) : ℝ := t ^ 6 + 6 * t ^ 4 + 24 * t ^ 2 + 48

lemma S3den_pos (t : ℝ) : 0 < S3den t := by
  unfold S3den
  positivity

lemma phi_le_96_div (t : ℝ) : phi t ≤ 96 / (5 * S3den t) := by
  let x : ℝ := t ^ 2 / 2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  have hsum_eval : (∑ i ∈ Finset.range 4, x ^ i / (Nat.factorial i : ℝ)) =
      S3den t / 48 := by
    simp [Finset.sum_range_succ, x, S3den]
    ring
  have hexp_ge : S3den t / 48 ≤ Real.exp x := by
    rw [← hsum_eval]
    exact hsum
  have hSpos : 0 < S3den t / 48 := by
    exact div_pos (S3den_pos t) (by norm_num)
  have hmul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp_nonneg : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hle1 : Real.exp (-x) * (S3den t / 48) ≤ 1 := by
    calc
      Real.exp (-x) * (S3den t / 48) ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_left hexp_ge hexp_nonneg
      _ = 1 := hmul
  have hexp_le : Real.exp (-x) ≤ 48 / S3den t := by
    have hpos : 0 < S3den t := S3den_pos t
    rw [le_div_iff₀ hpos]
    have hmul48 := mul_le_mul_of_nonneg_right hle1 (by norm_num : (0 : ℝ) ≤ 48)
    have heq : Real.exp (-x) * (S3den t / 48) * 48 = Real.exp (-x) * S3den t := by ring
    linarith
  have hphi : phi t = f0 * Real.exp (-x) := by
    rw [phi_eq_f0_mul t]
    congr 1
    dsimp [x]
    ring
  have hf0le : f0 ≤ (2 / 5 : ℝ) := le_trans f0_le (by norm_num)
  calc
    phi t = f0 * Real.exp (-x) := hphi
    _ ≤ (2 / 5 : ℝ) * Real.exp (-x) := by
      exact mul_le_mul_of_nonneg_right hf0le (Real.exp_pos _).le
    _ ≤ (2 / 5 : ℝ) * (48 / S3den t) := by
      exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = 96 / (5 * S3den t) := by
      have hS := (S3den_pos t).ne'
      field_simp [hS]
      norm_num

def Q2A (t m : ℝ) : ℝ := 2 * (t ^ 3 + t - m * (t ^ 4 + 2 * t ^ 2 - 1))
def Q2B (t m : ℝ) : ℝ :=
  4 * (m ^ 2 * (t ^ 4 + 2 * t ^ 2 - 1) - 2 * m * (t ^ 3 + t) + t ^ 2)

lemma wFun_eq_one_sub_two_mills_mul_phi (t : ℝ) :
    wFun t = 1 - 2 * mills t * phi t := by
  unfold wFun mills
  have hp : phi t ≠ 0 := (phi_pos t).ne'
  field_simp [hp]

lemma Q2_factor_mills (t : ℝ) :
    Q2Fun t (phi t) (wFun t) =
      phi t * (Q2A t (mills t) + phi t * Q2B t (mills t)) := by
  rw [show wFun t = 1 - 2 * mills t * phi t by exact wFun_eq_one_sub_two_mills_mul_phi t]
  unfold Q2Fun Q2A Q2B
  ring

lemma Q2A_ge {t : ℝ} (ht : 1 ≤ t) :
    4 / (t * (t ^ 2 + 3)) ≤ Q2A t (mills t) := by
  have htpos : 0 < t := by linarith
  have hM : 0 < t ^ 4 + 2 * t ^ 2 - 1 := by nlinarith [sq_nonneg t]
  have hm : mills t ≤ U3 t := mills_le_U3 htpos
  have hAm : Q2A t (U3 t) ≤ Q2A t (mills t) := by
    unfold Q2A
    nlinarith
  have heq : Q2A t (U3 t) = 4 / (t * (t ^ 2 + 3)) := by
    unfold Q2A U3
    have htne : t ≠ 0 := htpos.ne'
    have hden : t * (t ^ 2 + 3) ≠ 0 := by positivity
    field_simp [htne, hden]
    ring
  linarith

lemma Q2B_ge {t : ℝ} (ht : 1 ≤ t) :
    -(8 * t ^ 2 / (t ^ 4 + 2 * t ^ 2 - 1)) ≤ Q2B t (mills t) := by
  let M : ℝ := t ^ 4 + 2 * t ^ 2 - 1
  let m : ℝ := mills t
  have hM : 0 < M := by dsimp [M]; nlinarith [sq_nonneg t]
  have hident : Q2B t m = 4 * M * (m - (t ^ 3 + t) / M) ^ 2 - 8 * t ^ 2 / M := by
    unfold Q2B
    have hMne : M ≠ 0 := hM.ne'
    field_simp [hMne]
    dsimp [M]
    ring
  have hsq : 0 ≤ 4 * M * (m - (t ^ 3 + t) / M) ^ 2 := by positivity
  linarith

def PMills (t : ℝ) : ℝ :=
  5 * (t ^ 6 + 6 * t ^ 4 + 24 * t ^ 2 + 48) * (t ^ 4 + 2 * t ^ 2 - 1)
    - 192 * t ^ 3 * (t ^ 2 + 3)

lemma PMills_pos {t : ℝ} (ht : 1 ≤ t) : 0 < PMills t := by
  have hs : 0 ≤ t - 1 := by linarith
  have hpoly : 0 < 5 * (t - 1) ^ 10 + 50 * (t - 1) ^ 9 + 265 * (t - 1) ^ 8
      + 920 * (t - 1) ^ 7 + 2345 * (t - 1) ^ 6 + 4358 * (t - 1) ^ 5
      + 5965 * (t - 1) ^ 4 + 5644 * (t - 1) ^ 3 + 3382 * (t - 1) ^ 2
      + 1252 * (t - 1) + 22 := by positivity
  have heq : PMills t = 5 * (t - 1) ^ 10 + 50 * (t - 1) ^ 9 + 265 * (t - 1) ^ 8
      + 920 * (t - 1) ^ 7 + 2345 * (t - 1) ^ 6 + 4358 * (t - 1) ^ 5
      + 5965 * (t - 1) ^ 4 + 5644 * (t - 1) ^ 3 + 3382 * (t - 1) ^ 2
      + 1252 * (t - 1) + 22 := by
    unfold PMills
    ring
  rw [heq]
  exact hpoly

lemma Q2_pos_of_one_le {t : ℝ} (ht : 1 ≤ t) : 0 < Q2Fun t (phi t) (wFun t) := by
  have htpos : 0 < t := by linarith
  let f : ℝ := phi t
  let m : ℝ := mills t
  let M : ℝ := t ^ 4 + 2 * t ^ 2 - 1
  let S : ℝ := S3den t
  have hfpos : 0 < f := phi_pos t
  have hM : 0 < M := by dsimp [M]; nlinarith [sq_nonneg t]
  have hS : 0 < S := S3den_pos t
  have hA := Q2A_ge ht
  have hB := Q2B_ge ht
  have hfbound : f ≤ 96 / (5 * S) := by dsimp [f, S]; exact phi_le_96_div t
  have hAfB : 0 < Q2A t m + f * Q2B t m := by
    have hfB : -f * (8 * t ^ 2 / M) ≤ f * Q2B t m := by
      have hmul := mul_le_mul_of_nonneg_left hB hfpos.le
      nlinarith
    have hfB2 : -(96 / (5 * S)) * (8 * t ^ 2 / M) ≤ -f * (8 * t ^ 2 / M) := by
      have hneg : 0 ≤ 8 * t ^ 2 / M := by positivity
      have h := mul_le_mul_of_nonneg_right hfbound hneg
      nlinarith
    have hP := PMills_pos ht
    have hP' : 0 < 4 / (t * (t ^ 2 + 3)) - (96 / (5 * S)) * (8 * t ^ 2 / M) := by
      have hden1 : 0 < t * (t ^ 2 + 3) := by positivity
      have hden2 : 0 < 5 * S * M := by positivity
      have hP' : 0 < 5 * S3den t * (t ^ 4 + 2 * t ^ 2 - 1) -
          192 * t ^ 3 * (t ^ 2 + 3) := by
        simpa [S, M, PMills] using hP
      have hineq : 192 * t ^ 3 * (t ^ 2 + 3) < 5 * S * M := by
        dsimp only [S, M]
        linarith
      rw [sub_pos]
      have hA' : (96 / (5 * S) * (8 * t ^ 2 / M)) = (768 * t ^ 2) / (5 * S * M) := by
        field_simp [show S ≠ 0 by positivity, show M ≠ 0 by positivity]
        ring
      rw [hA']
      rw [div_lt_div_iff₀ hden2 hden1]
      nlinarith [hineq]
    dsimp [m] at hA hfB ⊢
    dsimp [M] at hfB hfB2 hP' ⊢
    linarith
  rw [Q2_factor_mills t]
  simpa [f, m] using mul_pos hfpos hAfB

end
end LassoFDR
