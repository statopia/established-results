import Curve

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Interval

namespace LassoFDR
noncomputable section

def gaussC : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

lemma phi_eq_gaussC (t : ℝ) : phi t = gaussC * Real.exp (-(t ^ 2) / 2) := by
  simpa [gaussC] using phi_eq t

lemma intervalIntegral_eq_two_mul_of_even {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ x, f (-x) = f x) (α : ℝ) (hα : 0 ≤ α) :
    (∫ x in (-α)..α, f x) = 2 * ∫ x in (0)..α, f x := by
  have hsplit : (∫ x in (-α)..α, f x) = (∫ x in (-α)..0, f x) + ∫ x in (0)..α, f x := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hneg : (∫ x in (-α)..0, f x) = ∫ x in (0)..α, f x := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := α)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro x _
    exact heven x
  rw [hsplit, hneg]
  ring

lemma xFn_deriv_eq_sinh (α t : ℝ) :
    phi (α - t) - phi (α + t) =
      2 * gaussC * Real.exp (-(α ^ 2 + t ^ 2) / 2) * Real.sinh (α * t) := by
  rw [phi_eq_gaussC, phi_eq_gaussC, Real.sinh_eq]
  have h1 : -(α - t) ^ 2 / 2 = -(α ^ 2 + t ^ 2) / 2 + α * t := by ring
  have h2 : -(α + t) ^ 2 / 2 = -(α ^ 2 + t ^ 2) / 2 - α * t := by ring
  rw [h1, h2, Real.exp_add, Real.exp_sub, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

lemma one_sub_xFn_eq_interval {α t : ℝ} (hα : 0 ≤ α) :
    1 - xFn α t = ∫ w in (-α - t)..(α - t), phi w := by
  have hsym : 1 - Phi (t - α) = Phi (α - t) := by
    have h := Phi_neg_add_Phi (t - α)
    have hneg : -(t - α) = α - t := by ring
    rw [hneg] at h
    linarith
  have hx : xFn α t = Phi (t - α) + Phi (-α - t) := rfl
  rw [hx]
  have hba : -α - t ≤ α - t := by linarith
  have hint : (∫ w in (-α - t)..(α - t), phi w)
      = ∫ w in Set.Ioc (-α - t) (α - t), phi w :=
    intervalIntegral.integral_of_le hba
  rw [hint, integral_Ioc_phi hba]
  linarith

lemma one_sub_xFn_eq_exp_integral {α t : ℝ} (hα : 0 ≤ α) :
    1 - xFn α t =
      gaussC * ∫ u in (-α)..α, Real.exp (-((u - t) ^ 2) / 2) := by
  rw [one_sub_xFn_eq_interval hα]
  have hcomp := intervalIntegral.integral_comp_add_right
    (f := fun w : ℝ => phi w) (a := -α) (b := α) (-t)
  have hshift : (∫ w in (-α - t)..(α - t), phi w)
      = ∫ u in (-α)..α, phi (u + -t) := by
    have := hcomp
    have h1 : -α + -t = -α - t := by ring
    have h2 : α + -t = α - t := by ring
    rw [h1, h2] at this
    exact this.symm
  rw [hshift]
  rw [intervalIntegral.integral_congr (g := fun u : ℝ => gaussC * Real.exp (-((u - t) ^ 2) / 2))]
  · rw [intervalIntegral.integral_const_mul]
  · intro u _
    simp only
    rw [phi_eq_gaussC]
    congr 2

def radKernel (u : ℝ) : ℝ := Real.exp (-(u ^ 2) / 2)

def coshInt (α t : ℝ) : ℝ := ∫ u in (0)..α, Real.cosh (t * u)

def radInt (α t : ℝ) : ℝ := ∫ u in (0)..α, radKernel u * Real.cosh (t * u)

def ratioC (α t : ℝ) : ℝ := radInt α t / coshInt α t

lemma continuous_radKernel : Continuous radKernel := by
  unfold radKernel
  exact Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)

lemma continuous_cosh_kernel (t : ℝ) : Continuous (fun u : ℝ => Real.cosh (t * u)) := by
  exact Real.continuous_cosh.comp (continuous_const.mul continuous_id)

lemma continuous_radInt_integrand (t : ℝ) :
    Continuous (fun u : ℝ => radKernel u * Real.cosh (t * u)) :=
  continuous_radKernel.mul (continuous_cosh_kernel t)

lemma one_sub_xFn_eq_radInt {α t : ℝ} (hα : 0 ≤ α) :
    1 - xFn α t = 2 * gaussC * Real.exp (-(t ^ 2) / 2) * radInt α t := by
  rw [one_sub_xFn_eq_exp_integral hα]
  let F : ℝ → ℝ := fun u => Real.exp (-((u - t) ^ 2) / 2)
  let G : ℝ → ℝ := fun u => Real.exp (-((u + t) ^ 2) / 2)
  have hFcont : Continuous F := by
    exact Real.continuous_exp.comp ((continuous_id.sub continuous_const).pow 2 |>.neg.div_const 2)
  have hGcont : Continuous G := by
    exact Real.continuous_exp.comp ((continuous_id.add continuous_const).pow 2 |>.neg.div_const 2)
  have hFsym : (∫ u in (-α)..α, F u) = ∫ u in (-α)..α, G u := by
    have hG : (∫ u in (-α)..α, G u) = ∫ u in (-α)..α, F (-u) := by
      apply intervalIntegral.integral_congr
      intro u _
      unfold F G
      congr 2
      ring
    rw [hG]
    have hcompN := intervalIntegral.integral_comp_neg (f := F) (a := -α) (b := α)
    simp only [neg_neg] at hcompN
    rw [hcompN]
  have hsum : 2 * (∫ u in (-α)..α, F u) = ∫ u in (-α)..α, (F u + G u) := by
    have h := intervalIntegral.integral_add (μ := volume) (a := -α) (b := α)
        (hFcont.intervalIntegrable _ _)
        (hGcont.intervalIntegrable _ _)
    rw [hFsym]
    linarith
  have hFG : ∀ u : ℝ, F u + G u =
      2 * Real.exp (-(t ^ 2) / 2) * radKernel u * Real.cosh (t * u) := by
    intro u
    unfold F G radKernel
    have e1 : Real.exp (-((u - t) ^ 2) / 2) =
        Real.exp (-(u ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) * Real.exp (t * u) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-((u + t) ^ 2) / 2) =
        Real.exp (-(u ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) * (Real.exp (t * u))⁻¹ := by
      calc
        Real.exp (-((u + t) ^ 2) / 2)
            = Real.exp ((-(u ^ 2) / 2 - t ^ 2 / 2) + -(t * u)) := by
          congr 1
          ring
        _ = Real.exp (-(u ^ 2) / 2 - t ^ 2 / 2) * Real.exp (-(t * u)) := by
          rw [Real.exp_add]
        _ = (Real.exp (-(u ^ 2) / 2) * Real.exp (-(t ^ 2) / 2)) * (Real.exp (t * u))⁻¹ := by
          rw [show -u ^ 2 / 2 - t ^ 2 / 2 = (-(u ^ 2) / 2) + (-(t ^ 2) / 2) by ring]
          rw [Real.exp_add, Real.exp_neg]
        _ = Real.exp (-(u ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) * (Real.exp (t * u))⁻¹ := by
          ring
    rw [e1, e2, Real.cosh_eq, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hFGint : (∫ u in (-α)..α, (F u + G u)) =
      ∫ u in (-α)..α, (2 * Real.exp (-(t ^ 2) / 2) * radKernel u * Real.cosh (t * u)) := by
    apply intervalIntegral.integral_congr
    intro u _
    exact hFG u
  have hkercont : Continuous (fun u : ℝ => 2 * Real.exp (-(t ^ 2) / 2) * radKernel u * Real.cosh (t * u)) := by
    exact (continuous_const.mul continuous_radKernel).mul (continuous_cosh_kernel t)
  have heven : ∀ u : ℝ, (2 * Real.exp (-(t ^ 2) / 2) * radKernel (-u) * Real.cosh (t * (-u))) =
      2 * Real.exp (-(t ^ 2) / 2) * radKernel u * Real.cosh (t * u) := by
    intro u
    unfold radKernel
    have : (-u) ^ 2 = u ^ 2 := by ring
    rw [this]
    have : t * -u = -(t * u) := by ring
    rw [this, Real.cosh_neg]
  have htwo := intervalIntegral_eq_two_mul_of_even hkercont heven α hα
  rw [hFGint] at hsum
  rw [htwo] at hsum
  have hinner : (∫ u in (0)..α,
      2 * Real.exp (-(t ^ 2) / 2) * radKernel u * Real.cosh (t * u))
      = 2 * Real.exp (-(t ^ 2) / 2) * radInt α t := by
    unfold radInt
    calc
      (∫ u in (0)..α, 2 * Real.exp (-(t ^ 2) / 2) * radKernel u * Real.cosh (t * u))
          = ∫ u in (0)..α,
              (2 * Real.exp (-(t ^ 2) / 2)) * (radKernel u * Real.cosh (t * u)) := by
        apply intervalIntegral.integral_congr
        intro u _
        ring
      _ = (2 * Real.exp (-(t ^ 2) / 2)) *
              ∫ u in (0)..α, radKernel u * Real.cosh (t * u) := by
        rw [intervalIntegral.integral_const_mul]
  rw [hinner] at hsum
  have hF : (∫ u in (-α)..α, Real.exp (-((u - t) ^ 2) / 2)) =
      2 * Real.exp (-(t ^ 2) / 2) * radInt α t := by linarith
  rw [hF]
  ring

lemma t_mul_coshInt (α t : ℝ) : t * coshInt α t = Real.sinh (α * t) := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) α,
      HasDerivAt (fun x : ℝ => Real.sinh (t * x)) (t * Real.cosh (t * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => t * x) t u := by
      simpa using (hasDerivAt_id u).const_mul t
    have h := (Real.hasDerivAt_sinh (t * u)).comp u hlin
    simpa [Function.comp_def, mul_comm] using h
  have hint : IntervalIntegrable (fun u : ℝ => t * Real.cosh (t * u)) volume 0 α :=
    ((continuous_const.mul (continuous_cosh_kernel t)).intervalIntegrable 0 α)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hleft : (∫ u in (0)..α, t * Real.cosh (t * u)) = t * coshInt α t := by
    unfold coshInt
    rw [intervalIntegral.integral_const_mul]
  rw [hleft] at h
  have hzero : Real.sinh (t * 0) = 0 := by simp
  have hαt : t * α = α * t := by ring
  rw [hzero, sub_zero, hαt] at h
  exact h

lemma coshInt_pos {α : ℝ} (hα : 0 < α) (t : ℝ) : 0 < coshInt α t := by
  unfold coshInt
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_cosh_kernel t).intervalIntegrable 0 α)
    (fun u _ => Real.cosh_pos (t * u)) hα

lemma ratio_eq_slope {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    (2 * t * (1 - xFn α t)) / (phi (α - t) - phi (α + t)) =
      2 * Real.exp (α ^ 2 / 2) * ratioC α t := by
  have hxpos : 0 < phi (α - t) - phi (α + t) := (xFn_hasDerivAt_pos hα ht).2
  have hsinhpos : 0 < Real.sinh (α * t) := Real.sinh_pos_iff.mpr (mul_pos hα ht)
  have hcoshpos : 0 < coshInt α t := coshInt_pos hα t
  have hden : 0 < 2 * gaussC * Real.exp (-(α ^ 2 + t ^ 2) / 2) * Real.sinh (α * t) := by
    have hg : 0 < gaussC := by
      unfold gaussC
      exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    positivity
  have hstep1 : (2 * t * (1 - xFn α t)) / (phi (α - t) - phi (α + t)) =
      (2 * t * (2 * gaussC * Real.exp (-(t ^ 2) / 2) * radInt α t)) /
        (2 * gaussC * Real.exp (-(α ^ 2 + t ^ 2) / 2) * Real.sinh (α * t)) := by
    rw [one_sub_xFn_eq_radInt hα.le, xFn_deriv_eq_sinh]
  rw [hstep1]
  have hcancel : 2 * gaussC * Real.exp (-(α ^ 2 + t ^ 2) / 2) ≠ 0 := by
    have hg : gaussC ≠ 0 := by
      unfold gaussC
      exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    positivity
  have hexp : Real.exp (-(α ^ 2 + t ^ 2) / 2) =
      Real.exp (-(α ^ 2) / 2) * Real.exp (-(t ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsinh : Real.sinh (α * t) = t * coshInt α t := by
    rw [← t_mul_coshInt α t]
  rw [hexp, hsinh, ratioC]
  have hgne : gaussC ≠ 0 := by
    unfold gaussC
    exact inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hαexp : Real.exp (-(α ^ 2 / 2)) * Real.exp (α ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have : -(α ^ 2 / 2) + α ^ 2 / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  field_simp [hcancel, ht.ne', Real.exp_ne_zero, hcoshpos.ne', hgne]
  rw [mul_assoc, hαexp, mul_one]

lemma cosh_order_diff (t1 t2 u v : ℝ) :
    Real.cosh (t2 * u) * Real.cosh (t1 * v) -
        Real.cosh (t1 * u) * Real.cosh (t2 * v) =
      Real.sinh (((t2 + t1) * (u + v)) / 2) *
          Real.sinh (((t2 - t1) * (u - v)) / 2) +
        Real.sinh (((t2 - t1) * (u + v)) / 2) *
          Real.sinh (((t2 + t1) * (u - v)) / 2) := by
  let A := ((t2 + t1) * (u + v)) / 2
  let B := ((t2 - t1) * (u - v)) / 2
  let C := ((t2 - t1) * (u + v)) / 2
  let D := ((t2 + t1) * (u - v)) / 2
  have h1 : t2 * u + t1 * v = A + B := by simp [A, B]; ring
  have h2 : t1 * u + t2 * v = A - B := by simp [A, B]; ring
  have h3 : t2 * u - t1 * v = C + D := by simp [C, D]; ring
  have h4 : t2 * v - t1 * u = C - D := by simp [C, D]; ring
  have hprod1 : Real.cosh (t2 * u) * Real.cosh (t1 * v)
      = (Real.cosh (t2 * u + t1 * v) + Real.cosh (t2 * u - t1 * v)) / 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  have hprod2 : Real.cosh (t1 * u) * Real.cosh (t2 * v)
      = (Real.cosh (t1 * u + t2 * v) + Real.cosh (t1 * u - t2 * v)) / 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  have hcoshflip : Real.cosh (t1 * u - t2 * v) = Real.cosh (t2 * v - t1 * u) := by
    have : t1 * u - t2 * v = -(t2 * v - t1 * u) := by ring
    rw [this, Real.cosh_neg]
  rw [hcoshflip] at hprod2
  rw [hprod1, hprod2, h1, h2, h3, h4]
  have hsum1 : Real.cosh (A + B) - Real.cosh (A - B) = 2 * Real.sinh A * Real.sinh B := by
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  have hsum2 : Real.cosh (C + D) - Real.cosh (C - D) = 2 * Real.sinh C * Real.sinh D := by
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  linarith

lemma cosh_order_diff_nonneg {t1 t2 u v : ℝ}
    (ht1 : 0 ≤ t1) (ht12 : t1 ≤ t2) (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ Real.cosh (t2 * u) * Real.cosh (t1 * v) -
        Real.cosh (t1 * u) * Real.cosh (t2 * v) := by
  rw [cosh_order_diff]
  have ht2 : 0 ≤ t2 := le_trans ht1 ht12
  have hu : 0 ≤ u := le_trans hv hvu
  have htu : 0 ≤ t2 + t1 := by linarith
  have huv' : 0 ≤ u + v := by linarith
  have hA : 0 ≤ ((t2 + t1) * (u + v)) / 2 := by
    exact div_nonneg (mul_nonneg htu huv') (by norm_num)
  have hB : 0 ≤ ((t2 - t1) * (u - v)) / 2 := by
    have : 0 ≤ t2 - t1 := sub_nonneg.mpr ht12
    have : 0 ≤ u - v := sub_nonneg.mpr hvu
    exact div_nonneg (mul_nonneg ‹0 ≤ t2 - t1› ‹0 ≤ u - v›) (by norm_num)
  have hdiff : 0 ≤ t2 - t1 := sub_nonneg.mpr ht12
  have hC : 0 ≤ ((t2 - t1) * (u + v)) / 2 := by
    exact div_nonneg (mul_nonneg hdiff huv') (by norm_num)
  have hD : 0 ≤ ((t2 + t1) * (u - v)) / 2 := by
    have hdt : 0 ≤ u - v := sub_nonneg.mpr hvu
    exact div_nonneg (mul_nonneg htu hdt) (by norm_num)
  exact add_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr hA) (Real.sinh_nonneg_iff.mpr hB))
    (mul_nonneg (Real.sinh_nonneg_iff.mpr hC) (Real.sinh_nonneg_iff.mpr hD))

lemma cosh_order_diff_pos {t1 t2 u v : ℝ}
    (ht1 : 0 ≤ t1) (ht12 : t1 < t2) (hv : 0 ≤ v) (hvu : v < u) :
    0 < Real.cosh (t2 * u) * Real.cosh (t1 * v) -
        Real.cosh (t1 * u) * Real.cosh (t2 * v) := by
  rw [cosh_order_diff]
  have hu : 0 < u := lt_of_le_of_lt hv hvu
  have hs : 0 < u + v := by linarith
  have hd : 0 < u - v := sub_pos.mpr hvu
  have hA : 0 < ((t2 + t1) * (u + v)) / 2 := by
    have hsum : 0 < t2 + t1 := by linarith
    exact div_pos (mul_pos hsum hs) (by norm_num)
  have hB : 0 < ((t2 - t1) * (u - v)) / 2 := by
    have : 0 < t2 - t1 := sub_pos.mpr ht12
    exact div_pos (mul_pos ‹0 < t2 - t1› hd) (by norm_num)
  have hC : 0 < ((t2 - t1) * (u + v)) / 2 := by
    have : 0 < t2 - t1 := sub_pos.mpr ht12
    exact div_pos (mul_pos ‹0 < t2 - t1› hs) (by norm_num)
  have hD : 0 < ((t2 + t1) * (u - v)) / 2 := by
    have hsum : 0 < t2 + t1 := by linarith
    exact div_pos (mul_pos hsum hd) (by norm_num)
  have h1 : 0 < Real.sinh (((t2 + t1) * (u + v)) / 2) := Real.sinh_pos_iff.mpr hA
  have h2 : 0 < Real.sinh (((t2 - t1) * (u - v)) / 2) := Real.sinh_pos_iff.mpr hB
  have h3 : 0 < Real.sinh (((t2 - t1) * (u + v)) / 2) := Real.sinh_pos_iff.mpr hC
  have h4 : 0 < Real.sinh (((t2 + t1) * (u - v)) / 2) := Real.sinh_pos_iff.mpr hD
  positivity

lemma radKernel_strictAntiOn : StrictAntiOn radKernel (Set.Ici 0) := by
  intro u hu v hv huv
  unfold radKernel
  apply Real.exp_lt_exp.mpr
  have hu0 : 0 ≤ u := hu
  have hv0 : 0 ≤ v := hv
  have hsq : u ^ 2 < v ^ 2 := by nlinarith
  linarith

lemma radKernel_le_of_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ v) :
    radKernel v ≤ radKernel u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact (radKernel_strictAntiOn hu hv hlt).le

lemma setIntegral_rect_prod_mul_cont {f g : ℝ → ℝ} {α : ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ z in (Set.Ioc (0 : ℝ) α ×ˢ Set.Ioc (0 : ℝ) α),
        f z.1 * g z.2 ∂(volume.prod volume)) =
      (∫ u in Set.Ioc (0 : ℝ) α, f u) * ∫ v in Set.Ioc (0 : ℝ) α, g v := by
  simpa using (MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume)
    (f := f) (g := g) (s := Set.Ioc (0 : ℝ) α) (t := Set.Ioc (0 : ℝ) α))

lemma continuous_rect_radKernel_first (t : ℝ) :
    Continuous (fun z : ℝ × ℝ => radKernel z.1 * Real.cosh (t * z.1)) := by
  exact (continuous_radKernel.comp continuous_fst).mul
    ((continuous_cosh_kernel t).comp continuous_fst)

lemma continuous_rect_cosh_first (t : ℝ) :
    Continuous (fun z : ℝ × ℝ => Real.cosh (t * z.1)) :=
  (continuous_cosh_kernel t).comp continuous_fst

lemma continuous_rect_cosh_second (t : ℝ) :
    Continuous (fun z : ℝ × ℝ => Real.cosh (t * z.2)) :=
  (continuous_cosh_kernel t).comp continuous_snd

lemma integrableOn_rect_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) (α : ℝ) :
    IntegrableOn f (Set.Ioc (0 : ℝ) α ×ˢ Set.Ioc (0 : ℝ) α) (volume.prod volume) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α) :=
    isCompact_Icc.prod isCompact_Icc
  have hmono : Set.Ioc (0 : ℝ) α ×ˢ Set.Ioc (0 : ℝ) α ⊆
      Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set hmono

lemma ratioC_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (ratioC α) (Set.Ici 0) := by
  intro t1 ht1 t2 ht2 ht12
  have ht1' : 0 ≤ t1 := ht1
  have ht12' : t1 < t2 := ht12
  have ht2' : 0 ≤ t2 := le_trans ht1' ht12'.le
  let s : Set ℝ := Set.Ioc (0 : ℝ) α
  let C : ℝ → ℝ → ℝ := fun u v =>
    Real.cosh (t1 * u) * Real.cosh (t2 * v) -
      Real.cosh (t2 * u) * Real.cosh (t1 * v)
  let F : ℝ × ℝ → ℝ := fun z => radKernel z.1 * C z.1 z.2
  let J : ℝ × ℝ → ℝ := fun z => (radKernel z.1 - radKernel z.2) * C z.1 z.2
  have hcontC : Continuous (fun z : ℝ × ℝ => C z.1 z.2) := by
    unfold C
    exact (((continuous_cosh_kernel t1).comp continuous_fst).mul
      ((continuous_cosh_kernel t2).comp continuous_snd)).sub
      (((continuous_cosh_kernel t2).comp continuous_fst).mul
      ((continuous_cosh_kernel t1).comp continuous_snd))
  have hcontF : Continuous F := by
    unfold F
    exact (continuous_radKernel.comp continuous_fst).mul hcontC
  have hcontJ : Continuous J := by
    unfold J
    exact ((continuous_radKernel.comp continuous_fst).sub
      (continuous_radKernel.comp continuous_snd)).mul hcontC
  have hprod1 : (∫ z in (s ×ˢ s), radKernel z.1 * C z.1 z.2 ∂(volume.prod volume)) =
      radInt α t1 * coshInt α t2 - radInt α t2 * coshInt α t1 := by
    have hA : (∫ z in (s ×ˢ s),
        (radKernel z.1 * Real.cosh (t1 * z.1)) * Real.cosh (t2 * z.2)
          ∂(volume.prod volume)) = radInt α t1 * coshInt α t2 := by
      rw [setIntegral_rect_prod_mul_cont
        (f := fun u => radKernel u * Real.cosh (t1 * u))
        (g := fun v => Real.cosh (t2 * v))
        (continuous_radKernel.mul (continuous_cosh_kernel t1))
        (continuous_cosh_kernel t2)]
      have hr : (∫ u in s, radKernel u * Real.cosh (t1 * u)) = radInt α t1 := by
        unfold radInt
        exact (intervalIntegral.integral_of_le hα.le).symm
      have hc : (∫ v in s, Real.cosh (t2 * v)) = coshInt α t2 := by
        unfold coshInt
        exact (intervalIntegral.integral_of_le hα.le).symm
      rw [hr, hc]
    have hB : (∫ z in (s ×ˢ s),
        (radKernel z.1 * Real.cosh (t2 * z.1)) * Real.cosh (t1 * z.2)
          ∂(volume.prod volume)) = radInt α t2 * coshInt α t1 := by
      rw [setIntegral_rect_prod_mul_cont
        (f := fun u => radKernel u * Real.cosh (t2 * u))
        (g := fun v => Real.cosh (t1 * v))
        (continuous_radKernel.mul (continuous_cosh_kernel t2))
        (continuous_cosh_kernel t1)]
      have hr : (∫ u in s, radKernel u * Real.cosh (t2 * u)) = radInt α t2 := by
        unfold radInt
        exact (intervalIntegral.integral_of_le hα.le).symm
      have hc : (∫ v in s, Real.cosh (t1 * v)) = coshInt α t1 := by
        unfold coshInt
        exact (intervalIntegral.integral_of_le hα.le).symm
      rw [hr, hc]
    have hsub : (∫ z in (s ×ˢ s), radKernel z.1 * C z.1 z.2 ∂(volume.prod volume)) =
        (∫ z in (s ×ˢ s),
          (radKernel z.1 * Real.cosh (t1 * z.1)) * Real.cosh (t2 * z.2)
            ∂(volume.prod volume)) -
        (∫ z in (s ×ˢ s),
          (radKernel z.1 * Real.cosh (t2 * z.1)) * Real.cosh (t1 * z.2)
            ∂(volume.prod volume)) := by
      let f1 : ℝ × ℝ → ℝ := fun z =>
        (radKernel z.1 * Real.cosh (t1 * z.1)) * Real.cosh (t2 * z.2)
      let f2 : ℝ × ℝ → ℝ := fun z =>
        (radKernel z.1 * Real.cosh (t2 * z.1)) * Real.cosh (t1 * z.2)
      have hf1 : IntegrableOn f1 (s ×ˢ s) (volume.prod volume) :=
        integrableOn_rect_continuous (by
          unfold f1
          exact ((continuous_radKernel.comp continuous_fst).mul
            ((continuous_cosh_kernel t1).comp continuous_fst)).mul
            ((continuous_cosh_kernel t2).comp continuous_snd)) α
      have hf2 : IntegrableOn f2 (s ×ˢ s) (volume.prod volume) :=
        integrableOn_rect_continuous (by
          unfold f2
          exact ((continuous_radKernel.comp continuous_fst).mul
            ((continuous_cosh_kernel t2).comp continuous_fst)).mul
            ((continuous_cosh_kernel t1).comp continuous_snd)) α
      rw [← MeasureTheory.integral_sub hf1 hf2]
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      intro z hz
      unfold f1 f2 C
      ring
    rw [hsub, hA, hB]
  have hswapF : (∫ z in (s ×ˢ s), F z ∂(volume.prod volume)) =
      ∫ z in (s ×ˢ s), F z.swap ∂(volume.prod volume) := by
    exact (setIntegral_prod_swap (μ := volume) (ν := volume) s s F).symm
  have hFint : IntegrableOn F (s ×ˢ s) (volume.prod volume) :=
    integrableOn_rect_continuous hcontF α
  have hFswap : IntegrableOn (fun z : ℝ × ℝ => F z.swap) (s ×ˢ s) (volume.prod volume) := by
    have : (fun z : ℝ × ℝ => F z.swap) = F ∘ Prod.swap := rfl
    rw [this]
    exact hFint.swap
  have hsum : (∫ z in (s ×ˢ s), (F z + F z.swap) ∂(volume.prod volume)) =
      2 * ∫ z in (s ×ˢ s), F z ∂(volume.prod volume) := by
    rw [MeasureTheory.integral_add hFint hFswap, ← hswapF]
    ring
  have hJ : ∀ z ∈ s ×ˢ s, F z + F z.swap = J z := by
    intro z hz
    unfold F J C
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have hJint : (∫ z in (s ×ˢ s), J z ∂(volume.prod volume)) =
      2 * ∫ z in (s ×ˢ s), F z ∂(volume.prod volume) := by
    calc
      (∫ z in (s ×ˢ s), J z ∂(volume.prod volume)) =
          ∫ z in (s ×ˢ s), (F z + F z.swap) ∂(volume.prod volume) := by
        apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
        intro z hz
        exact (hJ z hz).symm
      _ = 2 * ∫ z in (s ×ˢ s), F z ∂(volume.prod volume) := hsum
  have hJnonneg : ∀ z ∈ s ×ˢ s, 0 ≤ J z := by
    intro z hz
    rcases hz with ⟨hu_s, hv_s⟩
    have hu0 : 0 < z.1 := hu_s.1
    have hv0 : 0 < z.2 := hv_s.1
    have hu0' : 0 ≤ z.1 := hu0.le
    have hv0' : 0 ≤ z.2 := hv0.le
    unfold J C
    by_cases huv : z.2 ≤ z.1
    · have hw : radKernel z.1 - radKernel z.2 ≤ 0 :=
        sub_nonpos.mpr (radKernel_le_of_le hv0' hu0' huv)
      have hD : 0 ≤ Real.cosh (t2 * z.1) * Real.cosh (t1 * z.2) -
          Real.cosh (t1 * z.1) * Real.cosh (t2 * z.2) :=
        cosh_order_diff_nonneg ht1' ht12'.le hv0' huv
      have hC : Real.cosh (t1 * z.1) * Real.cosh (t2 * z.2) -
          Real.cosh (t2 * z.1) * Real.cosh (t1 * z.2) ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos hw hC
    · push_neg at huv
      have hw : 0 ≤ radKernel z.1 - radKernel z.2 :=
        sub_nonneg.mpr (radKernel_le_of_le hu0' hv0' huv.le)
      have hD : 0 ≤ Real.cosh (t2 * z.2) * Real.cosh (t1 * z.1) -
          Real.cosh (t1 * z.2) * Real.cosh (t2 * z.1) :=
        cosh_order_diff_nonneg ht1' ht12'.le hu0' huv.le
      have hC : 0 ≤ Real.cosh (t1 * z.1) * Real.cosh (t2 * z.2) -
          Real.cosh (t2 * z.1) * Real.cosh (t1 * z.2) := by
        rw [show Real.cosh (t1 * z.1) * Real.cosh (t2 * z.2) -
            Real.cosh (t2 * z.1) * Real.cosh (t1 * z.2) =
            Real.cosh (t2 * z.2) * Real.cosh (t1 * z.1) -
            Real.cosh (t1 * z.2) * Real.cosh (t2 * z.1) by ring]
        exact hD
      exact mul_nonneg hw hC
  have hJint_pos : 0 < ∫ z in (s ×ˢ s), J z ∂(volume.prod volume) := by
    have hJint_on : IntegrableOn J (s ×ˢ s) (volume.prod volume) :=
      integrableOn_rect_continuous hcontJ α
    have hnonneg_ae : 0 ≤ᵐ[(volume.prod volume).restrict (s ×ˢ s)] J := by
      rw [EventuallyLE, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      filter_upwards with z hz
      exact hJnonneg z hz
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg_ae hJint_on]
    let z0 : ℝ × ℝ := (α / 2, α / 4)
    have hz0_pos : 0 < J z0 := by
      unfold J C
      have hw : radKernel (α / 2) - radKernel (α / 4) < 0 := by
        have hlt : α / 2 > α / 4 := by linarith
        have hqpos : 0 ≤ α / 4 := by linarith
        have hhpos : 0 ≤ α / 2 := by linarith
        have hk : radKernel (α / 2) < radKernel (α / 4) :=
          radKernel_strictAntiOn hqpos hhpos hlt
        linarith
      have hD : 0 < Real.cosh (t2 * (α / 2)) * Real.cosh (t1 * (α / 4)) -
          Real.cosh (t1 * (α / 2)) * Real.cosh (t2 * (α / 4)) :=
        cosh_order_diff_pos ht1' ht12' (by linarith) (by linarith)
      have hC : Real.cosh (t1 * (α / 2)) * Real.cosh (t2 * (α / 4)) -
          Real.cosh (t2 * (α / 2)) * Real.cosh (t1 * (α / 4)) < 0 := by linarith
      exact mul_pos_of_neg_of_neg hw hC
    have hz0_support : z0 ∈ Function.support J := hz0_pos.ne'
    have hopen : IsOpen (Function.support J) := hcontJ.isOpen_support
    rcases Metric.isOpen_iff.mp hopen z0 hz0_support with ⟨ε, hεpos, hεsub⟩
    let r : ℝ := min ε (α / 8)
    have hrpos : 0 < r := lt_min hεpos (by linarith)
    have hball_supp : Metric.ball z0 r ⊆ Function.support J := by
      intro z hz
      apply hεsub
      rw [Metric.mem_ball] at hz ⊢
      exact lt_of_lt_of_le hz (min_le_left _ _)
    have hball_rect : Metric.ball z0 r ⊆ s ×ˢ s := by
      intro z hz
      rw [Metric.mem_ball] at hz
      rw [Prod.dist_eq, max_lt_iff] at hz
      have hdist1 : dist z.1 (α / 2) < r := hz.1
      have hdist2 : dist z.2 (α / 4) < r := hz.2
      have hr8 : r ≤ α / 8 := min_le_right _ _
      rw [Real.dist_eq] at hdist1 hdist2
      have hlo1 := (abs_lt.mp hdist1).1
      have hhi1 := (abs_lt.mp hdist1).2
      have hlo2 := (abs_lt.mp hdist2).1
      have hhi2 := (abs_lt.mp hdist2).2
      constructor
      · constructor
        · linarith
        · linarith
      · constructor
        · linarith
        · linarith
    have hball_sub : Metric.ball z0 r ⊆ Function.support J ∩ (s ×ˢ s) :=
      Set.subset_inter hball_supp hball_rect
    have hmeas_pos : 0 < (volume.prod volume) (Function.support J ∩ (s ×ˢ s)) :=
      (Metric.measure_ball_pos (volume.prod volume) z0 hrpos).trans_le (measure_mono hball_sub)
    exact hmeas_pos
  have hFpos : 0 < ∫ z in (s ×ˢ s), F z ∂(volume.prod volume) := by
    have := hJint_pos
    rw [hJint] at this
    linarith
  have hdiff_pos : 0 < radInt α t1 * coshInt α t2 - radInt α t2 * coshInt α t1 := by
    have hprod1' : (∫ z in (s ×ˢ s), F z ∂(volume.prod volume)) =
        radInt α t1 * coshInt α t2 - radInt α t2 * coshInt α t1 := hprod1
    rw [← hprod1']
    exact hFpos
  have hd1 : 0 < coshInt α t1 := coshInt_pos hα t1
  have hd2 : 0 < coshInt α t2 := coshInt_pos hα t2
  unfold ratioC
  rw [div_lt_div_iff₀ hd2 hd1]
  linarith

/-! ### Lemma C.1: strict concavity of the parametric envelope -/

lemma xFn_continuous (α : ℝ) : Continuous (fun t : ℝ => xFn α t) := by
  unfold xFn
  exact (continuous_Phi.comp (continuous_id.sub continuous_const)).add
    (continuous_Phi.comp (continuous_const.sub continuous_id))

def xRange (α : ℝ) : Set ℝ := Set.Ioo (2 * Phi (-α)) 1

def xInv (α x : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ x ≤ xFn α t}

def yOfX (α x : ℝ) : ℝ := yFn α (xInv α x)

lemma xInv_set_bddBelow (α x : ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ x ≤ xFn α t} := by
  refine ⟨0, ?_⟩
  intro t ht
  exact ht.1

lemma xInv_set_nonempty {α x : ℝ} (hα : 0 < α) (hx : x ∈ xRange α) :
    ({t : ℝ | 0 ≤ t ∧ x ≤ xFn α t}).Nonempty := by
  have hx1 : x < 1 := hx.2
  have hlim : ∀ᶠ t in atTop, x < xFn α t :=
    (xFn_tendsto_atTop (α := α)).eventually (Ioi_mem_nhds hx1)
  rcases (Filter.eventually_atTop.mp hlim) with ⟨T, hT⟩
  refine ⟨max T 0, ?_, le_of_lt (hT (max T 0) (le_max_left _ _))⟩
  exact le_max_right _ _

lemma xInv_set_closed (α x : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ x ≤ xFn α t} := by
  have hset : {t : ℝ | 0 ≤ t ∧ x ≤ xFn α t} = Set.Ici 0 ∩ (fun t => xFn α t) ⁻¹' Set.Ici x := by
    ext t
    simp [and_comm]
  rw [hset]
  exact isClosed_Ici.inter (IsClosed.preimage (xFn_continuous α) isClosed_Ici)

lemma xInv_nonneg {α x : ℝ} (hα : 0 < α) (hx : x ∈ xRange α) :
    0 ≤ xInv α x := by
  unfold xInv
  exact (IsClosed.csInf_mem (xInv_set_closed α x) (xInv_set_nonempty hα hx)
    (xInv_set_bddBelow α x)).1

lemma xInv_le_of_mem (α x : ℝ) {t : ℝ} (ht : 0 ≤ t ∧ x ≤ xFn α t) :
    xInv α x ≤ t := by
  unfold xInv
  exact csInf_le (xInv_set_bddBelow α x) ht

lemma xFn_xInv {α x : ℝ} (hα : 0 < α) (hx : x ∈ xRange α) :
    xFn α (xInv α x) = x := by
  have hne := xInv_set_nonempty hα hx
  have hbdd := xInv_set_bddBelow α x
  have ht_mem : xInv α x ∈ {t : ℝ | 0 ≤ t ∧ x ≤ xFn α t} := by
    unfold xInv
    exact IsClosed.csInf_mem (xInv_set_closed α x) hne hbdd
  have hnonneg : 0 ≤ xInv α x := ht_mem.1
  have hge : x ≤ xFn α (xInv α x) := ht_mem.2
  apply le_antisymm (show xFn α (xInv α x) ≤ x from ?_) hge
  by_contra hlt
  push_neg at hlt
  have htpos : 0 < xInv α x := by
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · rw [← h0] at hlt
      have hx0 : xFn α 0 = 2 * Phi (-α) := xFn_zero α
      linarith [hx.1]
    · exact hpos
  have hcont : ContinuousOn (fun t : ℝ => xFn α t) (Set.Icc 0 (xInv α x)) :=
    (xFn_continuous α).continuousOn
  have hmem : x ∈ Set.Ioo (xFn α 0) (xFn α (xInv α x)) := by
    constructor
    · simpa [xFn_zero α] using hx.1
    · exact hlt
  have hIVT := intermediate_value_Ioo (show (0 : ℝ) ≤ xInv α x from hnonneg) hcont hmem
  rcases hIVT with ⟨t, ht, hft⟩
  have htS : t ∈ {t : ℝ | 0 ≤ t ∧ x ≤ xFn α t} := ⟨le_of_lt ht.1, le_of_eq hft.symm⟩
  have hle : xInv α x ≤ t := xInv_le_of_mem α x htS
  linarith [ht.2]

lemma xInv_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (xInv α) (xRange α) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ xInv α x := xInv_nonneg hα hx
  have hy0 : 0 ≤ xInv α y := xInv_nonneg hα hy
  have hxeq : xFn α (xInv α x) = x := xFn_xInv hα hx
  have hyeq : xFn α (xInv α y) = y := xFn_xInv hα hy
  have hlt := (xFn_strictMonoOn hα).lt_iff_lt hx0 hy0
  exact hlt.mp (by simpa [hxeq, hyeq] using hxy)

lemma xInv_continuousOn {α : ℝ} (hα : 0 < α) :
    ContinuousOn (xInv α) (xRange α) := by
  intro x0 hx0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let t0 := xInv α x0
  have ht0eq : xFn α t0 = x0 := xFn_xInv hα hx0
  have ht0_nonneg : 0 ≤ t0 := xInv_nonneg hα hx0
  have ht0_pos : 0 < t0 := by
    rcases lt_or_eq_of_le ht0_nonneg with hpos | h0
    · exact hpos
    · rw [← h0] at ht0eq
      rw [xFn_zero] at ht0eq
      linarith [hx0.1]
  let r : ℝ := min (ε / 2) (t0 / 2)
  have hrpos : 0 < r := lt_min (by linarith) (by linarith)
  let tlo : ℝ := t0 - r
  let thi : ℝ := t0 + r
  have htlo_nonneg : 0 ≤ tlo := by
    have hrle : r ≤ t0 / 2 := min_le_right _ _
    dsimp [tlo]
    linarith
  have htlo_lt : tlo < t0 := by dsimp [tlo]; linarith
  have ht0_lt_thi : t0 < thi := by dsimp [thi]; linarith
  have hthi_nonneg : 0 ≤ thi := le_of_lt (by dsimp [thi]; linarith)
  have hmono := xFn_strictMonoOn hα
  have hflo : xFn α tlo < x0 := by
    rw [← ht0eq]
    exact hmono htlo_nonneg ht0_nonneg htlo_lt
  have hfhi : x0 < xFn α thi := by
    rw [← ht0eq]
    exact hmono ht0_nonneg hthi_nonneg ht0_lt_thi
  let δ : ℝ := min (x0 - xFn α tlo) (xFn α thi - x0)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδpos, ?_⟩
  intro y hy hyδ
  have hy1 : y < 1 := hy.2
  have hy_low : xFn α tlo < y := by
    have hmin : δ ≤ x0 - xFn α tlo := min_le_left _ _
    have hyx : |y - x0| < δ := by simpa [Real.dist_eq] using hyδ
    have hygt : y - x0 > -δ := (abs_lt.mp hyx).1
    linarith
  have hy_high : y < xFn α thi := by
    have hmin : δ ≤ xFn α thi - x0 := min_le_right _ _
    have hyx : |y - x0| < δ := by simpa [Real.dist_eq] using hyδ
    have hylt : y - x0 < δ := (abs_lt.mp hyx).2
    linarith
  have hty0 : 0 ≤ xInv α y := xInv_nonneg hα hy
  have htyeq : xFn α (xInv α y) = y := xFn_xInv hα hy
  have htylo : tlo < xInv α y := by
    by_contra hnot
    have hle : xInv α y ≤ tlo := le_of_not_gt hnot
    have hf := (hmono.le_iff_le hty0 htlo_nonneg).mpr hle
    rw [htyeq] at hf
    linarith
  have htys : xInv α y < thi := by
    by_contra hnot
    have hle : thi ≤ xInv α y := le_of_not_gt hnot
    have hf := (hmono.le_iff_le hthi_nonneg hty0).mpr hle
    rw [htyeq] at hf
    linarith
  have hdist : dist (xInv α y) (xInv α x0) < ε := by
    rw [Real.dist_eq]
    have h1 : -ε < xInv α y - t0 := by
      have hrle : r ≤ ε / 2 := min_le_left _ _
      dsimp [tlo] at htylo
      linarith
    have h2 : xInv α y - t0 < ε := by
      have hrle : r ≤ ε / 2 := min_le_left _ _
      dsimp [thi] at htys
      linarith
    exact abs_lt.mpr ⟨h1, h2⟩
  exact hdist

lemma xInv_hasDerivAt {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : x ∈ xRange α) :
    HasDerivAt (xInv α) (phi (α - xInv α x) - phi (α + xInv α x))⁻¹ x := by
  let t0 := xInv α x
  have ht0eq : xFn α t0 = x := xFn_xInv hα hx
  have ht0_nonneg : 0 ≤ t0 := xInv_nonneg hα hx
  have ht0_pos : 0 < t0 := by
    rcases lt_or_eq_of_le ht0_nonneg with hpos | h0
    · exact hpos
    · rw [← h0] at ht0eq
      rw [xFn_zero] at ht0eq
      linarith [hx.1]
  have hcont : ContinuousAt (xInv α) x :=
    (xInv_continuousOn hα).continuousAt (Ioo_mem_nhds hx.1 hx.2)
  have hf : HasDerivAt (fun s : ℝ => xFn α s)
      (phi (α - t0) - phi (α + t0)) t0 := xFn_hasDerivAt α t0
  have hfne : phi (α - t0) - phi (α + t0) ≠ 0 :=
    (xFn_hasDerivAt_pos hα ht0_pos).2.ne'
  have hfg : ∀ᶠ y in nhds x, (fun s : ℝ => xFn α s) ((fun z => xInv α z) y) = y := by
    have hopen : Set.Ioo (2 * Phi (-α)) 1 ∈ nhds x := Ioo_mem_nhds hx.1 hx.2
    filter_upwards [hopen] with y hy
    exact xFn_xInv hα hy
  simpa [t0] using HasDerivAt.of_local_left_inverse hcont hf hfne hfg

lemma continuous_yFn {α : ℝ} (hα : 0 < α) : Continuous (fun t : ℝ => yFn α t) :=
  continuous_iff_continuousAt.mpr fun t => (yFn_hasDerivAt (α := α) hα).continuousAt

lemma yOfX_continuousOn {α : ℝ} (hα : 0 < α) :
    ContinuousOn (yOfX α) (xRange α) := by
  unfold yOfX
  exact (continuous_yFn hα).comp_continuousOn (xInv_continuousOn hα)

lemma xInv_pos_of_mem {α x : ℝ} (hα : 0 < α) (hx : x ∈ xRange α) :
    0 < xInv α x := by
  have ht_nonneg := xInv_nonneg hα hx
  have ht_eq := xFn_xInv hα hx
  rcases lt_or_eq_of_le ht_nonneg with hpos | h0
  · exact hpos
  · rw [← h0] at ht_eq
    rw [xFn_zero] at ht_eq
    linarith [hx.1]

lemma deriv_yOfX_eq {α x : ℝ} (hα : 0 < α) (hx : x ∈ xRange α) :
    deriv (yOfX α) x =
      (2 * xInv α x * (1 - xFn α (xInv α x))) /
        (phi (α - xInv α x) - phi (α + xInv α x)) := by
  have htpos := xInv_pos_of_mem hα hx
  have hcomp : HasDerivAt (yOfX α)
      ((2 * xInv α x * (1 - xFn α (xInv α x))) *
        (phi (α - xInv α x) - phi (α + xInv α x))⁻¹) x := by
    have hinner : HasDerivAt (xInv α) (phi (α - xInv α x) - phi (α + xInv α x))⁻¹ x :=
      xInv_hasDerivAt hα hx
    exact (yFn_hasDerivAt (α := α) hα (t := xInv α x)).comp x hinner
  rw [hcomp.deriv, div_eq_mul_inv]

lemma deriv_yOfX_eq_ratio {α x : ℝ} (hα : 0 < α) (hx : x ∈ xRange α) :
    deriv (yOfX α) x =
      2 * Real.exp (α ^ 2 / 2) * ratioC α (xInv α x) := by
  rw [deriv_yOfX_eq hα hx]
  have htpos := xInv_pos_of_mem hα hx
  have hxeq := xFn_xInv hα hx
  simpa [hxeq] using ratio_eq_slope hα htpos

lemma deriv_yOfX_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (deriv (yOfX α)) (xRange α) := by
  intro x hx y hy hxy
  have htx : xInv α x < xInv α y := xInv_strictMonoOn hα hx hy hxy
  have ht0 : 0 ≤ xInv α x := xInv_nonneg hα hx
  have ht1 : 0 ≤ xInv α y := xInv_nonneg hα hy
  have hratio : ratioC α (xInv α y) < ratioC α (xInv α x) :=
    ratioC_strictAntiOn hα ht0 ht1 htx
  have hpos : 0 < 2 * Real.exp (α ^ 2 / 2) := by positivity
  rw [deriv_yOfX_eq_ratio hα hx, deriv_yOfX_eq_ratio hα hy]
  exact mul_lt_mul_of_pos_left hratio hpos

lemma lemma_C1_strictConcaveOn {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (xRange α) (yOfX α) := by
  have hconv : Convex ℝ (xRange α) := convex_Ioo _ _
  have hcont : ContinuousOn (yOfX α) (xRange α) := yOfX_continuousOn hα
  have hinterior : interior (xRange α) = xRange α := interior_Ioo
  apply StrictAntiOn.strictConcaveOn_of_deriv hconv hcont
  rw [hinterior]
  exact deriv_yOfX_strictAntiOn hα

end
end LassoFDR
