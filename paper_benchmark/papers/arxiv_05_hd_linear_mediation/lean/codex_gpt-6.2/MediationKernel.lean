import MediationLimits

open Filter Set
open scoped Topology Real BigOperators

noncomputable section
namespace Mediation

/-- The positive root in (A.2) solves the MP fixed-point equation (A.1). -/
lemma f1_fixed_point {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) :
    c*κ*(f1 κ c)^2 + (1-c+κ)*f1 κ c = 1 := by
  let a := 1-c+κ
  let s := Real.sqrt (a^2+4*c*κ)
  have hs : s^2 = a^2+4*c*κ := Real.sq_sqrt (by positivity)
  have h : 2*c*κ*f1 κ c = -a+s := by
    unfold f1 a s
    field_simp
    rfl
  have hh : (2*c*κ*f1 κ c+a)^2 = a^2+4*c*κ := by
    rw [h]
    nlinarith only [hs]
  have hmul : (4*c*κ)*(c*κ*(f1 κ c)^2 + a*f1 κ c - 1) = 0 := by
    nlinarith only [hh]
  have he := (mul_eq_zero.mp hmul).resolve_left (by positivity)
  change c*κ*(f1 κ c)^2+(1-c+κ)*f1 κ c = 1
  linarith

lemma f1_unique_positive {κ c x : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (hx : 0 < x) (he : c*κ*x^2+(1-c+κ)*x = 1) : x = f1 κ c := by
  have hh := f1_fixed_point hk hc
  have hmul : (x-f1 κ c)*(c*κ*(x+f1 κ c)+(1-c+κ)) = 0 := by
    nlinarith only [he,hh]
  have hpos : 0 < c*κ*x+1-c+κ := by
    have hprod : x*(c*κ*x+1-c+κ) = 1 := by nlinarith only [he]
    exact (mul_pos_iff_of_pos_left hx).mp (by rw [hprod]; norm_num)
  have hp : 0 < c*κ*(x+f1 κ c)+(1-c+κ) := by
    nlinarith only [hpos, mul_pos (mul_pos hc hk) (f1_pos hk hc)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hp.ne')

/-- Identification (D.6) of the limit of the finite system in [64] with
    the positive solution of the Marcenko--Pastur equation. -/
lemma finite_limit_center_eq {κ c g : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (hg : 0 < g) (h : κ*g = (1+c/(κ*(1+g)))⁻¹) :
    (κ*(1+g))⁻¹ = f1 κ c := by
  let u := κ*(1+g)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < 1+c/u := by positivity
  have hh : (u-κ)*(1+c/u)=1 := by
    rw [show u-κ = κ*g by unfold u; ring, show κ*g = (1+c/u)⁻¹ from h,
      inv_mul_cancel₀ hv.ne']
  have hh' : (u-κ)*(u+c)=u := by
    field_simp at hh
    exact hh
  apply f1_unique_positive hk hc (inv_pos.mpr hu)
  change c*κ*(u⁻¹)^2+(1-c+κ)*u⁻¹ = 1
  field_simp
  nlinarith only [hh']

/-- Companion transform identity used in (D.8). -/
lemma g2_companion {z c : ℝ} (hz : z < 0) (hc : 0 < c) :
    g2 z c = -(1-c)/z + c*f1 (-z) c := by
  have hk : 0 < -z := by linarith
  have hf := f1_fixed_point hk hc
  have hfn : f1 (-z) c ≠ 0 := (f1_pos hk hc).ne'
  unfold g2
  field_simp [hz.ne, hfn]
  nlinarith only [hf]

def companion (z c : ℝ) : ℝ := -(1-c)/z + c*f1 (-z) c

def h2 (z c : ℝ) : ℝ :=
  (c*(deriv (fun x => g2 x c) z)^2 *
    (deriv (fun x => companion x c) z * g2 z c - companion z c * deriv (fun x => g2 x c) z)) /
  (deriv (fun x => g1 x c) z * (g2 z c)^2)

lemma gaussian_h2_zero {z c : ℝ} (hz : z < 0) (hc : 0 < c) : h2 z c = 0 := by
  have he : (fun x => g2 x c) =ᶠ[𝓝 z] (fun x => companion x c) := by
    filter_upwards [Iio_mem_nhds hz] with x hx
    exact g2_companion hx hc
  have hd := he.deriv_eq
  unfold h2
  rw [← hd]
  unfold companion
  rw [← g2_companion hz hc]
  ring

lemma f2_pos {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) : 0 < f2 κ c := by
  let f := fun x => f1 x c
  let d := deriv f κ
  have hf : HasDerivAt f d κ := (f1_differentiable hk hc).hasDerivAt
  let F := fun x => c*x*(f x)^2 + (1-c+x)*f x - 1
  have hF : HasDerivAt F (c*(f κ)^2+2*c*κ*f κ*d + f κ + (1-c+κ)*d) κ := by
    have h1 := ((hasDerivAt_id κ).const_mul c).mul (hf.pow 2)
    have h2 := ((hasDerivAt_id κ).const_add (1-c)).mul hf
    convert (h1.add h2).sub_const 1 using 1 <;> simp [id_eq, Pi.pow_apply] <;> ring
  have he : F =ᶠ[𝓝 κ] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds hk] with x hx
    unfold F f
    rw [f1_fixed_point hx hc, sub_self]
  have hzero : HasDerivAt F 0 κ := (hasDerivAt_const κ (0:ℝ)).congr_of_eventuallyEq he
  have hd := hF.unique hzero
  have hp := f1_pos hk hc
  have hlt := f1_mul_lt_one hk hc
  have hfp := f1_fixed_point hk hc
  have hden : 0 < 2*c*κ*f κ + 1-c+κ := by
    unfold f f1
    have he : 2*c*κ*((-(1-c+κ)+Real.sqrt ((1-c+κ)^2+4*c*κ))/(2*c*κ)) =
        -(1-c+κ)+Real.sqrt ((1-c+κ)^2+4*c*κ) := by field_simp
    rw [he]
    have hs : 0 < Real.sqrt ((1-c+κ)^2+4*c*κ) := Real.sqrt_pos.2 (by positivity)
    linarith
  have hprod : (2*c*κ*f κ+1-c+κ)*(f κ+κ*d) = 1-κ*f κ := by
    have hh := congrArg (fun x : ℝ => κ*x) hd
    change c*κ*(f κ)^2+(1-c+κ)*f κ = 1 at hfp
    nlinarith only [hh,hfp]
  have hmul : 0 < (2*c*κ*f κ+1-c+κ)*(f κ+κ*d) := by rw [hprod]; exact sub_pos.mpr hlt
  exact (mul_pos_iff_of_pos_left hden).mp hmul

end Mediation
