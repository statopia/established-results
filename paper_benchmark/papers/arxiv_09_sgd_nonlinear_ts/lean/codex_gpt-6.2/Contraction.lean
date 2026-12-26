import Taylor

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
namespace SGD

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ν : Measure A} [IsProbabilityMeasure ν]

def contractionPower (p μ L γ : ℝ) : ℝ :=
  if p < 2 then 1-p*μ*γ + γ^p*2^(2-p)*L^p
  else (1+γ*L)^p-p*γ*L-p*μ*γ

def rho (p μ L γ : ℝ) : ℝ := (contractionPower p μ L γ)^(1/p)

private theorem norm_pow_factor {p a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    radialRemainder p a (t*a) = ((1+t)^p-1-p*t)*a^p := by
  unfold radialRemainder
  rw [show a+t*a=(1+t)*a by ring, Real.mul_rpow (by positivity : 0 ≤ 1+t) ha.le,
    Real.rpow_sub_one ha.ne']
  field_simp
  <;> ring

theorem contraction_large_moment {p μ L γ : ℝ} (hp : 2 ≤ p)
    (hμ : 0 < μ) (hL : 0 < L) (hγ : 0 < γ)
    (x : E) (hx : x ≠ 0) (f : A → E) (hf : inLp ν p f)
    (hb : lp ν p f ≤ γ*L*‖x‖)
    (hmean : ⟪x, ∫ z, f z ∂ν⟫ ≤ -μ*γ*‖x‖^2) :
    moment ν p (fun z => x + f z) ≤ contractionPower p μ L γ * ‖x‖^p := by
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp0 : 0 < p := by linarith
  have hsum : inLp ν p (fun z => x + f z) := (memLp_const x).add hf
  have hsumI := inLp_integrable_moment hp0 hsum
  have hfI := inLp_integrable (by linarith : 1 ≤ p) hf
  have hi : Integrable (fun z => ⟪x, f z⟫) ν :=
    (innerSL ℝ x).integrable_comp hfI
  have he : (∫ z, ⟪x, f z⟫ ∂ν) = ⟪x, ∫ z, f z ∂ν⟫ := integral_inner hfI x
  have hnorm : inLp ν p (fun z => ‖x‖ + ‖f z‖) := (memLp_const ‖x‖).add hf.norm
  have hnormI : Integrable (fun z => (‖x‖+‖f z‖)^p) ν := by
    convert inLp_integrable_moment hp0 hnorm using 1
    ext z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hR : Integrable (fun z => radialRemainder p ‖x‖ ‖f z‖) ν :=
    (hnormI.sub (integrable_const _)).sub (hfI.norm.const_mul _)
  have hle : ∀ z, ‖x+f z‖^p ≤ ‖x‖^p + (p*‖x‖^(p-2))*⟪x,f z⟫ +
      radialRemainder p ‖x‖ ‖f z‖ := by
    intro z
    have := lemma1_large_upper hp x (f z)
    unfold radialRemainder
    linarith
  have hI := integral_mono hsumI (((integrable_const _).add (hi.const_mul _)).add hR) hle
  change (∫ z, ‖x+f z‖^p ∂ν) ≤ ∫ z, ‖x‖^p + (p*‖x‖^(p-2))*⟪x,f z⟫ + radialRemainder p ‖x‖ ‖f z‖ ∂ν at hI
  have hIs : Integrable (fun z => ‖x‖^p + (p*‖x‖^(p-2))*⟪x,f z⟫) ν :=
    (integrable_const _).add (hi.const_mul _)
  rw [integral_add hIs hR, integral_add (integrable_const _) (hi.const_mul _),
    integral_const, integral_const_mul, he] at hI
  simp only [measureReal_univ_eq_one, one_smul] at hI
  have hRm := (mean_radial_bound_holder hp ha hf).trans
    (radial_mono (by linarith : 1 ≤ p) ha.le (lp_nonneg p f) (by positivity : 0 ≤ γ*L*‖x‖) hb)
  rw [norm_pow_factor ha (mul_nonneg hγ.le hL.le)] at hRm
  have hlin := mul_le_mul_of_nonneg_left hmean (show 0 ≤ p*‖x‖^(p-2) by positivity)
  have hpow : ‖x‖^(p-2)*‖x‖^2 = ‖x‖^p := by
    rw [← Real.rpow_two, ← Real.rpow_add ha]
    congr 1
    ring
  rw [show p*‖x‖^(p-2)*(-μ*γ*‖x‖^2) = -p*μ*γ*(‖x‖^(p-2)*‖x‖^2) by ring, hpow] at hlin
  unfold moment contractionPower
  rw [if_neg (not_lt.mpr hp)]
  linarith

theorem contraction_small_moment {p μ L γ : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hμ : 0 < μ) (hL : 0 < L) (hγ : 0 < γ)
    (x : E) (hx : x ≠ 0) (f : A → E) (hf : inLp ν p f)
    (hb : lp ν p f ≤ γ*L*‖x‖)
    (hmean : ⟪x, ∫ z, f z ∂ν⟫ ≤ -μ*γ*‖x‖^2) :
    moment ν p (fun z => x + f z) ≤ contractionPower p μ L γ * ‖x‖^p := by
  have ha : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp0 : 0 < p := by linarith
  have hsum : inLp ν p (fun z => x + f z) := (memLp_const x).add hf
  have hsumI := inLp_integrable_moment hp0 hsum
  have hfI := inLp_integrable hp.le hf
  have hfP := inLp_integrable_moment hp0 hf
  have hi : Integrable (fun z => ⟪x, f z⟫) ν :=
    (innerSL ℝ x).integrable_comp hfI
  have he : (∫ z, ⟪x, f z⟫ ∂ν) = ⟪x, ∫ z, f z ∂ν⟫ := integral_inner hfI x
  have hle : ∀ z, ‖x+f z‖^p ≤ ‖x‖^p + (p*‖x‖^(p-2))*⟪x,f z⟫ +
      (2:ℝ)^(2-p)*‖f z‖^p := by
    intro z
    linarith [lemma1_small_upper hp hp' x (f z)]
  have hI := integral_mono hsumI (((integrable_const _).add (hi.const_mul _)).add (hfP.const_mul _)) hle
  change (∫ z, ‖x+f z‖^p ∂ν) ≤ ∫ z, ‖x‖^p + (p*‖x‖^(p-2))*⟪x,f z⟫ + (2:ℝ)^(2-p)*‖f z‖^p ∂ν at hI
  have hIs : Integrable (fun z => ‖x‖^p + (p*‖x‖^(p-2))*⟪x,f z⟫) ν :=
    (integrable_const _).add (hi.const_mul _)
  rw [integral_add hIs (hfP.const_mul _), integral_add (integrable_const _) (hi.const_mul _),
    integral_const, integral_const_mul, he, integral_const_mul] at hI
  simp only [measureReal_univ_eq_one, one_smul] at hI
  have hlin := mul_le_mul_of_nonneg_left hmean (show 0 ≤ p*‖x‖^(p-2) by positivity)
  have hpow : ‖x‖^(p-2)*‖x‖^2 = ‖x‖^p := by
    rw [← Real.rpow_two, ← Real.rpow_add ha]
    congr 1
    ring
  rw [show p*‖x‖^(p-2)*(-μ*γ*‖x‖^2) = -p*μ*γ*(‖x‖^(p-2)*‖x‖^2) by ring, hpow] at hlin
  have hb' := (lp_le_iff_moment_le hp0 (by positivity : 0 ≤ γ*L*‖x‖) f).mp hb
  rw [Real.mul_rpow (by positivity : 0 ≤ γ*L) ha.le, Real.mul_rpow hγ.le hL.le] at hb'
  have hh := mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg (show 0 ≤ (2:ℝ) by norm_num) (2-p))
  unfold moment at hh
  unfold moment contractionPower
  rw [if_pos hp']
  linarith

-- (13) is positive except for the possible exact contraction at p = 2.
-- In all cases its nonnegativity will follow from the one-step estimate.
def admissible (p μ L γ : ℝ) : Prop :=
  0 < γ ∧ contractionPower p μ L γ < 1

theorem small_limit_iff {p μ L γ : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hμ : 0 < μ) (hL : 0 < L) (hγ : 0 < γ) :
    admissible p μ L γ ↔ γ < (p*μ / ((2:ℝ)^(2-p)*L^p))^(1/(p-1)) := by
  have hp0 : 0 < p-1 := by linarith
  have hD : 0 < (2:ℝ)^(2-p)*L^p := by positivity
  have hN : 0 < p*μ / ((2:ℝ)^(2-p)*L^p) := by positivity
  have hpow : γ^p = γ^(p-1)*γ := by
    rw [← Real.rpow_add_one hγ.ne']
    congr 1
    ring
  unfold admissible contractionPower
  rw [if_pos hp', and_iff_right hγ, ← Real.rpow_lt_rpow_iff hγ.le (Real.rpow_nonneg hN.le _) hp0]
  rw [one_div, Real.rpow_inv_rpow hN.le hp0.ne']
  rw [lt_div_iff₀ hD, hpow]
  constructor <;> intro h
  · by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn hγ.le
    nlinarith
  · have hh := mul_lt_mul_of_pos_right h hγ
    nlinarith

-- For p ≥ 2, the inequality defining admissibility is equivalent to being
-- below the positive root in (10), by strict convexity of the power.
theorem large_limit_iff {p μ L γ γmax : ℝ} (hp : 2 ≤ p) (hL : 0 < L)
    (hγ : 0 < γ) (hmax : 0 < γmax)
    (hroot : (1+γmax*L)^p = 1+p*γmax*L+p*μ*γmax) :
    admissible p μ L γ ↔ γ < γmax := by
  have hsc := strictConvexOn_rpow (p := p) (by linarith : 1 < p)
  have aux (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      (1+a*L)^p < (1-a/b) + (a/b)*(1+b*L)^p := by
    have hb : 0 < b := ha.trans hab
    have ht : 0 < a/b := div_pos ha hb
    have ht' : a/b < 1 := (div_lt_one hb).mpr hab
    have hc := hsc.2 (show (1:ℝ) ∈ Ici 0 from by norm_num)
      (show 1+b*L ∈ Ici 0 from by exact mem_Ici.mpr (by positivity))
      (show (1:ℝ) ≠ 1+b*L by nlinarith)
      (show 0 < 1-a/b by linarith) ht (by ring : 1-a/b+a/b=1)
    simp only [smul_eq_mul, mul_one, Real.one_rpow] at hc
    rw [show (1-a/b)+(a/b)*(1+b*L)=1+a*L by field_simp; ring] at hc
    exact hc
  unfold admissible contractionPower
  rw [if_neg (not_lt.mpr hp), and_iff_right hγ]
  constructor
  · intro h
    by_contra! hn
    rcases eq_or_lt_of_le hn with rfl | hlt
    · linarith
    · have hh := aux γmax γ hmax hlt
      rw [hroot] at hh
      have := mul_lt_mul_of_pos_left h (show 0 < γmax/γ by positivity)
      field_simp at hh this
      nlinarith
  · intro h
    have hh := aux γ γmax hγ h
    rw [hroot] at hh
    field_simp at hh
    nlinarith

end SGD
