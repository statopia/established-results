import Moment

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
namespace SGD

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ν : Measure A} [IsProbabilityMeasure ν]

-- The double integral Taylor identity used just before (45).
theorem radial_taylor_integral {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) :
    radialRemainder p a b =
      ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..s, p*(p-1)*(a+b*t)^(p-2)*b^2 := by
  let D : ℝ → ℝ := fun s => p*(a+b*s)^(p-1)*b-p*a^(p-1)*b
  let K : ℝ → ℝ := fun t => p*(p-1)*(a+b*t)^(p-2)*b^2
  have hD (s : ℝ) : HasDerivAt D (K s) s := by
    have h := (Real.hasDerivAt_rpow_const (p := p-1) (x := a+b*s) (Or.inr (by linarith))).comp s
        ((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul b))
    convert ((h.const_mul p).mul_const b).sub (hasDerivAt_const s (p*a^(p-1)*b)) using 1 <;>
      simp [D,K] <;> ring_nf
  have hK : Continuous K := by
    unfold K
    exact ((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr (by linarith)))).mul continuous_const)
  have he (s : ℝ) : ∫ t in (0:ℝ)..s, K t = D s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hK.intervalIntegrable 0 s)]
    simp [D]
  have hF (s : ℝ) : HasDerivAt (fun s => radialRemainder p a (b*s)) (D s) s := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (x := a+b*s) (Or.inr (by linarith))).comp s
        ((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul b))
    convert (h.sub (hasDerivAt_const s (a^p))).sub
      (((hasDerivAt_id s).const_mul b).const_mul (p*a^(p-1))) using 1 <;>
      simp [radialRemainder,D] <;> ring
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun s => (hD s).continuousAt
  change _ = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..s, K t
  simp_rw [he]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hDc.intervalIntegrable 0 1)]
  simp [radialRemainder]

-- The Hölder–Minkowski bound on the integrand of the Taylor remainder.
theorem radial_holder_bound {p a t : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (ht : 0 ≤ t)
    {f : A → E} (hf : inLp ν p f) :
    (∫ z, (a+t*‖f z‖)^(p-2)*‖f z‖^2 ∂ν) ≤
      (a+t*lp ν p f)^(p-2)*(lp ν p f)^2 := by
  have hp0 : 0 < p := by linarith
  by_cases hp2 : p = 2
  · subst p
    simp only [sub_self, Real.rpow_zero, one_mul]
    rw [← Real.rpow_two, lp_pow (by norm_num : (0:ℝ)<2)]
    simp [moment, Real.rpow_two]
  have hp2' : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
  let g : A → ℝ := fun z => a+t*‖f z‖
  have hg : inLp ν p g := (memLp_const a).add (hf.norm.const_mul t)
  have hg0 (z : A) : 0 ≤ g z := by dsimp [g]; positivity
  have hgp := inLp_integrable_moment hp0 hg
  have hfp := inLp_integrable_moment hp0 hf
  let r := p/(p-2)
  let s := p/2
  have hr : 0 < r := div_pos hp0 (by linarith)
  have hs : 0 < s := by dsimp [s]; positivity
  have hrc : r.HolderConjugate s := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · dsimp [r]; (apply (lt_div_iff₀ (by linarith : 0 < p-2)).mpr); linarith
    · dsimp [r,s]
      field_simp
      <;> ring
  have hG : inLp ν r (fun z => (g z)^(p-2)) := by
    have hmeas := (hg.1.norm.aemeasurable.pow_const (p-2)).aestronglyMeasurable
    have hmeas' : AEStronglyMeasurable (fun z => (g z)^(p-2)) ν := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hmeas
    apply (integrable_norm_rpow_iff hmeas' (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hr.le]
    convert hgp using 1
    ext z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg0 z) _),
      Real.norm_eq_abs, abs_of_nonneg (hg0 z), ← Real.rpow_mul (hg0 z)]
    congr 1
    dsimp [r]
    field_simp [show p-2 ≠ 0 by linarith]
  have hF : inLp ν s (fun z => ‖f z‖^2) := by
    have hmeas : AEStronglyMeasurable (fun z => ‖f z‖^2) ν := hf.1.norm.pow 2
    apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hs.le]
    convert hfp using 1
    ext z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [s]
    ring
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hrc
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hg0 z) (p-2))
    (Filter.Eventually.of_forall fun z => sq_nonneg ‖f z‖) hG hF
  have hgpow (z : A) : ((g z)^(p-2))^r = ‖g z‖^p := by
    rw [← Real.rpow_mul (hg0 z), Real.norm_eq_abs, abs_of_nonneg (hg0 z)]
    congr 1
    dsimp [r]; field_simp [show p-2 ≠ 0 by linarith]
  have hfpow (z : A) : (‖f z‖^2)^s = ‖f z‖^p := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [s]; ring
  simp_rw [hgpow, hfpow] at h
  have hr' : 1/r = (1/p)*(p-2) := by dsimp [r]; field_simp
  have hs' : 1/s = (1/p)*2 := by dsimp [s]; field_simp
  rw [hr', hs', Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    Real.rpow_two] at h
  have hgn : lp ν p g ≤ a+t*lp ν p f := by
    have hh := lp_add (by linarith : 1 ≤ p) (memLp_const a) (hf.norm.const_mul t)
    rw [lp_const hp0, Real.norm_eq_abs, abs_of_pos ha] at hh
    have hs := lp_smul hp0 hf.norm t
    rw [abs_of_nonneg ht, lp_norm hp0] at hs
    change lp ν p (fun z => t*‖f z‖) = _ at hs
    rw [hs] at hh
    exact hh
  calc
    _ ≤ (lp ν p g)^(p-2)*(lp ν p f)^2 := h
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (lp_nonneg _ _) hgn (by linarith)) (sq_nonneg _)


-- Integrating out the outer variable s gives the equivalent weighted Taylor
-- integral. This is the same triangle of integration as the preceding identity.
theorem radial_taylor_weighted {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) :
    radialRemainder p a b =
      ∫ t in (0:ℝ)..1, ((1-t)*p*(p-1))*(a+b*t)^(p-2)*b^2 := by
  let D : ℝ → ℝ := fun s => p*(a+b*s)^(p-1)*b-p*a^(p-1)*b
  let K : ℝ → ℝ := fun t => p*(p-1)*(a+b*t)^(p-2)*b^2
  have hD (s : ℝ) : HasDerivAt D (K s) s := by
    have h := (Real.hasDerivAt_rpow_const (p := p-1) (x := a+b*s) (Or.inr (by linarith))).comp s
        ((hasDerivAt_const s a).add ((hasDerivAt_id s).const_mul b))
    convert ((h.const_mul p).mul_const b).sub (hasDerivAt_const s (p*a^(p-1)*b)) using 1 <;>
      simp [D,K] <;> ring_nf
  have hK : Continuous K := by
    unfold K
    exact ((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr (by linarith)))).mul continuous_const)
  have he (s : ℝ) : ∫ t in (0:ℝ)..s, K t = D s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hK.intervalIntegrable 0 s)]
    simp [D]
  have hR := radial_taylor_integral hp ha hb
  change radialRemainder p a b = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..s, K t at hR
  simp_rw [he] at hR
  have hDc : Continuous D := continuous_iff_continuousAt.mpr fun s => (hD s).continuousAt
  have hprod (t : ℝ) : HasDerivAt (fun t => (1-t)*D t) (-D t+(1-t)*K t) t := by
    convert (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul (hD t)) using 1 <;> simp
  have hW : Continuous (fun t => (1-t)*K t) := (continuous_const.sub continuous_id).mul hK
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hprod t) (hDc.neg.add hW |>.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (hDc.neg.intervalIntegrable 0 1) (hW.intervalIntegrable 0 1),
    intervalIntegral.integral_neg] at hI
  simp [D] at hI
  rw [hR]
  calc
    _ = ∫ t in (0:ℝ)..1, (1-t)*K t := by linarith
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [K]
      ring

-- A measurable scalar version of (45), via Fubini and the Hölder integrand bound.
theorem mean_radial_bound_scalar {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a)
    {b : A → ℝ} (hb : Measurable b) (hb0 : ∀ z, 0 ≤ b z) (hbLp : inLp ν p b) :
    (∫ z, radialRemainder p a (b z) ∂ν) ≤ radialRemainder p a (lp ν p b) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p-1 := by linarith
  let T : Measure ℝ := volume.restrict (Ioc 0 1)
  have hT : IsFiniteMeasure T := by dsimp [T]; infer_instance
  let B := lp ν p b
  let W : ℝ × A → ℝ := fun w => ((1-w.1)*p*(p-1))*(a+w.1*b w.2)^(p-2)*(b w.2)^2
  have hWm : Measurable W := by
    unfold W
    fun_prop
  let C := p*(p-1)
  let M : A → ℝ := fun z => C*(a+b z)^p
  have hM : Integrable M ν := by
    have hsum : inLp ν p (fun z => a+b z) := (memLp_const a).add hbLp
    have hi := inLp_integrable_moment hp0 hsum
    have hi' : Integrable (fun z => (a+b z)^p) ν := by
      convert hi using 1
      ext z
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg ha.le (hb0 z))]
    exact hi'.const_mul C
  have hn (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (z : A) : 0 ≤ W (t,z) := by
    dsimp [W]
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1-t := by linarith [ht.2]
    have hbt := hb0 z
    positivity
  have hd (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (z : A) : W (t,z) ≤ M z := by
    have hbt : 0 ≤ b z := hb0 z
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 := ht.2
    have hcomp : a+t*b z ≤ a+b z := by
      nlinarith [mul_le_mul_of_nonneg_right ht1 hbt]
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ a+t*b z) hcomp (by linarith : 0 ≤ p-2)
    have hsq := pow_le_pow_left₀ hbt (show b z ≤ a+b z by linarith) 2
    have hc : 0 ≤ (1-t)*p*(p-1) := by
      exact mul_nonneg (mul_nonneg (by linarith) hp0.le) hp1
    have hc' : (1-t)*p*(p-1) ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg ht0 (mul_nonneg hp0.le hp1)]
    have hpw : (a+b z)^(p-2)*(a+b z)^2 = (a+b z)^p := by
      rw [← Real.rpow_two, ← Real.rpow_add (by positivity : 0 < a+b z)]
      congr 1; ring
    have hmono := mul_le_mul (mul_le_mul hc' hpow (Real.rpow_nonneg (by positivity) _) (by dsimp [C]; positivity)) hsq (sq_nonneg _) (by dsimp [C]; positivity)
    dsimp [M, W]
    rw [← hpw]
    nlinarith
  have hsec (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : Integrable (fun z => W (t,z)) ν := by
    apply hM.mono' (hWm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards [] with z
    change |W (t,z)| ≤ M z
    rw [abs_of_nonneg (hn t ht z)]
    exact hd t ht z
  have hWI : Integrable W (T.prod ν) := by
    apply (integrable_prod_iff hWm.aestronglyMeasurable).mpr
    refine ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hsec t ht
    · apply (integrable_const (∫ z, M z ∂ν)).mono' (hWm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change |∫ z, ‖W (t,z)‖ ∂ν| ≤ ∫ z, M z ∂ν
      rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      apply integral_mono (hsec t ht).norm hM
      intro z
      change ‖W (t,z)‖ ≤ M z
      rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht z)]
      exact hd t ht z
  let G : ℝ → ℝ := fun t => ((1-t)*p*(p-1))*(a+t*B)^(p-2)*B^2
  have hGcont : Continuous G := by
    dsimp [G]
    exact ((((continuous_const.sub continuous_id).mul continuous_const).mul continuous_const).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).rpow_const (fun _ => Or.inr (show 0 ≤ p-2 by linarith)))).mul continuous_const
  have hGI : Integrable G T := by
    exact (hGcont.intervalIntegrable 0 1).1
  have hle : ∀ᵐ t ∂T, (∫ z, W (t,z) ∂ν) ≤ G t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := radial_holder_bound hp ha ht.1.le hbLp
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)] at h
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (1-t)*p*(p-1) by
      exact mul_nonneg (mul_nonneg (by linarith [ht.2]) hp0.le) hp1)
    rw [← integral_const_mul] at hh
    change _ ≤ ((1-t)*p*(p-1))*(a+t*B)^(p-2)*B^2
    convert hh using 1
    · apply integral_congr_ae
      filter_upwards [] with z
      dsimp [W]
      ring
    · ring
    all_goals ring
  have hI := integral_mono_ae hWI.integral_prod_left hGI hle
  have hswap := integral_integral_swap (f := fun t z => W (t,z)) hWI
  rw [hswap] at hI
  have hR (z : A) : ∫ t, W (t,z) ∂T = radialRemainder p a (b z) := by
    rw [radial_taylor_weighted hp ha (hb0 z), intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [W]
    rw [mul_comm t (b z)]
  simp_rw [hR] at hI
  have hGR : (∫ t, G t ∂T) = radialRemainder p a B := by
    rw [radial_taylor_weighted hp ha (lp_nonneg p b), intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp [G,B]
    rw [mul_comm t (lp ν p b)]
  rwa [hGR] at hI

theorem mean_radial_bound_holder {p a : ℝ} (hp : 2 ≤ p) (ha : 0 < a) {f : A → E}
    (hf : inLp ν p f) :
    (∫ z, radialRemainder p a ‖f z‖ ∂ν) ≤ radialRemainder p a (lp ν p f) := by
  let b : A → ℝ := fun z => |(hf.1.norm.mk (fun z => ‖f z‖)) z|
  have hb : Measurable b := hf.1.norm.stronglyMeasurable_mk.measurable.abs
  have he : (fun z => ‖f z‖) =ᵐ[ν] b := by
    filter_upwards [hf.1.norm.ae_eq_mk] with z hz
    change ‖f z‖ = |(hf.1.norm.mk (fun z => ‖f z‖)) z|
    rw [← hz, abs_of_nonneg (norm_nonneg _)]
  have hbLp : inLp ν p b := (memLp_congr_ae he).mp hf.norm
  have hh := mean_radial_bound_scalar hp ha hb (fun z => abs_nonneg _) hbLp
  have hI : (∫ z, radialRemainder p a ‖f z‖ ∂ν) = ∫ z, radialRemainder p a (b z) ∂ν := by
    exact integral_congr_ae (he.mono fun z hz => congrArg (radialRemainder p a) hz)
  rw [hI]
  have hL : lp ν p b = lp ν p f := by
    unfold lp moment
    congr 1
    apply integral_congr_ae
    exact he.mono fun z hz => by
      change ‖f z‖ = b z at hz
      change ‖b z‖^p = ‖f z‖^p
      rw [← hz, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rwa [hL] at hh

end SGD
