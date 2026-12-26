import Mathlib

open scoped BigOperators MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Topology

namespace LassoFDR

noncomputable section

def phi (t : ℝ) : ℝ := gaussianPDFReal 0 1 t
def Phi (t : ℝ) : ℝ := ∫ u in Set.Iic t, phi u

lemma phi_eq (t : ℝ) : phi t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
  simp [phi, gaussianPDFReal_def]

lemma continuous_phi : Continuous phi := by
  have h : phi = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    funext t; exact phi_eq t
  rw [h]
  fun_prop

lemma phi_pos (t : ℝ) : 0 < phi t := gaussianPDFReal_pos 0 1 t one_ne_zero
lemma phi_nonneg (t : ℝ) : 0 ≤ phi t := (phi_pos t).le
lemma phi_even (t : ℝ) : phi (-t) = phi t := by simp [phi_eq]

lemma integrable_phi : Integrable phi volume := by
  exact integrable_gaussianPDFReal 0 1

lemma integral_phi : ∫ u : ℝ, phi u = 1 := by
  simpa [phi] using integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) one_ne_zero

lemma Phi_eq_Phi_zero_add_interval (x : ℝ) :
    Phi x = Phi 0 + ∫ u in (0 : ℝ)..x, phi u := by
  by_cases hx : 0 ≤ x
  · have hset : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := by
      ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hy
        by_cases hy0 : y ≤ 0
        · exact Or.inl hy0
        · exact Or.inr ⟨lt_of_not_ge hy0, hy⟩
      · rintro (hy | ⟨_, hy⟩) <;> linarith
    have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) x) := measurableSet_Ioc
    have hdisj : Disjoint (Set.Iic 0) (Set.Ioc 0 x) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; exact not_lt.mpr hy1 hy2.1
    have hIntIcc : IntegrableOn phi (Set.Iic 0) volume := integrable_phi.integrableOn
    have hIntIoc : IntegrableOn phi (Set.Ioc 0 x) volume := integrable_phi.integrableOn
    calc
      Phi x = ∫ u in Set.Iic x, phi u := rfl
      _ = (∫ u in Set.Iic 0, phi u) + (∫ u in Set.Ioc 0 x, phi u) := by
        rw [hset, setIntegral_union hdisj measurableSet_Ioc hIntIcc hIntIoc]
      _ = Phi 0 + ∫ u in (0 : ℝ)..x, phi u := by
        rw [intervalIntegral.integral_of_le hx]
        rfl
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have hset : Set.Iic 0 = Set.Iic x ∪ Set.Ioc x 0 := by
      ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hy
        by_cases hyx : y ≤ x
        · exact Or.inl hyx
        · exact Or.inr ⟨lt_of_not_ge hyx, hy⟩
      · rintro (hy | ⟨_, hy⟩) <;> linarith
    have hmeas : MeasurableSet (Set.Ioc x 0) := measurableSet_Ioc
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; exact not_lt.mpr hy1 hy2.1
    have hIntIcc : IntegrableOn phi (Set.Iic x) volume := integrable_phi.integrableOn
    have hIntIoc : IntegrableOn phi (Set.Ioc x 0) volume := integrable_phi.integrableOn
    have h0 : Phi 0 = Phi x + ∫ u in Set.Ioc x 0, phi u := by
      calc
        Phi 0 = ∫ u in Set.Iic 0, phi u := rfl
        _ = (∫ u in Set.Iic x, phi u) + (∫ u in Set.Ioc x 0, phi u) := by
          rw [hset, setIntegral_union hdisj measurableSet_Ioc hIntIcc hIntIoc]
        _ = Phi x + ∫ u in Set.Ioc x 0, phi u := rfl
    calc
      Phi x = Phi 0 - ∫ u in Set.Ioc x 0, phi u := by linarith
      _ = Phi 0 + ∫ u in (0 : ℝ)..x, phi u := by
        rw [intervalIntegral.integral_of_ge hx']
        ring

lemma Phi_hasDerivAt (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have hF : HasDerivAt (fun y : ℝ => ∫ u in (0 : ℝ)..y, phi u) (phi x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_phi.intervalIntegrable 0 x)
      (continuous_phi.stronglyMeasurableAtFilter volume (𝓝 x))
      continuous_phi.continuousAt
  have hEq : Phi = fun y => Phi 0 + ∫ u in (0 : ℝ)..y, phi u := by
    funext y; exact Phi_eq_Phi_zero_add_interval y
  rw [hEq]
  exact hF.const_add (Phi 0)

end

end LassoFDR
namespace LassoFDR
noncomputable section

lemma Phi_add_compl (t : ℝ) : Phi t + ∫ u in Set.Ioi t, phi u = 1 := by
  have h := integral_add_compl (s := Set.Iic t) measurableSet_Iic integrable_phi
  have hc : (Set.Iic t)ᶜ = Set.Ioi t := by ext u; simp [Set.mem_Ioi]
  rw [hc, integral_phi] at h
  exact h

lemma integral_Ioi_eq_Phi_neg (t : ℝ) :
    (∫ u in Set.Ioi t, phi u) = Phi (-t) := by
  have hmap : Measure.map (fun u : ℝ => -u) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self volume
  calc
    (∫ u in Set.Ioi t, phi u) = ∫ u in Set.Ioi t, phi u ∂(Measure.map (fun u : ℝ => -u) volume) := by
      rw [hmap]
    _ = ∫ u in (fun u : ℝ => -u) ⁻¹' (Set.Ioi t), phi (-u) := by
      exact measurableEmbedding_neg.setIntegral_map (μ := volume) phi (Set.Ioi t)
    _ = Phi (-t) := by
      have hpre : (fun u : ℝ => -u) ⁻¹' (Set.Ioi t) = Set.Iio (-t) := by
        ext u; change (t < -u) ↔ (u < -t); constructor <;> intro h <;> linarith
      rw [hpre]
      have hev : (fun u : ℝ => phi (-u)) = phi := by funext u; exact phi_even u
      rw [hev]
      rw [← integral_Iic_eq_integral_Iio]
      rfl

lemma Phi_neg_add_Phi (t : ℝ) : Phi (-t) + Phi t = 1 := by
  rw [← integral_Ioi_eq_Phi_neg, add_comm, Phi_add_compl]

lemma Phi_pos (t : ℝ) : 0 < Phi t := by
  have h1 : IntegrableOn phi (Set.Ioc (t - 1) t) volume := integrable_phi.integrableOn
  have hpos : 0 < ∫ u in Set.Ioc (t - 1) t, phi u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall phi_nonneg) h1]
    have : Function.support phi ∩ Set.Ioc (t - 1) t = Set.Ioc (t - 1) t := by
      ext u; simp [Function.mem_support, (phi_pos u).ne']
    rw [this]
    simp [Real.volume_Ioc]
  have hsub : Set.Ioc (t - 1) t ⊆ Set.Iic t := by intro u hu; exact hu.2
  exact lt_of_lt_of_le hpos (setIntegral_mono_set integrable_phi.integrableOn
    (Eventually.of_forall phi_nonneg) (Eventually.of_forall (fun x hx => hsub hx)))

lemma Phi_lt_one (t : ℝ) : Phi t < 1 := by
  have h := Phi_neg_add_Phi t
  have hp := Phi_pos (-t)
  linarith

lemma Phi_strictMono : StrictMono Phi := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(Phi_hasDerivAt x).deriv]
  exact phi_pos x

lemma Phi_mono : Monotone Phi := Phi_strictMono.monotone

lemma Phi_le_one (t : ℝ) : Phi t ≤ 1 := (Phi_lt_one t).le

lemma Phi_nonneg (t : ℝ) : 0 ≤ Phi t := (Phi_pos t).le

end
end LassoFDR
namespace LassoFDR
noncomputable section

lemma Phi_zero : Phi 0 = 1 / 2 := by
  have h := Phi_neg_add_Phi 0
  norm_num at h
  linarith

lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  have hlim : Tendsto (fun t : ℝ => ∫ u in (0 : ℝ)..t, phi u) atTop
      (𝓝 (∫ u in Set.Ioi 0, phi u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 integrable_phi.integrableOn tendsto_id
  have hhalf : (∫ u in Set.Ioi 0, phi u) = 1 / 2 := by
    have h := Phi_add_compl 0
    rw [Phi_zero] at h
    linarith
  rw [hhalf] at hlim
  have hPhi : Tendsto (fun t : ℝ => Phi 0 + ∫ u in (0 : ℝ)..t, phi u) atTop (𝓝 (Phi 0 + 1 / 2)) :=
    hlim.const_add (Phi 0)
  have hPhi' : Tendsto (fun t : ℝ => Phi 0 + ∫ u in (0 : ℝ)..t, phi u) atTop (𝓝 (Phi 0 + 1 / 2)) := hPhi
  have hval : Phi 0 + (1 / 2 : ℝ) = 1 := by rw [Phi_zero]; norm_num
  rw [hval] at hPhi'
  have hPhi1 := hPhi'
  exact hPhi1.congr (fun t => (Phi_eq_Phi_zero_add_interval t).symm)

lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  have hcomp : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
  have h1 : Tendsto (fun t : ℝ => Phi (-t)) atBot (𝓝 1) := tendsto_Phi_atTop.comp hcomp
  have h2' : Tendsto (fun t : ℝ => (1 : ℝ) - Phi (-t)) atBot (𝓝 ((1 : ℝ) - 1)) := by
    exact tendsto_const_nhds.sub h1
  have h2 : Tendsto (fun t : ℝ => (1 : ℝ) - Phi (-t)) atBot (𝓝 0) := by
    simpa using h2'
  refine h2.congr (fun t => ?_)
  have h := Phi_neg_add_Phi t
  linarith

lemma phi_tendsto_atTop_zero : Tendsto phi atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have hsq_top : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hcomp : Tendsto (fun x : ℝ => (x ^ 2 / 2) ^ 1 * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq_top
  have hsqexp : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 2 * ((x ^ 2 / 2) ^ 1 * Real.exp (-(x ^ 2 / 2)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (2 : ℝ)
    refine h2.congr' ?_
    filter_upwards with x
    ring_nf
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    have hbot0 : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hsq_top)
    have hbot : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * x ^ 2) atTop atBot := by
      refine hbot0.congr' ?_
      filter_upwards with x
      ring
    exact (Real.tendsto_exp_atBot).comp hbot
  have hbound : Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) + x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
      simpa using hexp0.add hsqexp
    have hsum' : Tendsto (fun x : ℝ => (1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
      refine hsum.congr' ?_
      filter_upwards with x
      ring
    have hc : Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * ((1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) atTop (𝓝 0) := by
      simpa using hsum'.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine hc.congr' ?_
    filter_upwards with x
    ring
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [phi_eq, Real.norm_eq_abs]
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he : 0 ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := (Real.exp_pos _).le
  have harg : -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
  rw [harg, abs_of_nonneg (mul_nonneg hc he)]
  have hleexp : Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ (1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    calc
      Real.exp (-(1 / 2 : ℝ) * x ^ 2) = (1 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by ring
      _ ≤ (1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        gcongr
        nlinarith [sq_nonneg x]
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hleexp hc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by ring

end
end LassoFDR
namespace LassoFDR
noncomputable section

lemma phi_hasDerivAt (x : ℝ) : HasDerivAt phi (-(x * phi x)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have harg0 : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x)) x := hpow.neg
  have harg : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    convert harg0.div_const 2 using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(x ^ 2) / 2)).comp x harg
  have hc : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * (-x))) x :=
    hexp.const_mul _
  have hphi : phi = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    funext t; exact phi_eq t
  rw [hphi]
  convert hc using 1
  ring_nf

lemma integrable_x_mul_phi : Integrable (fun x : ℝ => x * phi x) volume := by
  have h : Integrable (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    simpa using (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num))
  have hc : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) volume :=
    h.const_mul _
  refine hc.congr ?_
  filter_upwards with x
  rw [phi_eq]
  ring_nf

lemma integrable_x2_mul_phi : Integrable (fun x : ℝ => x ^ 2 * phi x) volume := by
  have hbase : Integrable (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    exact integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := 2) (by norm_num)
  have h : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    refine hbase.congr ?_
    filter_upwards with x
    congr 1
    exact Real.rpow_natCast x 2
  have hc : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) volume :=
    h.const_mul _
  refine hc.congr ?_
  filter_upwards with x
  rw [phi_eq]
  ring_nf

lemma tendsto_x_mul_phi_zero : Tendsto (fun x : ℝ => x * phi x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have hsq_top : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hcomp : Tendsto (fun x : ℝ => (x ^ 2 / 2) ^ 1 * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq_top
  have hsqexp : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => 2 * ((x ^ 2 / 2) ^ 1 * Real.exp (-(x ^ 2 / 2)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (2 : ℝ)
    refine h2.congr' ?_
    filter_upwards with x
    ring_nf
  have hsqphi : Tendsto (fun x : ℝ => x ^ 2 * phi x) atTop (𝓝 0) := by
    have hc : Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) atTop (𝓝 0) := by
      simpa using hsqexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine hc.congr' ?_
    filter_upwards with x
    rw [phi_eq]
    ring
  refine squeeze_zero_norm' ?_ hsqphi
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos x)]
  have h0 : 0 ≤ x := by linarith
  rw [abs_of_nonneg h0]
  have hle : x ≤ x ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hle (phi_nonneg x)

lemma tendsto_neg_Phi_zero : Tendsto (fun x : ℝ => Phi (-x)) atTop (𝓝 0) :=
  tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot

lemma integral_Ioi_x_mul_phi (a : ℝ) :
    (∫ x in Set.Ioi a, x * phi x) = phi a := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -phi t) (x * phi x) x := by
    intro x _
    simpa using (phi_hasDerivAt x).neg
  have hlim : Tendsto (fun x : ℝ => -phi x) atTop (𝓝 0) := by
    simpa using phi_tendsto_atTop_zero.neg
  have hint : IntegrableOn (fun x : ℝ => x * phi x) (Set.Ioi a) volume := integrable_x_mul_phi.integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using h

lemma integral_Ioi_x2_mul_phi (a : ℝ) :
    (∫ x in Set.Ioi a, x ^ 2 * phi x) = a * phi a + Phi (-a) := by
  have hFderiv : ∀ x, HasDerivAt (fun t : ℝ => -t * phi t - Phi (-t)) (x ^ 2 * phi x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t * phi t) (-(phi x) + x ^ 2 * phi x) x := by
      have hid : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hm := hid.mul (phi_hasDerivAt x)
      convert hm using 1
      ring
    have hPhiNeg : HasDerivAt (fun t : ℝ => Phi (-t)) (-phi x) x := by
      have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hc := (Phi_hasDerivAt (-x)).comp x hneg
      simpa [Function.comp_def, phi_even] using hc
    have h2 := h1.sub hPhiNeg
    convert h2 using 1
    ring
  have hFlim : Tendsto (fun x : ℝ => -x * phi x - Phi (-x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -x * phi x) atTop (𝓝 0) := by
      simpa using tendsto_x_mul_phi_zero.neg
    have h2 := h1.sub tendsto_neg_Phi_zero
    simpa using h2
  have hint : IntegrableOn (fun x : ℝ => x ^ 2 * phi x) (Set.Ioi a) volume := integrable_x2_mul_phi.integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hFderiv x) hint hFlim
  have hFa : -a * phi a - Phi (-a) = -(a * phi a + Phi (-a)) := by ring
  rw [h, hFa]
  ring

end
end LassoFDR
namespace LassoFDR
noncomputable section

lemma phi_tendsto_atBot_zero : Tendsto phi atBot (𝓝 0) := by
  have hcomp : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  have h1 := phi_tendsto_atTop_zero.comp hcomp
  refine h1.congr' ?_
  filter_upwards with x
  exact phi_even x

lemma integral_x_mul_phi : ∫ x : ℝ, x * phi x = 0 := by
  have hderiv : ∀ x, HasDerivAt (fun t : ℝ => -phi t) (x * phi x) x := by
    intro x
    simpa using (phi_hasDerivAt x).neg
  have hf : Integrable (fun t : ℝ => -phi t) volume := integrable_phi.neg
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hderiv integrable_x_mul_phi hf
  exact h

lemma neg_Phi_tendsto_atBot : Tendsto (fun x : ℝ => Phi (-x)) atBot (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
  exact tendsto_Phi_atTop.comp h

lemma integral_x2_mul_phi : ∫ x : ℝ, x ^ 2 * phi x = 1 := by
  have hderiv : ∀ x, HasDerivAt (fun t : ℝ => -t * phi t - Phi (-t)) (x ^ 2 * phi x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t * phi t) (-(phi x) + x ^ 2 * phi x) x := by
      have hid : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hm := hid.mul (phi_hasDerivAt x)
      convert hm using 1
      ring_nf
    have hPhiNeg : HasDerivAt (fun t : ℝ => Phi (-t)) (-phi x) x := by
      have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hc := (Phi_hasDerivAt (-x)).comp x hneg
      simpa [Function.comp_def, phi_even] using hc
    have h2 := h1.sub hPhiNeg
    convert h2 using 1
    ring_nf
  have htop : Tendsto (fun x : ℝ => -x * phi x - Phi (-x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -x * phi x) atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_x_mul_phi_zero.neg
    simpa using h1.sub tendsto_neg_Phi_zero
  have hbot : Tendsto (fun x : ℝ => -x * phi x - Phi (-x)) atBot (𝓝 (-1)) := by
    have h1 : Tendsto (fun x : ℝ => -x * phi x) atBot (𝓝 0) := by
      have hx : Tendsto (fun x : ℝ => x * phi x) atBot (𝓝 0) := by
        have hcomp0 : Tendsto (fun x : ℝ => -((-x) * phi (-x))) atBot (𝓝 0) := by
          simpa using (tendsto_x_mul_phi_zero.comp tendsto_neg_atBot_atTop).neg
        refine hcomp0.congr' ?_
        filter_upwards with x
        rw [phi_even]
        ring
      simpa [neg_mul] using hx.neg
    have h2 : Tendsto (fun x : ℝ => -x * phi x - Phi (-x)) atBot (𝓝 (0 - 1)) := h1.sub neg_Phi_tendsto_atBot
    simpa using h2
  have h := integral_of_hasDerivAt_of_tendsto hderiv integrable_x2_mul_phi hbot htop
  simpa using h

lemma integral_Iio_x_mul_phi (c : ℝ) :
    (∫ x in Set.Iio c, x * phi x) = -phi c := by
  have hsplit := integral_add_compl (s := Set.Iic c) measurableSet_Iic integrable_x_mul_phi
  have hcset : (Set.Iic c)ᶜ = Set.Ioi c := by ext x; simp [Set.mem_Ioi]
  rw [hcset] at hsplit
  rw [integral_Iic_eq_integral_Iio] at hsplit
  have hoi : (∫ x in Set.Ioi c, x * phi x) = phi c := integral_Ioi_x_mul_phi c
  rw [hoi, integral_x_mul_phi] at hsplit
  linarith

lemma integral_Iio_x2_mul_phi (c : ℝ) :
    (∫ x in Set.Iio c, x ^ 2 * phi x) = 1 - (c * phi c + Phi (-c)) := by
  have hsplit := integral_add_compl (s := Set.Iic c) measurableSet_Iic integrable_x2_mul_phi
  have hcset : (Set.Iic c)ᶜ = Set.Ioi c := by ext x; simp [Set.mem_Ioi]
  rw [hcset] at hsplit
  rw [integral_Iic_eq_integral_Iio] at hsplit
  have hoi : (∫ x in Set.Ioi c, x ^ 2 * phi x) = c * phi c + Phi (-c) := integral_Ioi_x2_mul_phi c
  rw [hoi, integral_x2_mul_phi] at hsplit
  linarith

end
end LassoFDR
namespace LassoFDR
noncomputable section

lemma integrable_x_mul_phi_fun : Integrable (fun x : ℝ => x * phi x) volume := integrable_x_mul_phi
lemma integrable_x2_mul_phi_fun : Integrable (fun x : ℝ => x ^ 2 * phi x) volume := integrable_x2_mul_phi

lemma integral_Ioi_sub_sq_mul_phi (α a : ℝ) :
    (∫ w in Set.Ioi a, (w - α) ^ 2 * phi w) = (1 + α ^ 2) * Phi (-a) + (a - 2 * α) * phi a := by
  let f : ℝ → ℝ := fun w => w ^ 2 * phi w
  let g : ℝ → ℝ := fun w => (-2 * α) * (w * phi w)
  let h : ℝ → ℝ := fun w => α ^ 2 * phi w
  have hfun : (fun w : ℝ => (w - α) ^ 2 * phi w) = f + (g + h) := by
    funext w; simp only [Pi.add_apply, f, g, h]; ring_nf
  have hf : IntegrableOn f (Set.Ioi a) volume := integrable_x2_mul_phi.integrableOn
  have hg : IntegrableOn g (Set.Ioi a) volume := (integrable_x_mul_phi.integrableOn.const_mul (-2 * α))
  have hh : IntegrableOn h (Set.Ioi a) volume := integrable_phi.integrableOn.const_mul (α ^ 2)
  have h1 := integral_add hf (hg.add hh)
  have h2 := integral_add hg hh
  rw [hfun]
  calc
    (∫ w in Set.Ioi a, (f + (g + h)) w) = (∫ w in Set.Ioi a, f w) + ∫ w in Set.Ioi a, (g + h) w := by
      simpa only [Pi.add_apply] using h1
    _ = (∫ w in Set.Ioi a, f w) + ((∫ w in Set.Ioi a, g w) + ∫ w in Set.Ioi a, h w) := by
      rw [show (∫ w in Set.Ioi a, (g + h) w) = (∫ w in Set.Ioi a, g w) + ∫ w in Set.Ioi a, h w by
        simpa only [Pi.add_apply] using h2]
    _ = (1 + α ^ 2) * Phi (-a) + (a - 2 * α) * phi a := by
      simp only [f, g, h, integral_const_mul, integral_Ioi_x2_mul_phi, integral_Ioi_x_mul_phi]
      have hphi_int : (∫ w in Set.Ioi a, phi w) = Phi (-a) := by
        have hh := Phi_add_compl a
        have hh2 := Phi_neg_add_Phi a
        linarith
      rw [hphi_int]
      ring_nf

lemma integral_Iio_add_sq_mul_phi (α b : ℝ) :
    (∫ w in Set.Iio b, (w + α) ^ 2 * phi w) = (1 + α ^ 2) * Phi b - (b + 2 * α) * phi b := by
  let f : ℝ → ℝ := fun w => w ^ 2 * phi w
  let g : ℝ → ℝ := fun w => (2 * α) * (w * phi w)
  let h : ℝ → ℝ := fun w => α ^ 2 * phi w
  have hfun : (fun w : ℝ => (w + α) ^ 2 * phi w) = f + (g + h) := by
    funext w; simp only [Pi.add_apply, f, g, h]; ring_nf
  have hf : IntegrableOn f (Set.Iio b) volume := integrable_x2_mul_phi.integrableOn
  have hg : IntegrableOn g (Set.Iio b) volume := (integrable_x_mul_phi.integrableOn.const_mul (2 * α))
  have hh : IntegrableOn h (Set.Iio b) volume := integrable_phi.integrableOn.const_mul (α ^ 2)
  have h1 := integral_add hf (hg.add hh)
  have h2 := integral_add hg hh
  rw [hfun]
  calc
    (∫ w in Set.Iio b, (f + (g + h)) w) = (∫ w in Set.Iio b, f w) + ∫ w in Set.Iio b, (g + h) w := by
      simpa only [Pi.add_apply] using h1
    _ = (∫ w in Set.Iio b, f w) + ((∫ w in Set.Iio b, g w) + ∫ w in Set.Iio b, h w) := by
      rw [show (∫ w in Set.Iio b, (g + h) w) = (∫ w in Set.Iio b, g w) + ∫ w in Set.Iio b, h w by
        simpa only [Pi.add_apply] using h2]
    _ = (1 + α ^ 2) * Phi b - (b + 2 * α) * phi b := by
      simp only [f, g, h, integral_const_mul, integral_Iio_x2_mul_phi, integral_Iio_x_mul_phi]
      have hphi_int : (∫ w in Set.Iio b, phi w) = Phi b := by
        rw [← integral_Iic_eq_integral_Iio]
        rfl
      rw [hphi_int]
      have hneg : Phi (-b) = 1 - Phi b := by linarith [Phi_neg_add_Phi b]
      rw [hneg]
      ring_nf

end
end LassoFDR
namespace LassoFDR
noncomputable section

def eta (α x : ℝ) : ℝ :=
  if x < -α then x + α else if α < x then x - α else 0

lemma eta_cases {α x : ℝ} (hα : 0 < α) :
    (x < -α → eta α x = x + α) ∧
    (α < x → eta α x = x - α) ∧
    (-α ≤ x → x ≤ α → eta α x = 0) := by
  unfold eta
  constructor
  · intro hx; simp [hx]
  · constructor
    · intro hx
      have hx' : ¬ x < -α := by linarith
      simp [hx, hx']
    · intro h1 h2
      have hx1 : ¬ x < -α := by linarith
      have hx2 : ¬ α < x := by linarith
      simp [hx1, hx2]

lemma eta_sq_le_sq {α x : ℝ} (hα : 0 ≤ α) : (eta α x) ^ 2 ≤ x ^ 2 := by
  unfold eta
  split_ifs with h1 h2
  · nlinarith [h1, hα]
  · have hx0 : 0 ≤ x := by linarith
    nlinarith [h2, hα]
  · nlinarith [sq_nonneg x]

lemma measurable_eta (α : ℝ) : Measurable (eta α) := by
  unfold eta
  exact (measurable_id.add_const α).ite (measurableSet_lt measurable_id measurable_const)
    ((measurable_id.sub_const α).ite (measurableSet_lt measurable_const measurable_id) measurable_const)

lemma integrable_eta_sq_mul_phi {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun w : ℝ => (eta α w) ^ 2 * phi w) volume := by
  refine Integrable.mono' integrable_x2_mul_phi ?_ ?_
  · exact (((measurable_eta α).pow_const 2).mul continuous_phi.measurable).aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (phi_nonneg w))]
    exact mul_le_mul_of_nonneg_right (eta_sq_le_sq hα) (phi_nonneg w)

lemma integral_eta_sq_split {α : ℝ} (hα : 0 < α) :
    (∫ w : ℝ, (eta α w) ^ 2 * phi w) =
      (∫ w in Set.Ioi α, (w - α) ^ 2 * phi w) + (∫ w in Set.Iio (-α), (w + α) ^ 2 * phi w) := by
  let f : ℝ → ℝ := fun w => (eta α w) ^ 2 * phi w
  have hf : Integrable f volume := integrable_eta_sq_mul_phi hα.le
  have h_total : (∫ w : ℝ, f w) = (∫ w in Set.Iic (-α), f w) + ∫ w in Set.Ioi (-α), f w := by
    have h := integral_add_compl (s := Set.Iic (-α)) measurableSet_Iic hf
    have hc0 : (Set.Iic (-α))ᶜ = Set.Ioi (-α) := by ext x; simp [Set.mem_Ioi]
    rw [hc0] at h
    exact h.symm
  have h_ioi : (∫ w in Set.Ioi (-α), f w) =
      (∫ w in Set.Ioc (-α) α, f w) + ∫ w in Set.Ioi α, f w := by
    have hset : Set.Ioi (-α) = Set.Ioc (-α) α ∪ Set.Ioi α := by
      ext w; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h
        by_cases hw : w ≤ α
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr (lt_of_not_ge hw)
      · rintro (⟨h, _⟩ | h) <;> linarith
    have hdisj : Disjoint (Set.Ioc (-α) α) (Set.Ioi α) := by
      rw [Set.disjoint_left]; intro w h1 h2; exact not_lt.mpr h1.2 h2
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hmid : (∫ w in Set.Ioc (-α) α, f w) = 0 := by
    have : (∫ w in Set.Ioc (-α) α, f w) = ∫ w in Set.Ioc (-α) α, (0 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro w hw
      have h1 : -α ≤ w := le_of_lt hw.1
      have h2 : w ≤ α := hw.2
      have heta : eta α w = 0 := (eta_cases hα).2.2 h1 h2
      simp [f, heta]
    rw [this]
    simp
  have hleft_eq : (∫ w in Set.Iic (-α), f w) =
      ∫ w in Set.Iio (-α), (w + α) ^ 2 * phi w := by
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio ?_
    intro w hw
    have heta : eta α w = w + α := (eta_cases hα).1 hw
    simp [f, heta]
  have hright_eq : (∫ w in Set.Ioi α, f w) =
      ∫ w in Set.Ioi α, (w - α) ^ 2 * phi w := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro w hw
    have heta : eta α w = w - α := (eta_cases hα).2.1 hw
    simp [f, heta]
  calc
    (∫ w : ℝ, (eta α w) ^ 2 * phi w) = ∫ w : ℝ, f w := rfl
    _ = (∫ w in Set.Iic (-α), f w) + ∫ w in Set.Ioi (-α), f w := h_total
    _ = (∫ w in Set.Iic (-α), f w) + ((∫ w in Set.Ioc (-α) α, f w) + ∫ w in Set.Ioi α, f w) := by
      rw [h_ioi]
    _ = (∫ w in Set.Iio (-α), (w + α) ^ 2 * phi w) + ∫ w in Set.Ioi α, (w - α) ^ 2 * phi w := by
      rw [hleft_eq, hright_eq, hmid, zero_add]
    _ = (∫ w in Set.Ioi α, (w - α) ^ 2 * phi w) + ∫ w in Set.Iio (-α), (w + α) ^ 2 * phi w := by
      ring

end
end LassoFDR
namespace LassoFDR
noncomputable section

def xFn (α t : ℝ) : ℝ := Phi (t - α) + Phi (-α - t)
def EetaSq (α : ℝ) : ℝ := ∫ w : ℝ, (eta α w) ^ 2 * phi w
def yFn (α t : ℝ) : ℝ := ∫ w : ℝ, (eta α (t + w) - t) ^ 2 * phi w

lemma EetaSq_eq {α : ℝ} (hα : 0 < α) :
    EetaSq α = 2 * (1 + α ^ 2) * Phi (-α) - 2 * α * phi α := by
  rw [EetaSq, integral_eta_sq_split hα]
  rw [integral_Ioi_sub_sq_mul_phi α α, integral_Iio_add_sq_mul_phi α (-α)]
  have hp : phi (-α) = phi α := phi_even α
  rw [hp]
  ring_nf

lemma xFn_zero (α : ℝ) : xFn α 0 = 2 * Phi (-α) := by
  simp [xFn]
  ring

lemma integrable_yFn_integrand {α t : ℝ} (hα : 0 ≤ α) :
    Integrable (fun w : ℝ => (eta α (t + w) - t) ^ 2 * phi w) volume := by
  let dom : ℝ → ℝ := fun w => (2 * w ^ 2 + 8 * t ^ 2) * phi w
  have hdom : Integrable dom volume := by
    have h1 : Integrable (fun w : ℝ => (2 * w ^ 2) * phi w) volume :=
      (integrable_x2_mul_phi.const_mul (2 : ℝ)).congr (by filter_upwards with w; ring)
    have h2 : Integrable (fun w : ℝ => (8 * t ^ 2) * phi w) volume :=
      (integrable_phi.const_mul (8 * t ^ 2)).congr (by filter_upwards with w; ring)
    exact (h1.add h2).congr (by filter_upwards with w; simp [dom]; ring)
  refine Integrable.mono' hdom ?_ ?_
  · have heta : Measurable (fun w : ℝ => eta α (t + w)) := (measurable_eta α).comp (measurable_id.const_add t)
    exact ((((heta.sub measurable_const).pow_const 2).mul continuous_phi.measurable)).aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (phi_nonneg w))]
    have heta_abs : |eta α (t + w)| ≤ |t + w| := sq_le_sq.mp (eta_sq_le_sq hα)
    have htriangle : |eta α (t + w) - t| ≤ |w| + 2 * |t| := by
      calc
        |eta α (t + w) - t| ≤ |eta α (t + w)| + |t| := abs_sub _ _
        _ ≤ |t + w| + |t| := by gcongr
        _ ≤ (|t| + |w|) + |t| := by gcongr; exact abs_add_le t w
        _ = |w| + 2 * |t| := by ring
    have hy : 0 ≤ |w| + 2 * |t| := by positivity
    have hsq : (eta α (t + w) - t) ^ 2 ≤ (|w| + 2 * |t|) ^ 2 := by
      apply sq_le_sq.mpr
      simpa [abs_of_nonneg hy] using htriangle
    have hpoly : (|w| + 2 * |t|) ^ 2 ≤ 2 * w ^ 2 + 8 * t ^ 2 := by
      have hw : |w| ^ 2 = w ^ 2 := sq_abs w
      have ht : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|w| - 2 * |t|), sq_nonneg (|w| - |t|), sq_nonneg w, sq_nonneg t, abs_nonneg w, abs_nonneg t]
    calc
      (eta α (t + w) - t) ^ 2 * phi w ≤ (2 * w ^ 2 + 8 * t ^ 2) * phi w := by
        exact mul_le_mul_of_nonneg_right (le_trans hsq hpoly) (phi_nonneg w)
      _ = dom w := rfl

lemma integral_Ioc_phi {b a : ℝ} (hba : b ≤ a) :
    (∫ w in Set.Ioc b a, phi w) = Phi a - Phi b := by
  have hset : Set.Iic a = Set.Iic b ∪ Set.Ioc b a := by
    ext w
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hw
      by_cases hwb : w ≤ b
      · exact Or.inl hwb
      · exact Or.inr ⟨lt_of_not_ge hwb, hw⟩
    · rintro (hw | ⟨_, hw⟩) <;> linarith
  have hdisj : Disjoint (Set.Iic b) (Set.Ioc b a) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    exact not_lt.mpr hw1 hw2.1
  have h := setIntegral_union hdisj measurableSet_Ioc
    integrable_phi.integrableOn integrable_phi.integrableOn
  have h' : (∫ w in Set.Iic a, phi w)
      = (∫ w in Set.Iic b, phi w) + (∫ w in Set.Ioc b a, phi w) := by
    rw [hset, setIntegral_union hdisj measurableSet_Ioc
      integrable_phi.integrableOn integrable_phi.integrableOn]
  change (∫ w in Set.Ioc b a, phi w) = (∫ w in Set.Iic a, phi w) - (∫ w in Set.Iic b, phi w)
  linarith

lemma yFn_eq_formula {α t : ℝ} (hα : 0 < α) :
    yFn α t = (1 + α ^ 2) * xFn α t + t ^ 2 * (1 - xFn α t)
      - (α + t) * phi (α - t) + (t - α) * phi (α + t) := by
  let f : ℝ → ℝ := fun w => (eta α (t + w) - t) ^ 2 * phi w
  let b : ℝ := -α - t
  let a : ℝ := α - t
  have hba : b ≤ a := by simp [a, b]; linarith
  have hf : Integrable f volume := integrable_yFn_integrand hα.le
  have h_total : (∫ w : ℝ, f w) = (∫ w in Set.Iic b, f w) + ∫ w in Set.Ioi b, f w := by
    have h := integral_add_compl (s := Set.Iic b) measurableSet_Iic hf
    have hc : (Set.Iic b)ᶜ = Set.Ioi b := by ext x; simp [Set.mem_Ioi]
    rw [hc] at h
    exact h.symm
  have h_ioi : (∫ w in Set.Ioi b, f w) =
      (∫ w in Set.Ioc b a, f w) + ∫ w in Set.Ioi a, f w := by
    have hset : Set.Ioi b = Set.Ioc b a ∪ Set.Ioi a := by
      ext w; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro h
        by_cases hw : w ≤ a
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr (lt_of_not_ge hw)
      · rintro (⟨h, _⟩ | h) <;> linarith
    have hdisj : Disjoint (Set.Ioc b a) (Set.Ioi a) := by
      rw [Set.disjoint_left]; intro w h1 h2; exact not_lt.mpr h1.2 h2
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hleft_eq : (∫ w in Set.Iic b, f w) =
      ∫ w in Set.Iio b, (w + α) ^ 2 * phi w := by
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio ?_
    intro w hw
    have htb : t + w < -α := by simp [b] at hw; linarith
    have heta : eta α (t + w) = t + w + α := (eta_cases hα).1 htb
    have hsub : t + w + α - t = w + α := by ring
    simp only [f, heta, hsub]
  have hright_eq : (∫ w in Set.Ioi a, f w) =
      ∫ w in Set.Ioi a, (w - α) ^ 2 * phi w := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro w hw
    have hta : α < t + w := by simp [a] at hw; linarith
    have heta : eta α (t + w) = t + w - α := (eta_cases hα).2.1 hta
    have hsub : t + w - α - t = w - α := by ring
    simp only [f, heta, hsub]
  have hmid_eq : (∫ w in Set.Ioc b a, f w) = t ^ 2 * (Phi a - Phi b) := by
    have hfun : (∫ w in Set.Ioc b a, f w) = ∫ w in Set.Ioc b a, t ^ 2 * phi w := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro w hw
      have h1 : -α ≤ t + w := by simp [b] at hw; linarith
      have h2 : t + w ≤ α := by simp [a] at hw; linarith
      have heta : eta α (t + w) = 0 := (eta_cases hα).2.2 h1 h2
      have hsub : (0 : ℝ) - t = -t := by ring
      simp only [f, heta, hsub]
      rw [show (-t) ^ 2 = t ^ 2 by ring]
    rw [hfun, integral_const_mul]
    rw [integral_Ioc_phi hba]
  have hleft_eval : (∫ w in Set.Iio b, (w + α) ^ 2 * phi w) =
      (1 + α ^ 2) * Phi b - (b + 2 * α) * phi b :=
    integral_Iio_add_sq_mul_phi α b
  have hright_eval : (∫ w in Set.Ioi a, (w - α) ^ 2 * phi w) =
      (1 + α ^ 2) * Phi (-a) + (a - 2 * α) * phi a :=
    integral_Ioi_sub_sq_mul_phi α a
  have hPhi_b : Phi b = Phi (-α - t) := rfl
  have hPhi_neg_a : Phi (-a) = Phi (t - α) := by simp [a]
  have hPhi_a : Phi a = 1 - Phi (t - α) := by
    have h := Phi_neg_add_Phi (t - α)
    have hneg : -(t - α) = a := by simp [a]
    rw [hneg] at h
    linarith
  have hphi_b : phi b = phi (α + t) := by
    have hb' : b = -(α + t) := by simp [b]; ring
    rw [hb', phi_even]
  have hphi_a : phi a = phi (α - t) := rfl
  change (∫ w : ℝ, f w) = _
  rw [h_total, h_ioi, hleft_eq, hright_eq, hmid_eq, hleft_eval, hright_eval]
  rw [hPhi_b, hPhi_neg_a, hPhi_a, hphi_b, hphi_a]
  simp only [xFn, a]
  have hb : b + 2 * α = α - t := by simp [b]; ring
  have ha : a - 2 * α = -α - t := by simp [a]; ring
  rw [hb, ha]
  ring
end
end LassoFDR
