import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import LocalPolyDensity

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

lemma intervalIntegral_swap_cont {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b)) :
    (∫ u in a..b, ∫ v in a..b, f u v) = ∫ v in a..b, ∫ u in a..b, f u v := by
  have hI : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    have hc : IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b) (volume.prod volume) :=
      hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub : Set.Ioc a b ×ˢ Set.Ioc a b ⊆ Set.Icc a b ×ˢ Set.Icc a b := by
      intro z hz
      exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
    have h1 : IntegrableOn (Function.uncurry f) (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume) :=
      hc.mono_set hsub
    change Integrable (Function.uncurry f) ((volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc a b)) at h1
    rwa [← Measure.prod_restrict] at h1
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [integral_integral_swap hI]


lemma continuousOn_parametric_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun u => ∫ w in a..b, f u w) (Set.Icc a b) := by
  have hIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  intro u₀ hu₀
  have hmeas : ∀ᶠ u in 𝓝[Set.Icc a b] u₀,
      AEStronglyMeasurable (f u) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hfu : ContinuousOn (fun w => f u w) (Set.Icc a b) :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hu, hw⟩)
    have hres : volume.restrict (Set.uIoc a b) ≤ volume.restrict (Set.Icc a b) := by
      refine Measure.restrict_mono ?_ le_rfl
      intro w hw
      have := Set.uIoc_subset_uIcc hw
      rwa [hIcc] at this
    exact (hfu.aestronglyMeasurable measurableSet_Icc).mono_measure hres
  have hbound : ∀ᶠ u in 𝓝[Set.Icc a b] u₀,
      ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Set.uIoc a b → ‖f u w‖ ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    refine Eventually.of_forall ?_
    intro w hw
    have hwI : w ∈ Set.Icc a b := by
      have := Set.uIoc_subset_uIcc hw
      rwa [hIcc] at this
    exact hC (u, w) ⟨hu, hwI⟩
  have hcont : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Set.uIoc a b →
      ContinuousWithinAt (fun u => f u w) (Set.Icc a b) u₀ := by
    refine Eventually.of_forall ?_
    intro w hw
    have hwI : w ∈ Set.Icc a b := by
      have := Set.uIoc_subset_uIcc hw
      rwa [hIcc] at this
    have hmap : ContinuousWithinAt (fun u : ℝ => (u, w)) (Set.Icc a b) u₀ :=
      ContinuousWithinAt.prodMk continuousWithinAt_id continuousWithinAt_const
    have hcomp := (hf (u₀, w) ⟨hu₀, hwI⟩).comp (f := fun u : ℝ => (u, w)) hmap
      (fun u hu => ⟨hu, hwI⟩)
    simpa [Function.comp] using hcomp
  exact intervalIntegral.continuousWithinAt_of_dominated_interval (a := a) (b := b) (bound := fun _ => C)
    hmeas hbound intervalIntegrable_const hcont

lemma min_kernel_integral_eq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ u in a..b, ∫ w in a..b, min u w * g u * g w)
      = a * (∫ u in a..b, g u) ^ 2 + ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
  let G : ℝ → ℝ := fun u => ∫ t in a..u, g t
  let N : ℝ → ℝ := fun u => ∫ t in a..u, G t
  have hgint : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hg_int_u : ∀ u ∈ Set.Icc a b, IntervalIntegrable g volume a u := by
    intro u hu
    exact (hg.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩)).intervalIntegrable_of_Icc hu.1
  have hg_int_ub : ∀ u ∈ Set.Icc a b, IntervalIntegrable g volume u b := by
    intro u hu
    exact (hg.mono (by intro t ht; exact ⟨le_trans hu.1 ht.1, ht.2⟩)).intervalIntegrable_of_Icc hu.2
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    have h : IntegrableOn g (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hg.integrableOn_compact isCompact_Icc
    simpa [G, Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval (f := g) (a := a) (b := b) h
  have hGint : IntervalIntegrable G volume a b := hGcont.intervalIntegrable_of_Icc hab
  have hG_int_u : ∀ u ∈ Set.Icc a b, IntervalIntegrable G volume a u := by
    intro u hu
    exact (hGcont.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩)).intervalIntegrable_of_Icc hu.1
  have hNcont : ContinuousOn N (Set.Icc a b) := by
    have h : IntegrableOn G (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hGcont.integrableOn_compact isCompact_Icc
    simpa [N, Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval (f := G) (a := a) (b := b) h
  have hGderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt G (g u) u := by
    intro u hu
    have huI : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2.le⟩
    have hgIoo : ContinuousOn g (Set.Ioo a b) := hg.mono Set.Ioo_subset_Icc_self
    have hmeas : StronglyMeasurableAtFilter g (𝓝 u) volume :=
      hgIoo.stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hcu : ContinuousAt g u :=
      hg.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hu) Set.Ioo_subset_Icc_self)
    exact intervalIntegral.integral_hasDerivAt_right (hg_int_u u huI) hmeas hcu
  have hNderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt N (G u) u := by
    intro u hu
    have huI : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2.le⟩
    have hGIoo : ContinuousOn G (Set.Ioo a b) := hGcont.mono Set.Ioo_subset_Icc_self
    have hmeas : StronglyMeasurableAtFilter G (𝓝 u) volume :=
      hGIoo.stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hcu : ContinuousAt G u :=
      hGcont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hu) Set.Ioo_subset_Icc_self)
    exact intervalIntegral.integral_hasDerivAt_right (hG_int_u u huI) hmeas hcu
  have hGa : G a = 0 := by simp [G]
  have hNa : N a = 0 := by simp [N]
  have hinner : ∀ u ∈ Set.Icc a b,
      (∫ w in a..b, min u w * g w) = u * G b - N u := by
    intro u hu
    have hmincont1 : ContinuousOn (fun w => min u w * g w) (Set.Icc a u) :=
      (continuous_const.min continuous_id).continuousOn.mul
        (hg.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩))
    have hmincont2 : ContinuousOn (fun w => min u w * g w) (Set.Icc u b) :=
      (continuous_const.min continuous_id).continuousOn.mul
        (hg.mono (by intro t ht; exact ⟨le_trans hu.1 ht.1, ht.2⟩))
    have hmin_i1 : IntervalIntegrable (fun w => min u w * g w) volume a u :=
      hmincont1.intervalIntegrable_of_Icc hu.1
    have hmin_i2 : IntervalIntegrable (fun w => min u w * g w) volume u b :=
      hmincont2.intervalIntegrable_of_Icc hu.2
    have hsplit : (∫ w in a..b, min u w * g w) =
        (∫ w in a..u, min u w * g w) + ∫ w in u..b, min u w * g w :=
      (intervalIntegral.integral_add_adjacent_intervals hmin_i1 hmin_i2).symm
    have hleft_eq : (∫ w in a..u, min u w * g w) = ∫ w in a..u, w * g w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [Set.uIcc_of_le hu.1] at hw
      change min u w * g w = w * g w
      rw [min_eq_right hw.2]
    have hright_eq : (∫ w in u..b, min u w * g w) = ∫ w in u..b, u * g w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [Set.uIcc_of_le hu.2] at hw
      change min u w * g w = u * g w
      rw [min_eq_left hw.1]
    have hleft_ibp : (∫ w in a..u, w * g w) = u * G u - N u := by
      have hcontG : ContinuousOn G (Set.uIcc a u) := by
        rw [Set.uIcc_of_le hu.1]
        exact hGcont.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩)
      have hcontId : ContinuousOn (fun w : ℝ => w) (Set.uIcc a u) := continuousOn_id
      have hderivId : ∀ w ∈ Set.Ioo (min a u) (max a u), HasDerivAt (fun x : ℝ => x) (1 : ℝ) w := by
        intro w _
        simpa using hasDerivAt_id w
      have hderivG : ∀ w ∈ Set.Ioo (min a u) (max a u), HasDerivAt G (g w) w := by
        intro w hw
        rw [min_eq_left hu.1, max_eq_right hu.1] at hw
        exact hGderiv w ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := a) (b := u) (u := fun x : ℝ => x) (v := G) (u' := fun _ => (1 : ℝ)) (v' := g)
        hcontId hcontG hderivId hderivG (intervalIntegrable_const) (hg_int_u u hu)
      calc
        (∫ w in a..u, w * g w)
            = u * G u - a * G a - ∫ w in a..u, (1 : ℝ) * G w := hibp
        _ = u * G u - N u := by
              simp [N, hGa]
    have hright_ibp : (∫ w in u..b, u * g w) = u * (G b - G u) := by
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_interval_sub_left (f := g) hgint (hg_int_u u hu)
      rw [← hsub]
    rw [hsplit, hleft_eq, hright_eq, hleft_ibp, hright_ibp]
    ring
  have houter : (∫ u in a..b, ∫ w in a..b, min u w * g u * g w)
      = ∫ u in a..b, g u * (u * G b - N u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have huI : u ∈ Set.Icc a b := hu
    have hgr : (∫ w in a..b, min u w * g u * g w)
        = g u * ∫ w in a..b, min u w * g w := by
      have hcongr : (∫ w in a..b, min u w * g u * g w)
          = ∫ w in a..b, g u * (min u w * g w) := by
        apply intervalIntegral.integral_congr
        intro w _
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    change (∫ w in a..b, min u w * g u * g w) = g u * (u * G b - N u)
    rw [hgr, hinner u huI]
  rw [houter]
  have hg_cont : ContinuousOn g (Set.Icc a b) := hg
  have hGN_cont : ContinuousOn (fun u => u * g u) (Set.Icc a b) :=
    continuousOn_id.mul hg_cont
  have hN_g_cont : ContinuousOn (fun u => g u * N u) (Set.Icc a b) :=
    hg_cont.mul hNcont
  have hsplit_integral : (∫ u in a..b, g u * (u * G b - N u))
      = G b * (∫ u in a..b, u * g u) - (∫ u in a..b, g u * N u) := by
    have hcongr : (∫ u in a..b, g u * (u * G b - N u))
        = ∫ u in a..b, (G b * (u * g u) - g u * N u) := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    rw [hcongr]
    have hint1 : IntervalIntegrable (fun u => G b * (u * g u)) volume a b :=
      (hGN_cont.intervalIntegrable_of_Icc hab).const_mul _
    have hint2 : IntervalIntegrable (fun u => g u * N u) volume a b :=
      hN_g_cont.intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have hu_g : (∫ u in a..b, u * g u) = b * G b - ∫ u in a..b, G u := by
    have hcontId : ContinuousOn (fun w : ℝ => w) (Set.uIcc a b) := continuousOn_id
    have hcontG : ContinuousOn G (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hGcont
    have hderivId : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt (fun x : ℝ => x) (1 : ℝ) w := by
      intro w _; simpa using hasDerivAt_id w
    have hderivG : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt G (g w) w := by
      intro w hw
      rw [min_eq_left hab, max_eq_right hab] at hw
      exact hGderiv w hw
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := a) (b := b) (u := fun x : ℝ => x) (v := G) (u' := fun _ => (1 : ℝ)) (v' := g)
      hcontId hcontG hderivId hderivG (intervalIntegrable_const) hgint
    calc
      (∫ u in a..b, u * g u)
          = b * G b - a * G a - ∫ u in a..b, (1 : ℝ) * G u := hibp
      _ = b * G b - ∫ u in a..b, G u := by simp [hGa]
  have hgN : (∫ u in a..b, g u * N u) = G b * (∫ u in a..b, G u) - ∫ u in a..b, (G u) ^ 2 := by
    have hcontN : ContinuousOn N (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hNcont
    have hcontG : ContinuousOn G (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hGcont
    have hderivN : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt N (G w) w := by
      intro w hw
      rw [min_eq_left hab, max_eq_right hab] at hw
      exact hNderiv w hw
    have hderivG : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt G (g w) w := by
      intro w hw
      rw [min_eq_left hab, max_eq_right hab] at hw
      exact hGderiv w hw
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := a) (b := b) (u := N) (v := G) (u' := G) (v' := g)
      hcontN hcontG hderivN hderivG hGint hgint
    have hintN : IntervalIntegrable (fun u => G u * G u) volume a b :=
      (hGcont.mul hGcont).intervalIntegrable_of_Icc hab
    have hcongr : (∫ u in a..b, g u * N u) = ∫ u in a..b, N u * g u := by
      apply intervalIntegral.integral_congr
      intro u _; ring
    rw [hcongr, hibp]
    have hNb : N b = ∫ u in a..b, G u := rfl
    rw [hNa, hNb, zero_mul, sub_zero]
    simp_rw [sq]
    ring
  have hGb : G b = ∫ u in a..b, g u := rfl
  have hNint : IntervalIntegrable N volume a b := hNcont.intervalIntegrable_of_Icc hab
  have hR : (∫ s in a..b, (G b - G s) ^ 2)
      = (b - a) * (G b) ^ 2 - 2 * G b * (∫ u in a..b, G u) + ∫ u in a..b, (G u) ^ 2 := by
    have hcongr : (∫ s in a..b, (G b - G s) ^ 2)
        = ∫ s in a..b, ((G b) ^ 2 - 2 * G b * G s + (G s) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    rw [hcongr]
    have hintConst : IntervalIntegrable (fun _ : ℝ => (G b) ^ 2) volume a b := intervalIntegrable_const
    have hintG : IntervalIntegrable (fun s => 2 * G b * G s) volume a b := hGint.const_mul _
    have hintG2 : IntervalIntegrable (fun s => (G s) ^ 2) volume a b :=
      (hGcont.pow 2).intervalIntegrable_of_Icc hab
    calc
      (∫ s in a..b, ((G b) ^ 2 - 2 * G b * G s + (G s) ^ 2))
          = (∫ s in a..b, ((G b) ^ 2 - 2 * G b * G s)) + (∫ s in a..b, (G s) ^ 2) := by
              rw [intervalIntegral.integral_add (hintConst.sub hintG) hintG2]
      _ = ((∫ s in a..b, (G b) ^ 2) - (∫ s in a..b, 2 * G b * G s)) + (∫ s in a..b, (G s) ^ 2) := by
              rw [intervalIntegral.integral_sub hintConst hintG]
      _ = ((b - a) * (G b) ^ 2 - 2 * G b * (∫ u in a..b, G u)) + (∫ u in a..b, (G u) ^ 2) := by
              rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hsubst : (∫ s in a..b, (G b - G s) ^ 2) = ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hsI : s ∈ Set.Icc a b := hs
    have hsub := intervalIntegral.integral_interval_sub_left (f := g) hgint (hg_int_u s hsI)
    simpa [G] using congrArg (fun z => z ^ 2) hsub
  rw [hsplit_integral, hu_g, hgN, hGb]
  rw [← hsubst, hR]
  ring


namespace Kernel
variable (hk : Kernel)

lemma kernelCovMatrix_quadratic (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (v : Fin (p + 1) → ℝ) :
    v ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ v) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        ∫ w in (intervalBounds pt c).1..(intervalBounds pt c).2,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  let F : Fin (p + 1) → Fin (p + 1) → ℝ → ℝ → ℝ := fun i j u w =>
    min u w * polyVec p u i * polyVec p w j * hk.K u * hk.K w
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hFcont (i j : Fin (p + 1)) :
      ContinuousOn (Function.uncurry (F i j)) (Set.Icc a b ×ˢ Set.Icc a b) := by
    have hmin : Continuous (Function.uncurry (fun u w : ℝ => min u w)) := continuous_min
    have hpolyi : Continuous (Function.uncurry (fun u w : ℝ => polyVec p u i)) := by
      unfold polyVec
      fun_prop
    have hpolyj : Continuous (Function.uncurry (fun u w : ℝ => polyVec p w j)) := by
      unfold polyVec
      fun_prop
    have hKu : ContinuousOn (Function.uncurry (fun u _w : ℝ => hk.K u)) (Set.Icc a b ×ˢ Set.Icc a b) :=
      hKcont.comp continuousOn_fst (fun q hq => hq.1)
    have hKw : ContinuousOn (Function.uncurry (fun _u w : ℝ => hk.K w)) (Set.Icc a b ×ˢ Set.Icc a b) :=
      hKcont.comp continuousOn_snd (fun q hq => hq.2)
    exact hmin.continuousOn.mul hpolyi.continuousOn |>.mul hpolyj.continuousOn |>.mul hKu |>.mul hKw
  have hFw_int (i j : Fin (p + 1)) {u : ℝ} (hu : u ∈ Set.Icc a b) :
      IntervalIntegrable (fun w => F i j u w) volume a b := by
    have hcont : ContinuousOn (fun w => F i j u w) (Set.Icc a b) := by
      have h := (hFcont i j).comp (continuousOn_const.prodMk continuousOn_id)
        (fun w hw => ⟨hu, hw⟩)
      simpa [Function.comp, Function.uncurry] using h
    exact hcont.intervalIntegrable_of_Icc hab
  have hparam_cont (i j : Fin (p + 1)) :
      ContinuousOn (fun u => ∫ w in a..b, F i j u w) (Set.Icc a b) := by
    have h := continuousOn_parametric_intervalIntegral hab (hFcont i j)
    simpa [Function.uncurry] using h
  have hinner_eq : ∀ u ∈ Set.Icc a b,
      (∫ w in a..b, min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ w in a..b, v i * (v j * F i j u w) := by
    intro u hu
    have hcongr : (∫ w in a..b,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∫ w in a..b, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), v i * (v j * F i j u w) := by
      apply intervalIntegral.integral_congr
      intro w _
      simp only [polyVec_dotProduct]
      have hv1 : (polyOfVec p v).eval u = ∑ i : Fin (p + 1), v i * polyVec p u i := by
        rw [eval_polyOfVec]
        simp [polyVec]
      have hv2 : (polyOfVec p v).eval w = ∑ i : Fin (p + 1), v i * polyVec p w i := by
        rw [eval_polyOfVec]
        simp [polyVec]
      rw [hv1, hv2]
      calc
        ((min u w * ∑ i : Fin (p + 1), v i * polyVec p u i) *
            ∑ j : Fin (p + 1), v j * polyVec p w j) * hk.K u * hk.K w
            = (∑ i : Fin (p + 1), v i * polyVec p u i) *
                (∑ j : Fin (p + 1), v j * polyVec p w j) *
                min u w * hk.K u * hk.K w := by ring
        _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
                v i * polyVec p u i * (v j * polyVec p w j) * hk.K u * hk.K w * min u w := by
              rw [Finset.sum_mul_sum]
              simp only [Finset.sum_mul, Finset.sum_apply]
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), v i * (v j * F i j u w) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              dsimp [F]
              ring
    rw [hcongr]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finset_sum]
      intro j _
      exact (hFw_int i j hu).const_mul (v j) |>.const_mul (v i)
    · intro i _
      have hsum : IntervalIntegrable
          (fun w => ∑ j : Fin (p + 1), v i * (v j * F i j u w)) volume a b := by
        convert IntervalIntegrable.sum Finset.univ
          (fun j _ => (hFw_int i j hu).const_mul (v j) |>.const_mul (v i)) using 1
        ext w
        simp [Finset.sum_apply]
      exact hsum
  have houter_eq :
      (∫ u in a..b, ∫ w in a..b,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ u in a..b, ∫ w in a..b, v i * (v j * F i j u w) := by
    have hcongr : (∫ u in a..b, ∫ w in a..b,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∫ u in a..b, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ w in a..b, v i * (v j * F i j u w) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      exact hinner_eq u hu
    rw [hcongr]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finset_sum]
      intro j _
      have hcont : ContinuousOn (fun u => ∫ w in a..b, v i * (v j * F i j u w)) (Set.Icc a b) := by
        have h1 : ContinuousOn (fun u => v j * ∫ w in a..b, F i j u w) (Set.Icc a b) :=
          continuousOn_const.mul (hparam_cont i j)
        have h2 : ContinuousOn (fun u => v i * (v j * ∫ w in a..b, F i j u w)) (Set.Icc a b) :=
          continuousOn_const.mul h1
        simpa [mul_assoc] using h2
      exact hcont.intervalIntegrable_of_Icc hab
    · intro i _
      have hsumcont : ContinuousOn
          (fun u => ∑ j : Fin (p + 1), ∫ w in a..b, v i * (v j * F i j u w)) (Set.Icc a b) := by
        apply continuousOn_finset_sum
        intro j _
        have h1 : ContinuousOn (fun u => v j * ∫ w in a..b, F i j u w) (Set.Icc a b) :=
          continuousOn_const.mul (hparam_cont i j)
        have h2 : ContinuousOn (fun u => v i * (v j * ∫ w in a..b, F i j u w)) (Set.Icc a b) :=
          continuousOn_const.mul h1
        simpa [mul_assoc] using h2
      exact hsumcont.intervalIntegrable_of_Icc hab
  have hsum_eq : (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ u in a..b, ∫ w in a..b, v i * (v j * F i j u w))
        = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            v i * ((∫ u in a..b, ∫ w in a..b, F i j u w) * v j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∫ u in a..b, ∫ w in a..b, v i * (v j * F i j u w))
          = ∫ u in a..b, v i * (v j * ∫ w in a..b, F i j u w) := by
              apply intervalIntegral.integral_congr
              intro u _
              change (∫ w in a..b, v i * (v j * F i j u w))
                = v i * (v j * ∫ w in a..b, F i j u w)
              have hcongr2 : (∫ w in a..b, v i * (v j * F i j u w))
                  = ∫ w in a..b, (v i * v j) * F i j u w := by
                apply intervalIntegral.integral_congr
                intro w _
                ring
              rw [hcongr2, intervalIntegral.integral_const_mul]
              ring
      _ = v i * (v j * ∫ u in a..b, ∫ w in a..b, F i j u w) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = v i * ((∫ u in a..b, ∫ w in a..b, F i j u w) * v j) := by ring
  have hleft : v ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ v) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        v i * ((∫ u in a..b, ∫ w in a..b, F i j u w) * v j) := by
    simp [dotProduct, Matrix.mulVec, kernelCovMatrix, Matrix.of_apply, F, a, b, Finset.mul_sum,
      mul_assoc, mul_comm, mul_left_comm]
  rw [hleft, ← hsum_eq, ← houter_eq]

end Kernel

/-! ### Positivity of the base covariance -/

namespace Kernel
variable (hk : Kernel)

lemma base_weight_moment (p k : ℕ) (hklt : k < p + 1) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    baseDensityWeight hk.K p pt c ⬝ᵥ
        (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p k) =
      (unitVec p 1) ⟨k, hklt⟩ := by
  let S := kernelMomentMatrix hk.K p pt c
  have hSymm : Sᵀ = S := kernelMomentMatrix_transpose hk.K p pt c
  have hSunit : IsUnit S := (hk.kernelMomentMatrix_posDef p pt c hc0 hc1).isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  calc
    baseDensityWeight hk.K p pt c ⬝ᵥ (S *ᵥ unitVec p k)
        = (S *ᵥ baseDensityWeight hk.K p pt c) ⬝ᵥ unitVec p k :=
          dotProduct_mulVec_of_transpose_eq hSymm
            (baseDensityWeight hk.K p pt c) (unitVec p k)
    _ = (S *ᵥ (S⁻¹ *ᵥ unitVec p 1)) ⬝ᵥ unitVec p k := rfl
    _ = ((S * S⁻¹) *ᵥ unitVec p 1) ⬝ᵥ unitVec p k := by
          rw [Matrix.mulVec_mulVec]
    _ = (1 *ᵥ unitVec p 1) ⬝ᵥ unitVec p k := by
          rw [Matrix.mul_nonsing_inv S hSdet]
    _ = (unitVec p 1) ⟨k, hklt⟩ := by
          rw [Matrix.one_mulVec]
          exact dotProduct_unitVec (unitVec p 1) hklt

lemma integral_polyVec_dot_mul_K (p : ℕ) (v : Fin (p + 1) → ℝ)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      (polyVec p u ⬝ᵥ v) * hk.K u) =
      v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hterm : ∀ j : Fin (p + 1), IntervalIntegrable
      (fun u => v j * (polyVec p u j * hk.K u)) volume a b := by
    intro j
    have hpoly : Continuous (fun u : ℝ => polyVec p u j) := by
      unfold polyVec
      fun_prop
    exact ((hpoly.continuousOn.mul hKcont).intervalIntegrable_of_Icc hab).const_mul (v j)
  have hint_eq (j : Fin (p + 1)) :
      (∫ u in a..b, polyVec p u j * hk.K u) =
        (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) j := by
    simp only [Matrix.mulVec, kernelMomentMatrix, Matrix.of_apply, dotProduct]
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1))]
    · simp [unitVec]
      apply intervalIntegral.integral_congr
      intro u _
      simp [polyVec]
    · intro j' _ hj'
      have hne : (j' : ℕ) ≠ 0 := by
        intro h
        exact hj' (Fin.ext h)
      simp [unitVec, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  calc
    (∫ u in a..b, (polyVec p u ⬝ᵥ v) * hk.K u)
        = ∫ u in a..b, ∑ j : Fin (p + 1), v j * (polyVec p u j * hk.K u) := by
            apply intervalIntegral.integral_congr
            intro u _
            simp only [dotProduct, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
    _ = ∑ j : Fin (p + 1), ∫ u in a..b, v j * (polyVec p u j * hk.K u) :=
          intervalIntegral.integral_finset_sum (s := Finset.univ) (h := fun j _ => hterm j)
    _ = ∑ j : Fin (p + 1), v j * (∫ u in a..b, polyVec p u j * hk.K u) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [intervalIntegral.integral_const_mul]
    _ = ∑ j : Fin (p + 1),
          v j * (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hint_eq j]
    _ = v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) := by
          simp [dotProduct, mul_assoc]

lemma integral_polyVec_dot_u_mul_K (hp : 1 ≤ p) (v : Fin (p + 1) → ℝ)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      u * (polyVec p u ⬝ᵥ v) * hk.K u) =
      v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have h1lt : 1 < p + 1 := Nat.succ_lt_succ hp
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hterm : ∀ j : Fin (p + 1), IntervalIntegrable
      (fun u => v j * ((u * polyVec p u j) * hk.K u)) volume a b := by
    intro j
    have hpoly : Continuous (fun u : ℝ => u * polyVec p u j) := by
      unfold polyVec
      fun_prop
    exact ((hpoly.continuousOn.mul hKcont).intervalIntegrable_of_Icc hab).const_mul (v j)
  have hint_eq (j : Fin (p + 1)) :
      (∫ u in a..b, u * polyVec p u j * hk.K u) =
        (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) j := by
    simp only [Matrix.mulVec, kernelMomentMatrix, Matrix.of_apply, dotProduct]
    rw [Finset.sum_eq_single (⟨1, h1lt⟩ : Fin (p + 1))]
    · simp [unitVec]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [polyVec, pow_one]
      ring
    · intro j' _ hj'
      have hne : (j' : ℕ) ≠ 1 := by
        intro h
        exact hj' (Fin.ext h)
      simp [unitVec, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  calc
    (∫ u in a..b, u * (polyVec p u ⬝ᵥ v) * hk.K u)
        = ∫ u in a..b, ∑ j : Fin (p + 1), v j * ((u * polyVec p u j) * hk.K u) := by
            apply intervalIntegral.integral_congr
            intro u _
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
    _ = ∑ j : Fin (p + 1), ∫ u in a..b, v j * ((u * polyVec p u j) * hk.K u) :=
          intervalIntegral.integral_finset_sum (s := Finset.univ) (h := fun j _ => hterm j)
    _ = ∑ j : Fin (p + 1), v j * (∫ u in a..b, u * polyVec p u j * hk.K u) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [intervalIntegral.integral_const_mul]
    _ = ∑ j : Fin (p + 1),
          v j * (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hint_eq j]
    _ = v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) := by
          simp [dotProduct, mul_assoc]

end Kernel


lemma exists_Ioo_of_continuousOn_ne_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {c : ℝ} (hc : c ∈ Set.Icc a b) (hne : g c ≠ 0) :
    ∃ x ∈ Set.Ioo a b, g x ≠ 0 := by
  by_cases hca : c = a
  · subst hca
    have hcont : ContinuousWithinAt g (Set.Icc c b) c := hg c ⟨le_rfl, hab.le⟩
    have hgcabs : 0 < |g c| := abs_pos.mpr hne
    obtain ⟨δ, hδpos, hδball⟩ :=
      (Metric.continuousWithinAt_iff.mp hcont) (|g c| / 2) (half_pos hgcabs)
    let t : ℝ := min ((b - c) / 2) (δ / 2)
    have htpos : 0 < t := lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδpos)
    have htle1 : t ≤ (b - c) / 2 := min_le_left _ _
    have htle2 : t ≤ δ / 2 := min_le_right _ _
    have htlt_b : c + t < b := by
      have hb : 0 < (b - c) / 2 := half_pos (sub_pos.mpr hab)
      linarith
    let x : ℝ := c + t
    have hxIoo : x ∈ Set.Ioo c b := ⟨by dsimp [x]; linarith, by simpa [x] using htlt_b⟩
    have hxIcc : x ∈ Set.Icc c b := ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hdist : dist x c < δ := by
      rw [Real.dist_eq]
      have hxsub : x - c = t := by dsimp [x]; ring
      rw [hxsub, abs_of_pos htpos]
      linarith
    have hclose := hδball hxIcc hdist
    rw [Real.dist_eq] at hclose
    have hgx_ne : g x ≠ 0 := by
      intro hgx0
      have hclose' : |g c| < |g c| / 2 := by simpa [hgx0] using hclose
      linarith
    exact ⟨x, hxIoo, hgx_ne⟩
  · by_cases hcb : c = b
    · subst hcb
      have hcont : ContinuousWithinAt g (Set.Icc a c) c := hg c ⟨hab.le, le_rfl⟩
      have hgcabs : 0 < |g c| := abs_pos.mpr hne
      obtain ⟨δ, hδpos, hδball⟩ :=
        (Metric.continuousWithinAt_iff.mp hcont) (|g c| / 2) (half_pos hgcabs)
      let t : ℝ := min ((c - a) / 2) (δ / 2)
      have htpos : 0 < t := lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδpos)
      have htle1 : t ≤ (c - a) / 2 := min_le_left _ _
      have htle2 : t ≤ δ / 2 := min_le_right _ _
      have htgt_a : a < c - t := by
        have ha : 0 < (c - a) / 2 := half_pos (sub_pos.mpr hab)
        linarith
      let x : ℝ := c - t
      have hxIoo : x ∈ Set.Ioo a c := ⟨by simpa [x] using htgt_a, by dsimp [x]; linarith⟩
      have hxIcc : x ∈ Set.Icc a c := ⟨hxIoo.1.le, hxIoo.2.le⟩
      have hdist : dist x c < δ := by
        rw [Real.dist_eq]
        have hxsub : x - c = -t := by dsimp [x]; ring
        rw [hxsub, abs_neg, abs_of_pos htpos]
        linarith
      have hclose := hδball hxIcc hdist
      rw [Real.dist_eq] at hclose
      have hgx_ne : g x ≠ 0 := by
        intro hgx0
        have hclose' : |g c| < |g c| / 2 := by simpa [hgx0] using hclose
        linarith
      exact ⟨x, hxIoo, hgx_ne⟩
    · exact ⟨c, ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), lt_of_le_of_ne hc.2 hcb⟩, hne⟩

lemma integral_tail_sq_pos {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hgint0 : ∫ u in a..b, g u = 0)
    (hne : ∃ c ∈ Set.Ioo a b, g c ≠ 0) :
    0 < ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
  let H : ℝ → ℝ := fun s => (∫ u in s..b, g u) ^ 2
  have hab_le : a ≤ b := hab.le
  have hgint : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab_le
  have hprim : ContinuousOn (fun s => ∫ u in a..s, g u) (Set.Icc a b) := by
    have h : IntegrableOn g (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab_le]
      exact hg.integrableOn_compact isCompact_Icc
    simpa [Set.uIcc_of_le hab_le] using
      intervalIntegral.continuousOn_primitive_interval (f := g) (a := a) (b := b) h
  have hGcont : ContinuousOn (fun s => ∫ u in s..b, g u) (Set.Icc a b) := by
    have heq : Set.EqOn (fun s => ∫ u in s..b, g u)
        (fun s => (∫ u in a..b, g u) - ∫ u in a..s, g u) (Set.Icc a b) := by
      intro s hs
      have has : IntervalIntegrable g volume a s :=
        (hg.mono (by intro t ht; exact ⟨ht.1, ht.2.trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
      exact (intervalIntegral.integral_interval_sub_left hgint has).symm
    exact (continuousOn_const.sub hprim).congr heq
  have hHcont : ContinuousOn H (Set.Icc a b) := hGcont.pow 2
  by_contra hnot
  push_neg at hnot
  have hHzero_or : 0 ≤ ∫ s in a..b, H s :=
    intervalIntegral.integral_nonneg hab_le (fun s _ => sq_nonneg _)
  have hHzero : ∫ s in a..b, H s = 0 := le_antisymm hnot hHzero_or
  have hHnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a b)] H :=
    ae_of_all _ (fun _ => sq_nonneg _)
  have hHae_Ioc : H =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab_le hHnonneg
      (hHcont.intervalIntegrable_of_Icc hab_le)).mp hHzero
  have hHae_Ioo : H =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)] 0 := by
    exact ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hHae_Ioc
  have hHeq_Ioo : Set.EqOn H 0 (Set.Ioo a b) := by
    refine eqOn_of_ae_eq hHae_Ioo (hHcont.mono Set.Ioo_subset_Icc_self)
      continuousOn_const ?_
    intro s hs
    have hsub : Set.Ioo a b ⊆ closure (interior (Set.Ioo a b)) := by
      simpa [interior_Ioo] using (subset_closure : Set.Ioo a b ⊆ closure (Set.Ioo a b))
    exact hsub hs
  have hGzero_Ioo : ∀ s ∈ Set.Ioo a b, ∫ u in s..b, g u = 0 := by
    intro s hs
    have hsIcc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    have hsIoc : s ∈ Set.Ioc a b := Set.Ioo_subset_Ioc_self hs
    have hH0 : H s = 0 := hHeq_Ioo hs
    exact (sq_eq_zero_iff.mp hH0)
  have hFzero_Ioo : ∀ s ∈ Set.Ioo a b, ∫ u in a..s, g u = 0 := by
    intro s hs
    have hsIcc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    have has : IntervalIntegrable g volume a s :=
      (hg.mono (by intro t ht; exact ⟨ht.1, ht.2.trans hsIcc.2⟩)).intervalIntegrable_of_Icc hsIcc.1
    have hsub := intervalIntegral.integral_interval_sub_left hgint has
    have hGb := hGzero_Ioo s hs
    linarith
  have hae_deriv := IntervalIntegrable.ae_hasDerivAt_integral (f := g) (a := a) (b := b) hgint
  have hg_zero_ae_Ioo : g =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)] 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b → g x = 0 := by
      filter_upwards [hae_deriv] with x hx hxIoo
      have hxIcc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hxIoo
      have hderiv : HasDerivAt (fun y => ∫ t in a..y, g t) (g x) x := by
        have hxU : x ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab_le]
          exact hxIcc
        have haU : a ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab_le]
          exact ⟨le_rfl, hab_le⟩
        exact hx hxU a haU
      have hev : (fun y => ∫ t in a..y, g t) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
        exact hFzero_Ioo y hy
      have hderiv0 : HasDerivAt (fun y => ∫ t in a..y, g t) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      exact hderiv.unique hderiv0
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae
  have hGeq_Ioo : Set.EqOn g 0 (Set.Ioo a b) := by
    refine eqOn_of_ae_eq hg_zero_ae_Ioo (hg.mono Set.Ioo_subset_Icc_self)
      continuousOn_const ?_
    intro s hs
    have hsub : Set.Ioo a b ⊆ closure (interior (Set.Ioo a b)) := by
      simpa [interior_Ioo] using (subset_closure : Set.Ioo a b ⊆ closure (Set.Ioo a b))
    exact hsub hs
  obtain ⟨c, hc, hcne⟩ := hne
  exact hcne (hGeq_Ioo hc)

namespace Kernel
variable (hk : Kernel)

lemma kernelCovMatrix_quadratic_eq_min (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (v : Fin (p + 1) → ℝ) :
    v ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ v) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        ∫ w in (intervalBounds pt c).1..(intervalBounds pt c).2,
          min u w * ((polyVec p u ⬝ᵥ v) * hk.K u) *
            ((polyVec p w ⬝ᵥ v) * hk.K w) := by
  rw [hk.kernelCovMatrix_quadratic p pt c hc0 hc1 v]
  apply intervalIntegral.integral_congr
  intro u _
  apply intervalIntegral.integral_congr
  intro w _
  ring

lemma baseCovariance_pos (hp : 1 ≤ p) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < baseDensityWeight hk.K p pt c ⬝ᵥ
      (kernelCovMatrix hk.K p pt c *ᵥ baseDensityWeight hk.K p pt c) := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  let w0 := baseDensityWeight hk.K p pt c
  let S := kernelMomentMatrix hk.K p pt c
  let g : ℝ → ℝ := fun u => (polyVec p u ⬝ᵥ w0) * hk.K u
  have hab : a < b := intervalBounds_lt pt c hc0
  have hab_le : a ≤ b := hab.le
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    have hpoly : Continuous (fun u : ℝ => polyVec p u ⬝ᵥ w0) := by
      unfold polyVec
      fun_prop
    exact hpoly.continuousOn.mul hKcont
  have hw0_ne : w0 ≠ 0 := by
    intro hzero
    have hSunit : IsUnit S := (hk.kernelMomentMatrix_posDef p pt c hc0 hc1).isUnit
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
    have hS_w0 : S *ᵥ w0 = unitVec p 1 := by
      dsimp [w0, S, baseDensityWeight]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSdet]
      exact Matrix.one_mulVec _
    have : unitVec p 1 = 0 := by
      rw [← hS_w0, hzero, Matrix.mulVec_zero]
    have hval : (unitVec p 1) (⟨1, Nat.succ_lt_succ hp⟩ : Fin (p + 1)) = 1 := by
      simp [unitVec]
    have : (1 : ℝ) = 0 := by
      rw [← hval, this, Pi.zero_apply]
    norm_num at this
  have hInt_poly_pos := hk.integral_poly_sq_mul_pos p pt c hc0 hc1 hw0_ne
  let Fpoly : ℝ → ℝ := fun u => ((polyOfVec p w0).eval u) ^ 2 * hk.K u
  have hFpoly_cont : ContinuousOn Fpoly (Set.Icc a b) := by
    dsimp [Fpoly]
    exact (Polynomial.continuous (polyOfVec p w0)).pow 2 |>.continuousOn.mul hKcont
  have hFpoly_nonneg : ∀ u ∈ Set.Icc a b, 0 ≤ Fpoly u := by
    intro u _
    dsimp [Fpoly]
    exact mul_nonneg (sq_nonneg _) (hk.h_nonneg u)
  have hExists_poly_pos : ∃ u ∈ Set.Icc a b, 0 < Fpoly u := by
    by_contra hnone
    push_neg at hnone
    have hFae : Fpoly =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a b)] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with u hu
      have huIcc : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2⟩
      have hle : Fpoly u ≤ 0 := hnone u huIcc
      exact le_antisymm hle (hFpoly_nonneg u huIcc)
    have hFint_zero : ∫ u in a..b, Fpoly u = 0 := by
      rw [intervalIntegral.integral_of_le hab_le]
      exact integral_eq_zero_of_ae hFae
    have hpos' : 0 < ∫ u in a..b, Fpoly u := by
      simpa [a, b, Fpoly] using hInt_poly_pos
    linarith
  obtain ⟨u0, hu0Icc, hu0pos⟩ := hExists_poly_pos
  have hg_u0_ne : g u0 ≠ 0 := by
    intro hgu
    dsimp [g] at hgu
    have hpoly_eval : (polyVec p u0 ⬝ᵥ w0) = (polyOfVec p w0).eval u0 :=
      polyVec_dotProduct w0 u0
    rw [hpoly_eval] at hgu
    have hmul : (polyOfVec p w0).eval u0 * hk.K u0 = 0 := hgu
    have hF0 : Fpoly u0 = 0 := by
      dsimp [Fpoly]
      calc
        ((polyOfVec p w0).eval u0) ^ 2 * hk.K u0
            = ((polyOfVec p w0).eval u0) * ((polyOfVec p w0).eval u0 * hk.K u0) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    linarith
  obtain ⟨c0, hc0Ioo, hc0_ne⟩ :=
    exists_Ioo_of_continuousOn_ne_zero hab hgcont hu0Icc hg_u0_ne
  have hIntg : ∫ u in a..b, g u = w0 ⬝ᵥ (S *ᵥ unitVec p 0) := by
    simpa [g, w0, S, a, b] using hk.integral_polyVec_dot_mul_K p w0 pt c hc0 hc1
  have hdot0 : w0 ⬝ᵥ (S *ᵥ unitVec p 0) = 0 := by
    have h0lt : 0 < p + 1 := Nat.succ_pos p
    have hbw := hk.base_weight_moment p 0 h0lt pt c hc0 hc1
    have hunit0 : (unitVec p 1) (⟨0, h0lt⟩ : Fin (p + 1)) = 0 := by
      simp [unitVec, show (0 : ℕ) ≠ 1 by norm_num]
    simpa [w0, S, hunit0] using hbw
  have hgint0 : ∫ u in a..b, g u = 0 := by
    rw [hIntg, hdot0]
  have hquad : w0 ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ w0) =
      ∫ u in a..b, ∫ w in a..b, min u w * g u * g w := by
    have h := hk.kernelCovMatrix_quadratic_eq_min p pt c hc0 hc1 w0
    simpa [a, b, g, mul_assoc] using h
  have hmin := min_kernel_integral_eq hab_le hgcont
  have htailpos : 0 < ∫ s in a..b, (∫ u in s..b, g u) ^ 2 :=
    integral_tail_sq_pos hab hgcont hgint0 ⟨c0, hc0Ioo, hc0_ne⟩
  calc
    0 < ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := htailpos
    _ = a * (∫ u in a..b, g u) ^ 2 + ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
          rw [hgint0]
          ring
    _ = ∫ u in a..b, ∫ w in a..b, min u w * g u * g w := hmin.symm
    _ = w0 ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ w0) := hquad.symm

end Kernel


namespace DGP
variable {p : ℕ} (d : DGP p)

lemma varianceScalar_pos (hk : Kernel) (hp : 1 ≤ p) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) :
    0 < d.varianceScalar hk.K x pt c := by
  rw [d.varianceScalar_eq_f_mul_base hk pt c hc0 hc1 hx]
  exact mul_pos (d.hf_pos x hx) (hk.baseCovariance_pos hp pt c hc0 hc1)

lemma exists_varianceScalar_lower (hk : Kernel) (hp : 1 ≤ p) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ m > 0, ∀ x ∈ Set.Icc d.xL d.xU, m ≤ d.varianceScalar hk.K x pt c := by
  obtain ⟨mf, hmfpos, hmf⟩ := d.exists_f_pos_lower
  let B := baseDensityWeight hk.K p pt c ⬝ᵥ
    (kernelCovMatrix hk.K p pt c *ᵥ baseDensityWeight hk.K p pt c)
  have hBpos : 0 < B := hk.baseCovariance_pos hp pt c hc0 hc1
  refine ⟨mf * B, mul_pos hmfpos hBpos, ?_⟩
  intro x hx
  rw [d.varianceScalar_eq_f_mul_base hk pt c hc0 hc1 hx]
  exact mul_le_mul_of_nonneg_right (hmf x hx) hBpos.le

lemma exists_f_abs_bound_all : ∃ M ≥ 0, ∀ t : ℝ, |d.f t| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := d.exists_f_abs_bound
  refine ⟨M, hM0, ?_⟩
  intro t
  by_cases ht : t ∈ Set.Icc d.xL d.xU
  · exact hM t ht
  · have hz : d.f t = 0 := by
      apply d.hf_support
      have hnot : ¬ (d.xL ≤ t ∧ t ≤ d.xU) := by simpa [Set.mem_Icc] using ht
      rcases not_and_or.mp hnot with hlt | hgt
      · exact Or.inl (not_le.mp hlt)
      · exact Or.inr (not_le.mp hgt)
    rw [hz, abs_zero]
    exact hM0

end DGP

noncomputable def linInfluenceKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (w : Fin (p + 1) → ℝ) (x h t u : ℝ) : ℝ :=
  ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
    (K u * d.f (x + h * u)) * (polyVec p u ⬝ᵥ w)

lemma measurable_linInfluenceKernel {p : ℕ} (d : DGP p) (hk : Kernel)
    (w : Fin (p + 1) → ℝ) (x h : ℝ) :
    Measurable (Function.uncurry (linInfluenceKernel d hk.K w x h)) := by
  have hmeas_le : MeasurableSet {z : ℝ × ℝ | z.1 ≤ x + h * z.2} := by
    exact measurableSet_le measurable_fst (measurable_const.add (measurable_const.mul measurable_snd))
  have hind : Measurable (fun z : ℝ × ℝ =>
      (if z.1 ≤ x + h * z.2 then (1 : ℝ) else 0)) :=
    Measurable.ite hmeas_le measurable_const measurable_const
  have hFarg : Measurable (fun z : ℝ × ℝ => d.F (x + h * z.2)) :=
    d.measurable_F.comp (measurable_const.add (measurable_const.mul measurable_snd))
  have hKarg : Measurable (fun z : ℝ × ℝ => hk.K z.2) :=
    hk.measurable.comp measurable_snd
  have hfarg : Measurable (fun z : ℝ × ℝ => d.f (x + h * z.2)) :=
    d.hf_meas.comp (measurable_const.add (measurable_const.mul measurable_snd))
  have hpoly : Measurable (fun z : ℝ × ℝ => polyVec p z.2 ⬝ᵥ w) := by
    have hcont : Continuous (fun u : ℝ => (polyOfVec p w).eval u) :=
      Polynomial.continuous (polyOfVec p w)
    have heq : (fun z : ℝ × ℝ => polyVec p z.2 ⬝ᵥ w) =
        fun z => (polyOfVec p w).eval z.2 := by
      funext z
      exact polyVec_dotProduct w z.2
    rw [heq]
    exact hcont.measurable.comp measurable_snd
  unfold Function.uncurry linInfluenceKernel
  exact (hind.sub hFarg).mul (hKarg.mul hfarg) |>.mul hpoly

lemma intervalIntegrable_of_bound_Ioc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} {C : ℝ}
    (hg : Measurable g) (hC : ∀ u ∈ Set.Ioc a b, |g u| ≤ C) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.of_bound (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with u hu
      simpa [Real.norm_eq_abs] using hC u hu)

lemma DGP.linInfluence_measurable_coord (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ)
    (k : Fin (p + 1)) :
    Measurable (fun t => linInfluence d hk.K x pt c h k t) := by
  have hjoint : Measurable (Function.uncurry (fun (t : ℝ) (u : ℝ) =>
      ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
        (hk.K u * d.f (x + h * u)) * polyVec p u k)) := by
    have hmeas_le : MeasurableSet {z : ℝ × ℝ | z.1 ≤ x + h * z.2} :=
      measurableSet_le measurable_fst (measurable_const.add (measurable_const.mul measurable_snd))
    have hind : Measurable (fun z : ℝ × ℝ =>
        (if z.1 ≤ x + h * z.2 then (1 : ℝ) else 0)) :=
      Measurable.ite hmeas_le measurable_const measurable_const
    have hFarg : Measurable (fun z : ℝ × ℝ => d.F (x + h * z.2)) :=
      d.measurable_F.comp (measurable_const.add (measurable_const.mul measurable_snd))
    have hKarg : Measurable (fun z : ℝ × ℝ => hk.K z.2) :=
      hk.measurable.comp measurable_snd
    have hfarg : Measurable (fun z : ℝ × ℝ => d.f (x + h * z.2)) :=
      d.hf_meas.comp (measurable_const.add (measurable_const.mul measurable_snd))
    have hpoly : Measurable (fun z : ℝ × ℝ => polyVec p z.2 k) := by
      have hcont : Continuous (fun u : ℝ => polyVec p u k) := by
        unfold polyVec
        fun_prop
      exact hcont.measurable.comp measurable_snd
    unfold Function.uncurry
    exact (hind.sub hFarg).mul (hKarg.mul hfarg) |>.mul hpoly
  have hinterval : Measurable (fun t => ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
        (hk.K u * d.f (x + h * u)) * polyVec p u k) := by
    let a := (intervalBounds pt c).1
    let b := (intervalBounds pt c).2
    let F : ℝ → ℝ → ℝ := fun t u =>
      ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
        (hk.K u * d.f (x + h * u)) * polyVec p u k
    have hjoint' : Measurable (Function.uncurry F) := by
      simpa [F] using hjoint
    have hsm : StronglyMeasurable (Function.uncurry F) := hjoint'.stronglyMeasurable
    rcases le_total a b with hab | hba
    · have hEq : (fun t => ∫ u in a..b, F t u) =
          fun t => ∫ u, F t u ∂(volume.restrict (Set.Ioc a b)) := by
        funext t
        rw [intervalIntegral.integral_of_le hab]
      rw [show (fun t => ∫ u in a..b, F t u) = _ from hEq]
      exact (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))).measurable
    · have hEq : (fun t => ∫ u in a..b, F t u) =
          fun t => -∫ u, F t u ∂(volume.restrict (Set.Ioc b a)) := by
        funext t
        rw [intervalIntegral.integral_of_ge hba]
      rw [show (fun t => ∫ u in a..b, F t u) = _ from hEq]
      have hsm' : StronglyMeasurable
          (fun t => ∫ u, Function.uncurry F (t, u) ∂(volume.restrict (Set.Ioc b a))) :=
        hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))
      exact hsm'.neg.measurable
  simpa [linInfluence] using hinterval

end

end LocalPolyDensity
