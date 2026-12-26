import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base

open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem cdf_interval_density_affine_integral_fe0828bf : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAC : ν ≪ (volume : Measure ℝ))
    (S : Set ℝ) (hSupport : S = ν.support)
    (F : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf ν t)
    (a b : ℝ) (hab : a < b) (g : ℝ → ℝ)
    (hFCont : ContinuousOn F (Set.Icc a b))
    (hgCont : ContinuousOn g (Set.Icc a b))
    (hgNonneg : ∀ t : ℝ, t ∈ Set.Icc a b → 0 ≤ g t)
    (hDeriv : ∀ t : ℝ, t ∈ Set.Ioo a b → HasDerivAt F (g t) t),
    ν.restrict (Set.Icc a b) =
      (volume.restrict (Set.Icc a b)).withDensity (fun t : ℝ => ENNReal.ofReal (g t)) ∧
    (∀ (x r d e : ℝ), 0 < r → d < e →
      Set.Icc d e = Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S x r →
      (fun u : ℝ => x + r * u) '' Set.Icc d e ⊆ Set.Icc a b →
      ∀ (H : ℝ → ℝ), Measurable H →
        (∃ C : ℝ, ∀ u : ℝ, |H u| ≤ C) →
        (∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → H u = 0) →
        (∫ t : ℝ, H ((t - x) / r) ∂ν) =
          r * (∫ u in Set.Icc d e, H u * g (x + r * u))) := by
  /- @proof-region region.target-node.session.42cd7e96b4319d8f begin -/
  intro ν hν hAC S hSupport F hCDF a b hab g hFCont hgCont hgNonneg hDeriv
  classical
  have haNull : ν {a} = 0 := hAC Real.volume_singleton
  have hIncrement (q : ℝ) (haq : a ≤ q) (hqb : q ≤ b) :
      ν (Set.Ioc a q) = ENNReal.ofReal (∫ t in Set.Ioc a q, g t) := by
    have hsub : Set.Icc a q ⊆ Set.Icc a b := fun t ht => ⟨ht.1, ht.2.trans hqb⟩
    have hgi : IntervalIntegrable g volume a q := by
      apply ContinuousOn.intervalIntegrable
      rw [show Set.uIcc a q = Set.Icc a q by simp [Set.uIcc, min_eq_left haq, max_eq_right haq]]
      exact hgCont.mono hsub
    have hFTC : (∫ t in a..q, g t) = F q - F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haq (hFCont.mono hsub)
        (fun t ht => hDeriv t ⟨ht.1, ht.2.trans_le hqb⟩) hgi
    rw [← intervalIntegral.integral_of_le haq, hFTC, hCDF]
    calc
      ν (Set.Ioc a q) = (cdf ν).measure (Set.Ioc a q) := by rw [ProbabilityTheory.measure_cdf]
      _ = _ := (cdf ν).measure_Ioc a q
  have hMeasure : ν.restrict (Set.Icc a b) =
      (volume.restrict (Set.Icc a b)).withDensity (fun t => ENNReal.ofReal (g t)) := by
    let μ := (volume.restrict (Set.Icc a b)).withDensity (fun t => ENNReal.ofReal (g t))
    have hμa : μ {a} = 0 := by
      apply withDensity_absolutelyContinuous (volume.restrict (Set.Icc a b))
        (fun t => ENNReal.ofReal (g t))
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null (fun _ ht => ht.1) Real.volume_singleton
    have hcut (m : Measure ℝ) (hm : m {a} = 0) (z : ℝ) (hz : a ≤ z) :
        m (Set.Iic z ∩ Set.Icc a b) = m (Set.Ioc a (min z b)) := by
      have hset : Set.Iic z ∩ Set.Icc a b = {a} ∪ Set.Ioc a (min z b) := by
        ext t
        change (t ≤ z ∧ a ≤ t ∧ t ≤ b) ↔ t = a ∨ (a < t ∧ t ≤ min z b)
        rw [le_min_iff]
        constructor
        · intro ⟨htz, hat, htb⟩
          rcases lt_or_eq_of_le hat with h | h
          · exact Or.inr ⟨h, htz, htb⟩
          · exact Or.inl h.symm
        · rintro (rfl | ⟨hat, htz, htb⟩)
          · exact ⟨hz, le_rfl, hab.le⟩
          · exact ⟨htz, hat.le, htb⟩
      have hd : Disjoint ({a} : Set ℝ) (Set.Ioc a (min z b)) := by
        simp
      rw [hset, measure_union hd measurableSet_Ioc, hm, zero_add]
    change ν.restrict (Set.Icc a b) = μ
    apply Measure.ext_of_Iic
    intro z
    rw [Measure.restrict_apply measurableSet_Iic]
    have hμ (s : Set ℝ) (hs : MeasurableSet s) :
        μ s = ∫⁻ t in s ∩ Set.Icc a b, ENNReal.ofReal (g t) := by
      simp only [μ, withDensity_apply _ hs, Measure.restrict_restrict hs]
    by_cases hz : a ≤ z
    · let q := min z b
      have haq : a ≤ q := le_min hz hab.le
      have hqb : q ≤ b := min_le_right _ _
      have hsub : Set.Ioc a q ⊆ Set.Icc a b := fun _ ht => ⟨ht.1.le, ht.2.trans hqb⟩
      calc
        ν (Set.Iic z ∩ Set.Icc a b) = ν (Set.Ioc a q) := hcut ν haNull z hz
        _ = ENNReal.ofReal (∫ t in Set.Ioc a q, g t) := hIncrement q haq hqb
        _ = μ (Set.Ioc a q) := by
          rw [hμ _ measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
          exact ofReal_integral_eq_lintegral_ofReal
            (Integrable.mono_measure
              (hgCont.integrableOn_Icc : Integrable g (volume.restrict (Set.Icc a b)))
              (Measure.restrict_mono hsub le_rfl))
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hgNonneg t (hsub ht))
        _ = μ (Set.Iic z) := by
          have hμrestrict : μ (Set.Iic z) = μ (Set.Iic z ∩ Set.Icc a b) := by
            rw [hμ _ measurableSet_Iic, hμ _ (measurableSet_Iic.inter measurableSet_Icc)]
            rw [Set.inter_assoc, Set.inter_self]
          rw [hμrestrict, hcut μ hμa z hz]
    · have hset : Set.Iic z ∩ Set.Icc a b = ∅ := by
        ext t
        exact ⟨fun ht => (hz (ht.2.1.trans ht.1)).elim, fun ht => ht.elim⟩
      rw [hμ _ measurableSet_Iic, hset]
      simp
  refine ⟨hMeasure, ?_⟩
  intro x r d e hr hde hregion himage H hH hbound hzero
  let φ : ℝ → ℝ := fun u => x + r * u
  let ψ : ℝ → ℝ := fun t => (t - x) / r
  let W := Set.Icc (φ d) (φ e)
  have hφψ (t : ℝ) : φ (ψ t) = t := by
    dsimp [φ, ψ]
    field_simp [ne_of_gt hr] <;> ring
  have hψφ (u : ℝ) : ψ (φ u) = u := by
    dsimp [φ, ψ]
    field_simp [ne_of_gt hr] <;> ring
  have hmono : StrictMono φ := by
    intro u v huv
    dsimp [φ]
    gcongr
  have hW : φ '' Set.Icc d e = W := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hmono.monotone hu.1, hmono.monotone hu.2⟩
    · intro ht
      have ht' : φ (ψ t) ∈ W := by rwa [hφψ]
      exact ⟨ψ t, ⟨hmono.le_iff_le.mp ht'.1, hmono.le_iff_le.mp ht'.2⟩, hφψ t⟩
  have hWI : W ⊆ Set.Icc a b := by
    rw [← hW]
    exact himage
  have hmW : MeasurableSet W := measurableSet_Icc
  have hlocal : (∫ t, H (ψ t) ∂ν) = ∫ t in W, H (ψ t) ∂ν := by
    rw [← integral_indicator hmW]
    apply integral_congr_ae
    have hs : ∀ᵐ t ∂ν, t ∈ S := by
      rw [hSupport]
      exact Measure.support_mem_ae
    filter_upwards [hs] with t ht
    by_cases htw : t ∈ W
    · simp [htw]
    · have hu : ψ t ∉ Set.Icc (-1 : ℝ) 1 := by
        intro hu'
        apply htw
        rw [← hW]
        refine ⟨ψ t, ?_, hφψ t⟩
        rw [hregion]
        exact ⟨hu', by change φ (ψ t) ∈ S; rwa [hφψ]⟩
      simp [htw, hzero _ hu]
  have hμW : ν.restrict W = (volume.restrict W).withDensity (fun t => ENNReal.ofReal (g t)) := by
    have h := congrArg (fun μ : Measure ℝ => μ.restrict W) hMeasure
    simpa only [Measure.restrict_restrict hmW, restrict_withDensity hmW,
      Set.inter_eq_left.mpr hWI] using h
  let g' : ℝ → ℝ := W.piecewise g (fun _ => 0)
  have hg' : Measurable g' :=
    (hgCont.mono hWI).measurable_piecewise continuous_const.continuousOn hmW
  have hgg' : ∀ᵐ t ∂volume.restrict W, g' t = g t := by
    filter_upwards [ae_restrict_mem (μ := volume) hmW] with t ht
    simp [g', ht]
  have hweighted : (∫ t in W, H (ψ t) ∂ν) = ∫ t in W, H (ψ t) * g t := by
    change (∫ t, H (ψ t) ∂ν.restrict W) = _
    have hDensity : ∀ᵐ t ∂volume.restrict W, ENNReal.ofReal (g t) = ENNReal.ofReal (g' t) :=
      hgg'.mono fun _ ht => congrArg ENNReal.ofReal ht.symm
    rw [hμW, withDensity_congr_ae hDensity]
    rw [integral_withDensity_eq_integral_toReal_smul hg'.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) hmW, hgg'] with t ht heq
    rw [heq, ENNReal.toReal_ofReal (hgNonneg t (hWI ht))]
    change g t * H (ψ t) = H (ψ t) * g t
    exact mul_comm _ _
  rw [hlocal, hweighted]
  let K : ℝ → ℝ := fun t => H (ψ t) * g t
  have hK (u : ℝ) : K (φ u) = H u * g (x + r * u) := by
    change H (ψ (φ u)) * g (φ u) = _
    rw [hψφ]
  change (∫ t in Set.Icc (φ d) (φ e), K t) =
    r * (∫ u in Set.Icc d e, H u * g (x + r * u))
  simp only [← hK, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hde.le,
    ← intervalIntegral.integral_of_le (hmono.monotone hde.le)]
  have hscale : (∫ u in d..e, K (φ u)) = r⁻¹ * (∫ t in φ d..φ e, K t) := by
    calc
      (∫ u in d..e, K (φ u)) = ∫ u in d..e, K (r * u + x) := by
        simp only [φ, add_comm x]
      _ = r⁻¹ • (∫ v in r * d..r * e, K (v + x)) :=
        intervalIntegral.integral_comp_mul_left (fun v => K (v + x)) (ne_of_gt hr)
      _ = r⁻¹ * (∫ t in φ d..φ e, K t) := by
        rw [intervalIntegral.integral_comp_add_right]
        change r⁻¹ * (∫ t in r * d + x..r * e + x, K t) = _
        simp only [φ, add_comm x]
  rw [hscale]
  field_simp [ne_of_gt hr]
  /- @proof-region region.target-node.session.42cd7e96b4319d8f end -/

end Statlib.Imported
