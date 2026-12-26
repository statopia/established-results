import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_69003117_94ea1334_f14e477a
open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_zero_absolutely_continuous_d3882c3d : ∀ (b : ℝ) (hb : 0 < b),
    polyaGammaMeasure b 0 ≪ (volume : Measure ℝ) := by
  /- @proof-region region.target-node.session.2f0eb83727135189 begin -/
  intro b hb
  letI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  have hgamma_ac : ProbabilityTheory.gammaMeasure b 1 ≪ (volume : Measure ℝ) := by
    unfold ProbabilityTheory.gammaMeasure
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  let c0 : ℝ := (1 / (2 * Real.pi ^ 2)) / (1 / 2 : ℝ) ^ 2
  have hc0 : 0 < c0 := by positivity
  have hscale_vol_ac : Measure.map (fun x : ℝ => c0 * x) (volume : Measure ℝ) ≪ volume := by
    let f : ℝ →ₗ[ℝ] ℝ := c0 • LinearMap.id
    have hdet : LinearMap.det f ≠ 0 := by
      rw [LinearMap.det_smul]
      simp [hc0.ne']
    have hmap : Measure.map f (volume : Measure ℝ) =
        ENNReal.ofReal |(LinearMap.det f)⁻¹| • (volume : Measure ℝ) :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℝ) hdet
    have hmap' : Measure.map (fun x : ℝ => c0 * x) (volume : Measure ℝ) =
        ENNReal.ofReal |(LinearMap.det f)⁻¹| • (volume : Measure ℝ) := by
      simpa [f, LinearMap.smul_apply] using hmap
    rw [hmap']
    refine Measure.AbsolutelyContinuous.mk ?_
    intro s hs hs0
    simp [Measure.smul_apply, hs0]
  have htrans_vol_ac : ∀ r : ℝ, Measure.map (fun x : ℝ => x + r) (volume : Measure ℝ) ≪ volume := by
    intro r
    have hmap : Measure.map (fun x : ℝ => x + r) (volume : Measure ℝ) = volume :=
      (inferInstance : (volume : Measure ℝ).IsAddRightInvariant).map_add_right_eq_self r
    rw [hmap]
  have hscale_meas : Measurable (fun x : ℝ => c0 * x) := by fun_prop
  have hscale_gamma_ac :
      Measure.map (fun x : ℝ => c0 * x) (ProbabilityTheory.gammaMeasure b 1) ≪
        (volume : Measure ℝ) :=
    (hgamma_ac.map hscale_meas).trans hscale_vol_ac
  have hkernel : ∀ r : ℝ,
      Measure.map (fun x : ℝ => c0 * x + r) (ProbabilityTheory.gammaMeasure b 1) ≪
        (volume : Measure ℝ) := by
    intro r
    have htrans_meas : Measurable (fun x : ℝ => x + r) := by fun_prop
    have hmap : Measure.map (fun x : ℝ => c0 * x + r)
          (ProbabilityTheory.gammaMeasure b 1) =
        Measure.map (fun x : ℝ => x + r)
          (Measure.map (fun x : ℝ => c0 * x) (ProbabilityTheory.gammaMeasure b 1)) := by
      rw [Measure.map_map]
      · rfl
      · exact htrans_meas
      · exact hscale_meas
    rw [hmap]
    exact (hscale_gamma_ac.map htrans_meas).trans (htrans_vol_ac r)
  have hgamma_support : ProbabilityTheory.gammaMeasure b 1 (Set.Iio 0) = 0 := by
    rw [ProbabilityTheory.gammaMeasure,
      MeasureTheory.withDensity_apply _ measurableSet_Iio]
    simp only [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal]
    apply MeasureTheory.setLIntegral_eq_zero measurableSet_Iio
    intro x hx
    have hneg : ¬ (0 : ℝ) ≤ x := by
      have hxneg : x < 0 := hx
      linarith
    simp [hneg]
  have hgamma_mean :
      ∫⁻ x : ℝ, ENNReal.ofReal x ∂ProbabilityTheory.gammaMeasure b 1 =
        ENNReal.ofReal b := by
    have hbase_int :
        IntegrableOn (fun x : ℝ => x ^ b * Real.exp (-x)) (Set.Ioi 0)
          (volume : Measure ℝ) := by
      simpa using integrableOn_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (s := b)
        (by linarith [hb]) le_rfl
    have hfun_eq : Set.EqOn
        (fun x : ℝ => x * ProbabilityTheory.gammaPDFReal b 1 x)
        (fun x : ℝ => (Real.Gamma b)⁻¹ * (x ^ b * Real.exp (-x)))
        (Set.Ioi 0) := by
      intro x hx
      have hxpos : 0 < x := hx
      have hxnn : 0 ≤ x := le_of_lt hxpos
      calc
        x * ProbabilityTheory.gammaPDFReal b 1 x
            = x * ((Real.Gamma b)⁻¹ * x ^ (b - 1) * Real.exp (-x)) := by
              simp [ProbabilityTheory.gammaPDFReal, hxnn]
        _ = (Real.Gamma b)⁻¹ * (x * x ^ (b - 1) * Real.exp (-x)) := by
              ring
        _ = (Real.Gamma b)⁻¹ * (x ^ b * Real.exp (-x)) := by
              have hpow : x * x ^ (b - 1) = x ^ b := by
                calc
                  x * x ^ (b - 1) = x ^ (1 : ℝ) * x ^ (b - 1) := by
                    rw [Real.rpow_one]
                  _ = x ^ ((1 : ℝ) + (b - 1)) := by
                    exact (Real.rpow_add hxpos (1 : ℝ) (b - 1)).symm
                  _ = x ^ b := by
                    congr 1
                    ring
              rw [hpow]
    have h_eq_ae :
        (fun x : ℝ => (Real.Gamma b)⁻¹ * (x ^ b * Real.exp (-x))) =ᵐ[
          (volume : Measure ℝ).restrict (Set.Ioi 0)]
          (fun x : ℝ => x * ProbabilityTheory.gammaPDFReal b 1 x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (hfun_eq hx).symm
    have hf_int_on :
        IntegrableOn (fun x : ℝ => x * ProbabilityTheory.gammaPDFReal b 1 x)
          (Set.Ioi 0) (volume : Measure ℝ) :=
      (hbase_int.const_mul ((Real.Gamma b)⁻¹)).congr h_eq_ae
    have hpoint : ∀ x : ℝ,
        ENNReal.ofReal x * ProbabilityTheory.gammaPDF b 1 x =
          ENNReal.ofReal (x * ProbabilityTheory.gammaPDFReal b 1 x) := by
      intro x
      by_cases hx : 0 ≤ x
      · rw [ProbabilityTheory.gammaPDF, ← ENNReal.ofReal_mul hx]
      · simp [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, hx]
    have hzero_out : ∀ x : ℝ, x ∉ Set.Ioi 0 →
        x * ProbabilityTheory.gammaPDFReal b 1 x = 0 := by
      intro x hx
      have hxle : x ≤ 0 := le_of_not_gt hx
      rcases lt_or_eq_of_le hxle with hxneg | rfl
      · have hnot : ¬ (0 : ℝ) ≤ x := not_le.mpr hxneg
        simp [ProbabilityTheory.gammaPDFReal, hnot]
      · simp
    have hrestrict :
        (∫⁻ x : ℝ, ENNReal.ofReal (x * ProbabilityTheory.gammaPDFReal b 1 x)) =
          ∫⁻ x : ℝ in Set.Ioi 0,
            ENNReal.ofReal (x * ProbabilityTheory.gammaPDFReal b 1 x) := by
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi]
      congr 1
      funext x
      by_cases hx : x ∈ Set.Ioi 0
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, hzero_out x hx]
    have hreal_nonneg :
        0 ≤ᶠ[ae (volume.restrict (Set.Ioi 0))]
          fun x : ℝ => x * ProbabilityTheory.gammaPDFReal b 1 x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (le_of_lt hx)
        (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x)
    have hreal_int :
        ∫ x : ℝ in Set.Ioi 0, x * ProbabilityTheory.gammaPDFReal b 1 x = b := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun_eq]
      simp_rw [MeasureTheory.integral_const_mul]
      have hint :
          ∫ x : ℝ in Set.Ioi 0, x ^ b * Real.exp (-x) = Real.Gamma (b + 1) := by
        have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := b + 1) (r := 1)
          (by linarith [hb]) zero_lt_one
        simpa [show b + 1 - 1 = b by ring, div_one, Real.one_rpow] using h
      rw [hint, Real.Gamma_add_one hb.ne']
      have hΓ : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
      field_simp [hΓ]
    have hmeas_pdf : Measurable (ProbabilityTheory.gammaPDF b 1) := by
      unfold ProbabilityTheory.gammaPDF
      exact (ProbabilityTheory.measurable_gammaPDFReal b 1).ennreal_ofReal
    have hmeas_x : Measurable (fun x : ℝ => ENNReal.ofReal x) :=
      measurable_id.ennreal_ofReal
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal x ∂ProbabilityTheory.gammaMeasure b 1
          = ∫⁻ x : ℝ,
              (ProbabilityTheory.gammaPDF b 1 * fun y => ENNReal.ofReal y) x := by
            rw [ProbabilityTheory.gammaMeasure]
            exact MeasureTheory.lintegral_withDensity_eq_lintegral_mul
              (volume : Measure ℝ) hmeas_pdf hmeas_x
      _ = ∫⁻ x : ℝ,
            ENNReal.ofReal (x * ProbabilityTheory.gammaPDFReal b 1 x) := by
            refine MeasureTheory.lintegral_congr ?_
            intro x
            simp only [Pi.mul_apply, hpoint x, mul_comm]
      _ = ∫⁻ x : ℝ in Set.Ioi 0,
            ENNReal.ofReal (x * ProbabilityTheory.gammaPDFReal b 1 x) := hrestrict
      _ = ENNReal.ofReal
            (∫ x : ℝ in Set.Ioi 0,
              x * ProbabilityTheory.gammaPDFReal b 1 x) :=
            (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int_on hreal_nonneg).symm
      _ = ENNReal.ofReal b := by rw [hreal_int]
  let w : ℕ → ℝ := fun k => (1 / (2 * Real.pi ^ 2)) / (((k : ℝ) + 1 / 2) ^ 2)
  have hw_nonneg : ∀ k : ℕ, 0 ≤ w k := by
    intro k
    unfold w
    positivity
  have h2sum : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv).2 (by norm_num)
  have hshiftsum : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
    have h := h2sum.comp_injective Nat.succ_injective
    simpa [Real.rpow_two, Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  have hw_bound : ∀ k : ℕ,
      w k ≤ (4 / (2 * Real.pi ^ 2)) * ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro k
    have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hhalf_pos : 0 < (((k + 1 : ℕ) : ℝ) / 2) := by positivity
    have hpos1 : 0 < (k : ℝ) + 1 / 2 := by linarith
    have hhalf_le : (((k + 1 : ℕ) : ℝ) / 2) ≤ (k : ℝ) + 1 / 2 := by
      push_cast
      linarith
    have hsq : (((k + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [hhalf_pos, hpos1, hhalf_le]
    have hinv : (((k : ℝ) + 1 / 2) ^ 2)⁻¹ ≤ ((((k + 1 : ℕ) : ℝ) / 2) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hhalf_pos) hsq
    have hc_nonneg : 0 ≤ 1 / (2 * Real.pi ^ 2) := by positivity
    calc
      w k = (1 / (2 * Real.pi ^ 2)) * (((k : ℝ) + 1 / 2) ^ 2)⁻¹ := by
        unfold w
        rw [div_eq_mul_inv]
      _ ≤ (1 / (2 * Real.pi ^ 2)) *
            ((((k + 1 : ℕ) : ℝ) / 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hc_nonneg
      _ = (4 / (2 * Real.pi ^ 2)) * ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          field_simp
          ring
  have hw_summable : Summable w :=
    Summable.of_nonneg_of_le hw_nonneg hw_bound
      (hshiftsum.mul_left (4 / (2 * Real.pi ^ 2)))
  let ν : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
  have hcoord_neg (k : ℕ) : ν {g : ℕ → ℝ | g k < 0} = 0 := by
    have heval : Measurable (fun g : ℕ → ℝ => g k) := measurable_pi_apply k
    change ν ((fun g : ℕ → ℝ => g k) ⁻¹' Set.Iio 0) = 0
    rw [← Measure.map_apply heval measurableSet_Iio]
    change Measure.map (fun g : ℕ → ℝ => g k)
        (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1))
        (Set.Iio 0) = 0
    rw [Measure.infinitePi_map_eval
      (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) k]
    exact hgamma_support
  have hcoord_ae : ∀ᵐ g ∂ν, ∀ k : ℕ, 0 ≤ g k := by
    rw [ae_iff]
    have hnull : ν (⋃ k : ℕ, {g : ℕ → ℝ | g k < 0}) = 0 :=
      measure_iUnion_null hcoord_neg
    refine measure_mono_null ?_ hnull
    intro g hg
    simp only [Set.mem_setOf_eq] at hg
    push_neg at hg
    obtain ⟨k, hk⟩ := hg
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  let F : (ℕ → ℝ) → ENNReal := fun g =>
    ∑' k : ℕ, ENNReal.ofReal (w k) * ENNReal.ofReal (g k)
  have hF_meas : Measurable F := by
    dsimp [F]
    refine Measurable.ennreal_tsum ?_
    intro k
    exact measurable_const.mul ((measurable_pi_apply k).ennreal_ofReal)
  have hterm (k : ℕ) :
      ∫⁻ g : ℕ → ℝ, ENNReal.ofReal (g k) ∂ν = ENNReal.ofReal b := by
    rw [← MeasureTheory.lintegral_map (μ := ν)
      (f := fun x : ℝ => ENNReal.ofReal x)
      (g := fun g : ℕ → ℝ => g k)
      measurable_id.ennreal_ofReal (measurable_pi_apply k)]
    change (∫⁻ x : ℝ, ENNReal.ofReal x ∂
      Measure.map (fun g : ℕ → ℝ => g k)
        (Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1))) = _
    rw [Measure.infinitePi_map_eval]
    exact hgamma_mean
  have hF_lintegral_eq :
      ∫⁻ g : ℕ → ℝ, F g ∂ν = ∑' k : ℕ, ENNReal.ofReal (w k * b) := by
    dsimp [F]
    calc
      ∫⁻ g : ℕ → ℝ,
          (∑' k : ℕ, ENNReal.ofReal (w k) * ENNReal.ofReal (g k)) ∂ν
          = ∑' k : ℕ,
              ∫⁻ g : ℕ → ℝ,
                ENNReal.ofReal (w k) * ENNReal.ofReal (g k) ∂ν :=
            MeasureTheory.lintegral_tsum (fun k =>
              (measurable_const.mul
                ((measurable_pi_apply k).ennreal_ofReal)).aemeasurable)
      _ = ∑' k : ℕ, ENNReal.ofReal (w k * b) := by
            congr 1 with k
            rw [MeasureTheory.lintegral_const_mul (ENNReal.ofReal (w k))
              ((measurable_pi_apply k).ennreal_ofReal)]
            rw [hterm k, ← ENNReal.ofReal_mul (hw_nonneg k)]
  have hF_lintegral_ne_top : ∫⁻ g : ℕ → ℝ, F g ∂ν ≠ ⊤ := by
    rw [hF_lintegral_eq]
    exact (hw_summable.mul_right b).tsum_ofReal_ne_top
  have hF_ae_lt_top : ∀ᵐ g ∂ν, F g < ⊤ :=
    MeasureTheory.ae_lt_top hF_meas hF_lintegral_ne_top
  have hae_summable : ∀ᵐ g ∂ν, Summable (fun k : ℕ => w k * g k) := by
    filter_upwards [hcoord_ae, hF_ae_lt_top] with g hg_nonneg hF_lt
    have htsum_eq :
        (∑' k : ℕ, ENNReal.ofReal (w k * g k)) = F g := by
      dsimp [F]
      refine tsum_congr ?_
      intro k
      rw [ENNReal.ofReal_mul (hw_nonneg k)]
    have hsum_ne_top :
        (∑' k : ℕ, ENNReal.ofReal (w k * g k)) ≠ ⊤ := by
      rw [htsum_eq]
      exact ne_of_lt hF_lt
    have hsum_nn :
        Summable (fun k : ℕ =>
          ENNReal.toNNReal (ENNReal.ofReal (w k * g k))) :=
      ENNReal.summable_toNNReal_of_tsum_ne_top hsum_ne_top
    have hsum_real_aux :
        Summable (fun k : ℕ =>
          (ENNReal.toNNReal (ENNReal.ofReal (w k * g k)) : ℝ)) :=
      NNReal.summable_coe.mpr hsum_nn
    refine hsum_real_aux.congr ?_
    intro k
    have hnonneg : 0 ≤ w k * g k :=
      mul_nonneg (hw_nonneg k) (hg_nonneg k)
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hnonneg]
  let consFun : (ℕ → ℝ) × ℝ → (ℕ → ℝ) :=
    fun p => fun n => Nat.rec (motive := fun _ => ℝ) p.2 (fun k _ => p.1 k) n
  have hcons_data := infinite_pi_cons_map_prod_94ea1334
    (ProbabilityTheory.gammaMeasure b 1) ν rfl
  have hcons_meas : Measurable consFun := hcons_data.1
  have hcons_map :
      Measure.map consFun
          (Measure.prod ν (ProbabilityTheory.gammaMeasure b 1)) = ν :=
    hcons_data.2
  let tailE : (ℕ → ℝ) → ℝ := fun h =>
    (∑' k : ℕ, ENNReal.ofReal (w (k + 1) * h k)).toReal
  have htailE_meas : Measurable tailE := by
    dsimp [tailE]
    refine Measurable.ennreal_toReal ?_
    refine Measurable.ennreal_tsum ?_
    intro k
    exact (measurable_const.mul (measurable_pi_apply k)).ennreal_ofReal
  let G : (ℕ → ℝ) → ℝ := fun g => c0 * g 0 + tailE (fun k => g (k + 1))
  have hG_meas : Measurable G := by
    dsimp [G]
    refine (measurable_const.mul (measurable_pi_apply 0)).add ?_
    exact htailE_meas.comp
      (measurable_pi_iff.mpr (fun k => measurable_pi_apply (k + 1)))
  let H : (ℕ → ℝ) × ℝ → ℝ := fun p => c0 * p.2 + tailE p.1
  have hH_meas : Measurable H := by
    dsimp [H]
    exact (measurable_const.mul measurable_snd).add
      (htailE_meas.comp measurable_fst)
  have hG_cons : G ∘ consFun = H := by
    funext p
    rfl
  have hmap_G_prod :
      Measure.map G ν =
        Measure.map H (Measure.prod ν (ProbabilityTheory.gammaMeasure b 1)) := by
    calc
      Measure.map G ν
          = Measure.map G
              (Measure.map consFun
                (Measure.prod ν (ProbabilityTheory.gammaMeasure b 1))) := by
                rw [hcons_map]
      _ = Measure.map (G ∘ consFun)
            (Measure.prod ν (ProbabilityTheory.gammaMeasure b 1)) :=
              Measure.map_map hG_meas hcons_meas
      _ = Measure.map H (Measure.prod ν (ProbabilityTheory.gammaMeasure b 1)) := by
            rw [hG_cons]
  have hH_ac :
      Measure.map H
          (Measure.prod ν (ProbabilityTheory.gammaMeasure b 1)) ≪
        (volume : Measure ℝ) := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro A hA hA_zero
    rw [Measure.map_apply hH_meas hA]
    have hs_meas : MeasurableSet {p : (ℕ → ℝ) × ℝ | H p ∈ A} := hH_meas hA
    change (Measure.prod ν (ProbabilityTheory.gammaMeasure b 1))
      {p : (ℕ → ℝ) × ℝ | H p ∈ A} = 0
    rw [Measure.prod_apply hs_meas]
    have hsec : ∀ h : ℕ → ℝ,
        (ProbabilityTheory.gammaMeasure b 1)
            (Prod.mk h ⁻¹' {p : (ℕ → ℝ) × ℝ | H p ∈ A}) = 0 := by
      intro h
      change (ProbabilityTheory.gammaMeasure b 1)
          ((fun x : ℝ => c0 * x + tailE h) ⁻¹' A) = 0
      rw [← Measure.map_apply (by fun_prop) hA]
      exact hkernel (tailE h) hA_zero
    simp_rw [hsec]
    simp
  have hG_ac : Measure.map G ν ≪ (volume : Measure ℝ) := by
    rw [hmap_G_prod]
    exact hH_ac
  let φ : (ℕ → ℝ) → ℝ := fun g =>
    (1 / (2 * Real.pi ^ 2)) *
      ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)
  have hw0 : w 0 = c0 := by
    simp [w, c0]
  have hφG : φ =ᵐ[ν] G := by
    filter_upwards [hcoord_ae, hae_summable] with g hg_nonneg hg_sum
    have hφ_eq_tsum : φ g = ∑' k : ℕ, w k * g k := by
      dsimp [φ, w]
      rw [← tsum_mul_left]
      refine tsum_congr ?_
      intro k
      ring
    have htail_sum : Summable (fun k : ℕ => w (k + 1) * g (k + 1)) :=
      hg_sum.comp_injective Nat.succ_injective
    have htail_nonneg : ∀ k : ℕ, 0 ≤ w (k + 1) * g (k + 1) := by
      intro k
      exact mul_nonneg (hw_nonneg (k + 1)) (hg_nonneg (k + 1))
    have htail_eq :
        tailE (fun k : ℕ => g (k + 1)) =
          ∑' k : ℕ, w (k + 1) * g (k + 1) := by
      dsimp [tailE]
      have htsum_ofReal :
          (∑' k : ℕ, ENNReal.ofReal (w (k + 1) * g (k + 1))) =
            ENNReal.ofReal (∑' k : ℕ, w (k + 1) * g (k + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg htail_nonneg htail_sum).symm
      rw [htsum_ofReal, ENNReal.toReal_ofReal (tsum_nonneg htail_nonneg)]
    calc
      φ g = ∑' k : ℕ, w k * g k := hφ_eq_tsum
      _ = w 0 * g 0 + ∑' k : ℕ, w (k + 1) * g (k + 1) :=
            hg_sum.tsum_eq_zero_add
      _ = c0 * g 0 + ∑' k : ℕ, w (k + 1) * g (k + 1) := by
            rw [hw0]
      _ = c0 * g 0 + tailE (fun k : ℕ => g (k + 1)) := by
            rw [htail_eq]
      _ = G g := rfl
  have hφ_ac : Measure.map φ ν ≪ (volume : Measure ℝ) := by
    rw [Measure.map_congr hφG]
    exact hG_ac
  have hparent : polyaGammaMeasure b 0 = Measure.map φ ν := by
    unfold polyaGammaMeasure
    rw [dif_pos hb]
    simp [φ, ν]
  rw [hparent]
  exact hφ_ac
  /- @proof-region region.target-node.session.2f0eb83727135189 end -/

end Statlib.Imported
