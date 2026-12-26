import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_tilted_product_pushforward_71863ae9 : ∀ (b psi : ℝ) (hb : 0 < b),
    Measure.map
        (fun g : ℕ → ℝ =>
          (1 / (2 * Real.pi ^ 2)) *
            ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2))
        (Measure.infinitePi fun k : ℕ =>
          ProbabilityTheory.gammaMeasure b
            (1 + (psi ^ 2 / 2) *
              (1 / (2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2))))) =
      polyaGammaMeasure b psi := by
  /- @proof-region region.target-node.session.69b085451653bb2e begin -/
  intro b psi hb
  let r : ℕ → ℝ := fun k =>
    1 + (psi ^ 2 / 2) *
      (1 / (2 * Real.pi ^ 2 * (((k : ℝ) + 1 / 2) ^ 2)))
  have hrpos : ∀ k : ℕ, 0 < r k := by
    intro k
    dsimp [r]
    positivity
  have hscale : ∀ k : ℕ,
      Measure.map (fun x : ℝ => r k * x)
          (ProbabilityTheory.gammaMeasure b (r k)) =
        ProbabilityTheory.gammaMeasure b 1 := by
    intro k
    unfold ProbabilityTheory.gammaMeasure
    have hk : 0 < r k := hrpos k
    apply Measure.ext
    intro s hs
    let f : ℝ → ℝ := fun x => r k * x
    let u : Set ℝ := f ⁻¹' s
    have hf_meas : Measurable f := by
      dsimp [f]
      measurability
    have humeas : MeasurableSet u := hf_meas hs
    have hf_inj : Set.InjOn f u := by
      intro x _ y _ hxy
      dsimp [f] at hxy
      exact mul_left_cancel₀ hk.ne' hxy
    have hderiv : ∀ x ∈ u, HasDerivWithinAt f (r k) u x := by
      intro x _
      exact (hasDerivAt_const_mul (r k)).hasDerivWithinAt
    have himage : f '' u = s := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        refine ⟨y / r k, ?_, ?_⟩
        · dsimp [u, f]
          have hcalc : r k * (y / r k) = y := by
            field_simp [hk.ne']
          simpa [hcalc] using hy
        · dsimp [f]
          field_simp [hk.ne']
    rw [Measure.map_apply hf_meas hs]
    change (volume.withDensity (gammaPDF b (r k))) u =
      (volume.withDensity (gammaPDF b 1)) s
    rw [MeasureTheory.withDensity_apply (gammaPDF b (r k)) humeas]
    rw [MeasureTheory.withDensity_apply (gammaPDF b 1) hs]
    let G : ℝ → ENNReal := fun y =>
      ENNReal.ofReal ((r k)⁻¹) * gammaPDF b (r k) (y / r k)
    have hsub := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      (s := u) (f := f) (f' := fun _ : ℝ => r k)
      humeas hderiv hf_inj G
    have hcancel : ∀ x : ℝ,
        ENNReal.ofReal |r k| * G (f x) = gammaPDF b (r k) x := by
      intro x
      have habs : |r k| = r k := abs_of_pos hk
      have hmul :
          ENNReal.ofReal (r k) * ENNReal.ofReal ((r k)⁻¹) = 1 := by
        rw [← ENNReal.ofReal_mul hk.le]
        rw [mul_inv_cancel₀ hk.ne']
        simp
      have hdiv : (r k * x) / r k = x := by
        field_simp [hk.ne']
      simp only [G, f, habs, hdiv]
      rw [← mul_assoc, hmul, one_mul]
    have hsub' : ∫⁻ y in s, G y = ∫⁻ x in u, gammaPDF b (r k) x := by
      simpa [himage, hcancel] using hsub
    have hG : ∀ y : ℝ, G y = gammaPDF b 1 y := by
      intro y
      dsimp [G]
      by_cases hy : 0 ≤ y
      · have hyc : 0 ≤ y / r k := div_nonneg hy hk.le
        rw [ProbabilityTheory.gammaPDF_of_nonneg hyc]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk.le)]
        rw [ProbabilityTheory.gammaPDF_of_nonneg hy]
        congr 1
        have harg : r k * (y / r k) = y := by
          field_simp [hk.ne']
        have hpow :
            (y / r k) ^ (b - 1) = y ^ (b - 1) / (r k) ^ (b - 1) := by
          exact Real.div_rpow hy hk.le _
        have hcpow : (r k) ^ b / (r k) ^ (b - 1) = r k := by
          have h := Real.rpow_sub hk b (b - 1)
          have hsubexp : b - (b - 1) = 1 := by ring
          rw [hsubexp, Real.rpow_one] at h
          exact h.symm
        rw [harg, hpow]
        simp only [one_mul]
        rw [show (1 : ℝ) ^ b = 1 by simp]
        calc
          (r k)⁻¹ *
              ((r k) ^ b / Real.Gamma b *
                (y ^ (b - 1) / (r k) ^ (b - 1)) *
                  Real.exp (-y)) =
              ((r k) ^ b / (r k) ^ (b - 1)) * (r k)⁻¹ *
                (1 / Real.Gamma b * y ^ (b - 1) * Real.exp (-y)) := by
                ring
          _ = r k * (r k)⁻¹ *
                (1 / Real.Gamma b * y ^ (b - 1) * Real.exp (-y)) := by
                rw [hcpow]
          _ = 1 / Real.Gamma b * y ^ (b - 1) * Real.exp (-y) := by
                field_simp [hk.ne']
      · have hyneg : y < 0 := lt_of_not_ge hy
        have hyc : y / r k < 0 := div_neg_of_neg_of_pos hyneg hk
        rw [ProbabilityTheory.gammaPDF_of_neg hyc, mul_zero,
          ProbabilityTheory.gammaPDF_of_neg hyneg]
    have hGfun : G = fun y : ℝ => gammaPDF b 1 y := funext hG
    rw [← hsub', hGfun]
  have hS : (fun g : ℕ → ℝ =>
        (1 / (2 * Real.pi ^ 2)) *
          ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)) =
      (fun h : ℕ → ℝ =>
          (1 / (2 * Real.pi ^ 2)) *
            ∑' k : ℕ,
              h k / (((k : ℝ) + 1 / 2) ^ 2 +
                psi ^ 2 / (4 * Real.pi ^ 2))) ∘
        (fun g : ℕ → ℝ => fun k : ℕ => r k * g k) := by
    funext g
    simp only [Function.comp_apply]
    congr 1
    apply tsum_congr
    intro k
    have hx : 0 < ((k : ℝ) + 1 / 2) ^ 2 := by positivity
    have hd : 0 < ((k : ℝ) + 1 / 2) ^ 2 + psi ^ 2 / (4 * Real.pi ^ 2) := by
      positivity
    dsimp [r]
    field_simp [hx.ne', hd.ne']
    ring
  haveI : ∀ k : ℕ,
      IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b (r k)) :=
    fun k => ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (hrpos k)
  haveI : ∀ _ : ℕ,
      IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  have hR : Measure.map
        (fun g : ℕ → ℝ => fun k : ℕ => r k * g k)
        (Measure.infinitePi fun k : ℕ =>
          ProbabilityTheory.gammaMeasure b (r k)) =
      Measure.infinitePi (fun _ : ℕ =>
        ProbabilityTheory.gammaMeasure b 1) := by
    simpa [hscale] using
      (MeasureTheory.Measure.infinitePi_map_pi
        (μ := fun k : ℕ => ProbabilityTheory.gammaMeasure b (r k))
        (f := fun k : ℕ => fun x : ℝ => r k * x)
        (by intro k; measurability))
  rw [polyaGammaMeasure, dif_pos hb]
  let Sψ : (ℕ → ℝ) → ℝ := fun h =>
    (1 / (2 * Real.pi ^ 2)) *
      ∑' k : ℕ,
        h k / (((k : ℝ) + 1 / 2) ^ 2 +
          psi ^ 2 / (4 * Real.pi ^ 2))
  have hSψ : AEMeasurable Sψ
      (Measure.infinitePi (fun _ : ℕ =>
        ProbabilityTheory.gammaMeasure b 1)) := by
    let ν : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ =>
      ProbabilityTheory.gammaMeasure b 1)
    change AEMeasurable Sψ ν
    have hgamma_neg0 :
        ProbabilityTheory.gammaMeasure b 1 (Set.Iio (0 : ℝ)) = 0 := by
      unfold ProbabilityTheory.gammaMeasure
      rw [MeasureTheory.withDensity_apply (ProbabilityTheory.gammaPDF b 1)
        measurableSet_Iio]
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Iio
        (fun x hx => ProbabilityTheory.gammaPDF_of_neg hx)]
      simp
    have hcoord_zero : ∀ k : ℕ,
        ν {g : ℕ → ℝ | g k < 0} = 0 := by
      intro k
      let t : ℕ → Set ℝ := fun i =>
        if i = k then Set.Iio (0 : ℝ) else Set.univ
      have hset : {g : ℕ → ℝ | g k < 0} =
          Set.pi ((↑({k} : Finset ℕ)) : Set ℕ) t := by
        ext g
        simp [t]
      rw [hset]
      have hprob : ∀ i : ℕ, IsProbabilityMeasure
          ((fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1) i) :=
        fun _ => ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
      have hpi := MeasureTheory.Measure.infinitePi_pi
        (μ := fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)
        (hμ := hprob)
        (s := ({k} : Finset ℕ)) (t := t)
        (by
          intro i _
          dsimp [t]
          split_ifs
          · exact measurableSet_Iio
          · exact MeasurableSet.univ)
      rw [hpi]
      simp [t, hgamma_neg0]
    have hpos_ae : ∀ᵐ g ∂ν, ∀ k : ℕ, 0 ≤ g k := by
      rw [MeasureTheory.ae_all_iff]
      intro k
      rw [MeasureTheory.ae_iff]
      have hset : {g : ℕ → ℝ | ¬ 0 ≤ g k} =
          {g : ℕ → ℝ | g k < 0} := by
        ext g
        simp
      rw [hset]
      exact hcoord_zero k
    let d : ℕ → ℝ := fun k =>
      ((k : ℝ) + 1 / 2) ^ 2 + psi ^ 2 / (4 * Real.pi ^ 2)
    let F : (ℕ → ℝ) → ℝ := fun h =>
      (1 / (2 * Real.pi ^ 2)) *
        (∑' k : ℕ, ENNReal.ofReal (h k / d k)).toReal
    have hFmeas : Measurable F := by
      have hterm : ∀ k : ℕ, Measurable
          (fun h : ℕ → ℝ => ENNReal.ofReal (h k / d k)) := by
        intro k
        measurability
      have hsummeas : Measurable
          (fun h : ℕ → ℝ => ∑' k : ℕ, ENNReal.ofReal (h k / d k)) :=
        Measurable.ennreal_tsum hterm
      exact measurable_const.mul
        (ENNReal.measurable_toReal.comp hsummeas)
    have htsum_nonneg_eq : ∀ (fseq : ℕ → ℝ),
        (∀ k : ℕ, 0 ≤ fseq k) →
        (∑' k : ℕ, fseq k) =
          (∑' k : ℕ, ENNReal.ofReal (fseq k)).toReal := by
      intro fseq hfseq
      by_cases hsum : Summable fseq
      · have hof := ENNReal.ofReal_tsum_of_nonneg hfseq hsum
        have hnonneg : 0 ≤ ∑' k : ℕ, fseq k := tsum_nonneg hfseq
        calc
          ∑' k : ℕ, fseq k =
              (ENNReal.ofReal (∑' k : ℕ, fseq k)).toReal := by
                rw [ENNReal.toReal_ofReal hnonneg]
          _ = (∑' k : ℕ, ENNReal.ofReal (fseq k)).toReal := by
                rw [hof]
      · have hsumEnn : (∑' k : ℕ, ENNReal.ofReal (fseq k)) = ⊤ := by
          by_contra hne
          have hbound : ∀ n : ℕ,
              ∑ i ∈ Finset.range n, fseq i ≤
                (∑' k : ℕ, ENNReal.ofReal (fseq k)).toReal := by
            intro n
            have hle_enn :
                ∑ i ∈ Finset.range n, ENNReal.ofReal (fseq i) ≤
                  ∑' k : ℕ, ENNReal.ofReal (fseq k) := by
              rw [ENNReal.tsum_eq_iSup_nat]
              exact le_iSup
                (fun n : ℕ =>
                  ∑ i ∈ Finset.range n, ENNReal.ofReal (fseq i)) n
            have hsum_toReal :
                (∑ i ∈ Finset.range n, ENNReal.ofReal (fseq i)).toReal =
                  ∑ i ∈ Finset.range n, fseq i := by
              rw [ENNReal.toReal_sum]
              · refine Finset.sum_congr rfl ?_
                intro i _
                exact ENNReal.toReal_ofReal (hfseq i)
              · intro i _
                simp
            calc
              ∑ i ∈ Finset.range n, fseq i =
                  (∑ i ∈ Finset.range n,
                    ENNReal.ofReal (fseq i)).toReal := by
                    rw [hsum_toReal]
              _ ≤ (∑' k : ℕ, ENNReal.ofReal (fseq k)).toReal := by
                    exact ENNReal.toReal_mono hne hle_enn
          have hsumm : Summable fseq :=
            summable_of_sum_range_le hfseq hbound
          exact hsum hsumm
        have hreal_tsum : (∑' k : ℕ, fseq k) = 0 :=
          tsum_eq_zero_of_not_summable hsum
        rw [hsumEnn, hreal_tsum]
        simp
    have hSψ_eq : Sψ =ᵐ[ν] F := by
      refine hpos_ae.mono ?_
      intro h hh
      dsimp [Sψ, F, d]
      congr 1
      apply htsum_nonneg_eq
      intro k
      have hdpos : 0 ≤
          ((k : ℝ) + 1 / 2) ^ 2 + psi ^ 2 / (4 * Real.pi ^ 2) := by
        positivity
      exact div_nonneg (hh k) hdpos
    exact hFmeas.aemeasurable.congr hSψ_eq.symm
  rw [← hR] at hSψ
  have hRmeas : Measurable
      (fun g : ℕ → ℝ => fun k : ℕ => r k * g k) := by
    measurability
  have hcomp := AEMeasurable.map_map_of_aemeasurable
    (μ := Measure.infinitePi fun k : ℕ =>
      ProbabilityTheory.gammaMeasure b (r k))
    (f := fun g : ℕ → ℝ => fun k : ℕ => r k * g k)
    (g := Sψ) hSψ hRmeas.aemeasurable
  rw [hR] at hcomp
  rw [← hS] at hcomp
  exact hcomp.symm
  /- @proof-region region.target-node.session.69b085451653bb2e end -/

end Statlib.Imported
