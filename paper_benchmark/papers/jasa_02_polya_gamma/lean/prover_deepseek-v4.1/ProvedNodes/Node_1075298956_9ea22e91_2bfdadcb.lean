import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_3113246806_7c1cc159_fd90b5d6
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.ProvedNodes.Node_752943288_79e0569a_f7d2c121
open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_zero_absolutely_continuous_volume_9ea22e91 : ∀ (b : ℝ) (hb : 0 < b),
    polyaGammaMeasure b 0 ≪ (volume : MeasureTheory.Measure ℝ) := by
  /- @proof-region region.target-node.session.3e65ad4359f8b33f begin -/
  intro b hb
  have hbne : b ≠ 0 := ne_of_gt hb
  have hgamma : gammaMeasure b 1 =
      (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (gammaPDFReal b 1 x)) := rfl
  let γ : Measure ℝ := gammaMeasure b 1
  letI : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hb (by norm_num)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => γ)
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => γ)
  let splitNat : ℕ ≃ Unit ⊕ ℕ :=
    { toFun := fun n => match n with | 0 => Sum.inl () | n + 1 => Sum.inr n
      invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr n => n + 1
      left_inv := by intro n; cases n <;> rfl
      right_inv := by intro s; cases s with | inl u => cases u; rfl | inr n => rfl }
  let eπ : (ℕ → ℝ) ≃ᵐ ((Unit ⊕ ℕ) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Unit ⊕ ℕ => ℝ) splitNat
  let eSum : ((Unit ⊕ ℕ) → ℝ) ≃ᵐ ((Unit → ℝ) × (ℕ → ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ℕ => ℝ)
  let eUnit : (Unit → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique Unit ℝ
  let e : (ℕ → ℝ) ≃ᵐ (ℝ × (ℕ → ℝ)) :=
    (eπ.trans eSum).trans (eUnit.prodCongr (MeasurableEquiv.refl (ℕ → ℝ)))
  let C : ℝ := 1 / (2 * Real.pi ^ 2)
  let F : (ℕ → ℝ) → ℝ := fun g =>
    C * ∑' k : ℕ, g k / (((k : ℝ) + 1 / 2) ^ 2)
  let a0 : ℝ := C / ((0 : ℝ) + 1 / 2) ^ 2
  let R : (ℕ → ℝ) → ℝ := fun h =>
    C * (∑' k : ℕ, ENNReal.ofReal (h k / (((k : ℝ) + 1 + 1 / 2) ^ 2))).toReal
  let S : ℝ × (ℕ → ℝ) → ℝ := fun p => a0 * p.1 + R p.2
  have hgamma_nonneg : γ {x : ℝ | x ≤ 0} = 0 := by
    change gammaMeasure b 1 {x : ℝ | x ≤ 0} = 0
    rw [gammaMeasure, MeasureTheory.withDensity_apply']
    have hbad : (volume.restrict {x : ℝ | x ≤ 0}) {x : ℝ | gammaPDF b 1 x ≠ 0} = 0 := by
      have hmeas0 : MeasurableSet {x : ℝ | x ≤ 0} :=
        measurableSet_le measurable_id measurable_const
      rw [Measure.restrict_apply' hmeas0]
      have hsub : {x : ℝ | gammaPDF b 1 x ≠ 0} ∩ {x : ℝ | x ≤ 0} ⊆ {(0 : ℝ)} := by
        intro x hx
        rcases hx with ⟨hxne, hxle⟩
        have hx0 : x = 0 := by
          by_contra hne
          exact hxne (gammaPDF_of_neg (lt_of_le_of_ne hxle hne))
        simp [hx0]
      exact measure_mono_null hsub (by simp : (volume : Measure ℝ) {(0 : ℝ)} = 0)
    have hae : (fun x : ℝ => gammaPDF b 1 x) =ᵐ[(volume.restrict {x : ℝ | x ≤ 0})] 0 := by
      change ∀ᵐ x ∂(volume.restrict {x : ℝ | x ≤ 0}), gammaPDF b 1 x = 0
      rw [MeasureTheory.ae_iff]
      simpa using hbad
    rw [MeasureTheory.lintegral_congr_ae hae]
    simp
  have hsumm_meas : MeasurableSet {g : ℕ → ℝ |
      Summable (fun k : ℕ => g k / (((k : ℝ) + 1 / 2) ^ 2))} := by
    let term : (ℕ → ℝ) → ℕ → ℝ := fun g k => g k / (((k : ℝ) + 1 / 2) ^ 2)
    let G : (ℕ → ℝ) → ENNReal := fun g => ∑' k : ℕ, ENNReal.ofReal |term g k|
    have hG : Measurable G := by
      apply Measurable.ennreal_tsum
      intro k
      have hk : Measurable (fun g : ℕ → ℝ => |term g k|) := by
        measurability
      exact ENNReal.measurable_ofReal.comp hk
    have hset : {g : ℕ → ℝ | Summable (fun k : ℕ => g k / (((k : ℝ) + 1 / 2) ^ 2))} =
        {g : ℕ → ℝ | G g < ⊤} := by
      ext g
      constructor
      · intro hg
        exact hg.abs.tsum_ofReal_lt_top
      · intro hGlt
        have hne : (∑' k : ℕ, ENNReal.ofReal |term g k|) ≠ ⊤ := ne_of_lt hGlt
        have hs := ENNReal.summable_toReal hne
        have hseq : (fun k : ℕ => (ENNReal.ofReal |term g k|).toReal) =
            (fun k : ℕ => |term g k|) := by
          funext k
          exact ENNReal.toReal_ofReal (abs_nonneg _)
        rw [hseq] at hs
        exact Summable.of_abs hs
    rw [hset]
    exact measurableSet_lt hG measurable_const
  have hmeasure : polyaGammaMeasure b 0 = Measure.map F P := by
    simp [polyaGammaMeasure, hb, F, C, P, γ]
  have he_apply (g : ℕ → ℝ) : e g = (g 0, fun k => g (k + 1)) := by
    simp [e, eπ, eSum, eUnit, splitNat, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.funUnique,
      MeasurableEquiv.piUnique, Equiv.piCongrLeft_apply]
    change ((MeasurableEquiv.piUnique (fun _ : Unit => ℝ)) (fun _ : Unit => g 0),
      fun k : ℕ => g (k + 1)) = (g 0, fun k : ℕ => g (k + 1))
    apply Prod.ext
    · rfl
    · rfl
  have hlaw : Measure.map e P = γ.prod Q := by
    let T : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun g => (g 0, fun k : ℕ => g (k + 1))
    have hTe : T = e := by
      funext g
      exact (he_apply g).symm
    calc
      Measure.map e P = Measure.map T P := by rw [hTe]
      _ = γ.prod Q := by
        simpa [T, P, Q, γ] using infinite_pi_head_tail_product_7c1cc159 b hb
  have hsum_ae : ∀ᵐ g ∂P,
      Summable (fun k : ℕ => g k / (((k : ℝ) + 1 / 2) ^ 2)) := by
    rw [MeasureTheory.ae_iff]
    have hz : P {g : ℕ → ℝ | Summable (fun k : ℕ => g k / (((k : ℝ) + 1 / 2) ^ 2))} = 1 := by
      simpa [P, γ] using weighted_gamma_series_summable_ae_79e0569a b hb
    have hset : {g : ℕ → ℝ | ¬ Summable (fun k : ℕ => g k / (((k : ℝ) + 1 / 2) ^ 2))} =
        {g : ℕ → ℝ | Summable (fun k : ℕ => g k / (((k : ℝ) + 1 / 2) ^ 2))}ᶜ := by
      ext g
      simp
    rw [hset, MeasureTheory.measure_compl hsumm_meas (MeasureTheory.measure_ne_top P _), hz,
      MeasureTheory.measure_univ]
    simp
  have hcoord_nonneg_P : ∀ᵐ g ∂P, ∀ k : ℕ, 0 ≤ g k := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    rw [MeasureTheory.ae_iff]
    have hmap : Measure.map (fun g : ℕ → ℝ => g k) P = γ := by
      simpa [P] using Measure.infinitePi_map_eval (fun _ : ℕ => γ) k
    have hset : {g : ℕ → ℝ | ¬ 0 ≤ g k} =
        (fun g : ℕ → ℝ => g k) ⁻¹' {x : ℝ | x < 0} := by
      ext g
      simp
    rw [hset]
    change P ((fun g : ℕ → ℝ => g k) ⁻¹' Set.Iio (0 : ℝ)) = 0
    rw [← Measure.map_apply (measurable_pi_apply k) measurableSet_Iio, hmap]
    apply measure_mono_null (s := {x : ℝ | x < 0}) (t := {x : ℝ | x ≤ 0})
    · intro x hx
      have hx' : x < 0 := by simpa using hx
      exact le_of_lt hx'
    · exact hgamma_nonneg
  have hconv : (fun g => S (e g)) =ᵐ[P] F := by
    filter_upwards [hsum_ae, hcoord_nonneg_P] with g hg hnonneg
    rw [he_apply]
    simp only [S, F, a0, R, C]
    have hRtail : (∑' k : ℕ,
        ENNReal.ofReal (g (k + 1) / (((k : ℝ) + 1 + 1 / 2) ^ 2))).toReal =
        ∑' k : ℕ, g (k + 1) / (((k : ℝ) + 1 + 1 / 2) ^ 2) := by
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.ofReal_ne_top)]
      congr 1
      funext k
      exact ENNReal.toReal_ofReal
        (div_nonneg (hnonneg (k + 1)) (sq_nonneg (((k : ℝ) + 1 + 1 / 2))))
    rw [hRtail]
    have hsplit := hg.sum_add_tsum_nat_add 1
    rw [← hsplit]
    simp only [Finset.sum_range_one, Nat.cast_add, Nat.cast_one]
    ring
  have hSmeas : Measurable S := by
    have hsumR : Measurable (fun h : ℕ → ℝ =>
        ∑' k : ℕ, ENNReal.ofReal (h k / (((k : ℝ) + 1 + 1 / 2) ^ 2))) := by
      apply Measurable.ennreal_tsum
      intro k
      have hden : Measurable (fun h : ℕ → ℝ =>
          h k / (((k : ℝ) + 1 + 1 / 2) ^ 2)) := by
        measurability
      exact ENNReal.measurable_ofReal.comp hden
    have hRmeas : Measurable R := by
      exact measurable_const.mul (ENNReal.measurable_toReal.comp hsumR)
    show Measurable (fun p : ℝ × (ℕ → ℝ) => a0 * p.1 + R p.2)
    exact (measurable_const.mul measurable_fst).add (hRmeas.comp measurable_snd)
  have hfinal : Measure.map S (γ.prod Q) ≪ (volume : Measure ℝ) := by
    haveI : IsProbabilityMeasure Q := by
      dsimp [Q]
      infer_instance
    have ha0_ne : a0 ≠ 0 := by
      simp [a0, C]
    have hprod_ac : γ.prod Q ≪ (volume : Measure ℝ).prod Q := by
      rw [show γ = (volume : Measure ℝ).withDensity
          (fun x => ENNReal.ofReal (gammaPDFReal b 1 x)) from hgamma]
      rw [MeasureTheory.prod_withDensity_left
        (f := fun x : ℝ => ENNReal.ofReal (gammaPDFReal b 1 x))
        (ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal b 1))]
      exact withDensity_absolutelyContinuous _ _
    intro A hA0
    let B : Set ℝ := MeasureTheory.toMeasurable (volume : Measure ℝ) A
    have hAB : A ⊆ B := MeasureTheory.subset_toMeasurable (volume : Measure ℝ) A
    have hBmeas : MeasurableSet B := MeasureTheory.measurableSet_toMeasurable (volume : Measure ℝ) A
    have hB0 : (volume : Measure ℝ) B = 0 := by
      rw [MeasureTheory.measure_toMeasurable]
      exact hA0
    apply measure_mono_null hAB
    rw [Measure.map_apply hSmeas hBmeas]
    have hpre_meas : MeasurableSet (S ⁻¹' B) := hSmeas hBmeas
    have hP'zero : ((volume : Measure ℝ).prod Q) (S ⁻¹' B) = 0 := by
      rw [Measure.prod_apply_symm hpre_meas]
      have hinner_zero : (fun h : ℕ → ℝ => (volume : Measure ℝ)
          ((fun x : ℝ => (x, h)) ⁻¹' (S ⁻¹' B))) = 0 := by
        funext h
        change (volume : Measure ℝ) {x : ℝ | S (x, h) ∈ B} = 0
        have hshift : (volume : Measure ℝ)
            ((fun y : ℝ => R h + y) ⁻¹' B) = 0 := by
          have hmeas_shift : Measurable (fun y : ℝ => R h + y) := by
            measurability
          have hmap := (inferInstance : (volume : Measure ℝ).IsAddHaarMeasure).map_add_left_eq_self (R h)
          rw [← Measure.map_apply hmeas_shift hBmeas, hmap]
          exact hB0
        have hset : {x : ℝ | S (x, h) ∈ B} =
            (fun x : ℝ => a0 * x) ⁻¹' ((fun y : ℝ => R h + y) ⁻¹' B) := by
          ext x
          simp [S, add_comm]
        rw [hset, Real.volume_preimage_mul_left ha0_ne, hshift, mul_zero]
      rw [hinner_zero]
      exact MeasureTheory.lintegral_zero
    exact hprod_ac hP'zero
  calc
    polyaGammaMeasure b 0 = Measure.map F P := hmeasure
    _ = Measure.map (S ∘ e) P := by
      exact (Measure.map_congr hconv).symm
    _ = Measure.map S (Measure.map e P) := by
      rw [Measure.map_map hSmeas e.measurable]
    _ = Measure.map S (γ.prod Q) := by rw [hlaw]
    _ ≪ (volume : Measure ℝ) := hfinal
  /- @proof-region region.target-node.session.3e65ad4359f8b33f end -/

end Statlib.Imported
