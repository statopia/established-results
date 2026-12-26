import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Vocabulary
import ProverJobs.job_b9598c77_0a41_4e1b_b4e4_55716f586029.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false in
theorem polya_gamma_infinite_pi_expectation_4704dd4e : ∀ (b psi : ℝ) (hb : 0 < b),
    (∫ g : ℕ → ℝ,
        Real.exp (-((1 / (2 * Real.pi ^ 2)) *
          (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) *
          (psi ^ 2 / 2)))
      ∂(Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)))
    = ∏' k : ℕ,
        Real.rpow
          (1 + psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2))
          (-b) := by
  /- @proof-region region.target-node.session.581e5fbaab5f644a begin -/
  intro b psi hb
  let t : ℝ := psi ^ 2 / 2
  have ht : 0 ≤ t := by
    dsimp [t]
    positivity
  let c : ℕ → ℝ := fun k =>
    2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum_c : Summable c := by
    have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hbase
    have hmul : Summable (fun k : ℕ =>
        (2 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)) :=
      hshift.mul_left (2 / Real.pi ^ 2)
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hmul
    · dsimp [c]
      positivity
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hden_pos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
      have hden2_pos : 0 < (2 * (k : ℝ) + 1) ^ 2 := by positivity
      have hle : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
      have hrec : 1 / (2 * (k : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le hden_pos hle
      have hC : 0 ≤ 2 / Real.pi ^ 2 := by positivity
      calc
        c k = (2 / Real.pi ^ 2) * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
          dsimp [c]
          field_simp [hpi.ne']
        _ ≤ (2 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hrec hC
  have hpdf_fun : ProbabilityTheory.gammaPDF b 1 =
      fun x : ℝ => ENNReal.ofReal (ProbabilityTheory.gammaPDFReal b 1 x) := by
    funext x
    rw [ProbabilityTheory.gammaPDF_eq]
    rfl
  have hmeas_pdf : Measurable (ProbabilityTheory.gammaPDF b 1) := by
    rw [hpdf_fun]
    exact (ProbabilityTheory.measurable_gammaPDFReal b 1).ennreal_ofReal
  have hpdf_lt : ∀ᵐ x : ℝ ∂(MeasureTheory.volume : Measure ℝ),
      ProbabilityTheory.gammaPDF b 1 x < ⊤ := by
    rw [hpdf_fun]
    exact ae_of_all _ (fun x => ENNReal.ofReal_lt_top)
  have htoReal_pdf : ∀ x : ℝ, (ProbabilityTheory.gammaPDF b 1 x).toReal =
      ProbabilityTheory.gammaPDFReal b 1 x := by
    intro x
    rw [hpdf_fun]
    exact ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg hb (by norm_num) x)
  have hgamma : ∀ s : ℝ, 0 ≤ s →
      (∫ x : ℝ, Real.exp (-(s * x)) ∂ ProbabilityTheory.gammaMeasure b 1)
        = Real.rpow (1 + s) (-b) := by
    intro s hs
    rw [show ProbabilityTheory.gammaMeasure b 1 =
        MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1) by rfl]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := ProbabilityTheory.gammaPDF b 1)
      (g := fun x : ℝ => Real.exp (-(s * x)))
      hmeas_pdf hpdf_lt]
    have hcongr : (fun x : ℝ =>
          (ProbabilityTheory.gammaPDF b 1 x).toReal • Real.exp (-(s * x))) =
        fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * Real.exp (-(s * x)) := by
      funext x
      rw [htoReal_pdf x, smul_eq_mul]
    rw [hcongr]
    have hzero : ∀ x : ℝ, x ∉ Set.Ici (0 : ℝ) →
        ProbabilityTheory.gammaPDFReal b 1 x * Real.exp (-(s * x)) = 0 := by
      intro x hx
      have hxlt : x < 0 := by
        simpa [Set.mem_Ici] using hx
      simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hxlt]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ici (0 : ℝ)) hzero]
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hformula : ∀ x : ℝ, 0 < x →
        ProbabilityTheory.gammaPDFReal b 1 x * Real.exp (-(s * x)) =
          (1 / Real.Gamma b) *
            (x ^ (b - 1) * Real.exp (-((1 + s) * x))) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have hpdf : ProbabilityTheory.gammaPDFReal b 1 x =
          (1 / Real.Gamma b) * (x ^ (b - 1) * Real.exp (-x)) := by
        simp [ProbabilityTheory.gammaPDFReal, hx0]
        ring
      calc
        ProbabilityTheory.gammaPDFReal b 1 x * Real.exp (-(s * x))
            = ((1 / Real.Gamma b) * (x ^ (b - 1) * Real.exp (-x))) *
                Real.exp (-(s * x)) := by rw [hpdf]
        _ = (1 / Real.Gamma b) *
              (x ^ (b - 1) * (Real.exp (-x) * Real.exp (-(s * x)))) := by ring
        _ = (1 / Real.Gamma b) *
              (x ^ (b - 1) * Real.exp (-((1 + s) * x))) := by
          rw [← Real.exp_add]
          congr 2
          ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hformula]
    rw [MeasureTheory.integral_const_mul]
    have hs1 : 0 < 1 + s := by linarith
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hb hs1]
    have hGamma_ne : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    rw [show (1 / Real.Gamma b) *
          (((1 / (1 + s)) ^ b * Real.Gamma b)) =
        (1 / (1 + s)) ^ b by field_simp [hGamma_ne]]
    rw [one_div, Real.inv_rpow (le_of_lt hs1), ← Real.rpow_neg (le_of_lt hs1)]
    rfl
  have hgamma_nn : ∀ᵐ x : ℝ ∂ ProbabilityTheory.gammaMeasure b 1, 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    change (ProbabilityTheory.gammaMeasure b 1) {x : ℝ | ¬ 0 ≤ x} = 0
    rw [show ProbabilityTheory.gammaMeasure b 1 =
        MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1) by rfl]
    rw [MeasureTheory.withDensity_apply_eq_zero hmeas_pdf]
    have hempty : {x : ℝ | ProbabilityTheory.gammaPDF b 1 x ≠ 0} ∩
        {x : ℝ | ¬ 0 ≤ x} = ∅ := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨hne, hnot⟩
        have hxlt : x < 0 := not_le.mp hnot
        have hz : ProbabilityTheory.gammaPDFReal b 1 x = 0 := by
          simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hxlt]
        apply hne
        rw [hpdf_fun]
        simp [hz]
      · intro hx
        simp at hx
    rw [hempty]
    simp
  have hmean_val : (∫ x : ℝ, x ∂ ProbabilityTheory.gammaMeasure b 1) = b := by
    rw [show ProbabilityTheory.gammaMeasure b 1 =
        MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1) by rfl]
    rw [integral_withDensity_eq_integral_toReal_smul
      (f := ProbabilityTheory.gammaPDF b 1)
      (g := fun x : ℝ => x) hmeas_pdf hpdf_lt]
    have hcongr : (fun x : ℝ => (ProbabilityTheory.gammaPDF b 1 x).toReal • x) =
        fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * x := by
      funext x
      rw [htoReal_pdf x, smul_eq_mul]
    rw [hcongr]
    have hzero : ∀ x : ℝ, x ∉ Set.Ici (0 : ℝ) →
        ProbabilityTheory.gammaPDFReal b 1 x * x = 0 := by
      intro x hx
      have hxlt : x < 0 := by simpa [Set.mem_Ici] using hx
      simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hxlt]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ici (0 : ℝ)) hzero]
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hformula : ∀ x : ℝ, 0 < x →
        ProbabilityTheory.gammaPDFReal b 1 x * x =
          (1 / Real.Gamma b) * (x ^ b * Real.exp (-x)) := by
      intro x hx
      have hx0 : 0 ≤ x := le_of_lt hx
      have hpdf : ProbabilityTheory.gammaPDFReal b 1 x =
          (1 / Real.Gamma b) * (x ^ (b - 1) * Real.exp (-x)) := by
        simp [ProbabilityTheory.gammaPDFReal, hx0]
        ring
      have hxpow : x ^ (b - 1) * x = x ^ b := by
        calc
          x ^ (b - 1) * x = x ^ (b - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ ((b - 1) + 1) := by rw [← Real.rpow_add hx (b - 1) 1]
          _ = x ^ b := by ring_nf
      calc
        ProbabilityTheory.gammaPDFReal b 1 x * x
            = ((1 / Real.Gamma b) * (x ^ (b - 1) * Real.exp (-x))) * x := by
              rw [hpdf]
        _ = (1 / Real.Gamma b) * ((x ^ (b - 1) * x) * Real.exp (-x)) := by ring
        _ = (1 / Real.Gamma b) * (x ^ b * Real.exp (-x)) := by rw [hxpow]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hformula]
    rw [MeasureTheory.integral_const_mul]
    have hint : (∫ x : ℝ in Set.Ioi 0, x ^ b * Real.exp (-x)) =
        Real.Gamma (b + 1) := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := b + 1) (r := 1) (by linarith) (by norm_num)
      simpa [sub_eq_add_neg, one_div, one_mul] using h
    rw [hint, Real.Gamma_add_one hb.ne']
    have hGamma_ne : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
    field_simp [hGamma_ne]
  have hgamma_int : Integrable (fun x : ℝ => x) (ProbabilityTheory.gammaMeasure b 1) := by
    have hdens : Integrable
        (fun x : ℝ => x * (ProbabilityTheory.gammaPDF b 1 x).toReal)
        (MeasureTheory.volume : Measure ℝ) := by
      have hcongr : (fun x : ℝ =>
            x * (ProbabilityTheory.gammaPDF b 1 x).toReal) =
          fun x : ℝ => ProbabilityTheory.gammaPDFReal b 1 x * x := by
        funext x
        rw [htoReal_pdf x]
        ring
      rw [hcongr]
      have hpow : IntegrableOn (fun x : ℝ => x ^ b * Real.exp (-x))
          (Set.Ioi (0 : ℝ)) (MeasureTheory.volume : Measure ℝ) := by
        simpa [Real.rpow_one] using
          integrableOn_rpow_mul_exp_neg_rpow
            (p := (1 : ℝ)) (s := b) (by linarith) (by norm_num)
      have hright : IntegrableOn (fun x : ℝ =>
            (1 / Real.Gamma b) * (x ^ b * Real.exp (-x)))
          (Set.Ioi (0 : ℝ)) (MeasureTheory.volume : Measure ℝ) :=
        hpow.const_mul (1 / Real.Gamma b)
      have hright' : IntegrableOn (fun x : ℝ =>
            ProbabilityTheory.gammaPDFReal b 1 x * x)
          (Set.Ioi (0 : ℝ)) (MeasureTheory.volume : Measure ℝ) := by
        refine (MeasureTheory.integrableOn_congr_fun ?_ measurableSet_Ioi).2 hright
        intro x hx
        have hxpos : 0 < x := hx
        have hx0 : 0 ≤ x := le_of_lt hxpos
        have hpdf : ProbabilityTheory.gammaPDFReal b 1 x =
            (1 / Real.Gamma b) * (x ^ (b - 1) * Real.exp (-x)) := by
          simp [ProbabilityTheory.gammaPDFReal, hx0]
          ring
        have hxpow : x ^ (b - 1) * x = x ^ b := by
          calc
            x ^ (b - 1) * x = x ^ (b - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = x ^ ((b - 1) + 1) := by rw [← Real.rpow_add hxpos (b - 1) 1]
            _ = x ^ b := by ring_nf
        calc
          ProbabilityTheory.gammaPDFReal b 1 x * x
              = ((1 / Real.Gamma b) * (x ^ (b - 1) * Real.exp (-x))) * x := by
                rw [hpdf]
          _ = (1 / Real.Gamma b) * ((x ^ (b - 1) * x) * Real.exp (-x)) := by ring
          _ = (1 / Real.Gamma b) * (x ^ b * Real.exp (-x)) := by rw [hxpow]
      have hcompl : IntegrableOn (fun x : ℝ =>
            ProbabilityTheory.gammaPDFReal b 1 x * x)
          (Set.Ioi (0 : ℝ))ᶜ (MeasureTheory.volume : Measure ℝ) := by
        rw [MeasureTheory.integrableOn_congr_fun
          (g := fun _ : ℝ => (0 : ℝ)) ?_ measurableSet_Ioi.compl]
        · simpa using (integrable_zero : Integrable (fun _ : ℝ => (0 : ℝ))
            (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))ᶜ))
        · intro x hx
          have hx0 : x ≤ 0 := le_of_not_gt (by simpa [Set.mem_Ioi] using hx)
          by_cases hxlt : x < 0
          · simp [ProbabilityTheory.gammaPDFReal, not_le.mpr hxlt]
          · have hxz : x = 0 := le_antisymm hx0 (le_of_not_gt hxlt)
            subst x
            simp
      have hunion : IntegrableOn (fun x : ℝ =>
            ProbabilityTheory.gammaPDFReal b 1 x * x)
          (Set.univ : Set ℝ) (MeasureTheory.volume : Measure ℝ) := by
        have hcover : Set.Ioi (0 : ℝ) ∪ (Set.Ioi (0 : ℝ))ᶜ = Set.univ := by
          ext x
          by_cases hx : x ∈ Set.Ioi (0 : ℝ)
          · simp [hx]
          · have hxle : x ≤ 0 := le_of_not_gt (by simpa [Set.mem_Ioi] using hx)
            simp [hx, hxle]
        have hu := hright'.union hcompl
        rwa [hcover] at hu
      exact (MeasureTheory.integrableOn_univ).1 hunion
    have hIntWD : Integrable (fun x : ℝ => x)
        (MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1)) :=
      (MeasureTheory.integrable_withDensity_iff hmeas_pdf hpdf_lt).2 hdens
    rw [show ProbabilityTheory.gammaMeasure b 1 =
        MeasureTheory.volume.withDensity (ProbabilityTheory.gammaPDF b 1) by rfl]
    exact hIntWD
  have hgamma_norm_integral :
      (∫ x : ℝ, ‖x‖ ∂ ProbabilityTheory.gammaMeasure b 1) = b := by
    have hae : (fun x : ℝ => ‖x‖) =ᵐ[ProbabilityTheory.gammaMeasure b 1]
        fun x : ℝ => x := by
      filter_upwards [hgamma_nn] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg hx]
    rw [MeasureTheory.integral_congr_ae hae, hmean_val]
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := by
    intro k
    dsimp [c]
    positivity
  let μ : ℕ → Measure ℝ := fun _ => ProbabilityTheory.gammaMeasure b 1
  haveI : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure b 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hb (by norm_num)
  have hcoord_int : ∀ k : ℕ,
      Integrable (fun g : ℕ → ℝ => g k) (Measure.infinitePi μ) := by
    intro k
    have hmap := MeasureTheory.Measure.infinitePi_map_eval μ k
    have hIntMap : Integrable (fun x : ℝ => x)
        (Measure.map (fun g : ℕ → ℝ => g k) (Measure.infinitePi μ)) := by
      rw [hmap]
      exact hgamma_int
    have hiff := MeasureTheory.integrable_map_measure
      (f := fun g : ℕ → ℝ => g k) (g := fun x : ℝ => x)
      (μ := Measure.infinitePi μ)
      (measurable_id : Measurable (fun x : ℝ => x)).aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable
    simpa [Function.comp_def] using hiff.1 hIntMap
  have hcoord_nn : ∀ k : ℕ,
      ∀ᵐ g : ℕ → ℝ ∂ Measure.infinitePi μ, 0 ≤ g k := by
    intro k
    have hmap := MeasureTheory.Measure.infinitePi_map_eval μ k
    have hnn_map : ∀ᵐ x : ℝ ∂ Measure.map (fun g : ℕ → ℝ => g k)
        (Measure.infinitePi μ), 0 ≤ x := by
      rw [hmap]
      simpa [μ] using hgamma_nn
    exact MeasureTheory.ae_of_ae_map (measurable_pi_apply k).aemeasurable hnn_map
  have hcoord_all_nn : ∀ᵐ g : ℕ → ℝ ∂ Measure.infinitePi μ,
      ∀ k : ℕ, 0 ≤ g k := by
    rw [MeasureTheory.ae_all_iff]
    exact hcoord_nn
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi μ
  have hcoord_norm : ∀ k : ℕ,
      (∫ g : ℕ → ℝ, ‖g k‖ ∂ν) = b := by
    intro k
    have hmap := MeasureTheory.Measure.infinitePi_map_eval μ k
    have hint := MeasureTheory.integral_map
      (μ := Measure.infinitePi μ)
      (φ := fun g : ℕ → ℝ => g k) (f := fun x : ℝ => ‖x‖)
      (measurable_pi_apply k).aemeasurable
      (continuous_norm.measurable.aestronglyMeasurable)
    rw [hmap] at hint
    have hint' : (∫ x : ℝ, ‖x‖ ∂ ProbabilityTheory.gammaMeasure b 1) =
        ∫ g : ℕ → ℝ, ‖g k‖ ∂ν := by
      simpa [μ, ν] using hint
    rw [hgamma_norm_integral] at hint'
    exact hint'.symm
  let w : ℕ → (ℕ → ℝ) → ℝ := fun k g => c k * g k
  have hw_int : ∀ k : ℕ, Integrable (w k) ν := by
    intro k
    unfold w
    exact (hcoord_int k).const_mul (c k)
  have hw_norm_int : ∀ k : ℕ, (∫ g : ℕ → ℝ, ‖w k g‖ ∂ν) = c k * b := by
    intro k
    have hcongr : (fun g : ℕ → ℝ => ‖w k g‖) =
        fun g : ℕ → ℝ => c k * ‖g k‖ := by
      funext g
      unfold w
      rw [norm_mul, Real.norm_of_nonneg (hc_nonneg k)]
    rw [hcongr, MeasureTheory.integral_const_mul, hcoord_norm k]
  have hsum_norm_int : Summable (fun k : ℕ =>
      ∫ g : ℕ → ℝ, ‖w k g‖ ∂ν) := by
    have h := hsum_c.mul_right b
    simpa only [hw_norm_int] using h
  let H : (ℕ → ℝ) → ENNReal := fun g =>
    ∑' k : ℕ, ENNReal.ofReal |w k g|
  have hterm_meas : ∀ k : ℕ,
      Measurable (fun g : ℕ → ℝ => ENNReal.ofReal |w k g|) := by
    intro k
    unfold w
    have hraw : Measurable (fun g : ℕ → ℝ => ‖c k * g k‖) :=
      (measurable_const.mul (measurable_pi_apply k)).norm
    simpa [Real.norm_eq_abs] using hraw.ennreal_ofReal
  have hH_meas : Measurable H := by
    dsimp [H]
    exact Measurable.ennreal_tsum hterm_meas
  have hH_lintegral : (∫⁻ g : ℕ → ℝ, H g ∂ν) =
      ∑' k : ℕ, ENNReal.ofReal (c k * b) := by
    dsimp [H]
    rw [MeasureTheory.lintegral_tsum
      (fun k : ℕ => (hterm_meas k).aemeasurable)]
    have hl : ∀ k : ℕ,
        (∫⁻ g : ℕ → ℝ, ENNReal.ofReal |w k g| ∂ν) =
          ENNReal.ofReal (c k * b) := by
      intro k
      have hint_abs : Integrable (fun g : ℕ → ℝ => |w k g|) ν := by
        simpa [Real.norm_eq_abs] using (hw_int k).norm
      have hint_val : (∫ g : ℕ → ℝ, |w k g| ∂ν) = c k * b := by
        simpa [Real.norm_eq_abs] using hw_norm_int k
      have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := ν) (f := fun g : ℕ → ℝ => |w k g|)
        hint_abs (ae_of_all _ (fun g => abs_nonneg (w k g)))
      rw [hint_val] at h
      exact h.symm
    simp_rw [hl]
  have hH_ne_top : (∫⁻ g : ℕ → ℝ, H g ∂ν) ≠ ⊤ := by
    rw [hH_lintegral]
    exact (hsum_c.mul_right b).tsum_ofReal_ne_top
  have hH_lt : ∀ᵐ g : ℕ → ℝ ∂ν, H g < ⊤ :=
    MeasureTheory.ae_lt_top hH_meas hH_ne_top
  have hsum_w_ae : ∀ᵐ g : ℕ → ℝ ∂ν,
      Summable (fun k : ℕ => w k g) := by
    filter_upwards [hH_lt] with g hg
    have habs_summable : Summable (fun k : ℕ => ‖w k g‖) := by
      apply summable_of_sum_range_le (f := fun k : ℕ => ‖w k g‖)
        (c := (H g).toReal)
      · intro k
        exact norm_nonneg _
      · intro n
        have hfin_eq : ENNReal.ofReal (∑ i ∈ Finset.range n, |w i g|) =
            ∑ i ∈ Finset.range n, ENNReal.ofReal |w i g| := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i hi
          exact abs_nonneg _
        have hle_sum : ∑ i ∈ Finset.range n, ENNReal.ofReal |w i g| ≤ H g := by
          dsimp [H]
          exact ENNReal.sum_le_tsum (Finset.range n)
        have hto := ENNReal.toReal_mono hg.ne hle_sum
        have hfin_real : (∑ i ∈ Finset.range n,
              ENNReal.ofReal |w i g|).toReal =
            ∑ i ∈ Finset.range n, |w i g| := by
          rw [← hfin_eq]
          exact ENNReal.toReal_ofReal
            (Finset.sum_nonneg (fun i hi => abs_nonneg (w i g)))
        simpa [hfin_real] using hto
    exact habs_summable.of_norm
  have hfin : ∀ N : ℕ,
      (∫ g : ℕ → ℝ,
          Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t)
        ∂(Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)))
      = ∏ k ∈ Finset.range N, Real.rpow (1 + t * c k) (-b) := by
    intro N
    let s : Finset ℕ := Finset.range N
    let F : ((k : ↥s) → ℝ) → ℝ := fun y =>
      ∏ k : ↥s, Real.exp (-((t * c (k : ℕ)) * y k))
    have hpt : ∀ g : ℕ → ℝ,
        Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t) = F (s.restrict g) := by
      intro g
      have hsum : -(∑ k ∈ Finset.range N, c k * g k) * t =
          ∑ k ∈ s, -((t * c k) * g k) := by
        dsimp [s]
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      rw [hsum, Real.exp_sum]
      dsimp [F]
      rw [← Finset.prod_attach]
    have hmeas_F : AEStronglyMeasurable F (Measure.pi fun k : ↥s => μ (k : ℕ)) := by
      have hcoord : ∀ k ∈ s.attach,
          Measurable (fun y : ↥s → ℝ =>
            Real.exp (-((t * c (k : ℕ)) * y k))) := by
        intro k hk
        exact Real.measurable_exp.comp
          ((measurable_const.mul (measurable_pi_apply k)).neg)
      have hmeas : Measurable F := by
        dsimp [F]
        exact Finset.measurable_prod s.attach hcoord
      exact hmeas.aestronglyMeasurable
    calc
      (∫ g : ℕ → ℝ,
          Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t)
        ∂(Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gammaMeasure b 1)))
          = ∫ g : ℕ → ℝ, F (s.restrict g) ∂(Measure.infinitePi μ) := by
            rw [show (fun g : ℕ → ℝ =>
                Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t)) =
                fun g => F (s.restrict g) from funext hpt]
      _ = ∫ y : ((k : ↥s) → ℝ), F y ∂Measure.pi (fun k : ↥s => μ (k : ℕ)) := by
            exact MeasureTheory.integral_restrict_infinitePi μ hmeas_F
      _ = ∏ k : ↥s, ∫ x : ℝ, Real.exp (-((t * c (k : ℕ)) * x)) ∂μ (k : ℕ) := by
            dsimp [F]
            exact MeasureTheory.integral_fintype_prod_eq_prod
              (fun (k : ↥s) (x : ℝ) => Real.exp (-((t * c (k : ℕ)) * x)))
      _ = ∏ k : ↥s, Real.rpow (1 + t * c (k : ℕ)) (-b) := by
            apply Finset.prod_congr rfl
            intro k hk
            exact hgamma (t * c (k : ℕ)) (mul_nonneg ht (hc_nonneg (k : ℕ)))
      _ = ∏ k ∈ Finset.range N, Real.rpow (1 + t * c k) (-b) := by
            dsimp [s]
            exact Finset.prod_attach (Finset.range N)
              (fun k => Real.rpow (1 + t * c k) (-b))
  have hc_coef : ∀ k : ℕ, c k =
      (1 / (2 * Real.pi ^ 2)) * (1 / ((k : ℝ) + 1 / 2) ^ 2) := by
    intro k
    have hk : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi.ne'
    dsimp [c]
    field_simp [hpi.ne', hpi2, hk]
  have hseq_meas : ∀ N : ℕ, AEStronglyMeasurable
      (fun g : ℕ → ℝ =>
        Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t)) ν := by
    intro N
    have hsum_meas : Measurable (fun g : ℕ → ℝ =>
        ∑ k ∈ Finset.range N, c k * g k) := by
      exact Finset.measurable_sum (Finset.range N)
        (fun k hk => measurable_const.mul (measurable_pi_apply k))
    have harg : Measurable (fun g : ℕ → ℝ =>
        -(∑ k ∈ Finset.range N, c k * g k) * t) :=
      hsum_meas.neg.mul measurable_const
    exact (Real.measurable_exp.comp harg).aestronglyMeasurable
  have hbound : ∀ N : ℕ, ∀ᵐ g : ℕ → ℝ ∂ν,
      ‖Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t)‖ ≤ (1 : ℝ) := by
    intro N
    filter_upwards [hcoord_all_nn] with g hnn
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, c k * g k :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (hc_nonneg k) (hnn k))
    have harg_nonpos : -(∑ k ∈ Finset.range N, c k * g k) * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum_nonneg) ht
    have hexp_le : Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t) ≤ 1 := by
      simpa using (Real.exp_le_exp.mpr harg_nonpos)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hexp_le
  have hbound_int : Integrable (fun _ : ℕ → ℝ => (1 : ℝ)) ν :=
    integrable_const (1 : ℝ)
  have hlim_ae : ∀ᵐ g : ℕ → ℝ ∂ν,
      Filter.Tendsto (fun N : ℕ =>
        Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t)) Filter.atTop
        (nhds (Real.exp (-((1 / (2 * Real.pi ^ 2)) *
          (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) *
          (psi ^ 2 / 2))))) := by
    filter_upwards [hsum_w_ae] with g hsumw
    let coef : ℝ := 1 / (2 * Real.pi ^ 2)
    have hw_rep : (fun k : ℕ => w k g) =
        fun k : ℕ => coef * (g k / ((k : ℝ) + 1 / 2) ^ 2) := by
      funext k
      unfold w
      dsimp [coef]
      rw [hc_coef k]
      ring
    have hcoef_ne : coef ≠ 0 := by
      dsimp [coef]
      positivity
    have ha_sum : Summable (fun k : ℕ => g k / ((k : ℝ) + 1 / 2) ^ 2) := by
      rw [hw_rep] at hsumw
      exact (summable_mul_left_iff hcoef_ne).1 hsumw
    have hweighted_tsum : (∑' k : ℕ, w k g) =
        coef * ∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2 := by
      rw [hw_rep]
      exact ha_sum.tsum_mul_left coef
    have hsum_tendsto := hsumw.hasSum.tendsto_sum_nat
    have harg_tendsto : Filter.Tendsto
        (fun N : ℕ => -(∑ k ∈ Finset.range N, w k g) * t) Filter.atTop
        (nhds (-(∑' k : ℕ, w k g) * t)) :=
      (hsum_tendsto.neg).mul_const t
    have hexp_tendsto : Filter.Tendsto
        (fun N : ℕ => Real.exp (-(∑ k ∈ Finset.range N, w k g) * t)) Filter.atTop
        (nhds (Real.exp (-(∑' k : ℕ, w k g) * t))) :=
      (Real.continuous_exp.tendsto _).comp harg_tendsto
    have harg_eq : -(∑' k : ℕ, w k g) * t =
        -((1 / (2 * Real.pi ^ 2)) *
          (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) * (psi ^ 2 / 2)) := by
      rw [hweighted_tsum]
      dsimp [coef, t]
      ring
    rw [harg_eq] at hexp_tendsto
    simpa [w] using hexp_tendsto
  have hDCT : Filter.Tendsto
      (fun N : ℕ => ∫ g : ℕ → ℝ,
        Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t) ∂ν) Filter.atTop
      (nhds (∫ g : ℕ → ℝ,
        Real.exp (-((1 / (2 * Real.pi ^ 2)) *
          (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) *
          (psi ^ 2 / 2))) ∂ν)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun (N : ℕ) (g : ℕ → ℝ) =>
        Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t))
      (f := fun g : ℕ → ℝ =>
        Real.exp (-((1 / (2 * Real.pi ^ 2)) *
          (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) *
          (psi ^ 2 / 2))))
      (bound := fun _ : ℕ → ℝ => (1 : ℝ))
      hseq_meas hbound_int hbound hlim_ae
  have hfinν : ∀ N : ℕ,
      (∫ g : ℕ → ℝ,
        Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t) ∂ν) =
      ∏ k ∈ Finset.range N, Real.rpow (1 + t * c k) (-b) := by
    intro N
    exact hfin N
  have hP_tendsto : Filter.Tendsto (fun N : ℕ =>
      ∏ k ∈ Finset.range N, Real.rpow (1 + t * c k) (-b)) Filter.atTop
      (nhds (∫ g : ℕ → ℝ,
        Real.exp (-((1 / (2 * Real.pi ^ 2)) *
          (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) *
          (psi ^ 2 / 2))) ∂ν)) := by
    have hfun_eq : (fun N : ℕ => ∫ g : ℕ → ℝ,
        Real.exp (-(∑ k ∈ Finset.range N, c k * g k) * t) ∂ν) =
        fun N : ℕ => ∏ k ∈ Finset.range N, Real.rpow (1 + t * c k) (-b) := by
      funext N
      exact hfinν N
    have h := hDCT
    rw [hfun_eq] at h
    exact h
  let a : ℕ → ℝ := fun k => Real.rpow (1 + t * c k) (-b)
  have hbase_pos : ∀ k : ℕ, 0 < 1 + t * c k := by
    intro k
    have htc : 0 ≤ t * c k := mul_nonneg ht (hc_nonneg k)
    linarith
  have ha_pos : ∀ k : ℕ, 0 < a k := by
    intro k
    exact Real.rpow_pos_of_pos (hbase_pos k) (-b)
  have hlog_abs_le : ∀ k : ℕ,
      |Real.log (a k)| ≤ b * (t * c k) := by
    intro k
    have htc : 0 ≤ t * c k := mul_nonneg ht (hc_nonneg k)
    have hbase_ge1 : 1 ≤ 1 + t * c k := by linarith
    have hlogbase_nonneg : 0 ≤ Real.log (1 + t * c k) :=
      Real.log_nonneg hbase_ge1
    have hlog_a : Real.log (a k) = -b * Real.log (1 + t * c k) := by
      dsimp [a]
      exact Real.log_rpow (hbase_pos k) (-b)
    have hlogbase_le : Real.log (1 + t * c k) ≤ t * c k := by
      have h := Real.log_le_sub_one_of_pos (hbase_pos k)
      simpa using h
    have hb_nonneg : 0 ≤ b := le_of_lt hb
    have hmul := mul_le_mul_of_nonneg_left hlogbase_le hb_nonneg
    rw [hlog_a, abs_mul, abs_neg, abs_of_pos hb,
      abs_of_nonneg hlogbase_nonneg]
    exact hmul
  have hbound_log_sum : Summable (fun k : ℕ => b * (t * c k)) :=
    ((hsum_c.mul_left t).mul_left b)
  have habs_log_sum : Summable (fun k : ℕ => |Real.log (a k)|) :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hlog_abs_le hbound_log_sum
  have hlog_sum : Summable (fun k : ℕ => Real.log (a k)) := by
    have hnorm : Summable (fun k : ℕ => ‖Real.log (a k)‖) := by
      simpa [Real.norm_eq_abs] using habs_log_sum
    exact hnorm.of_norm
  have hprod_eq_exp : (∏' k : ℕ, a k) =
      Real.exp (∑' k : ℕ, Real.log (a k)) :=
    (Real.rexp_tsum_eq_tprod ha_pos hlog_sum).symm
  have hlog_tendsto := hlog_sum.hasSum.tendsto_sum_nat
  have hexpsum_tendsto :=
    (Real.continuous_exp.tendsto _).comp hlog_tendsto
  have hP_eq_exp : ∀ N : ℕ,
      (∏ k ∈ Finset.range N, a k) =
        Real.exp (∑ k ∈ Finset.range N, Real.log (a k)) := by
    intro N
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl ?_
    intro k hk
    exact (Real.exp_log (ha_pos k)).symm
  have hP_tendsto_tprod : Filter.Tendsto (fun N : ℕ =>
      ∏ k ∈ Finset.range N, a k) Filter.atTop
      (nhds (∏' k : ℕ, a k)) := by
    have hfun_eq : (fun N : ℕ =>
        Real.exp (∑ k ∈ Finset.range N, Real.log (a k))) =
        fun N : ℕ => ∏ k ∈ Finset.range N, a k := by
      funext N
      exact (hP_eq_exp N).symm
    have h := hexpsum_tendsto
    simp only [Function.comp_def] at h
    rw [hfun_eq] at h
    rw [← hprod_eq_exp] at h
    exact h
  have hP_tendsto_a : Filter.Tendsto (fun N : ℕ =>
      ∏ k ∈ Finset.range N, a k) Filter.atTop
      (nhds (∫ g : ℕ → ℝ,
        Real.exp (-((1 / (2 * Real.pi ^ 2)) *
          (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) *
          (psi ^ 2 / 2))) ∂ν)) := by
    simpa [a] using hP_tendsto
  have hI_eq : (∫ g : ℕ → ℝ,
      Real.exp (-((1 / (2 * Real.pi ^ 2)) *
        (∑' k : ℕ, g k / ((k : ℝ) + 1 / 2) ^ 2) *
        (psi ^ 2 / 2))) ∂ν) = ∏' k : ℕ, a k :=
    tendsto_nhds_unique hP_tendsto_a hP_tendsto_tprod
  rw [hI_eq]
  have htck : ∀ k : ℕ, t * c k =
      psi ^ 2 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2) := by
    intro k
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi.ne'
    have hden : (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    dsimp [t, c]
    field_simp [hpi2, hden]
  have ha_eq : a = fun k : ℕ =>
      Real.rpow (1 + psi ^ 2 /
        (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2)) (-b) := by
    funext k
    dsimp [a]
    rw [htck k]
  rw [ha_eq]
  /- @proof-region region.target-node.session.581e5fbaab5f644a end -/

end Statlib.Imported
