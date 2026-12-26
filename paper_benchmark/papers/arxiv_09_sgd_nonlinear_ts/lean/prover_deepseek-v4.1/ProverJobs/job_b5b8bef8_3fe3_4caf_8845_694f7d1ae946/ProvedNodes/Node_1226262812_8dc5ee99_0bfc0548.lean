import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem rpow_second_order_increment_integral_bound_8dc5ee99 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (p a r : ℝ) (hp : 2 ≤ p) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (f : Ω → ℝ) (hf_meas : Measurable f) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable (fun ω => (f ω) ^ p) ν)
    (hf_mom : ∫ ω, (f ω) ^ p ∂ν ≤ r ^ p),
    (∀ ω, 0 ≤ (a + f ω) ^ p - a ^ p - p * a ^ (p - 1) * f ω) ∧
    Integrable (fun ω => (a + f ω) ^ p - a ^ p - p * a ^ (p - 1) * f ω) ν ∧
    (∫ ω, ((a + f ω) ^ p - a ^ p - p * a ^ (p - 1) * f ω) ∂ν
      ≤ (a + r) ^ p - a ^ p - p * a ^ (p - 1) * r) := by
  /- @proof-region region.target-node.session.5fa7a8ff1ec4a631 begin -/
  intro Ω _ ν _ p a r hp ha hr f hf_meas hf_nonneg hf_int hf_mom
  let Q : ℝ → ℝ := fun t => (a + t) ^ p - a ^ p - p * a ^ (p - 1) * t
  have hp_pos : 0 < p := by linarith
  have hp_ge_one : 1 ≤ p := by linarith
  have hpm1_nonneg : 0 ≤ p - 1 := by linarith
  have hQ_deriv : ∀ t : ℝ,
      HasDerivAt Q (p * ((a + t) ^ (p - 1) - a ^ (p - 1))) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => a + x) 1 t := by
      simpa [add_comm] using (hasDerivAt_id t).const_add a
    have hpow : HasDerivAt (fun x : ℝ => (a + x) ^ p) (p * (a + t) ^ (p - 1)) t := by
      simpa using ((Real.hasDerivAt_rpow_const (x := a + t) (p := p) (Or.inr hp_ge_one)).comp t hlin)
    have hlin2 : HasDerivAt (fun x : ℝ => p * a ^ (p - 1) * x) (p * a ^ (p - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (p * a ^ (p - 1))
    have hsub := (hpow.sub_const (a ^ p)).sub hlin2
    simpa [Q, mul_sub] using hsub
  have hQ_diff : Differentiable ℝ Q := fun t => (hQ_deriv t).differentiableAt
  have hQ_mono : MonotoneOn Q (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact hQ_diff.continuous.continuousOn
    · exact hQ_diff.differentiableOn
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := ht
      have hbase : a ≤ a + t := by linarith
      have hpowle : a ^ (p - 1) ≤ (a + t) ^ (p - 1) :=
        Real.rpow_le_rpow ha hbase hpm1_nonneg
      rw [(hQ_deriv t).deriv]
      exact mul_nonneg hp_pos.le (sub_nonneg.mpr hpowle)
  have hQ_zero : Q 0 = 0 := by
    simp [Q]
  have h_nonneg_f : ∀ ω, 0 ≤ Q (f ω) := by
    intro ω
    have hmemf : f ω ∈ Set.Ici (0 : ℝ) := hf_nonneg ω
    have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hle := hQ_mono hmem0 hmemf (hf_nonneg ω)
    simpa [hQ_zero] using hle
  have hQmeas : Measurable (fun ω => Q (f ω)) :=
    hQ_diff.continuous.measurable.comp hf_meas
  have hpair : Integrable (fun ω => Q (f ω)) ν ∧ ∫ ω, Q (f ω) ∂ν ≤ Q r := by
    by_cases hr0 : r = 0
    · have hrpow0 : r ^ p = 0 := by
        rw [hr0]
        exact Real.zero_rpow hp_pos.ne'
      have hint_nonneg : 0 ≤ ∫ ω, (f ω) ^ p ∂ν :=
        integral_nonneg (fun ω => Real.rpow_nonneg (hf_nonneg ω) p)
      have hint_zero : ∫ ω, (f ω) ^ p ∂ν = 0 :=
        le_antisymm (by simpa [hrpow0] using hf_mom) hint_nonneg
      have hfpow_ae : (fun ω => (f ω) ^ p) =ᶠ[ae ν] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg
          (fun ω => Real.rpow_nonneg (hf_nonneg ω) p) hf_int).mp hint_zero
      have hf_ae_zero : f =ᶠ[ae ν] (0 : Ω → ℝ) := by
        filter_upwards [hfpow_ae] with ω hω
        by_contra hne
        have hposf : 0 < f ω := lt_of_le_of_ne (hf_nonneg ω) (Ne.symm hne)
        have hpospow : 0 < (f ω) ^ p := Real.rpow_pos_of_pos hposf p
        have hω' : (f ω) ^ p = 0 := by simpa using hω
        linarith
      have hQ_ae_zero : (fun ω => Q (f ω)) =ᶠ[ae ν] (0 : Ω → ℝ) := by
        filter_upwards [hf_ae_zero] with ω hω
        simpa [hω] using hQ_zero
      have hQ_int : Integrable (fun ω => Q (f ω)) ν := by
        apply Integrable.mono' (g := fun _ : Ω => (0 : ℝ)) (integrable_const (0 : ℝ))
        · exact hQmeas.aestronglyMeasurable
        · filter_upwards [hQ_ae_zero] with ω hω
          simp [hω]
      have hQ_int_zero : ∫ ω, Q (f ω) ∂ν = 0 := by
        rw [integral_congr_ae hQ_ae_zero]
        simp
      refine ⟨hQ_int, ?_⟩
      rw [hQ_int_zero]
      have hrQzero : Q r = 0 := by simpa [hr0] using hQ_zero
      rw [hrQzero]
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      let phi : ℝ → ℝ := fun u => (1 + u) ^ (p - 1) - u ^ (p - 1)
      have hpm1_ge_one : 1 ≤ p - 1 := by linarith
      have hphi_deriv : ∀ u : ℝ, HasDerivAt phi
          ((p - 1) * (1 + u) ^ (p - 2) - (p - 1) * u ^ (p - 2)) u := by
        intro u
        have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
          simpa [add_comm] using (hasDerivAt_id u).const_add 1
        have hpow1 : HasDerivAt (fun x : ℝ => (1 + x) ^ (p - 1))
            ((p - 1) * (1 + u) ^ (p - 2)) u := by
          simpa [show p - 1 - 1 = p - 2 by ring] using
            ((Real.hasDerivAt_rpow_const (x := 1 + u) (p := p - 1)
              (Or.inr hpm1_ge_one)).comp u hlin)
        have hpow2 : HasDerivAt (fun x : ℝ => x ^ (p - 1))
            ((p - 1) * u ^ (p - 2)) u := by
          simpa [show p - 1 - 1 = p - 2 by ring] using
            (Real.hasDerivAt_rpow_const (x := u) (p := p - 1) (Or.inr hpm1_ge_one))
        simpa [phi] using hpow1.sub hpow2
      have hphi_diff : Differentiable ℝ phi := fun u => (hphi_deriv u).differentiableAt
      have hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
        · exact hphi_diff.continuous.continuousOn
        · exact hphi_diff.differentiableOn
        · intro u hu
          rw [interior_Ici] at hu
          have hupos : 0 < u := hu
          rw [(hphi_deriv u).deriv]
          have hpowle : u ^ (p - 2) ≤ (1 + u) ^ (p - 2) := by
            apply Real.rpow_le_rpow (le_of_lt hupos)
            · linarith
            · linarith
          have hmul : 0 ≤ (p - 1) * ((1 + u) ^ (p - 2) - u ^ (p - 2)) :=
            mul_nonneg (by linarith) (sub_nonneg.mpr hpowle)
          simpa [mul_sub] using hmul
      have hnum : ∀ x : ℝ, 0 < x →
          (a + x) ^ (p - 1) - a ^ (p - 1) = x ^ (p - 1) * phi (a / x) := by
        intro x hx
        have hxnonneg : 0 ≤ x := le_of_lt hx
        have hux_nonneg : 0 ≤ a / x := div_nonneg ha hxnonneg
        have honeux_nonneg : 0 ≤ 1 + a / x := by linarith
        have h1 : (a + x) ^ (p - 1) = x ^ (p - 1) * (1 + a / x) ^ (p - 1) := by
          rw [← Real.mul_rpow hxnonneg honeux_nonneg]
          congr 1
          field_simp [ne_of_gt hx]
          ring
        have h2 : a ^ (p - 1) = x ^ (p - 1) * (a / x) ^ (p - 1) := by
          rw [← Real.mul_rpow hxnonneg hux_nonneg]
          congr 1
          field_simp [ne_of_gt hx]
        rw [h1, h2]
        simp [phi, mul_sub]
      let C : ℝ := ((a + r) ^ (p - 1) - a ^ (p - 1)) / r ^ (p - 1)
      have hCeq : C = phi (a / r) := by
        dsimp [C]
        rw [hnum r hrpos]
        have hrpow_ne : r ^ (p - 1) ≠ 0 :=
          ne_of_gt (Real.rpow_pos_of_pos hrpos (p - 1))
        field_simp [hrpow_ne]
      have hC_nonneg : 0 ≤ C := by
        dsimp [C]
        apply div_nonneg
        · exact sub_nonneg.mpr (Real.rpow_le_rpow ha (by linarith) hpm1_nonneg)
        · exact le_of_lt (Real.rpow_pos_of_pos hrpos (p - 1))
      let D : ℝ → ℝ := fun t => Q t - C * t ^ p
      have hD_hasDeriv : ∀ t : ℝ, HasDerivAt D
          (p * ((a + t) ^ (p - 1) - a ^ (p - 1)) - C * (p * t ^ (p - 1))) t := by
        intro t
        have htp : HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t :=
          Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inr hp_ge_one)
        have hterm : HasDerivAt (fun x : ℝ => C * x ^ p) (C * (p * t ^ (p - 1))) t :=
          htp.const_mul C
        have h := (hQ_deriv t).sub hterm
        simpa [D] using h
      have hD_diff : Differentiable ℝ D := fun t => (hD_hasDeriv t).differentiableAt
      have hD_deriv_nonneg : ∀ x : ℝ, 0 < x → x ≤ r → 0 ≤ deriv D x := by
        intro x hxpos hxr
        have hax_nonneg : 0 ≤ a / x := div_nonneg ha hxpos.le
        have har_nonneg : 0 ≤ a / r := div_nonneg ha hrpos.le
        have hu_le : a / r ≤ a / x := div_le_div_of_nonneg_left ha hxpos hxr
        have hCle : C ≤ phi (a / x) := by
          have hphi := hphi_mono (Set.mem_Ici.mpr har_nonneg) (Set.mem_Ici.mpr hax_nonneg) hu_le
          simpa [hCeq] using hphi
        have hxpow_nonneg : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hxpos.le (p - 1)
        have hcore : 0 ≤ (a + x) ^ (p - 1) - a ^ (p - 1) - C * x ^ (p - 1) := by
          have hmul : 0 ≤ x ^ (p - 1) * (phi (a / x) - C) :=
            mul_nonneg hxpow_nonneg (sub_nonneg.mpr hCle)
          rw [hnum x hxpos]
          rw [show x ^ (p - 1) * phi (a / x) - C * x ^ (p - 1)
              = x ^ (p - 1) * (phi (a / x) - C) by ring]
          exact hmul
        rw [(hD_hasDeriv x).deriv]
        have hfactor : p * ((a + x) ^ (p - 1) - a ^ (p - 1)) - C * (p * x ^ (p - 1))
            = p * ((a + x) ^ (p - 1) - a ^ (p - 1) - C * x ^ (p - 1)) := by ring
        rw [hfactor]
        exact mul_nonneg hp_pos.le hcore
      have hD_deriv_nonpos : ∀ x : ℝ, r ≤ x → deriv D x ≤ 0 := by
        intro x hrx
        have hxpos : 0 < x := lt_of_lt_of_le hrpos hrx
        have hax_nonneg : 0 ≤ a / x := div_nonneg ha hxpos.le
        have har_nonneg : 0 ≤ a / r := div_nonneg ha hrpos.le
        have hu_le : a / x ≤ a / r := div_le_div_of_nonneg_left ha hrpos hrx
        have hphile : phi (a / x) ≤ C := by
          have hphi := hphi_mono (Set.mem_Ici.mpr hax_nonneg) (Set.mem_Ici.mpr har_nonneg) hu_le
          simpa [hCeq] using hphi
        have hxpow_nonneg : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hxpos.le (p - 1)
        have hcore : (a + x) ^ (p - 1) - a ^ (p - 1) - C * x ^ (p - 1) ≤ 0 := by
          have hmul : x ^ (p - 1) * (phi (a / x) - C) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hxpow_nonneg (sub_nonpos.mpr hphile)
          rw [hnum x hxpos]
          rw [show x ^ (p - 1) * phi (a / x) - C * x ^ (p - 1)
              = x ^ (p - 1) * (phi (a / x) - C) by ring]
          exact hmul
        rw [(hD_hasDeriv x).deriv]
        have hfactor : p * ((a + x) ^ (p - 1) - a ^ (p - 1)) - C * (p * x ^ (p - 1))
            = p * ((a + x) ^ (p - 1) - a ^ (p - 1) - C * x ^ (p - 1)) := by ring
        rw [hfactor]
        exact mul_nonpos_of_nonneg_of_nonpos hp_pos.le hcore
      have hD_inc : MonotoneOn D (Set.Icc 0 r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
        · exact hD_diff.continuous.continuousOn
        · exact hD_diff.differentiableOn
        · intro x hx
          rw [interior_Icc] at hx
          obtain ⟨hx0, hxr⟩ := hx
          exact hD_deriv_nonneg x hx0 (le_of_lt hxr)
      have hD_anti : AntitoneOn D (Set.Ici r) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici r)
        · exact hD_diff.continuous.continuousOn
        · exact hD_diff.differentiableOn
        · intro x hx
          rw [interior_Ici] at hx
          have hxr : r < x := hx
          exact hD_deriv_nonpos x (le_of_lt hxr)
      have htangent : ∀ t : ℝ, 0 ≤ t → Q t ≤ Q r + C * (t ^ p - r ^ p) := by
        intro t ht
        have hDle : D t ≤ D r := by
          by_cases htr : t ≤ r
          · exact hD_inc (Set.mem_Icc.mpr ⟨ht, htr⟩)
              (Set.mem_Icc.mpr ⟨hrpos.le, le_rfl⟩) htr
          · have hrt : r < t := lt_of_not_ge htr
            exact hD_anti (Set.mem_Ici.mpr le_rfl)
              (Set.mem_Ici.mpr (le_of_lt hrt)) (le_of_lt hrt)
        dsimp [D] at hDle
        calc Q t ≤ Q r - C * r ^ p + C * t ^ p := by linarith
          _ = Q r + C * (t ^ p - r ^ p) := by ring
      have hR_inter : ∀ ω, Q (f ω) ≤ Q r + C * ((f ω) ^ p - r ^ p) :=
        fun ω => htangent (f ω) (hf_nonneg ω)
      have hdiff_int : Integrable (fun ω => (f ω) ^ p - r ^ p) ν :=
        hf_int.sub (integrable_const (r ^ p))
      have hR_int : Integrable (fun ω => Q r + C * ((f ω) ^ p - r ^ p)) ν :=
        (integrable_const (Q r)).add (hdiff_int.const_mul C)
      have hdom : ∀ ω, ‖Q (f ω)‖ ≤ Q r + C * (f ω) ^ p := by
        intro ω
        have hnorm : ‖Q (f ω)‖ = Q (f ω) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (h_nonneg_f ω)]
        rw [hnorm]
        have hCr : 0 ≤ C * r ^ p := mul_nonneg hC_nonneg (Real.rpow_nonneg hr p)
        have ht := hR_inter ω
        have hstep : Q r + C * ((f ω) ^ p - r ^ p) ≤ Q r + C * (f ω) ^ p := by
          have heq : C * ((f ω) ^ p - r ^ p) = C * (f ω) ^ p - C * r ^ p := by ring
          linarith
        linarith
      have hg_int : Integrable (fun ω => Q r + C * (f ω) ^ p) ν :=
        (integrable_const (Q r)).add (hf_int.const_mul C)
      have hQf_int : Integrable (fun ω => Q (f ω)) ν := by
        apply Integrable.mono' (g := fun ω => Q r + C * (f ω) ^ p) hg_int
        · exact hQmeas.aestronglyMeasurable
        · exact Filter.Eventually.of_forall hdom
      have hint_le_rhs : ∫ ω, Q (f ω) ∂ν ≤
          ∫ ω, Q r + C * ((f ω) ^ p - r ^ p) ∂ν :=
        integral_mono hQf_int hR_int hR_inter
      have hIntRHS : ∫ ω, Q r + C * ((f ω) ^ p - r ^ p) ∂ν
          = Q r + C * ((∫ ω, (f ω) ^ p ∂ν) - r ^ p) := by
        rw [integral_add (integrable_const (Q r)) (hdiff_int.const_mul C)]
        rw [integral_const_mul]
        rw [integral_sub hf_int (integrable_const (r ^ p))]
        simp
      refine ⟨hQf_int, ?_⟩
      calc ∫ ω, Q (f ω) ∂ν
          ≤ ∫ ω, Q r + C * ((f ω) ^ p - r ^ p) ∂ν := hint_le_rhs
        _ = Q r + C * ((∫ ω, (f ω) ^ p ∂ν) - r ^ p) := hIntRHS
        _ ≤ Q r := by
          have hsubnonpos : (∫ ω, (f ω) ^ p ∂ν) - r ^ p ≤ 0 := sub_nonpos.mpr hf_mom
          have hmulnonpos : C * ((∫ ω, (f ω) ^ p ∂ν) - r ^ p) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hC_nonneg hsubnonpos
          linarith
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    simpa [Q] using h_nonneg_f ω
  · simpa [Q] using hpair.1
  · simpa [Q] using hpair.2
  /- @proof-region region.target-node.session.5fa7a8ff1ec4a631 end -/

end Statlib.Imported

