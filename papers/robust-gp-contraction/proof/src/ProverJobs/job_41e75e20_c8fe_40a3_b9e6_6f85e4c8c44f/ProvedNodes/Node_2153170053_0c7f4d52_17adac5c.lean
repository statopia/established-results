import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Vocabulary
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Base

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
open Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] theorem1RegressionMeasurableSpace
universe u

set_option autoImplicit false in
theorem statopia_math_node_2153170053_0c7f4d52 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (alpha : ℝ) (halpha : 0 < alpha) (halpha_ne : alpha ≠ 1)
    (k : ℕ) (hk : 1 ≤ k),
    let Pk : Measure (Fin k → Ω) := Measure.pi (fun _ : Fin k => P)
    let Qk : Measure (Fin k → Ω) := Measure.pi (fun _ : Fin k => Q)
    let scale : EReal := ((1 / (alpha - 1) : ℝ) : EReal)
    scale * ENNReal.log (∫⁻ x : Fin k → Ω, (Pk.rnDeriv Qk x).rpow alpha ∂Qk) =
      (k : EReal) * (scale * ENNReal.log (∫⁻ x : Ω, (P.rnDeriv Q x).rpow alpha ∂Q)) := by
  /- @proof-region region.external.6ccdee1151ee020d483550b577531811 begin -/
  intro Ω _ P Q _ _ hPQ alpha halpha halpha_ne k hk
  dsimp only
  classical
  have hmeas : ∀ (n : ℕ) (f : Fin n → Ω → ENNReal),
      (∀ i, Measurable (f i)) → Measurable (fun x : Fin n → Ω => ∏ i, f i (x i)) := by
    intro n
    induction n with
    | zero =>
        intro f hf
        simpa using (show Measurable (fun _ : Fin 0 → Ω => (1 : ENNReal)) by fun_prop)
    | succ n ih =>
        intro f hf
        simp only [Fin.prod_univ_succ]
        exact ((hf 0).comp (by fun_prop)).mul
          ((ih (fun i => f i.succ) (fun i => hf i.succ)).comp (by fun_prop))
  have hfactor : ∀ (n : ℕ) (μ : Fin n → Measure Ω) [∀ i, SigmaFinite (μ i)]
      (f : Fin n → Ω → ENNReal), (∀ i, Measurable (f i)) →
        (∫⁻ x : Fin n → Ω, ∏ i, f i (x i) ∂(Measure.pi μ)) =
          ∏ i, ∫⁻ y, f i y ∂(μ i) := by
    intro n
    induction n with
    | zero =>
        intro μ _ f hf
        simp [Measure.pi_of_empty]
    | succ n ih =>
        intro μ _ f hf
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
        let g : Ω × (Fin n → Ω) → ENNReal :=
          fun z => f 0 z.1 * ∏ i, f ((0 : Fin (n + 1)).succAbove i) (z.2 i)
        have hg : Measurable g := ((hf 0).comp (by fun_prop)).mul
          ((hmeas n _ (fun i => hf _)).comp (by fun_prop))
        calc
          _ = ∫⁻ x : Fin (n + 1) → Ω, g (e x) ∂(Measure.pi μ) := by
            congr 1
            funext x
            rw [Fin.prod_univ_succAbove _ 0]
            rfl
          _ = ∫⁻ z, g z ∂((μ 0).prod (Measure.pi fun i => μ ((0 : Fin (n + 1)).succAbove i))) :=
            (measurePreserving_piFinSuccAbove μ 0).lintegral_comp hg
          _ = _ := by
            dsimp only [g]
            rw [lintegral_prod_mul (hf 0).aemeasurable (hmeas n _ (fun i => hf _)).aemeasurable,
              ih _ _ (fun i => hf _), Fin.prod_univ_succAbove _ 0]
  have hmoment :
      (∫⁻ x : Fin k → Ω, ((Measure.pi (fun _ : Fin k => P)).rnDeriv
        (Measure.pi (fun _ : Fin k => Q)) x).rpow alpha
        ∂(Measure.pi (fun _ : Fin k => Q))) =
      (∫⁻ x : Ω, (P.rnDeriv Q x).rpow alpha ∂Q) ^ k := by
    let Pk : Measure (Fin k → Ω) := Measure.pi (fun _ : Fin k => P)
    let Qk : Measure (Fin k → Ω) := Measure.pi (fun _ : Fin k => Q)
    let r := P.rnDeriv Q
    let R : (Fin k → Ω) → ENNReal := fun x => ∏ i, r (x i)
    have hr : Measurable r := P.measurable_rnDeriv Q
    have hR : Measurable R := hmeas k (fun _ => r) (fun _ => hr)
    have hwd : Pk = Qk.withDensity R := by
      apply Measure.pi_eq
      intro s hs
      have hs' : MeasurableSet (Set.univ.pi s) :=
        MeasurableSet.pi Set.finite_univ.countable (fun i _ => hs i)
      rw [withDensity_apply R hs']
      change (∫⁻ x, R x ∂((Measure.pi (fun _ : Fin k => Q)).restrict (Set.univ.pi s))) = _
      rw [Measure.restrict_pi_pi]
      rw [hfactor k _ (fun _ => r) (fun _ => hr)]
      exact Finset.prod_congr rfl (fun i _ => P.setLIntegral_rnDeriv' hPQ (hs i))
    have hae : Pk.rnDeriv Qk =ᵐ[Qk] R := by
      rw [hwd]
      exact Qk.rnDeriv_withDensity hR
    change (∫⁻ x, (Pk.rnDeriv Qk x).rpow alpha ∂Qk) = _
    calc
      _ = ∫⁻ x, (R x).rpow alpha ∂Qk := by
        apply lintegral_congr_ae
        filter_upwards [hae] with x hx
        rw [hx]
      _ = ∫⁻ x : Fin k → Ω, ∏ i, (r (x i)).rpow alpha ∂Qk := by
        congr 1
        funext x
        exact (ENNReal.prod_rpow_of_nonneg halpha.le).symm
      _ = _ := by
        change (∫⁻ x : Fin k → Ω, ∏ i, (r (x i)).rpow alpha
          ∂(Measure.pi fun _ : Fin k => Q)) = _
        rw [hfactor k _ (fun _ x => (r x).rpow alpha) (fun _ => hr.pow_const alpha)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, r]
  rw [hmoment, ENNReal.log_pow]
  let c : ℝ := 1 / (alpha - 1)
  have hc : c ≠ 0 := one_div_ne_zero (sub_ne_zero.mpr halpha_ne)
  have hkpos : (0 : EReal) < (k : EReal) := by
    rw [← EReal.coe_natCast]
    exact EReal.coe_pos.mpr (Nat.cast_pos.mpr (by omega))
  let z := ENNReal.log (∫⁻ x : Ω, (P.rnDeriv Q x).rpow alpha ∂Q)
  change (c : EReal) * ((k : EReal) * z) = (k : EReal) * ((c : EReal) * z)
  refine EReal.rec (motive := fun z =>
    (c : EReal) * ((k : EReal) * z) = (k : EReal) * ((c : EReal) * z)) ?_ (fun t => ?_) ?_ z
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · have h : (c : EReal) < 0 := by exact_mod_cast hc'
      rw [EReal.mul_bot_of_pos hkpos, EReal.mul_bot_of_neg h, EReal.mul_top_of_pos hkpos]
    · have h : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc'
      rw [EReal.mul_bot_of_pos hkpos, EReal.mul_bot_of_pos h, EReal.mul_bot_of_pos hkpos]
  · rw [← EReal.coe_natCast]
    simp only [← EReal.coe_mul]
    congr 1
    ring
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · have h : (c : EReal) < 0 := by exact_mod_cast hc'
      rw [EReal.mul_top_of_pos hkpos, EReal.mul_top_of_neg h, EReal.mul_bot_of_pos hkpos]
    · have h : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc'
      rw [EReal.mul_top_of_pos hkpos, EReal.mul_top_of_pos h, EReal.mul_top_of_pos hkpos]
  /- @proof-region region.external.6ccdee1151ee020d483550b577531811 end -/

end

end Statlib.Imported
