import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbeProb

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma condExp_of_indep_comap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (U : Ω → β) (hU : Measurable U) (hX : Measurable X)
    (h : X ⟂ᵢ[μ] U) {f : β → ℝ} (hf : StronglyMeasurable f) :
    μ[fun ω => f (U ω) | MeasurableSpace.comap X (inferInstance : MeasurableSpace α)] =ᵐ[μ]
      fun _ => ∫ ω, f (U ω) ∂μ := by
  have hIndep : Indep (MeasurableSpace.comap U (inferInstance : MeasurableSpace β))
      (MeasurableSpace.comap X (inferInstance : MeasurableSpace α)) μ :=
    ((IndepFun_iff_Indep X U μ).1 h).symm
  have hFU : StronglyMeasurable[MeasurableSpace.comap U (inferInstance : MeasurableSpace β)]
      (fun ω => f (U ω)) := by
    have hcomp : Measurable[MeasurableSpace.comap U (inferInstance : MeasurableSpace β)] (f ∘ U) := by
      exact hf.measurable.comp (measurable_iff_comap_le.mpr le_rfl)
    -- `Measurable[comap U] (f ∘ U)` means `f ∘ U` is strongly measurable on that source
    exact hcomp.stronglyMeasurable
  have hind := condExp_indep_eq (μ := μ) (m := mΩ)
    hU.comap_le hX.comap_le hFU hIndep
  simpa [Function.comp_def] using hind

end ProbeProb

namespace ProbeProb

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma condExp_X_mul_U {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (U : Ω → β) (hU : Measurable U) (hX : Measurable X)
    (h : X ⟂ᵢ[μ] U) {a : α → ℝ} (ha : Measurable a)
    {b : β → ℝ} (hb : StronglyMeasurable b)
    (hbint : Integrable (fun ω => b (U ω)) μ)
    (hprod : Integrable (fun ω => a (X ω) * b (U ω)) μ) :
    μ[fun ω => a (X ω) * b (U ω) |
        MeasurableSpace.comap X (inferInstance : MeasurableSpace α)] =ᵐ[μ]
      fun ω => a (X ω) * ∫ η, b (U η) ∂μ := by
  have haX : StronglyMeasurable[MeasurableSpace.comap X (inferInstance : MeasurableSpace α)]
      (fun ω => a (X ω)) := by
    have hmeas : Measurable[MeasurableSpace.comap X (inferInstance : MeasurableSpace α)]
        (fun ω => a (X ω)) := by
      exact ha.comp (measurable_iff_comap_le.mpr le_rfl)
    exact hmeas.stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := MeasurableSpace.comap X (inferInstance : MeasurableSpace α)) haX hprod hbint
  have hbconst := condExp_of_indep_comap (μ := μ) X U hU hX h hb
  have hp : (μ[fun ω => a (X ω) * b (U ω) |
      MeasurableSpace.comap X (inferInstance : MeasurableSpace α)]) =ᵐ[μ]
      fun ω => a (X ω) * μ[fun ω => b (U ω) |
        MeasurableSpace.comap X (inferInstance : MeasurableSpace α)] ω := by
    simpa [Pi.mul_apply] using hpull
  filter_upwards [hp, hbconst] with ω hp hc
  rw [hp, hc]


end ProbeProb
