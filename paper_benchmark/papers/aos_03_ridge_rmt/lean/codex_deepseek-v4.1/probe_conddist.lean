import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbeCond

variable {α Γ : Type*} [MeasurableSpace α]
  {β : Type*} [MeasurableSpace β]
  [MeasurableSpace Γ] [StandardBorelSpace Γ] [Nonempty Γ]
  {μ : Measure α} [IsProbabilityMeasure μ]

lemma condDistrib_eq_map_of_indep
    (X : α → β) (U : α → Γ) (hX : Measurable X) (hU : Measurable U)
    (h : X ⟂ᵢ[μ] U) :
    condDistrib U X μ =ᵐ[μ.map X] Kernel.const β (μ.map U) := by
  have hmap : μ.map (fun a => (X a, U a)) = (μ.map X).prod (μ.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable).1 h
  have hc1 : (μ.map X) ⊗ₘ condDistrib U X μ = μ.map (fun a => (X a, U a)) :=
    compProd_map_condDistrib hU.aemeasurable
  have hc2 : (μ.map X) ⊗ₘ Kernel.const β (μ.map U) = μ.map (fun a => (X a, U a)) := by
    rw [Measure.compProd_const, hmap]
  have heq : (μ.map X) ⊗ₘ condDistrib U X μ =
      (μ.map X) ⊗ₘ Kernel.const β (μ.map U) := by rw [hc1, hc2]
  exact Kernel.compProd_eq_iff.1 heq

end ProbeCond

namespace ProbeCond

variable {α Γ : Type*} [MeasurableSpace α]
  {β : Type*} [MeasurableSpace β]
  [MeasurableSpace Γ] [StandardBorelSpace Γ] [Nonempty Γ]
  {μ : Measure α} [IsProbabilityMeasure μ]

lemma condExp_comp_indep_eq_integral
    (X : α → β) (U : α → Γ) (hX : Measurable X) (hU : Measurable U)
    (h : X ⟂ᵢ[μ] U) {g : β × Γ → ℝ} (hg : StronglyMeasurable g)
    (hint : Integrable (fun ω => g (X ω, U ω)) μ) :
    μ[fun ω => g (X ω, U ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => ∫ η, g (X ω, U η) ∂μ := by
  have hcond := condExp_prod_ae_eq_integral_condDistrib (μ := μ) (Y := U) (X := X)
    hX hU.aemeasurable hg hint
  have hcd := condDistrib_eq_map_of_indep (μ := μ) X U hX hU h
  have hcd_ae : ∀ᵐ ω ∂μ, condDistrib U X μ (X ω) = Kernel.const β (μ.map U) (X ω) := by
    -- pull back a.e. equality along measurable X
    have h' : ∀ᵐ x ∂μ.map X, condDistrib U X μ x = Kernel.const β (μ.map U) x := hcd
    exact ae_of_ae_map hX.aemeasurable h'
  filter_upwards [hcond, hcd_ae] with ω hc hd
  rw [hc, hd]
  simp only [Kernel.const_apply]
  have hmapint : ∫ y : Γ, g (X ω, y) ∂(μ.map U) = ∫ η : α, g (X ω, U η) ∂μ := by
    simpa [Function.comp_def] using
      (integral_map (μ := μ) (φ := U) (f := fun y : Γ => g (X ω, y))
        hU.aemeasurable (hg.comp_measurable (measurable_prodMk_left (x := X ω))).aestronglyMeasurable)
  exact hmapint

end ProbeCond
