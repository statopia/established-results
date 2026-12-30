import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_3842417831_ed2dea15_d919ea1c
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_465431748_41fb0985_58def158

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem binary_product_tradeoff_invariance_40f52182 : ∀ {Ω₁ Ω₂ Ω₁' Ω₂' : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂']
    (P₁ Q₁ : Measure Ω₁) (P₂ Q₂ : Measure Ω₂)
    (R₁ S₁ : Measure Ω₁') (R₂ S₂ : Measure Ω₂')
    (hP₁ : IsProbabilityMeasure P₁) (hQ₁ : IsProbabilityMeasure Q₁)
    (hP₂ : IsProbabilityMeasure P₂) (hQ₂ : IsProbabilityMeasure Q₂)
    (hR₁ : IsProbabilityMeasure R₁) (hS₁ : IsProbabilityMeasure S₁)
    (hR₂ : IsProbabilityMeasure R₂) (hS₂ : IsProbabilityMeasure S₂)
    (h₁ : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff P₁ Q₁ α = tradeOff R₁ S₁ α)
    (h₂ : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff P₂ Q₂ α = tradeOff R₂ S₂ α),
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff (Measure.prod P₁ P₂) (Measure.prod Q₁ Q₂) α =
        tradeOff (Measure.prod R₁ R₂) (Measure.prod S₁ S₂) α := by
  /- @proof-region region.target-node.session.7902fe98e6309ef2 begin -/
  intro Ω₁ Ω₂ Ω₁' Ω₂' _ _ _ _ P₁ Q₁ P₂ Q₂ R₁ S₁ R₂ S₂
    hP₁ hQ₁ hP₂ hQ₂ hR₁ hS₁ hR₂ hS₂ h₁ h₂ α hα
  let Qs₁ : Measure Ω₁ := Q₁.singularPart P₁
  let Ss₁ : Measure Ω₁' := S₁.singularPart R₁
  let L₁ : Ω₁ → ℝ≥0∞ := Measure.rnDeriv Q₁ P₁
  let L₁' : Ω₁' → ℝ≥0∞ := Measure.rnDeriv S₁ R₁
  let Qs₂ : Measure Ω₂ := Q₂.singularPart P₂
  let Ss₂ : Measure Ω₂' := S₂.singularPart R₂
  let L₂ : Ω₂ → ℝ≥0∞ := Measure.rnDeriv Q₂ P₂
  let L₂' : Ω₂' → ℝ≥0∞ := Measure.rnDeriv S₂ R₂
  have hQ₁_decomp : Q₁ = Qs₁ + P₁.withDensity L₁ := by
    dsimp [Qs₁, L₁]
    exact (Measure.singularPart_add_rnDeriv Q₁ P₁).symm
  have hS₁_decomp : S₁ = Ss₁ + R₁.withDensity L₁' := by
    dsimp [Ss₁, L₁']
    exact (Measure.singularPart_add_rnDeriv S₁ R₁).symm
  have hQ₂_decomp : Q₂ = Qs₂ + P₂.withDensity L₂ := by
    dsimp [Qs₂, L₂]
    exact (Measure.singularPart_add_rnDeriv Q₂ P₂).symm
  have hS₂_decomp : S₂ = Ss₂ + R₂.withDensity L₂' := by
    dsimp [Ss₂, L₂']
    exact (Measure.singularPart_add_rnDeriv S₂ R₂).symm
  have hQs₁_sing : Measure.MutuallySingular Qs₁ P₁ := by
    dsimp [Qs₁]
    exact Measure.mutuallySingular_singularPart Q₁ P₁
  have hSs₁_sing : Measure.MutuallySingular Ss₁ R₁ := by
    dsimp [Ss₁]
    exact Measure.mutuallySingular_singularPart S₁ R₁
  have hQs₂_sing : Measure.MutuallySingular Qs₂ P₂ := by
    dsimp [Qs₂]
    exact Measure.mutuallySingular_singularPart Q₂ P₂
  have hSs₂_sing : Measure.MutuallySingular Ss₂ R₂ := by
    dsimp [Ss₂]
    exact Measure.mutuallySingular_singularPart S₂ R₂
  have hL₁_meas : Measurable L₁ := Measure.measurable_rnDeriv Q₁ P₁
  have hL₁'_meas : Measurable L₁' := Measure.measurable_rnDeriv S₁ R₁
  have hL₂_meas : Measurable L₂ := Measure.measurable_rnDeriv Q₂ P₂
  have hL₂'_meas : Measurable L₂' := Measure.measurable_rnDeriv S₂ R₂
  have hL₁_fin_eq : P₁ {x : Ω₁ | L₁ x = ⊤} = 0 := by
    have hae := Measure.rnDeriv_lt_top Q₁ P₁
    simpa [not_lt] using MeasureTheory.ae_iff.mp hae
  have hL₁'_fin_eq : R₁ {x : Ω₁' | L₁' x = ⊤} = 0 := by
    have hae := Measure.rnDeriv_lt_top S₁ R₁
    simpa [not_lt] using MeasureTheory.ae_iff.mp hae
  have hL₂_fin_eq : P₂ {x : Ω₂ | L₂ x = ⊤} = 0 := by
    have hae := Measure.rnDeriv_lt_top Q₂ P₂
    simpa [not_lt] using MeasureTheory.ae_iff.mp hae
  have hL₂'_fin_eq : R₂ {x : Ω₂' | L₂' x = ⊤} = 0 := by
    have hae := Measure.rnDeriv_lt_top S₂ R₂
    simpa [not_lt] using MeasureTheory.ae_iff.mp hae
  have h₁_data :=
    (tradeoff_characterization_41fb0985 P₁ Q₁ R₁ S₁ hP₁ hQ₁ hR₁ hS₁
      Qs₁ L₁ Ss₁ L₁' hL₁_meas hL₁'_meas hQ₁_decomp hS₁_decomp
      hQs₁_sing hSs₁_sing hL₁_fin_eq hL₁'_fin_eq).mp h₁
  have h₂_data :=
    (tradeoff_characterization_41fb0985 P₂ Q₂ R₂ S₂ hP₂ hQ₂ hR₂ hS₂
      Qs₂ L₂ Ss₂ L₂' hL₂_meas hL₂'_meas hQ₂_decomp hS₂_decomp
      hQs₂_sing hSs₂_sing hL₂_fin_eq hL₂'_fin_eq).mp h₂
  have hQs₁_fin : IsFiniteMeasure Qs₁ := inferInstance
  have hQs₂_fin : IsFiniteMeasure Qs₂ := inferInstance
  have hSs₁_fin : IsFiniteMeasure Ss₁ := inferInstance
  have hSs₂_fin : IsFiniteMeasure Ss₂ := inferInstance
  have hL₁_fin_ae : Filter.Eventually (fun x => L₁ x < ⊤) (MeasureTheory.ae P₁) :=
    Measure.rnDeriv_lt_top Q₁ P₁
  have hL₂_fin_ae : Filter.Eventually (fun x => L₂ x < ⊤) (MeasureTheory.ae P₂) :=
    Measure.rnDeriv_lt_top Q₂ P₂
  have hL₁'_fin_ae : Filter.Eventually (fun x => L₁' x < ⊤) (MeasureTheory.ae R₁) :=
    Measure.rnDeriv_lt_top S₁ R₁
  have hL₂'_fin_ae : Filter.Eventually (fun x => L₂' x < ⊤) (MeasureTheory.ae R₂) :=
    Measure.rnDeriv_lt_top S₂ R₂
  obtain ⟨Qs12, Ss12, L12, L12', hQs12_fin, hSs12_fin,
    hL12_meas, hL12'_meas, hL12_fin_ae, hL12'_fin_ae,
    hQprod_decomp, hSprod_decomp, hQs12_sing, hSs12_sing,
    hQs12_mass, hLaw12⟩ :=
    product_radon_nikodym_law_transport_ed2dea15
      P₁ Q₁ P₂ Q₂ R₁ S₁ R₂ S₂ Qs₁ Qs₂ Ss₁ Ss₂ L₁ L₂ L₁' L₂'
      hP₁ hQ₁ hP₂ hQ₂ hR₁ hS₁ hR₂ hS₂
      hQs₁_fin hQs₂_fin hSs₁_fin hSs₂_fin
      hL₁_meas hL₂_meas hL₁'_meas hL₂'_meas
      hL₁_fin_ae hL₂_fin_ae hL₁'_fin_ae hL₂'_fin_ae
      hQ₁_decomp hQ₂_decomp hS₁_decomp hS₂_decomp
      hQs₁_sing hQs₂_sing hSs₁_sing hSs₂_sing
      h₁_data.1 h₂_data.1 h₁_data.2 h₂_data.2
  have hL12_fin_eq : (Measure.prod P₁ P₂) {x | L12 x = ⊤} = 0 := by
    simpa [not_lt] using MeasureTheory.ae_iff.mp hL12_fin_ae
  have hL12'_fin_eq : (Measure.prod R₁ R₂) {x | L12' x = ⊤} = 0 := by
    simpa [not_lt] using MeasureTheory.ae_iff.mp hL12'_fin_ae
  exact
    (tradeoff_characterization_41fb0985
      (Measure.prod P₁ P₂) (Measure.prod Q₁ Q₂)
      (Measure.prod R₁ R₂) (Measure.prod S₁ S₂)
      inferInstance inferInstance inferInstance inferInstance
      Qs12 L12 Ss12 L12' hL12_meas hL12'_meas
      hQprod_decomp hSprod_decomp hQs12_sing hSs12_sing
      hL12_fin_eq hL12'_fin_eq).mpr ⟨hQs12_mass, hLaw12⟩ α hα
  /- @proof-region region.target-node.session.7902fe98e6309ef2 end -/

end Statlib.Imported

