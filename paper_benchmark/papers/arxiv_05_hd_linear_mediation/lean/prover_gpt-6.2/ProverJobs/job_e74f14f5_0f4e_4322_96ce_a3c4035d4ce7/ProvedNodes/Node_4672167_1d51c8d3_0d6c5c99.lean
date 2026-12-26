import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem joint_law_of_separated_tests_1d51c8d3 : ∀ {Ω : Type*} {S : Type*} {V : Type*} {X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace V] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Z : Ω → S) (U : Ω → V) (T : S × X → V)
    (hZ : Measurable Z) (hU : Measurable U) (hT : Measurable T)
    (hTests : ∀ (g : S → ℝ) (f : V → ℝ),
      Measurable g → Measurable f →
      (∃ C : ℝ, ∀ z : S, |g z| ≤ C) →
      (∃ D : ℝ, ∀ v : V, |f v| ≤ D) →
      (∫ ω : Ω, g (Z ω) * f (U ω) ∂μ) =
        (∫ ω : Ω, g (Z ω) * (∫ x : X, f (T (Z ω, x)) ∂ν) ∂μ))
    (B : Set (S × V)) (hB : MeasurableSet B),
    μ {ω : Ω | (Z ω, U ω) ∈ B} =
      MeasureTheory.lintegral μ (fun ω : Ω => ν {x : X | (Z ω, T (Z ω, x)) ∈ B}) := by
  /- @proof-region region.target-node.session.837fc4c495925aa1 begin -/
  intro Ω S V X mΩ mS mV mX μ ν iμ iν Z U T hZ hU hT hTests B hB
  let P : Ω → S × V := fun ω => (Z ω, U ω)
  let Q : Ω × X → S × V := fun p => (Z p.1, T (Z p.1, p.2))
  have hP : Measurable P := hZ.prodMk hU
  have hQ : Measurable Q :=
    (hZ.comp measurable_fst).prodMk (hT.comp ((hZ.comp measurable_fst).prodMk measurable_snd))
  letI : IsFiniteMeasure (Measure.map P μ) := ⟨by
    rw [Measure.map_apply hP MeasurableSet.univ]
    change μ Set.univ < ⊤
    exact lt_of_le_of_ne le_top (measure_ne_top μ Set.univ)⟩
  have hLaw : Measure.map P μ = Measure.map Q (μ.prod ν) := by
    apply Measure.ext_prod
    intro A C hA hC
    have hAC : MeasurableSet (A ×ˢ C) := by measurability
    let E := P ⁻¹' (A ×ˢ C)
    let F := Q ⁻¹' (A ×ˢ C)
    have hE : MeasurableSet E := hP hAC
    have hF : MeasurableSet F := hQ hAC
    let g : S → ℝ := A.indicator 1
    let f : V → ℝ := C.indicator 1
    have hg : Measurable g := by
      dsimp [g]
      measurability
    have hf : Measurable f := by
      dsimp [f]
      measurability
    have hg1 : ∃ r : ℝ, ∀ z, |g z| ≤ r := by
      refine ⟨1, fun z => ?_⟩
      by_cases hz : z ∈ A <;> simp [g, hz]
    have hf1 : ∃ r : ℝ, ∀ v, |f v| ≤ r := by
      refine ⟨1, fun v => ?_⟩
      by_cases hv : v ∈ C <;> simp [f, hv]
    have hLeft : (fun ω => g (Z ω) * f (U ω)) = E.indicator 1 := by
      funext ω
      by_cases ha : Z ω ∈ A <;> by_cases hc : U ω ∈ C <;>
        simp [g, f, E, P, Set.indicator, ha, hc]
    have hRight : (fun p : Ω × X => g (Z p.1) * f (T (Z p.1, p.2))) = F.indicator 1 := by
      funext p
      by_cases ha : Z p.1 ∈ A <;> by_cases hc : T (Z p.1, p.2) ∈ C <;>
        simp [g, f, F, Q, Set.indicator, ha, hc]
    have hInt : Integrable (F.indicator (1 : Ω × X → ℝ)) (μ.prod ν) :=
      (integrable_const (1 : ℝ)).indicator hF
    have hReal : μ.real E = (μ.prod ν).real F := calc
      μ.real E = ∫ ω, g (Z ω) * f (U ω) ∂μ := by
        rw [hLeft, integral_indicator_one hE]
      _ = ∫ ω, g (Z ω) * (∫ x, f (T (Z ω, x)) ∂ν) ∂μ := hTests g f hg hf hg1 hf1
      _ = ∫ p : Ω × X, g (Z p.1) * f (T (Z p.1, p.2)) ∂(μ.prod ν) := by
        rw [integral_prod _ (hRight.symm ▸ hInt)]
        exact congrArg (fun j : Ω → ℝ => ∫ ω, j ω ∂μ)
          (funext fun ω => (integral_const_mul (g (Z ω)) (fun x => f (T (Z ω, x)))).symm)
      _ = (μ.prod ν).real F := by rw [hRight, integral_indicator_one hF]
    rw [Measure.map_apply hP hAC, Measure.map_apply hQ hAC]
    change μ E = (μ.prod ν) F
    rcases (ENNReal.toReal_eq_toReal_iff _ _).mp hReal with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (measure_ne_top (μ.prod ν) F h).elim
    · exact (measure_ne_top μ E h).elim
  have hMass : μ (P ⁻¹' B) = (μ.prod ν) (Q ⁻¹' B) := by
    have h : (Measure.map P μ) B = (Measure.map Q (μ.prod ν)) B :=
      congrArg (fun κ : Measure (S × V) => κ B) hLaw
    rwa [Measure.map_apply hP hB, Measure.map_apply hQ hB] at h
  rw [Measure.prod_apply (hQ hB)] at hMass
  exact hMass
  /- @proof-region region.target-node.session.837fc4c495925aa1 end -/

end Statlib.Imported

