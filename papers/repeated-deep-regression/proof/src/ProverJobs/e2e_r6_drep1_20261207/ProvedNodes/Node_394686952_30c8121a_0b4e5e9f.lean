import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_394686952_30c8121a : ∀ {ι : Type*} [Fintype ι]
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (ν : Measure 𝒳) (hν : IsProbabilityMeasure ν)
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → ι → 𝒳) (ε : ι → Bool)
    (hX_meas : ∀ p : ι, Measurable (fun ω : Ωp => X ω p))
    (hX_indep : iIndepFun (fun p : ι => fun ω : Ωp => X ω p) μ)
    (hX_law : ∀ p : ι, μ.map (fun ω : Ωp => X ω p) = ν),
    Measurable (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)) ∧
    Measurable (fun z : Ωp × Ωp => fun p : ι =>
      if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p)) ∧
    (μ.prod μ).map (fun z : Ωp × Ωp => fun p : ι =>
        if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p)) =
      (μ.prod μ).map (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)) ∧
    (μ.prod μ).map (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)) =
      Measure.pi (fun _ : ι => ν.prod ν) ∧
    (∀ (G : (ι → 𝒳 × 𝒳) → ℝ), Measurable G →
      Integrable G ((μ.prod μ).map (fun z : Ωp × Ωp => fun p : ι =>
        if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p))) →
      Integrable G ((μ.prod μ).map (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p))) →
      ∫ y, G y ∂((μ.prod μ).map (fun z : Ωp × Ωp => fun p : ι =>
          if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p))) =
        ∫ y, G y ∂((μ.prod μ).map (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)))) ∧
    (∀ (G : (ι → 𝒳 × 𝒳) → ℝ), Measurable G →
      Integrable (fun z : Ωp × Ωp => G (fun p : ι =>
        if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p))) (μ.prod μ) →
      Integrable (fun z : Ωp × Ωp => G (fun p : ι => (X z.1 p, X z.2 p))) (μ.prod μ) →
      ∫ z, G (fun p : ι =>
          if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p)) ∂(μ.prod μ) =
        ∫ z, G (fun p : ι => (X z.1 p, X z.2 p)) ∂(μ.prod μ)) := by
  /- @proof-region region.target-node.session.a3b3a55034dd1826 begin -/
  intro ι instι 𝒳 inst𝒳 Ωp instΩp ν hν μ hμ X ε hX_meas hX_indep hX_law
  have heval : ∀ p : ι, Measurable (fun w : ι → 𝒳 => w p) :=
    fun p => measurable_pi_iff.mp measurable_id p
  have hZ0_meas : Measurable (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)) := by
    rw [measurable_pi_iff]
    intro p
    exact ((hX_meas p).comp measurable_fst).prodMk ((hX_meas p).comp measurable_snd)
  have hZeps_meas : Measurable (fun z : Ωp × Ωp => fun p : ι =>
      if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p)) := by
    rw [measurable_pi_iff]
    intro p
    by_cases hp : ε p = true
    · simpa [hp] using ((hX_meas p).comp measurable_fst).prodMk ((hX_meas p).comp measurable_snd)
    · simpa [hp] using ((hX_meas p).comp measurable_snd).prodMk ((hX_meas p).comp measurable_fst)
  have hA_meas : Measurable (fun ω : Ωp => fun p : ι => X ω p) := measurable_pi_iff.mpr hX_meas
  have hA_law : Measure.map (fun ω : Ωp => fun p : ι => X ω p) μ = Measure.pi (fun _ : ι => ν) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun p (ω : Ωp) => X ω p)
      (fun p => (hX_meas p).aemeasurable)).mp hX_indep
    simpa only [hX_law] using h
  have hP : Measure.map (fun z : Ωp × Ωp =>
        ((fun ω : Ωp => fun p : ι => X ω p) z.1, (fun ω : Ωp => fun p : ι => X ω p) z.2)) (μ.prod μ)
      = (Measure.pi (fun _ : ι => ν)).prod (Measure.pi (fun _ : ι => ν)) := by
    have h := Measure.map_prod_map (f := fun ω : Ωp => fun p : ι => X ω p)
      (g := fun ω : Ωp => fun p : ι => X ω p) μ μ hA_meas hA_meas
    rw [hA_law] at h
    exact h.symm
  have hΦ_meas : Measurable (fun w : (ι → 𝒳) × (ι → 𝒳) => fun p : ι => (w.1 p, w.2 p)) := by
    rw [measurable_pi_iff]
    intro p
    exact ((heval p).comp measurable_fst).prodMk ((heval p).comp measurable_snd)
  have hΦAA_meas : Measurable (fun z : Ωp × Ωp =>
      ((fun ω : Ωp => fun p : ι => X ω p) z.1, (fun ω : Ωp => fun p : ι => X ω p) z.2)) :=
    Measurable.prodMk (hA_meas.comp measurable_fst) (hA_meas.comp measurable_snd)
  have hcrux : Measure.map (fun w : (ι → 𝒳) × (ι → 𝒳) => fun p : ι => (w.1 p, w.2 p))
      ((Measure.pi (fun _ : ι => ν)).prod (Measure.pi (fun _ : ι => ν)))
      = Measure.pi (fun _ : ι => ν.prod ν) := by
    have h := measurePreserving_arrowProdEquivProdArrow 𝒳 𝒳 ι (fun _ : ι => ν) (fun _ : ι => ν)
    rw [← h.map_eq, Measure.map_map hΦ_meas h.measurable]
    have hcomp : ((fun w : (ι → 𝒳) × (ι → 𝒳) => fun p : ι => (w.1 p, w.2 p)) ∘
        ⇑(MeasurableEquiv.arrowProdEquivProdArrow 𝒳 𝒳 ι)) = id := by
      funext w p
      rfl
    rw [hcomp, Measure.map_id]
  have hlaw0 : Measure.map (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)) (μ.prod μ)
      = Measure.pi (fun _ : ι => ν.prod ν) := by
    rw [show (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p))
        = (fun w : (ι → 𝒳) × (ι → 𝒳) => fun p : ι => (w.1 p, w.2 p)) ∘
          (fun z : Ωp × Ωp => ((fun ω : Ωp => fun p : ι => X ω p) z.1,
            (fun ω : Ωp => fun p : ι => X ω p) z.2)) from rfl]
    rw [← Measure.map_map hΦ_meas hΦAA_meas, hP, hcrux]
  have hslice : ∀ p : ι, Measure.map (fun x : 𝒳 × 𝒳 => if ε p = true then x else (x.2, x.1))
      (ν.prod ν) = ν.prod ν := by
    intro p
    by_cases hp : ε p = true
    · simpa [hp] using (Measure.map_id (μ := ν.prod ν))
    · simpa [hp] using (Measure.prod_swap (μ := ν) (ν := ν))
  have hPsi_law : Measure.map (fun w : ι → 𝒳 × 𝒳 => fun p : ι =>
        if ε p = true then w p else ((w p).2, (w p).1))
      (Measure.pi (fun _ : ι => ν.prod ν)) = Measure.pi (fun _ : ι => ν.prod ν) := by
    have hfm : ∀ p : ι,
        AEMeasurable (fun x : 𝒳 × 𝒳 => if ε p = true then x else (x.2, x.1)) (ν.prod ν) := by
      intro p
      by_cases hp : ε p = true
      · simpa [hp] using (measurable_id : Measurable (fun x : 𝒳 × 𝒳 => x)).aemeasurable
      · simpa [hp] using (Measurable.prodMk measurable_snd measurable_fst).aemeasurable
    have h := Measure.pi_map_pi (μ := fun _ : ι => ν.prod ν)
      (f := fun p (x : 𝒳 × 𝒳) => if ε p = true then x else (x.2, x.1)) hfm
    simp only [hslice] at h
    exact h
  have hΨ_meas : Measurable (fun w : ι → 𝒳 × 𝒳 => fun p : ι =>
      if ε p = true then w p else ((w p).2, (w p).1)) := by
    rw [measurable_pi_iff]
    intro p
    have hev : Measurable (fun w : ι → 𝒳 × 𝒳 => w p) := measurable_pi_iff.mp measurable_id p
    by_cases hp : ε p = true
    · simpa [hp] using hev
    · simpa [hp] using Measurable.prodMk (measurable_snd.comp hev) (measurable_fst.comp hev)
  have hlaw_eps : Measure.map (fun z : Ωp × Ωp => fun p : ι =>
        if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p)) (μ.prod μ)
      = Measure.map (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)) (μ.prod μ) := by
    rw [show (fun z : Ωp × Ωp => fun p : ι =>
          if ε p = true then (X z.1 p, X z.2 p) else (X z.2 p, X z.1 p))
        = (fun w : ι → 𝒳 × 𝒳 => fun p : ι =>
            if ε p = true then w p else ((w p).2, (w p).1)) ∘
          (fun z : Ωp × Ωp => fun p : ι => (X z.1 p, X z.2 p)) from rfl]
    rw [← Measure.map_map hΨ_meas hZ0_meas, hlaw0, hPsi_law]
  refine ⟨hZ0_meas, hZeps_meas, hlaw_eps, hlaw0, ?_, ?_⟩
  · intro G hG _ _
    rw [hlaw_eps, hlaw0]
  · intro G hG _ _
    rw [← integral_map (f := G) hZ0_meas.aemeasurable hG.aestronglyMeasurable,
      ← integral_map (f := G) hZeps_meas.aemeasurable hG.aestronglyMeasurable,
      hlaw_eps, hlaw0]
  /- @proof-region region.target-node.session.a3b3a55034dd1826 end -/

end

end Statlib.Imported

