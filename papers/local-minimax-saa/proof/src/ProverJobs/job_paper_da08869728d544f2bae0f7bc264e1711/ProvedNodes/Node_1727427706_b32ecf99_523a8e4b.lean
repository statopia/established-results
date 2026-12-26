import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret
open ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

set_option autoImplicit false in
theorem statopia_math_node_1727427706_b32ecf99 : ∀ {X Theta : Type*} [MeasurableSpace X]
    (d : ℕ) (W : Set (Vec d)) (hWNonempty : W.Nonempty)
    (hWCompact : IsCompact W) (hWConvex : Convex ℝ W)
    (P : Theta → Measure X) (hP : ∀ theta : Theta, IsProbabilityMeasure (P theta))
    (loss : Theta → W → ℝ)
    (hAffine : ∀ theta : Theta, ∃ (a : ℝ) (b : Vec d),
      ∀ w : W, loss theta w = a + inner ℝ b (w : Vec d))
    (delta : Kernel X W) [IsMarkovKernel delta],
    ∃ barycenter : X → W,
      Measurable barycenter ∧
      (∀ x : X, (barycenter x : Vec d) = ∫ w : W, (w : Vec d) ∂(delta x)) ∧
      (∀ (theta : Theta) (x : X),
        loss theta (barycenter x) = ∫ w : W, loss theta w ∂(delta x)) ∧
      (∀ theta : Theta,
        (∫ x : X, loss theta (barycenter x) ∂(P theta)) =
          ∫ x : X, (∫ w : W, loss theta w ∂(delta x)) ∂(P theta)) := by
  /- @proof-region region.external.2ab020743db940b07290a0d038009a9c begin -/
  intro X Theta _ d W hWNonempty hWCompact hWConvex P hP loss hAffine delta _
  let B (x : X) : Vec d := ∫ w : W, (w : Vec d) ∂(delta x)
  have hCont : Continuous (fun w : W => (w : Vec d)) := continuous_subtype_val
  have hInt (x : X) : Integrable (fun w : W => (w : Vec d)) (delta x) := by
    obtain ⟨C, hC⟩ := hWCompact.bddAbove_image (f := fun v : Vec d => ‖v‖) (by fun_prop)
    exact Integrable.of_bound hCont.stronglyMeasurable.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun w : W => hC ⟨w, w.property, rfl⟩)
  have hMem (x : X) : B x ∈ W :=
    hWConvex.integral_mem hWCompact.isClosed (Filter.Eventually.of_forall fun w : W => w.property)
      (hInt x)
  let barycenter (x : X) : W := ⟨B x, hMem x⟩
  have hMeas : Measurable barycenter := by
    have hB : Measurable B := (hCont.stronglyMeasurable.integral_kernel (κ := delta)).measurable
    exact hB.subtype_mk
  have hLoss (theta : Theta) (x : X) :
      loss theta (barycenter x) = ∫ w : W, loss theta w ∂(delta x) := by
    obtain ⟨a, b, hab⟩ := hAffine theta
    let L : Vec d →L[ℝ] ℝ := innerSL ℝ b
    have hEq (w : W) : loss theta w = a + L (w : Vec d) := by
      simpa only [L, innerSL_apply_apply] using hab w
    simp only [hEq]
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_const a) (L.integrable_comp (hInt x)),
      L.integral_comp_comm (hInt x)]
    change a + L (B x) = (∫ _ : W, a ∂(delta x)) + L (B x)
    simp [MeasureTheory.integral_const]
  refine ⟨barycenter, hMeas, fun _ => rfl, hLoss, ?_⟩
  intro theta
  rw [show (fun x => loss theta (barycenter x)) =
    (fun x => ∫ w : W, loss theta w ∂(delta x)) from funext (hLoss theta)]
  /- @proof-region region.external.2ab020743db940b07290a0d038009a9c end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
