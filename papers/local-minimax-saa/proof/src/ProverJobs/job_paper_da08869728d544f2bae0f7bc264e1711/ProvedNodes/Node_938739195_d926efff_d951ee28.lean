import Lean
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Vocabulary
import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

open Statlib.Imported
open MeasureTheory
open scoped BigOperators
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))

open MeasureTheory
open scoped BigOperators
open LocalGaussianRegret

set_option autoImplicit false in
theorem statopia_math_node_938739195_d926efff : ∀ (d n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : 0 < M) (mu : Vec d)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper)
    (Theta : Set (Vec d × Mat d)) (hThetaNonempty : Theta.Nonempty)
    (hThetaCompact : IsCompact Theta)
    (hThetaSubset : Theta ⊆ Set.prod {t : Vec d | ‖t‖ ≤ M} (covClass d lower upper))
    (W : Set (Vec d)) (hWNonempty : W.Nonempty) (hWCompact : IsCompact W)
    (deltaSeq : ℕ → {kap : ProbabilityTheory.Kernel (Fin n → Vec d) W //
      ProbabilityTheory.IsMarkovKernel kap})
    (delta : {kap : ProbabilityTheory.Kernel (Fin n → Vec d) W //
      ProbabilityTheory.IsMarkovKernel kap}),
    let K := {kap : ProbabilityTheory.Kernel (Fin n → Vec d) W //
      ProbabilityTheory.IsMarkovKernel kap}
    let laws (theta : Theta) : Measure (Fin n → Vec d) :=
      sampleLaw n (localMean n mu theta.val.1) theta.val.2
    have laws_probability (theta : Theta) : IsProbabilityMeasure (laws theta) := by
      have hcov : theta.val.2 ∈ covClass d lower upper := (hThetaSubset theta.property).2
      have hpsd : theta.val.2.PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun u => ?_⟩
        · change theta.val.2.conjTranspose = theta.val.2
          simpa [Matrix.conjTranspose, Matrix.transpose] using hcov.1
        · have hq := (hcov.2 (WithLp.toLp 2 u : Vec d)).1
          have hnonneg : 0 ≤ quadratic theta.val.2 (WithLp.toLp 2 u : Vec d) :=
            le_trans (mul_nonneg hLower.le (sq_nonneg _)) hq
          simpa [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hnonneg
      haveI hgauss : IsProbabilityMeasure
          (gaussianLaw (localMean n mu theta.val.1) theta.val.2) := by
        unfold gaussianLaw
        haveI : IsProbabilityMeasure
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (localMean n mu theta.val.1).ofLp theta.val.2) := by
          have hsymm : (1 / 2 : ℝ) • (theta.val.2 + theta.val.2.transpose) = theta.val.2 := by
            rw [hcov.1]
            ext i j
            change (1 / 2 : ℝ) * (theta.val.2 i j + theta.val.2 i j) = theta.val.2 i j
            ring
          have hpsd_symm : ((1 / 2 : ℝ) • (theta.val.2 + theta.val.2.transpose)).PosSemidef := by
            rwa [hsymm]
          rw [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure, dif_pos hpsd_symm]
          apply Measure.isProbabilityMeasure_map
          apply Measurable.aemeasurable
          simp only [Matrix.mulVec, dotProduct]
          fun_prop
        exact Measure.isProbabilityMeasure_map
          (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
      unfold laws sampleLaw
      infer_instance
    let marginals (kap : K) (theta : Theta) : ProbabilityMeasure W :=
      ⟨(laws theta).bind kap.val, by
        letI : IsProbabilityMeasure (laws theta) := laws_probability theta
        letI : ProbabilityTheory.IsMarkovKernel kap.val := kap.property
        exact Measure.instIsProbabilityMeasureBindCoeKernelOfIsMarkovKernel⟩
    let weakTopology : TopologicalSpace K := TopologicalSpace.induced marginals inferInstance
    Filter.Tendsto deltaSeq Filter.atTop (@nhds K weakTopology delta) ↔
      ∀ (theta : Theta) (h : BoundedContinuousFunction W ℝ),
        Filter.Tendsto
          (fun k : ℕ => ∫ x, (∫ w, h w ∂((deltaSeq k).val x)) ∂(laws theta))
          Filter.atTop
          (nhds (∫ x, (∫ w, h w ∂(delta.val x)) ∂(laws theta))) := by
  /- @proof-region region.external.3809fcc7bd8fe7ebbba636e3703ddbb7 begin -/
  intro d n hn M hM mu lower upper hLower hBounds Theta hThetaNonempty
    hThetaCompact hThetaSubset W hWNonempty hWCompact deltaSeq delta
    K laws laws_probability marginals weakTopology
  change Filter.Tendsto deltaSeq Filter.atTop
    (@nhds K (TopologicalSpace.induced marginals inferInstance) delta) ↔ _
  rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  have hintegral (kap : K) (theta : Theta) (h : BoundedContinuousFunction W ℝ) :
      (∫ w, h w ∂(marginals kap theta : Measure W)) =
        ∫ x, (∫ w, h w ∂(kap.val x)) ∂(laws theta) := by
    letI : IsProbabilityMeasure (laws theta) := laws_probability theta
    letI : ProbabilityTheory.IsMarkovKernel kap.val := kap.property
    change (∫ w, h w ∂((laws theta).bind kap.val)) = _
    have hi : Integrable h ((laws theta).bind kap.val) := h.integrable _
    have hc := ProbabilityTheory.Kernel.integral_comp
      (a := ()) (κ := ProbabilityTheory.Kernel.const Unit (laws theta))
      (η := kap.val) (f := (h : W → ℝ))
    simp only [ProbabilityTheory.Kernel.comp_const, ProbabilityTheory.Kernel.const_apply] at hc
    exact hc hi
  constructor
  · intro hlim theta h
    simpa only [Function.comp_apply, hintegral] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hlim theta) h)
  · intro hlim theta
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro h
    simpa only [Function.comp_apply, hintegral] using hlim theta h
  /- @proof-region region.external.3809fcc7bd8fe7ebbba636e3703ddbb7 end -/

end Statlib.Imported

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
