import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2058997536_493d0e9a_e9e7d10e
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2254326662_6b56c835_8214c8cd
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_919343003_9e9b3a69_60d4804c

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem locally_lipschitz_cutoff_approximation_cc3f9016 : ∀ (m : ℕ)
    (μ : ℝ → Measure (DataSpace m))
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      μ r ≪ (volume : Measure (DataSpace m)))
    (hmu_meas : ∀ (φ : DataSpace m → ℝ), Measurable φ →
      (∃ M : ℝ, ∀ x : DataSpace m, |φ x| ≤ M) →
      Measurable (fun r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1} =>
        ∫ x, φ x ∂(μ (r : ℝ))))
    (f : DataSpace m → ℝ)
    (hf_lip : LocallyLipschitz f)
    (hf_sq : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hf_grad : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r) ∂volume < ⊤),
    ∃ C : ℝ, 0 ≤ C ∧ ∃ χ : ℝ → DataSpace m → ℝ,
      (∀ R : ℝ, 1 ≤ R → SmoothCompactSupport (χ R)) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m, 0 ≤ χ R x ∧ χ R x ≤ 1) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m, euclidNormSq x ≤ R ^ 2 → χ R x = 1) ∧
      (∀ R : ℝ, 1 ≤ R →
        Function.support (χ R) ⊆ {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2}) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m,
        Real.sqrt (euclidNormSq (gradVec (χ R) x)) ≤ C / R) ∧
      (∀ R : ℝ, 1 ≤ R →
        ∃ K : NNReal,
          LipschitzWith K (fun x : DataSpace m => f x * χ R x) ∧
          HasCompactSupport (fun x : DataSpace m => f x * χ R x)) ∧
      Tendsto
        (fun R : ℝ =>
          ∫⁻ r in Set.Icc (0 : ℝ) 1,
            ∫⁻ x, ENNReal.ofReal ((f x * χ R x - f x) ^ 2) ∂(μ r) ∂volume)
        (Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R})
        (𝓝 (0 : ENNReal)) ∧
      Tendsto
        (fun R : ℝ =>
          ∫⁻ r in Set.Icc (0 : ℝ) 1,
            ∫⁻ x,
              ENNReal.ofReal
                (euclidNormSq (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x))
              ∂(μ r) ∂volume)
        (Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R})
        (𝓝 (0 : ENNReal)) := by
  /- @proof-region region.target-node.session.cf541b22500df2f2 begin -/
  intro m μ hprob hmu_ac hmu_meas f hf_lip hf_sq hf_grad
  obtain ⟨C, hC, χ, hχ⟩ := smooth_radial_cutoff_family_dataspace_493d0e9a m
  have hχ_smooth : ∀ R : ℝ, 1 ≤ R → SmoothCompactSupport (χ R) :=
    fun R hR => (hχ R hR).1
  have hχ_range : ∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m,
      0 ≤ χ R x ∧ χ R x ≤ 1 :=
    fun R hR => (hχ R hR).2.1
  have hχ_one : ∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m,
      euclidNormSq x ≤ R ^ 2 → χ R x = 1 :=
    fun R hR => (hχ R hR).2.2.1
  have hχ_supp : ∀ R : ℝ, 1 ≤ R →
      Function.support (χ R) ⊆ {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2} :=
    fun R hR => (hχ R hR).2.2.2.1
  have hχ_grad : ∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m,
      Real.sqrt (euclidNormSq (gradVec (χ R) x)) ≤ C / R :=
    fun R hR => (hχ R hR).2.2.2.2
  have hprod : ∀ R : ℝ, 1 ≤ R →
      ∃ K : NNReal,
        LipschitzWith K (fun x : DataSpace m => f x * χ R x) ∧
        HasCompactSupport (fun x : DataSpace m => f x * χ R x) :=
    fun R hR =>
      locally_lipschitz_mul_smooth_compact_product_9e9b3a69 m f (χ R) hf_lip
        (hχ_smooth R hR)
  have hT :=
    weighted_cutoff_value_gradient_tendsto_6b56c835 μ hprob hmu_ac hmu_meas
      f hf_lip hf_sq hf_grad C hC χ hχ_smooth hχ_range hχ_one hχ_supp hχ_grad
  refine ⟨C, hC, χ, hχ_smooth, hχ_range, hχ_one, hχ_supp, hχ_grad, hprod,
    hT.1, hT.2⟩
  /- @proof-region region.target-node.session.cf541b22500df2f2 end -/

end Statlib.Imported

