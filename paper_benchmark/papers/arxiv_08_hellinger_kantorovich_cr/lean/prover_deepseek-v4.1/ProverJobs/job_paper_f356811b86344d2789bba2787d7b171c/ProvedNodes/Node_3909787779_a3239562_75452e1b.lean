import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1372223515_4f3e97a2_3c6c3b55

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
theorem weighted_slope_slice_bound_and_sqrt_energy_a3239562 : ∀ {m : ℕ} (hm : 1 ≤ m)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (hμ_prob_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      IsProbabilityMeasure (μ r) ∧ μ r ≪ (volume : Measure (DataSpace m)))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hξ_meas : Measurable (fun p : ℝ × DataSpace m => ξ p.1 p.2))
    (hv_meas : Measurable (fun p : ℝ × DataSpace m => v p.1 p.2))
    (hE_meas : AEMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal
        ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hE_int : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal
        ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r))
      ∂volume < ⊤)
    (g : DataSpace m → ℝ) (hg_cont : Continuous g)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀)
    (C : ℝ) (hC : 0 ≤ C)
    (L : ℝ) (hL : 0 ≤ L)
    (gseq : ℕ → DataSpace m → ℝ)
    (hgseq_smooth : ∀ n : ℕ, N₀ ≤ n → SmoothCompactSupport (gseq n))
    (hgseq_approx : ∀ n : ℕ, 0 < n → N₀ ≤ n → ∀ x : DataSpace m,
      |gseq n x - g x| ≤ C / (n : ℝ))
    (hgseq_grad_bound : ∀ n : ℕ, N₀ ≤ n → ∀ x : DataSpace m,
      Real.sqrt (euclidNormSq (gradVec (gseq n) x)) ≤ L)
    (hg_grad_bound : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Real.sqrt (euclidNormSq (gradVec g x)) ≤ L)
    (hgseq_grad_tendsto : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Tendsto (fun n : ℕ => gradVec (gseq n) x) atTop (𝓝 (gradVec g x))),
    let E : ℝ → ENNReal := fun r => ∫⁻ x, ENNReal.ofReal
      ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r)
    Integrable (fun r : ℝ => Real.sqrt (E r).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      E r < ⊤ ∧
      (lam < 1 →
        Integrable (fun x => gradDotField g (v r) x) (μ r) ∧
        ∀ n : ℕ, N₀ ≤ n →
          Integrable (fun x => gradDotField (gseq n) (v r) x) (μ r)) ∧
      (0 < lam →
        Integrable (fun x => g x * ξ r x) (μ r) ∧
        ∀ n : ℕ, N₀ ≤ n →
          Integrable (fun x => gseq n x * ξ r x) (μ r)) ∧
      Tendsto (fun n : ℕ =>
        (1 - lam) * (∫ x, gradDotField (gseq n) (v r) x ∂(μ r)) +
          lam * (∫ x, gseq n x * ξ r x ∂(μ r)))
        atTop
        (𝓝 ((1 - lam) * (∫ x, gradDotField g (v r) x ∂(μ r)) +
          lam * (∫ x, g x * ξ r x ∂(μ r)))) ∧
      (∀ n : ℕ, N₀ ≤ n →
        |((1 - lam) * (∫ x, gradDotField (gseq n) (v r) x ∂(μ r)) +
            lam * (∫ x, gseq n x * ξ r x ∂(μ r))) -
          ((1 - lam) * (∫ x, gradDotField g (v r) x ∂(μ r)) +
            lam * (∫ x, g x * ξ r x ∂(μ r)))| ≤
          (2 * L + C / (N₀ : ℝ)) * Real.sqrt (E r).toReal) := by
  /- @proof-region region.target-node.session.1ef51fc4fed1072b begin -/
  intro m hm lam hlam0 hlam1 μ hμ_prob_ac ξ v hξ_meas hv_meas hE_meas hE_int
    g hg_cont N₀ hN₀ C hC L hL gseq hgseq_smooth hgseq_approx hgseq_grad_bound
    hg_grad_bound hgseq_grad_tendsto
  let E : ℝ → ENNReal := fun r => ∫⁻ x, ENNReal.ofReal
    ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r)
  change Integrable (fun r : ℝ => Real.sqrt (E r).toReal)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      E r < ⊤ ∧
      (lam < 1 →
        Integrable (fun x => gradDotField g (v r) x) (μ r) ∧
        ∀ n : ℕ, N₀ ≤ n →
          Integrable (fun x => gradDotField (gseq n) (v r) x) (μ r)) ∧
      (0 < lam →
        Integrable (fun x => g x * ξ r x) (μ r) ∧
        ∀ n : ℕ, N₀ ≤ n →
          Integrable (fun x => gseq n x * ξ r x) (μ r)) ∧
      Tendsto (fun n : ℕ =>
        (1 - lam) * (∫ x, gradDotField (gseq n) (v r) x ∂(μ r)) +
          lam * (∫ x, gseq n x * ξ r x ∂(μ r)))
        atTop
        (𝓝 ((1 - lam) * (∫ x, gradDotField g (v r) x ∂(μ r)) +
          lam * (∫ x, g x * ξ r x ∂(μ r)))) ∧
      (∀ n : ℕ, N₀ ≤ n →
        |((1 - lam) * (∫ x, gradDotField (gseq n) (v r) x ∂(μ r)) +
            lam * (∫ x, gseq n x * ξ r x ∂(μ r))) -
          ((1 - lam) * (∫ x, gradDotField g (v r) x ∂(μ r)) +
            lam * (∫ x, g x * ξ r x ∂(μ r)))| ≤
          (2 * L + C / (N₀ : ℝ)) * Real.sqrt (E r).toReal)
  constructor
  · have hE_int_ne : ∫⁻ r : ℝ, E r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≠ ⊤ :=
      ne_of_lt hE_int
    have hE_real_int : Integrable (fun r : ℝ => (E r).toReal)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      integrable_toReal_of_lintegral_ne_top
        (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) hE_meas hE_int_ne
    have hsqrt_aem : AEMeasurable (fun r : ℝ => Real.sqrt (E r).toReal)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (Real.continuous_sqrt.measurable.comp ENNReal.measurable_toReal).comp_aemeasurable hE_meas
    have hsqrt_asm : AEStronglyMeasurable (fun r : ℝ => Real.sqrt (E r).toReal)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := hsqrt_aem.aestronglyMeasurable
    have hsum_int : Integrable (fun r : ℝ => 1 + (E r).toReal)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have h1 : Integrable (fun r : ℝ => (1 : ℝ))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := integrable_const 1
      exact h1.add hE_real_int
    refine Integrable.mono' hsum_int hsqrt_asm ?_
    filter_upwards with r
    have hy : 0 ≤ (E r).toReal := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (E r).toReal)]
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (E r).toReal]⟩
  · have hE_lt_top : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), E r < ⊤ :=
      ae_lt_top' hE_meas (ne_of_lt hE_int)
    filter_upwards [hE_lt_top, ae_restrict_mem measurableSet_Icc] with r hrE hrI
    refine ⟨hrE, ?_⟩
    have hξr : Measurable (fun x : DataSpace m => ξ r x) := by
      have hpair : Measurable (fun x : DataSpace m => (r, x)) :=
        Measurable.prodMk measurable_const measurable_id
      exact hξ_meas.comp hpair
    have hvr : Measurable (fun x : DataSpace m => v r x) := by
      have hpair : Measurable (fun x : DataSpace m => (r, x)) :=
        Measurable.prodMk measurable_const measurable_id
      exact hv_meas.comp hpair
    exact fixed_slice_integral_convergence_and_envelope_4f3e97a2
      (m := m) hm lam hlam0 hlam1 (μ r)
      (hν_prob := (hμ_prob_ac r hrI).1) (hμ_prob_ac r hrI).2
      (fun x : DataSpace m => ξ r x) (fun x : DataSpace m => v r x)
      hξr hvr (E r) rfl hrE g hg_cont N₀ hN₀ C L hC hL gseq
      hgseq_smooth hgseq_approx hgseq_grad_bound hg_grad_bound hgseq_grad_tendsto
  /- @proof-region region.target-node.session.1ef51fc4fed1072b end -/

end Statlib.Imported

