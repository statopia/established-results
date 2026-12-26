import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1212603618_f6125734_b393de57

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
theorem weighted_slope_l1_limit_lipschitz_approx_33a302d1 : ∀ (m : ℕ) (hm : 1 ≤ m)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1, μ r ≪ (volume : Measure (DataSpace m)))
    (hmeas : Measurable (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)))
    (hE_meas : AEMeasurable
      (fun r : ℝ => ∫⁻ x : DataSpace m,
        ENNReal.ofReal ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (henergy : ∫⁻ r in Set.Icc (0 : ℝ) 1,
        (∫⁻ x : DataSpace m,
          ENNReal.ofReal ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r))
        ∂volume < ⊤)
    (g : DataSpace m → ℝ) (hg_cont : Continuous g)
    (N0 : ℕ) (hN0 : 1 ≤ N0)
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (gn : ℕ → DataSpace m → ℝ)
    (hgn_smooth : ∀ n, N0 ≤ n → SmoothCompactSupport (gn n))
    (happrox : ∀ n : ℕ, N0 ≤ n → 0 < n → ∀ x : DataSpace m,
      |gn n x - g x| ≤ C / (n : ℝ))
    (hgrad_bound_n : ∀ n, N0 ≤ n → ∀ x : DataSpace m,
      Real.sqrt (euclidNormSq (gradVec (gn n) x)) ≤ L)
    (hgrad_bound : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Real.sqrt (euclidNormSq (gradVec g x)) ≤ L)
    (hgrad_conv : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Tendsto (fun n : ℕ => gradVec (gn n) x) atTop (𝓝 (gradVec g x)))
    (hH_int : ∀ n, N0 ≤ n →
      IntervalIntegrable
        (fun r : ℝ =>
          (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (v r) x ∂(μ r)) +
          lam * (∫ x : DataSpace m, gn n x * ξ r x ∂(μ r)))
        volume 0 1),
    IntervalIntegrable
      (fun r : ℝ =>
        (1 - lam) * (∫ x : DataSpace m, gradDotField g (v r) x ∂(μ r)) +
        lam * (∫ x : DataSpace m, g x * ξ r x ∂(μ r)))
      volume 0 1 ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      Tendsto
        (fun n : ℕ =>
          intervalIntegral
            (fun r : ℝ =>
              (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (v r) x ∂(μ r)) +
              lam * (∫ x : DataSpace m, gn n x * ξ r x ∂(μ r)))
            s t volume)
        atTop
        (𝓝 (intervalIntegral
            (fun r : ℝ =>
              (1 - lam) * (∫ x : DataSpace m, gradDotField g (v r) x ∂(μ r)) +
              lam * (∫ x : DataSpace m, g x * ξ r x ∂(μ r)))
            s t volume))) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => ∫ x : DataSpace m, gn n x ∂(μ r)) atTop
        (𝓝 (∫ x : DataSpace m, g x ∂(μ r)))) := by
  /- @proof-region region.target-node.session.9f588e4ce0f354d9 begin -/
  intro m hm lam hlam0 hlam1 μ ξ v hprob hmu_ac hmeas hE_meas henergy
    g hg_cont N0 hN0 C L hC hL gn hgn_smooth happrox hgrad_bound_n
    hgrad_bound hgrad_conv hH_int
  have hcore := weighted_slope_l1_convergence_f6125734
    m hm lam hlam0 hlam1 μ hprob hmu_ac
    (fun p : ℝ × DataSpace m => ξ p.1 p.2)
    (fun p : ℝ × DataSpace m => v p.1 p.2)
    hmeas hE_meas henergy g hg_cont N0 hN0 C L hC hL gn hgn_smooth
    (fun n hpos hn => happrox n hn hpos)
    hgrad_bound_n hgrad_bound hgrad_conv hH_int
  refine ⟨hcore.1, hcore.2, ?_⟩
  · intro r hr
    haveI : IsProbabilityMeasure (μ r) := hprob r hr
    have hN0_pos_nat : 0 < N0 := lt_of_lt_of_le Nat.zero_lt_one hN0
    have hN0_pos_real : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast hN0_pos_nat
    have hN0_cont : Continuous (gn N0) := (hgn_smooth N0 le_rfl).1.continuous
    obtain ⟨M, hM⟩ := (hgn_smooth N0 le_rfl).2.exists_bound_of_continuous hN0_cont
    have hM' : ∀ x, |gn N0 x| ≤ M := fun x => by
      simpa [Real.norm_eq_abs] using hM x
    have hg_bd : ∀ x, |g x| ≤ M + C / (N0 : ℝ) := by
      intro x
      have hdiff := happrox N0 le_rfl hN0_pos_nat x
      calc
        |g x| = |(g x - gn N0 x) + gn N0 x| := by rw [sub_add_cancel]
        _ ≤ |g x - gn N0 x| + |gn N0 x| := abs_add_le _ _
        _ = |gn N0 x - g x| + |gn N0 x| := by rw [abs_sub_comm]
        _ ≤ C / (N0 : ℝ) + M := add_le_add hdiff (hM' x)
        _ = M + C / (N0 : ℝ) := by ring
    have hg_int : Integrable g (μ r) :=
      MeasureTheory.Integrable.of_bound hg_cont.aestronglyMeasurable
        (M + C / (N0 : ℝ))
        (Filter.Eventually.of_forall (fun x => by
          simpa [Real.norm_eq_abs] using hg_bd x))
    have hpoint : ∀ n, N0 ≤ n →
        ‖(∫ x, gn n x ∂(μ r)) - (∫ x, g x ∂(μ r))‖ ≤ C / (n : ℝ) := by
      intro n hn
      have hn_pos_nat : 0 < n := lt_of_lt_of_le hN0_pos_nat hn
      have hdiff_bd : ∀ᵐ x ∂(μ r), ‖gn n x - g x‖ ≤ C / (n : ℝ) := by
        refine Filter.Eventually.of_forall ?_
        intro x
        simpa [Real.norm_eq_abs] using happrox n hn hn_pos_nat x
      have hdiff_meas : AEStronglyMeasurable (fun x : DataSpace m => gn n x - g x) (μ r) :=
        ((hgn_smooth n hn).1.continuous.sub hg_cont).aestronglyMeasurable
      have hdiff_int : Integrable (fun x : DataSpace m => gn n x - g x) (μ r) :=
        MeasureTheory.Integrable.of_bound hdiff_meas (C / (n : ℝ)) hdiff_bd
      have hgn_int : Integrable (gn n) (μ r) := by
        have hsum := hdiff_int.add hg_int
        have hsum' : Integrable (fun x : DataSpace m => (gn n x - g x) + g x) (μ r) := by
          simpa only [Pi.add_apply] using hsum
        have hfun : (fun x : DataSpace m => (gn n x - g x) + g x) = gn n := by
          funext x
          exact sub_add_cancel (gn n x) (g x)
        rw [← hfun]
        exact hsum'
      have hnorm_int : Integrable (fun x : DataSpace m => ‖gn n x - g x‖) (μ r) :=
        hdiff_int.norm
      have hconst_int : Integrable (fun _ : DataSpace m => C / (n : ℝ)) (μ r) :=
        integrable_const _
      have hmono : (∫ x, ‖gn n x - g x‖ ∂(μ r)) ≤
          ∫ x, (C / (n : ℝ)) ∂(μ r) :=
        MeasureTheory.integral_mono_ae hnorm_int hconst_int hdiff_bd
      have hconst_val : (∫ _ : DataSpace m, C / (n : ℝ) ∂(μ r)) = C / (n : ℝ) := by
        simp
      calc
        ‖(∫ x, gn n x ∂(μ r)) - (∫ x, g x ∂(μ r))‖
            = ‖∫ x, (gn n x - g x) ∂(μ r)‖ := by
                rw [MeasureTheory.integral_sub hgn_int hg_int]
        _ ≤ ∫ x, ‖gn n x - g x‖ ∂(μ r) :=
              MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x, (C / (n : ℝ)) ∂(μ r) := hmono
        _ = C / (n : ℝ) := hconst_val
    have hnorm_zero : Tendsto
        (fun n : ℕ => ‖(∫ x, gn n x ∂(μ r)) - (∫ x, g x ∂(μ r))‖)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
        (tendsto_const_div_atTop_nhds_zero_nat C)
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      exact hpoint n hn
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  /- @proof-region region.target-node.session.9f588e4ce0f354d9 end -/

end Statlib.Imported

