import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1533449736_33a302d1_cb0e658e
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_229537739_f3046413_77968d8c
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2360828746_07a27bd7_fdec2443
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_3797852737_6d4f2f6a_fa3f001d
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_09d644dca8f0a8aeedfc
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_0200c4ee6f6e18e19373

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
theorem smooth_compact_lipschitz_energy_identity_367d7450 : ∀ (m : ℕ)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      μ r ≪ (volume : Measure (DataSpace m)))
    (hmeas : Measurable (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)))
    (hsol : SolvesTransportSource lam μ ξ v)
    (henergy : ∫⁻ r in Set.Icc (0 : ℝ) 1,
        (∫⁻ x : DataSpace m,
          ENNReal.ofReal ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x))
          ∂(μ r))
        ∂volume < ⊤)
    (g : DataSpace m → ℝ)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : DataSpace m,
      |g x - g y| ≤ L * Real.sqrt (euclidNormSq (x - y)))
    (hg_cs : HasCompactSupport g),
    IntervalIntegrable
      (fun r : ℝ =>
        (1 - lam) * (∫ x : DataSpace m, gradDotField g (v r) x ∂(μ r)) +
        lam * (∫ x : DataSpace m, g x * ξ r x ∂(μ r)))
      volume 0 1 ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (∫ x : DataSpace m, g x ∂(μ t)) - (∫ x : DataSpace m, g x ∂(μ s)) =
        ∫ r in s..t,
          ((1 - lam) * (∫ x : DataSpace m, gradDotField g (v r) x ∂(μ r)) +
           lam * (∫ x : DataSpace m, g x * ξ r x ∂(μ r))) := by
  /- @proof-region region.target-node.session.df0b2cef407958bb begin -/
  intro m lam hlam0 hlam1 μ ξ v hprob hmu_ac hmeas hsol henergy g hg_lip hg_cs
  by_cases hm0 : m = 0
  · subst m
    have hg_smooth : SmoothCompactSupport g := by
      refine ⟨?_, hg_cs⟩
      have hconst : g = fun _ => g (0 : DataSpace 0) := by
        funext x
        congr 1
        exact Subsingleton.elim x 0
      rw [hconst]
      exact contDiff_const
    have hsol_g := hsol.2 g hg_smooth
    have hac_g := absolutely_continuous_interval_integral_07a27bd7
      (fun t : ℝ => ∫ x : DataSpace 0, g x ∂(μ t))
      (fun r : ℝ =>
        (1 - lam) * (∫ x : DataSpace 0, gradDotField g (v r) x ∂(μ r)) +
          lam * (∫ x : DataSpace 0, g x * ξ r x ∂(μ r)))
      hsol_g.1 hsol_g.2
    constructor
    · exact hac_g.1
    · intro s t hs hst ht
      exact (hac_g.2 s t hs hst ht).symm
  · have hm : 1 ≤ m := by omega
    rcases hg_lip with ⟨L, hL0, hLlip⟩
    rcases lipschitz_mollifier_gradient_approx_6d4f2f6a hm g L hL0 hLlip hg_cs with
      ⟨gn, N0, C, K, hN0, hC, hK, hsuppg, hsuppG, hgbound, hgtend, hgnprops⟩
    have hnorm_cont : Continuous (fun z : DataSpace m => Real.sqrt (euclidNormSq z)) := by
      unfold euclidNormSq
      continuity
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro x
      have hlim : Tendsto (fun y : DataSpace m => Real.sqrt (euclidNormSq (y - x)))
          (𝓝 x) (𝓝 0) := by
        have hsub : Continuous (fun y : DataSpace m => y - x) :=
          continuous_id.sub continuous_const
        have hx := (hnorm_cont.comp hsub).tendsto x
        simpa [Function.comp, euclidNormSq] using hx
      have h1 : Tendsto (fun y : DataSpace m => |g y - g x|) (𝓝 x) (𝓝 0) := by
        exact squeeze_zero
          (f := fun y : DataSpace m => |g y - g x|)
          (g := fun y : DataSpace m => L * Real.sqrt (euclidNormSq (y - x)))
          (fun y => abs_nonneg (g y - g x))
          (fun y => hLlip y x)
          (by simpa using hlim.const_mul L)
      have hdist : Tendsto (fun y : DataSpace m => dist (g y) (g x)) (𝓝 x) (𝓝 0) := by
        simpa [Real.dist_eq] using h1
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hmem := Metric.tendsto_nhds.mp hdist ε hε
      rcases Metric.eventually_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
      exact ⟨δ, hδ, fun y hy => by
        have h := hball hy
        simpa [Real.dist_eq, abs_abs] using h⟩
    have hgn_smooth : ∀ n, N0 ≤ n → SmoothCompactSupport (gn n) :=
      fun n hn => (hgnprops n hn).1
    have hgn_approx : ∀ n, N0 ≤ n → 0 < n → ∀ x : DataSpace m,
        |gn n x - g x| ≤ C / (n : ℝ) :=
      fun n hn _ x => (hgnprops n hn).2.2.2 x
    have hgn_grad_bound : ∀ n, N0 ≤ n → ∀ x : DataSpace m,
        Real.sqrt (euclidNormSq (gradVec (gn n) x)) ≤ L :=
      fun n hn x => (hgnprops n hn).2.2.1 x
    have hH_interval : ∀ n, N0 ≤ n →
        IntervalIntegrable
          (fun r : ℝ =>
            (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (v r) x ∂(μ r)) +
              lam * (∫ x : DataSpace m, gn n x * ξ r x ∂(μ r)))
          volume (0 : ℝ) 1 := by
      intro n hn
      rcases hsol.2 (gn n) (hgn_smooth n hn) with ⟨hacn, hdern⟩
      exact (absolutely_continuous_interval_integral_07a27bd7
        (fun t : ℝ => ∫ x : DataSpace m, gn n x ∂(μ t))
        (fun r : ℝ =>
          (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (v r) x ∂(μ r)) +
            lam * (∫ x : DataSpace m, gn n x * ξ r x ∂(μ r)))
        hacn hdern).1
    have hcont : ∀ f : DataSpace m → ℝ, SmoothCompactSupport f →
        ContinuousOn (fun r : ℝ => ∫ x : DataSpace m, f x ∂(μ r)) (Set.Icc (0 : ℝ) 1) := by
      intro f hf
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        (hsol.2 f hf).1.continuousOn
    have hE_meas : AEMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal ((lam * ξ r x) ^ 2 +
            (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have hF : Measurable (fun p : ℝ × DataSpace m =>
          ENNReal.ofReal ((lam * ξ p.1 p.2) ^ 2 +
            (1 - lam) ^ 2 * euclidNormSq (v p.1 p.2))) := by
        have hξ : Measurable (fun p : ℝ × DataSpace m => ξ p.1 p.2) := by
          simpa [Function.comp] using measurable_fst.comp hmeas
        have hv : Measurable (fun p : ℝ × DataSpace m => v p.1 p.2) := by
          simpa [Function.comp] using measurable_snd.comp hmeas
        have hnorm_sq_cont : Continuous (fun z : DataSpace m => euclidNormSq z) := by
          unfold euclidNormSq
          continuity
        have hvn : Measurable (fun p : ℝ × DataSpace m => euclidNormSq (v p.1 p.2)) :=
          hnorm_sq_cont.measurable.comp hv
        have hξ1 : Measurable (fun p : ℝ × DataSpace m => lam * ξ p.1 p.2) :=
          hξ.const_mul lam
        have hξ1sq : Measurable (fun p : ℝ × DataSpace m => (lam * ξ p.1 p.2) ^ 2) := by
          simpa [pow_two] using hξ1.mul hξ1
        have hsum : Measurable (fun p : ℝ × DataSpace m =>
            (lam * ξ p.1 p.2) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v p.1 p.2)) := by
          exact hξ1sq.add ((measurable_const : Measurable fun _ : ℝ × DataSpace m => (1 - lam) ^ 2).mul hvn)
        exact hsum.ennreal_ofReal
      exact (slice_energy_aemeasurable_from_smooth_test_f3046413
        m μ hprob hcont
        (fun p : ℝ × DataSpace m =>
          ENNReal.ofReal ((lam * ξ p.1 p.2) ^ 2 +
            (1 - lam) ^ 2 * euclidNormSq (v p.1 p.2)))
        hF).2
    have hB := weighted_slope_l1_limit_lipschitz_approx_33a302d1
      m hm lam hlam0 hlam1 μ ξ v hprob hmu_ac hmeas hE_meas henergy g hg_cont N0 hN0 C L hC hL0 gn
      hgn_smooth hgn_approx hgn_grad_bound hgbound hgtend hH_interval
    constructor
    · exact hB.1
    · intro s t hs hst ht
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hs hst, ht⟩
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, le_trans hst ht⟩
      have hleft : Tendsto
          (fun n : ℕ =>
            (∫ x : DataSpace m, gn n x ∂(μ t)) -
              (∫ x : DataSpace m, gn n x ∂(μ s)))
          atTop
          (𝓝 ((∫ x : DataSpace m, g x ∂(μ t)) -
            (∫ x : DataSpace m, g x ∂(μ s)))) :=
        (hB.2.2 t htI).sub (hB.2.2 s hsI)
      have hright := hB.2.1 s t hs hst ht
      have heq : (fun n : ℕ =>
            (∫ x : DataSpace m, gn n x ∂(μ t)) -
              (∫ x : DataSpace m, gn n x ∂(μ s)))
          =ᶠ[atTop]
          (fun n : ℕ =>
            ∫ r in s..t,
              (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (v r) x ∂(μ r)) +
                lam * (∫ x : DataSpace m, gn n x * ξ r x ∂(μ r))) := by
        filter_upwards [Filter.eventually_ge_atTop N0] with n hn
        rcases hsol.2 (gn n) (hgn_smooth n hn) with ⟨hacn, hdern⟩
        have hftc := absolutely_continuous_interval_integral_07a27bd7
          (fun u : ℝ => ∫ x : DataSpace m, gn n x ∂(μ u))
          (fun r : ℝ =>
            (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (v r) x ∂(μ r)) +
              lam * (∫ x : DataSpace m, gn n x * ξ r x ∂(μ r)))
          hacn hdern
        exact (hftc.2 s t hs hst ht).symm
      have hleft' : Tendsto
          (fun n : ℕ =>
            ∫ r in s..t,
              (1 - lam) * (∫ x : DataSpace m, gradDotField (gn n) (v r) x ∂(μ r)) +
                lam * (∫ x : DataSpace m, gn n x * ξ r x ∂(μ r)))
          atTop
          (𝓝 ((∫ x : DataSpace m, g x ∂(μ t)) -
            (∫ x : DataSpace m, g x ∂(μ s)))) :=
        hleft.congr' heq
      exact tendsto_nhds_unique hleft' hright
  /- @proof-region region.target-node.session.df0b2cef407958bb end -/

end Statlib.Imported

