import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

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
theorem bounded_continuous_integral_measurable_716b8955 : ∀ (m : ℕ)
    (lam : ℝ)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hsol : SolvesTransportSource lam μ ξ v)
    (g : DataSpace m → ℝ)
    (hg_cont : Continuous g)
    (hg_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DataSpace m, |g x| ≤ C),
    Measurable (fun r : Set.Icc (0 : ℝ) 1 => ∫ x, g x ∂(μ (r : ℝ))) := by
  /- @proof-region region.target-node.session.373350adb6d55518 begin -/
  intro m lam μ ξ v hprob hsol g hg_cont hg_bound
  have h_smooth : ∀ f : DataSpace m → ℝ, SmoothCompactSupport f →
      Measurable (fun r : Set.Icc (0 : ℝ) 1 => ∫ x, f x ∂(μ (r : ℝ))) := by
    intro f hf
    have hcont := (hsol.2 f hf).1.continuousOn
    have hcont' : Continuous (fun r : Set.Icc (0 : ℝ) 1 => ∫ x, f x ∂(μ (r : ℝ))) := by
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hcont
      rw [continuousOn_iff_continuous_restrict] at hcont
      exact hcont
    exact hcont'.measurable
  have h_cc : ∀ h : DataSpace m → ℝ, Continuous h → HasCompactSupport h →
      Measurable (fun r : Set.Icc (0 : ℝ) 1 => ∫ x, h x ∂(μ (r : ℝ))) := by
    intro h hhcont hhcomp
    choose φ hφ using fun n : ℕ =>
      hhcont.exists_contDiff_approx (⊤ : ℕ∞) (continuous_const)
        (fun x => by positivity : ∀ x : DataSpace m, 0 < (1 : ℝ) / ((n : ℝ) + 1))
    have hφsmooth : ∀ n : ℕ, SmoothCompactSupport (φ n) := by
      intro n
      refine ⟨?_, ?_⟩
      · simpa [show ((⊤ : ℕ∞) : WithTop ℕ∞) = ∞ by rfl] using (hφ n).1
      · exact HasCompactSupport.of_support_subset_isCompact hhcomp
          (fun x hx => subset_closure ((hφ n).2.2 hx))
    obtain ⟨M₀, hM₀⟩ := hhcomp.exists_bound_of_continuous hhcont
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    have hMbound : ∀ x : DataSpace m, ‖h x‖ ≤ M := fun x =>
      (hM₀ x).trans (le_max_left _ _)
    have hconv : ∀ r : Set.Icc (0 : ℝ) 1,
        Tendsto (fun n : ℕ => ∫ x, φ n x ∂(μ (r : ℝ))) atTop
          (nhds (∫ x, h x ∂(μ (r : ℝ)))) := by
      intro r
      haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob r r.2
      refine tendsto_integral_of_dominated_convergence
        (fun _ : DataSpace m => M + 1) ?_ ?_ ?_ ?_
      · intro n
        exact ((hφ n).1.continuous).aestronglyMeasurable
      · exact integrable_const (M + 1)
      · intro n
        filter_upwards with x
        have hdist : ‖φ n x - h x‖ < 1 / ((n : ℝ) + 1) := by
          simpa [dist_eq_norm] using (hφ n).2.1 x
        have hle_one : 1 / ((n : ℝ) + 1) ≤ 1 := by
          have hpos : 0 < (n : ℝ) + 1 := by positivity
          rw [div_le_one hpos]
          have hn0 : (0 : ℝ) ≤ n := by positivity
          linarith
        calc
          ‖φ n x‖ = ‖h x + (φ n x - h x)‖ := by ring_nf
          _ ≤ ‖h x‖ + ‖φ n x - h x‖ := norm_add_le _ _
          _ ≤ M + 1 := by
            have := hMbound x
            linarith
      · filter_upwards with x
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hzero := (Metric.tendsto_atTop.mp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε
        obtain ⟨N, hN⟩ := hzero
        refine ⟨N, fun n hn => ?_⟩
        have hsmall : 1 / ((n : ℝ) + 1) < ε := by
          have hposden : 0 < (n : ℝ) + 1 := by positivity
          have hpos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hposden
          have hh := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hh
          exact hh
        exact lt_trans ((hφ n).2.1 x) hsmall
    exact measurable_of_tendsto_metrizable
      (fun n => h_smooth (φ n) (hφsmooth n))
      (tendsto_pi_nhds.mpr hconv)
  obtain ⟨C₀, hC₀, hgC₀⟩ := hg_bound
  let ψ : ℕ → DataSpace m → ℝ := fun n x =>
    max (0 : ℝ) (min (1 : ℝ) ((n : ℝ) - ‖x‖))
  have hψcont : ∀ n : ℕ, Continuous (ψ n) := by
    intro n
    simp only [ψ]
    exact continuous_const.max
      (continuous_const.min (continuous_const.sub continuous_norm))
  have hψ_nonneg : ∀ n x, 0 ≤ ψ n x := fun n x =>
    le_max_left (0 : ℝ) _
  have hψ_le_one : ∀ n x, ψ n x ≤ 1 := fun n x =>
    max_le zero_le_one (min_le_left _ _)
  have hψsupp : ∀ n : ℕ,
      Function.support (ψ n) ⊆ Metric.closedBall (0 : DataSpace m) (n : ℝ) := by
    intro n x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hnot
    have hgt : (n : ℝ) < ‖x‖ := lt_of_not_ge hnot
    have hminle : min (1 : ℝ) ((n : ℝ) - ‖x‖) ≤ (n : ℝ) - ‖x‖ :=
      min_le_right _ _
    have hneg : (n : ℝ) - ‖x‖ < 0 := by linarith
    have hmax : max (0 : ℝ) (min (1 : ℝ) ((n : ℝ) - ‖x‖)) = 0 :=
      max_eq_left (le_of_lt (lt_of_le_of_lt hminle hneg))
    exact hx (by simpa [ψ] using hmax)
  have hψcomp : ∀ n : ℕ, HasCompactSupport (ψ n) := by
    intro n
    exact HasCompactSupport.of_support_subset_isCompact
      (ProperSpace.isCompact_closedBall (0 : DataSpace m) (n : ℝ)) (hψsupp n)
  have hψtendsto : ∀ x : DataSpace m,
      Tendsto (fun n : ℕ => ψ n x) atTop (nhds 1) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖ + 1)
    refine ⟨N, fun n hn => ?_⟩
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnx : ‖x‖ + 1 ≤ (n : ℝ) := hN.trans hNn
    have hge : (1 : ℝ) ≤ (n : ℝ) - ‖x‖ := by linarith
    have hψ1 : ψ n x = 1 := by
      simp [ψ, min_eq_left hge]
    rw [hψ1, dist_self]
    simpa using hε
  have hFcont : ∀ n : ℕ, Continuous (fun x : DataSpace m => g x * ψ n x) :=
    fun n => hg_cont.mul (hψcont n)
  have hFcomp : ∀ n : ℕ, HasCompactSupport (fun x : DataSpace m => g x * ψ n x) := by
    intro n
    have hsub : Function.support (fun x : DataSpace m => g x * ψ n x) ⊆
        Function.support (ψ n) := by
      intro x hx hzero
      exact hx (by simp [hzero])
    exact HasCompactSupport.of_support_subset_isCompact (hψcomp n)
      (fun x hx => subset_closure (hsub hx))
  have hconv : ∀ r : Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => ∫ x, g x * ψ n x ∂(μ (r : ℝ))) atTop
        (nhds (∫ x, g x ∂(μ (r : ℝ)))) := by
    intro r
    haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob r r.2
    refine tendsto_integral_of_dominated_convergence
      (fun _ : DataSpace m => C₀) ?_ ?_ ?_ ?_
    · intro n
      exact (hFcont n).aestronglyMeasurable
    · exact integrable_const C₀
    · intro n
      filter_upwards with x
      have hψabs : |ψ n x| ≤ 1 := by
        rw [abs_of_nonneg (hψ_nonneg n x)]
        exact hψ_le_one n x
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |g x| * |ψ n x| ≤ C₀ * 1 :=
          mul_le_mul (hgC₀ x) hψabs (abs_nonneg _) hC₀
        _ = C₀ := mul_one C₀
    · filter_upwards with x
      have hx := (hψtendsto x).const_mul (g x)
      simpa using hx
  exact measurable_of_tendsto_metrizable
    (fun n => h_cc (fun x : DataSpace m => g x * ψ n x) (hFcont n) (hFcomp n))
    (tendsto_pi_nhds.mpr hconv)
  /- @proof-region region.target-node.session.373350adb6d55518 end -/

end Statlib.Imported

