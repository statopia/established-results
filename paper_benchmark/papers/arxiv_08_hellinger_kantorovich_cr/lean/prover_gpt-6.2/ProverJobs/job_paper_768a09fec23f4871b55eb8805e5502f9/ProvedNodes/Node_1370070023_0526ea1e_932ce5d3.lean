import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Vocabulary
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base

namespace PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9

open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem measurable_probability_slices_0526ea1e : ∀ {m : ℕ}
    (mu : Set.Icc (0 : ℝ) 1 → Measure (HKSpace m))
    (hprob : ∀ t : Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (mu t))
    (hcont : ∀ g : HKSpace m → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      Continuous (fun t : Set.Icc (0 : ℝ) 1 => ∫ x, g x ∂(mu t))),
    ∃ k : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (HKSpace m),
      ProbabilityTheory.IsMarkovKernel k ∧ ∀ t : Set.Icc (0 : ℝ) 1, k t = mu t := by
  /- @proof-region region.target-node.session.d33271669a175482 begin -/
  intro m mu hprob hcont
  letI (t : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (mu t) := hprob t
  have hbounded (U : Set (HKSpace m)) (hU : IsOpen U) (hK : IsCompact (closure U)) :
      Measurable (fun t => mu t U) := by
    obtain ⟨f, hfU, hf, hrange⟩ := hU.exists_contDiff_support_eq (n := ⊤)
    have hfr (x : HKSpace m) : f x ∈ Set.Icc (0 : ℝ) 1 := hrange ⟨x, rfl⟩
    let g (n : ℕ) (x : HKSpace m) : ℝ := 1 - (1 - f x) ^ n
    have hg (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g n) := by
      dsimp [g]
      fun_prop
    have hgK (n : ℕ) : HasCompactSupport (g n) := by
      apply hK.of_isClosed_subset isClosed_closure
      apply closure_mono
      intro x hx
      by_contra hn
      have hz : f x = 0 := by
        by_contra hne
        exact hn (hfU ▸ hne)
      change g n x ≠ 0 at hx
      simp [g, hz] at hx
    have hg_nonneg (n : ℕ) (x : HKSpace m) : 0 ≤ g n x := by
      have hx := hfr x
      have hpow : (1 - f x) ^ n ≤ 1 := by
        exact pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
      exact sub_nonneg.mpr hpow
    have hint (n : ℕ) : Measurable (fun t => ∫⁻ x, ENNReal.ofReal (g n x) ∂(mu t)) := by
      have heq : (fun t => ∫⁻ x, ENNReal.ofReal (g n x) ∂(mu t)) =
          fun t => ENNReal.ofReal (∫ x, g n x ∂(mu t)) := by
        funext t
        exact (ofReal_integral_eq_lintegral_ofReal
          ((hg n).continuous.integrable_of_hasCompactSupport (hgK n))
          (Filter.Eventually.of_forall (hg_nonneg n))).symm
      rw [heq]
      exact ENNReal.measurable_ofReal.comp (hcont (g n) (hg n) (hgK n)).measurable
    have hmono : Monotone (fun n x => ENNReal.ofReal (g n x)) := by
      intro i j hij x
      apply ENNReal.ofReal_le_ofReal
      dsimp [g]
      have hx := hfr x
      have h0 : 0 ≤ 1 - f x := sub_nonneg.mpr hx.2
      have h1 : 1 - f x ≤ 1 := by linarith [hx.1]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [pow_add]
      have hk : (1 - f x) ^ k ≤ 1 := pow_le_one₀ h0 h1
      have hmul := mul_le_mul_of_nonneg_left hk (pow_nonneg h0 i)
      rw [mul_one] at hmul
      linarith
    have hpt (x : HKSpace m) :
        (⨆ n, ENNReal.ofReal (g n x)) = U.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      by_cases hx : x ∈ U
      · have hne : f x ≠ 0 := by
          change x ∈ Function.support f
          rwa [hfU]
        have hfx : 0 < f x := lt_of_le_of_ne (hfr x).1 (Ne.symm hne)
        have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
          (sub_nonneg.mpr (hfr x).2) (show 1 - f x < 1 by linarith)
        have hc : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := by
          exact tendsto_const_nhds
        have ht : Filter.Tendsto (fun n => g n x) Filter.atTop (nhds 1) := by
          simpa [g] using hc.sub hp
        have ht' := (ENNReal.continuous_ofReal.tendsto 1).comp ht
        apply tendsto_nhds_unique (tendsto_atTop_iSup (fun i j hij => hmono hij x))
        simpa [Function.comp_def, hx] using ht'
      · have hz : f x = 0 := by
          by_contra hne
          exact hx (hfU ▸ hne)
        simp [g, hz, hx]
    have heq : (fun t => mu t U) = fun t => ⨆ n, ∫⁻ x, ENNReal.ofReal (g n x) ∂(mu t) := by
      funext t
      rw [← lintegral_iSup (μ := mu t) (f := fun n x => ENNReal.ofReal (g n x))
        (fun n => ENNReal.measurable_ofReal.comp (hg n).continuous.measurable) hmono]
      simp_rw [hpt]
      rw [lintegral_indicator hU.measurableSet]
      simp
    rw [heq]
    exact Measurable.iSup hint
  have hopen : ∀ U : Set (HKSpace m), IsOpen U → Measurable (fun t => mu t U) := by
    intro U hU
    let V (n : ℕ) := U ∩ Metric.ball (0 : HKSpace m) (n : ℝ)
    have hV (n : ℕ) : IsOpen (V n) := hU.inter Metric.isOpen_ball
    have hVK (n : ℕ) : IsCompact (closure (V n)) := by
      apply (ProperSpace.isCompact_closedBall (0 : HKSpace m) (n : ℝ)).of_isClosed_subset
        isClosed_closure
      exact (closure_mono (fun _ hx => hx.2)).trans Metric.closure_ball_subset_closedBall
    have hVm : Monotone V := by
      intro i j hij x hx
      exact ⟨hx.1, Metric.ball_subset_ball (by exact_mod_cast hij) hx.2⟩
    have hUnion : (⋃ n, V n) = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact hn.1
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : HKSpace m))
        exact Set.mem_iUnion.mpr ⟨n, hx, Metric.mem_ball.mpr hn⟩
    have heq : (fun t => mu t U) = fun t => ⨆ n, mu t (V n) := by
      funext t
      rw [← hUnion, hVm.measure_iUnion]
    rw [heq]
    exact Measurable.iSup (fun n => hbounded (V n) (hV n) (hVK n))
  have hmeas : Measurable mu := by
    apply Measure.measurable_of_measurable_coe
    apply MeasurableSpace.induction_on_inter
      (C := fun s _ => Measurable (fun t => mu t s))
      (s := {s | IsOpen s}) (BorelSpace.measurable_eq (α := HKSpace m)) isPiSystem_isOpen
    · simpa using (measurable_const : Measurable (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ≥0∞)))
    · exact hopen
    · intro s hs hm
      have heq : (fun t => mu t sᶜ) = fun t => 1 - mu t s := by
        funext t
        rw [measure_compl hs (by have := hprob t; finiteness)]
        simp
      rw [heq]
      fun_prop
    · intro f hd hf hm
      have heq : (fun t => mu t (⋃ i, f i)) = fun t => ∑' i, mu t (f i) := by
        funext t
        exact measure_iUnion hd hf
      rw [heq]
      exact Measurable.ennreal_tsum hm
  let k : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (HKSpace m) := ⟨mu, hmeas⟩
  exact ⟨k, ⟨hprob⟩, fun _ => rfl⟩
  /- @proof-region region.target-node.session.d33271669a175482 end -/

end

end Statlib.Imported

