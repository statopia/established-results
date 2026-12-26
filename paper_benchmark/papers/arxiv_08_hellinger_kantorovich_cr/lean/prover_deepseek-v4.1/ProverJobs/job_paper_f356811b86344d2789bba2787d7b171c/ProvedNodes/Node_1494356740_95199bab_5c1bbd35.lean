import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1451161295_716b8955_67db7128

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
theorem measurable_probability_kernel_of_solves_95199bab : ∀ {m : ℕ} (lam : ℝ)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hsol : SolvesTransportSource lam μ ξ v),
    ∃ κ : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (DataSpace m),
      ProbabilityTheory.IsMarkovKernel κ ∧
        ∀ r : Set.Icc (0 : ℝ) 1, (κ r) = μ (r : ℝ) := by
  /- @proof-region region.target-node.session.772a95a0ad39b5f2 begin -/
  intro m lam μ ξ v hprob hsol
  have htest : ∀ f : DataSpace m → ℝ, SmoothCompactSupport f →
      Measurable (fun r : Set.Icc (0 : ℝ) 1 => ∫ x, f x ∂(μ (r : ℝ))) := by
    intro f hf
    have hcont : ContinuousOn (fun t : ℝ => ∫ x, f x ∂(μ t)) (Set.Icc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        (hsol.2 f hf).1.continuousOn
    exact hcont.restrict.measurable
  have hmeas : Measurable (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ)) := by
    rw [MeasureTheory.Measure.measurable_measure]
    intro B hB
    have hopen : ∀ U : Set (DataSpace m), IsOpen U →
        Measurable (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) U) := by
      intro U hU
      by_cases hUuniv : U = Set.univ
      · rw [hUuniv]
        have hEq : (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) Set.univ) =
            fun _ : Set.Icc (0 : ℝ) 1 => (1 : ENNReal) := by
          funext r
          haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
          simp
        rw [hEq]
        exact measurable_const
      · let s : Set (DataSpace m) := Uᶜ
        have hsne : s.Nonempty := by
          by_contra h
          have hsempty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
          apply hUuniv
          exact Set.compl_empty_iff.mp (by simpa [s] using hsempty)
        let F : ℕ → DataSpace m → ℝ := fun n x =>
          min (1 : ℝ) ((n : ℝ) * Metric.infDist x s)
        have hF_cont : ∀ n, Continuous (F n) := by
          intro n
          dsimp [F]
          exact continuous_const.min
            (continuous_const.mul (Metric.continuous_infDist_pt s))
        have hF_abs : ∀ (n : ℕ) (x : DataSpace m), |F n x| ≤ 1 := by
          intro n x
          have hdist : 0 ≤ Metric.infDist x s := Metric.infDist_nonneg
          have hprod : 0 ≤ (n : ℝ) * Metric.infDist x s :=
            mul_nonneg (Nat.cast_nonneg n) hdist
          have hnonneg : 0 ≤ F n x := by
            dsimp [F]
            exact le_min zero_le_one hprod
          have hle : F n x ≤ 1 := by
            dsimp [F]
            exact min_le_left _ _
          exact abs_le.mpr ⟨by linarith, hle⟩
        have hF_bound : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |F n x| ≤ C :=
          fun n => ⟨1, zero_le_one, hF_abs n⟩
        have hFn_meas : ∀ n : ℕ,
            Measurable (fun r : Set.Icc (0 : ℝ) 1 => ∫ x, F n x ∂(μ (r : ℝ))) := by
          intro n
          exact bounded_continuous_integral_measurable_716b8955
            m lam μ ξ v hprob hsol (F n) (hF_cont n) (hF_bound n)
        have hsclosed : IsClosed s := by simpa [s] using hU.isClosed_compl
        have hF_tendsto : ∀ x : DataSpace m,
            Tendsto (fun n : ℕ => F n x) atTop
              (nhds ((U.indicator fun _ : DataSpace m => (1 : ℝ)) x)) := by
          intro x
          by_cases hx : x ∈ U
          · have hnot : x ∉ closure s := by
              rw [hsclosed.closure_eq]
              intro hxs
              have hnotU : x ∉ U := by simpa [s] using hxs
              exact hnotU hx
            have hpos : 0 < Metric.infDist x s :=
              (Metric.infDist_pos_iff_notMem_closure hsne).mp hnot
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x s)
            have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * Metric.infDist x s := by
              rw [Filter.eventually_atTop]
              refine ⟨N, fun n hn => ?_⟩
              have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              have hdne : Metric.infDist x s ≠ 0 := ne_of_gt hpos
              have hmul : (1 / Metric.infDist x s) * Metric.infDist x s = 1 := by
                field_simp
              have hlt : 1 < (N : ℝ) * Metric.infDist x s := by
                have h' := mul_lt_mul_of_pos_right hN hpos
                rwa [hmul] at h'
              have hleNd : (N : ℝ) * Metric.infDist x s ≤
                  (n : ℝ) * Metric.infDist x s :=
                mul_le_mul_of_nonneg_right hNle (le_of_lt hpos)
              linarith
            have heq : ∀ᶠ n : ℕ in atTop, F n x = 1 :=
              hev.mono fun n hn => by
                dsimp [F]
                exact min_eq_left hn
            have hlim : Tendsto (fun n : ℕ => F n x) atTop (nhds (1 : ℝ)) := by
              exact tendsto_const_nhds.congr' (heq.mono fun n hn => hn.symm)
            simpa [Set.indicator_of_mem hx] using hlim
          · have hxs : x ∈ s := by simpa [s] using hx
            have hd0 : Metric.infDist x s = 0 :=
              Metric.infDist_zero_of_mem_closure (subset_closure hxs)
            have hall : ∀ n : ℕ, F n x = 0 := by
              intro n
              dsimp [F]
              simp [hd0]
            have hlim : Tendsto (fun n : ℕ => F n x) atTop (nhds (0 : ℝ)) := by
              have hfun : (fun n : ℕ => F n x) = fun _ : ℕ => (0 : ℝ) := funext hall
              rw [hfun]
              exact tendsto_const_nhds
            simpa [Set.indicator_of_notMem hx] using hlim
        have hconv_int : ∀ r : Set.Icc (0 : ℝ) 1,
            Tendsto (fun n : ℕ => ∫ x, F n x ∂(μ (r : ℝ))) atTop
              (nhds (∫ x, (U.indicator fun _ : DataSpace m => (1 : ℝ)) x
                ∂(μ (r : ℝ)))) := by
          intro r
          haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
          refine MeasureTheory.tendsto_integral_of_dominated_convergence
            (bound := fun _ : DataSpace m => (1 : ℝ)) ?_ ?_ ?_ ?_
          · intro n
            exact (hF_cont n).aestronglyMeasurable
          · exact integrable_const (1 : ℝ)
          · intro n
            exact Filter.Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using hF_abs n x
          · exact Filter.Eventually.of_forall hF_tendsto
        have hmeasure_meas : Measurable (fun r : Set.Icc (0 : ℝ) 1 =>
            ENNReal.ofReal (∫ x, (U.indicator fun _ : DataSpace m => (1 : ℝ)) x
              ∂(μ (r : ℝ)))) := by
          let seq : ℕ → Set.Icc (0 : ℝ) 1 → ENNReal := fun n r =>
            ENNReal.ofReal (∫ x, F n x ∂(μ (r : ℝ)))
          have hseq_meas : ∀ n, Measurable (seq n) := by
            intro n
            exact ENNReal.continuous_ofReal.measurable.comp (hFn_meas n)
          have hseq_tendsto : Tendsto seq atTop
              (nhds fun r : Set.Icc (0 : ℝ) 1 =>
                ENNReal.ofReal (∫ x,
                  (U.indicator fun _ : DataSpace m => (1 : ℝ)) x ∂(μ (r : ℝ)))) := by
            rw [tendsto_pi_nhds]
            intro r
            exact (ENNReal.continuous_ofReal.tendsto _).comp (hconv_int r)
          exact ENNReal.measurable_of_tendsto hseq_meas hseq_tendsto
        have hEq : (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) U) =
            fun r : Set.Icc (0 : ℝ) 1 =>
              ENNReal.ofReal (∫ x,
                (U.indicator fun _ : DataSpace m => (1 : ℝ)) x ∂(μ (r : ℝ))) := by
          funext r
          haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
          have hInt : (∫ x, (U.indicator fun _ : DataSpace m => (1 : ℝ)) x
              ∂(μ (r : ℝ))) = (μ (r : ℝ)).real U := by
            simpa using (MeasureTheory.integral_indicator_one
              (μ := μ (r : ℝ)) hU.measurableSet)
          rw [hInt]
          exact (MeasureTheory.ofReal_measureReal (measure_ne_top _ _)).symm
        rw [hEq]
        exact hmeasure_meas
    have hpi : IsPiSystem {U : Set (DataSpace m) | IsOpen U} := by
      intro U hU V hV _
      change IsOpen U at hU
      change IsOpen V at hV
      exact hU.inter hV
    have hgenerate : (inferInstance : MeasurableSpace (DataSpace m)) =
        MeasurableSpace.generateFrom {U : Set (DataSpace m) | IsOpen U} := by
      simpa [borel] using (BorelSpace.measurable_eq (α := DataSpace m))
    refine MeasurableSpace.induction_on_inter
      (s := {U : Set (DataSpace m) | IsOpen U}) hgenerate hpi ?_ ?_ ?_ ?_ B hB
    · simp
    · exact hopen
    · intro t htm hCt
      have hEq : (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) tᶜ) =
          fun r : Set.Icc (0 : ℝ) 1 => (1 : ENNReal) - μ (r : ℝ) t := by
        funext r
        haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
        rw [measure_compl htm (measure_ne_top _ _)]
        simp
      rw [hEq]
      exact measurable_const.sub hCt
    · intro f hdisj hfm hCf
      have hEq : (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) (⋃ i, f i)) =
          fun r : Set.Icc (0 : ℝ) 1 => ∑' i, μ (r : ℝ) (f i) := by
        funext r
        exact MeasureTheory.measure_iUnion hdisj hfm
      rw [hEq]
      exact Measurable.ennreal_tsum hCf
  refine ⟨⟨fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ), hmeas⟩, ?_, ?_⟩
  · exact ⟨fun r => hprob (r : ℝ) r.2⟩
  · intro r
    rfl
  /- @proof-region region.target-node.session.772a95a0ad39b5f2 end -/

end Statlib.Imported

