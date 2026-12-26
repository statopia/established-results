import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1654223908_2ddad5be_32f1d4f7
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1794888176_5f032da8_332abf89

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem degenerate_empirical_response_l2_bound_2f433c89 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ)
    (h : ℕ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hX_support : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_zero : ∀ u : ℝ, 1 < |u| → K u = 0)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) Filter.atTop Filter.atTop),
    let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
    let H : ℕ → ℝ → Fin (p + 1) → ℝ := fun n z i =>
      ∫ y, (((if z ≤ y then (1 : ℝ) else 0) - F y) *
        K ((y - x) / h n) * polyBasis p ((y - x) / h n) i) ∂ν
    let Cn : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω i =>
      ∑ k : Fin n,
        polyBasis p ((X (k : ℕ) ω - x) / h n) i *
          (Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) - F (X (k : ℕ) ω)) *
          K ((X (k : ℕ) ω - x) / h n)
    let Pn : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω i =>
      ∑ r : Fin n, H n (X (r : ℕ) ω) i
    let Un : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω i => Cn n ω i - Pn n ω i
    ∃ C_U : ℝ, 0 ≤ C_U ∧ ∃ N_U : ℕ, 1 ≤ N_U ∧
      ∀ n : ℕ, N_U ≤ n →
        Integrable (fun ω => ∑ i : Fin (p + 1), (Un n ω i) ^ 2) μ ∧
        ∫ ω, (∑ i : Fin (p + 1), (Un n ω i) ^ 2) ∂μ ≤ C_U * h n := by
  /- @proof-region region.target-node.session.77a77f9702aef282 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep
    hX_ident hX_law hX_support hF_cont hf_pos hK_nonneg hK_zero hK_cont hK_support
    hh_pos hh_zero hh_bal
  dsimp only
  obtain ⟨A, C, N, hA, hC, hN, hbound⟩ :=
    local_mass_and_kernel_projection_bound_5f032da8 ν p hp x hx_support hF_cont hf_pos
      h_support_smooth K hK_nonneg hK_cont hK_support h hh_pos hh_zero
  let φ : Fin (p + 1) → ℝ → ℝ := fun i u => polyBasis p u i
  have hφ_meas : ∀ i : Fin (p + 1), Measurable (φ i) := by
    intro i
    have hpow : Measurable (fun u : ℝ => u ^ (i : ℕ)) := by
      induction (i : ℕ) with
      | zero => simpa using (measurable_const : Measurable (fun _ : ℝ => (1 : ℝ)))
      | succ k ih => simpa [pow_succ] using ih.mul measurable_id
    simpa [φ, polyBasis] using hpow
  have hK_meas : Measurable K := by
    let s : Set ℝ := {-1, 1}
    have hs_fin : s.Finite := Set.toFinite s
    apply measurable_of_measurable_on_compl_finite s hs_fin
    apply Continuous.measurable
    rw [← continuousOn_iff_continuous_restrict]
    intro x hx
    have hx' : x ≠ -1 ∧ x ≠ 1 := by simpa [s] using hx
    by_cases hlt : x < -1
    · have hzero : K =ᶠ[nhds x] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        have hy' : y < -1 := hy
        apply hK_zero y
        rw [abs_of_neg (by linarith)]
        linarith
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr hzero.symm).continuousWithinAt
    · by_cases hgt : 1 < x
      · have hzero : K =ᶠ[nhds x] fun _ : ℝ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
          have hy' : 1 < y := hy
          apply hK_zero y
          rw [abs_of_pos (by linarith)]
          linarith
        exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr hzero.symm).continuousWithinAt
      · have hxm : -1 < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx'.1)
        have hxp : x < 1 := lt_of_le_of_ne (not_lt.mp hgt) hx'.2
        have hmem : Set.Icc (-1 : ℝ) 1 ∈ nhds x := by
          apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (-1 : ℝ) 1 from ⟨hxm, hxp⟩))
          intro y hy
          exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
        exact (hK_cont.continuousAt hmem).continuousWithinAt
  have hG_int : ∀ n : ℕ, N ≤ n → ∀ (i : Fin (p + 1)) (z : ℝ),
      Integrable (fun y : ℝ =>
        φ i ((y - x) / h n) *
          ((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) ν := by
    intro n hn i z
    exact (hbound n hn).2.1 i z
  have hlocal : ∀ n : ℕ, N ≤ n →
      (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ A * h n := by
    intro n hn
    exact (hbound n hn).1
  have hH_bound : ∀ n : ℕ, N ≤ n → ∀ z : ℝ,
      (∑ i : Fin (p + 1),
        |(∫ t, φ i ((t - x) / h n) *
          ((if z ≤ t then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν t) *
          K ((t - x) / h n) ∂ν)| ^ 2) ≤ C ^ 2 * (h n) ^ 2 := by
    intro n hn z
    exact (hbound n hn).2.2.1 z
  have hq_bound : ∀ n : ℕ, N ≤ n → ∀ y z : ℝ,
      (∑ i : Fin (p + 1),
        |φ i ((y - x) / h n) *
            ((if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n) -
          (∫ t, φ i ((t - x) / h n) *
            ((if z ≤ t then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν t) *
            K ((t - x) / h n) ∂ν)| ^ 2) ≤
        C ^ 2 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2 := by
    intro n hn y z
    exact (hbound n hn).2.2.2 y z
  have hh_pos' : ∀ n : ℕ, 1 ≤ n → 0 < h n := fun n _ => hh_pos n
  have hprob :=
    degenerate_empirical_response_probability_bound_2ddad5be μ ν X p hp x h φ K A C hA hC N hN
      hX_meas hX_indep hX_law hh_pos' hh_zero hφ_meas hK_meas hG_int hlocal hH_bound hq_bound
  have hH_eq : ∀ (n : ℕ) (i : Fin (p + 1)) (z : ℝ),
      (∫ y : ℝ,
        (((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n) * polyBasis p ((y - x) / h n) i) ∂ν) =
      (∫ t : ℝ,
        polyBasis p ((t - x) / h n) i *
          ((if z ≤ t then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν t) *
          K ((t - x) / h n) ∂ν) := by
    intro n i z
    apply integral_congr_ae
    filter_upwards with y
    ring
  rcases hprob with ⟨C_U, hCU, N_U, hNN, hU⟩
  refine ⟨C_U, hCU, N_U, le_trans hN hNN, ?_⟩
  intro n hn
  have h := hU n hn
  constructor
  · simpa [hH_eq, sq_abs] using h.1
  · simpa [hH_eq, sq_abs] using h.2
  /- @proof-region region.target-node.session.77a77f9702aef282 end -/

end Statlib.Imported

