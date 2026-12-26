import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3002000552_fa317d89_ca65516d
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3168759830_035da720_392dd60f
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ExternalNodes.Node_6541b493aae199e08410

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
theorem asymptotic_design_and_variance_bounds_ed18f1a6 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_symm : ∀ u, K (-u) = K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) Filter.atTop Filter.atTop)
    (hh_rate : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) * (h n) ^ (2 * p + 1))
      (fun _ : ℕ => (1 : ℝ))),
    ∃ M_A : ℝ, 0 ≤ M_A ∧ ∃ n_A : ℕ,
      (∀ n : ℕ, n_A ≤ n →
        (asymptoticA ν p K x (h n)).det ≠ 0 ∧
          ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A) ∧
      ∃ c_V : ℝ, ∃ C_V : ℝ, ∃ n_V : ℕ,
        n_A ≤ n_V ∧ 0 < c_V ∧ c_V ≤ C_V ∧
          ∀ n : ℕ, n_V ≤ n →
            let q : Fin (p + 1) → ℝ :=
              (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)
            c_V ≤ dotProduct q ((asymptoticB ν p K x (h n)).mulVec q) ∧
              dotProduct q ((asymptoticB ν p K x (h n)).mulVec q) ≤ C_V := by
  /- @proof-region region.target-node.session.ef0ee595f978c463 begin -/
  intro ν _ p hp x hx_support h_support_smooth hF_cont hf_pos K hK_nonneg hK_symm hK_cont hK_support h hh_pos hh_zero hh_bal hh_rate
  classical
  obtain ⟨δ, hδpos, hOrd, hsmooth⟩ := h_support_smooth
  obtain ⟨n0, I, hI_mem, hscaled⟩ :=
    scaled_support_eventually_interval_035da720 ν x hx_support
      ⟨δ, hδpos, hOrd⟩ hF_cont hf_pos h hh_pos hh_zero
  let A0 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun i j => densityAt ν x * ∫ u in I, polyBasis p u i * polyBasis p u j * K u
  let B0 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun i j => (densityAt ν x) ^ (3 : ℕ) *
      ∫ u in I, ∫ v in I,
        min u v * polyBasis p u i * polyBasis p v j * K u * K v
  have hK_out : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    by_contra hKu
    have hmem : u ∈ Function.support K := hKu
    have hcl : u ∈ closure (Function.support K) := subset_closure hmem
    rw [hK_support] at hcl
    exact hu hcl
  have hI_sub : I ⊆ Set.Icc (-1 : ℝ) 1 := by
    rcases hI_mem with rfl | rfl | rfl <;>
      intro u hu <;> simp only [Set.mem_Icc] at hu ⊢ <;>
      constructor <;> linarith
  have hI_meas : MeasurableSet I := by
    rcases hI_mem with rfl | rfl | rfl <;> exact measurableSet_Icc
  have hS_meas : ∀ n : ℕ, MeasurableSet (scaledSupport ν x (h n)) := by
    intro n
    have hcont : Continuous fun u : ℝ => x + h n * u :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact hcont.measurable ((MeasureTheory.Measure.isClosed_support (μ := ν)).measurableSet)
  have hIntEq : ∀ (n : ℕ), n0 ≤ n → ∀ g : ℝ → ℝ,
      (∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → g u = 0) →
      ∫ u in scaledSupport ν x (h n), g u = ∫ u in I, g u := by
    intro n hn g hg
    have hind : (scaledSupport ν x (h n)).indicator g = I.indicator g := by
      funext u
      by_cases huI : u ∈ I
      · have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := hI_sub huI
        have huS : u ∈ scaledSupport ν x (h n) := (hscaled n hn u huIcc).2 huI
        rw [Set.indicator_of_mem huS, Set.indicator_of_mem huI]
      · by_cases huIcc : u ∈ Set.Icc (-1 : ℝ) 1
        · have huS : u ∉ scaledSupport ν x (h n) := by
            intro hmem
            exact huI ((hscaled n hn u huIcc).1 hmem)
          rw [Set.indicator_of_notMem huS, Set.indicator_of_notMem huI]
        · have hg0 : g u = 0 := hg u huIcc
          by_cases huS : u ∈ scaledSupport ν x (h n)
          · rw [Set.indicator_of_mem huS, Set.indicator_of_notMem huI, hg0]
          · rw [Set.indicator_of_notMem huS, Set.indicator_of_notMem huI]
    have hint := congrArg (fun f : ℝ → ℝ => ∫ u : ℝ, f u) hind
    simpa [MeasureTheory.integral_indicator (hS_meas n),
      MeasureTheory.integral_indicator hI_meas] using hint
  have hAset : ∀ n : ℕ, n0 ≤ n → asymptoticA ν p K x (h n) = A0 := by
    intro n hn
    ext i j
    have hg : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 →
        polyBasis p u i * polyBasis p u j * K u = 0 := by
      intro u hu
      rw [hK_out u hu, mul_zero]
    have hint := hIntEq n hn
      (fun u => polyBasis p u i * polyBasis p u j * K u) hg
    simp only [asymptoticA, A0]
    rw [hint]
  have hBset : ∀ n : ℕ, n0 ≤ n → asymptoticB ν p K x (h n) = B0 := by
    intro n hn
    ext i j
    let F : ℝ → ℝ → ℝ := fun u v =>
      min u v * polyBasis p u i * polyBasis p v j * K u * K v
    have hInner : ∀ u : ℝ,
        ∫ v in scaledSupport ν x (h n), F u v = ∫ v in I, F u v := by
      intro u
      apply hIntEq n hn (fun v => F u v)
      intro v hv
      simp only [F]
      rw [hK_out v hv, mul_zero]
    have hOuter :
        ∫ u in scaledSupport ν x (h n),
          ∫ v in scaledSupport ν x (h n), F u v
        = ∫ u in I, ∫ v in I, F u v := by
      calc
        ∫ u in scaledSupport ν x (h n),
            ∫ v in scaledSupport ν x (h n), F u v
          = ∫ u in scaledSupport ν x (h n),
              ∫ v in I, F u v := by
              apply MeasureTheory.setIntegral_congr_fun (hS_meas n)
              intro u hu
              exact hInner u
        _ = ∫ u in I, ∫ v in I, F u v := by
              apply hIntEq n hn (fun u => ∫ v in I, F u v)
              intro u hu
              simp [F, hK_out u hu]
    simpa only [asymptoticB, B0, F] using
      congrArg (fun z : ℝ => (densityAt ν x) ^ (3 : ℕ) * z) hOuter
  have hAchild : ∀ i j : Fin (p + 1),
      A0 i j = densityAt ν x *
        ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u := by
    intro i j
    simp only [A0, polyBasis, pow_add]
  have hBchild : ∀ i j : Fin (p + 1),
      B0 i j = (densityAt ν x) ^ (3 : ℕ) *
        ∫ u in I, ∫ v in I,
          min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v := by
    intro i j
    simp only [B0, polyBasis]
  obtain ⟨hApos, hAdet, q, hAq, hq_unique, hVeq, hVpos⟩ :=
    interval_gram_and_variance_positivity_fa317d89 p hp (densityAt ν x) hf_pos
      K hK_nonneg hK_cont hK_support I hI_mem A0 B0 hAchild hBchild
  have hunit : IsUnit A0.det := isUnit_iff_ne_zero.mpr hAdet
  have hinv_mul : A0 * A0⁻¹ = 1 := Matrix.mul_nonsing_inv A0 hunit
  have hinv_solves : A0.mulVec (A0⁻¹.mulVec (slopeSelector p)) = slopeSelector p := by
    rw [Matrix.mulVec_mulVec, hinv_mul]
    simp
  have hinv_eq_q : A0⁻¹.mulVec (slopeSelector p) = q :=
    hq_unique (A0⁻¹.mulVec (slopeSelector p)) hinv_solves
  let V : ℝ := dotProduct q (B0.mulVec q)
  have hVdef : V = dotProduct q (B0.mulVec q) := rfl
  have hA_bound : ∀ n : ℕ, n0 ≤ n →
      (asymptoticA ν p K x (h n)).det ≠ 0 ∧
        ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ ‖A0⁻¹‖ := by
    intro n hn
    rw [hAset n hn]
    exact ⟨hAdet, le_rfl⟩
  have hV_bound : ∀ n : ℕ, n0 ≤ n →
      let qn : Fin (p + 1) → ℝ :=
        (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)
      V / 2 ≤ dotProduct qn ((asymptoticB ν p K x (h n)).mulVec qn) ∧
        dotProduct qn ((asymptoticB ν p K x (h n)).mulVec qn) ≤ V := by
    intro n hn
    dsimp only
    have hqn : (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p) = q := by
      rw [hAset n hn]
      exact hinv_eq_q
    have hdot :
        dotProduct ((asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p))
          ((asymptoticB ν p K x (h n)).mulVec
            ((asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p))) = V := by
      rw [hAset n hn, hBset n hn, hinv_eq_q]
    rw [hdot]
    exact ⟨by linarith, le_rfl⟩
  refine ⟨‖A0⁻¹‖, norm_nonneg _, n0, hA_bound, V / 2, V, n0,
    le_rfl, by linarith, by linarith, hV_bound⟩
  /- @proof-region region.target-node.session.ef0ee595f978c463 end -/

end Statlib.Imported

