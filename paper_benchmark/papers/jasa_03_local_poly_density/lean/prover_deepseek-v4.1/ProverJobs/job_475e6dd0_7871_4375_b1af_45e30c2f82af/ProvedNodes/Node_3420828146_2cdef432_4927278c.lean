import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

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
theorem local_cdf_derivative_interval_mass_2cdef432 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (δ₀ : ℝ) (hδ₀_pos : 0 < δ₀)
    (h_support_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀)))
    (h_support_smooth : ContDiffOn ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ₀) (x + δ₀))),
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ y ∈ interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ) (x + δ),
        HasDerivWithinAt (Statlib.StatFoundation.Convergence.populationCDF ν)
          (densityAt ν y) (MeasureTheory.Measure.support ν) y ∧
        HasDerivAt (Statlib.StatFoundation.Convergence.populationCDF ν)
          (densityAt ν y) y ∧
        0 ≤ densityAt ν y) ∧
      ContinuousOn (densityAt ν)
        (interior (MeasureTheory.Measure.support ν) ∩ Set.Ioo (x - δ) (x + δ)) ∧
      (∀ a b : ℝ, a < b → x - δ < a → b < x + δ →
        Set.Icc a b ⊆ interior (MeasureTheory.Measure.support ν) →
        (ν (Set.Ioc a b)).toReal = ∫ y in a..b, densityAt ν y) := by
  /- @proof-region region.target-node.session.b58016f7dbd6076a begin -/
  intro ν hprob p hp x hx_support hF_cont δ₀ hδ₀_pos h_support_ord h_support_smooth
  refine ⟨δ₀, hδ₀_pos, le_rfl, ?_, ?_, ?_⟩
  · intro y hy
    have hU_open : IsOpen
        (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) :=
      isOpen_interior.inter isOpen_Ioo
    have hU_mem : (interior (MeasureTheory.Measure.support ν) ∩
        Set.Ioo (x - δ₀) (x + δ₀)) ∈ nhds y := hU_open.mem_nhds hy
    have hT_mem : (MeasureTheory.Measure.support ν ∩
        Set.Ioo (x - δ₀) (x + δ₀)) ∈ nhds y :=
      Filter.mem_of_superset hU_mem (by
        intro z hz
        exact ⟨interior_subset hz.1, hz.2⟩)
    have hS_mem : MeasureTheory.Measure.support ν ∈ nhds y :=
      Filter.mem_of_superset hT_mem (by
        intro z hz
        exact hz.1)
    have hFcd : ContDiffAt ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
      h_support_smooth.contDiffAt hT_mem
    have hFcd2 : ContDiffAt ℝ 2
        (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
      hFcd.of_le (by exact_mod_cast (show 2 ≤ p + 1 by omega))
    have hFcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞)
        (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
      hFcd2.of_le (by norm_num)
    have hFdiff : DifferentiableAt ℝ
        (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
      hFcd1.differentiableAt (by norm_num)
    have hFderiv : HasDerivAt
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (deriv (Statlib.StatFoundation.Convergence.populationCDF ν) y) y :=
      hFdiff.hasDerivAt
    have hdensity_eq : densityAt ν y =
        deriv (Statlib.StatFoundation.Convergence.populationCDF ν) y := by
      unfold densityAt
      rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hS_mem]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdensity_eq]
      exact hFderiv.hasDerivWithinAt
    · rw [hdensity_eq]
      exact hFderiv
    · rw [hdensity_eq]
      exact (Statlib.StatFoundation.Convergence.populationCDF_mono ν).deriv_nonneg
  · intro y hy
    have hU_open : IsOpen
        (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) :=
      isOpen_interior.inter isOpen_Ioo
    have hSmoothU : ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) :=
      h_support_smooth.mono (by
        intro z hz
        exact ⟨interior_subset hz.1, hz.2⟩)
    have hContIter : ContinuousOn
        (iteratedDerivWithin 1
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (interior (MeasureTheory.Measure.support ν) ∩
            Set.Ioo (x - δ₀) (x + δ₀)))
        (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) :=
      hSmoothU.continuousOn_iteratedDerivWithin
        (by exact_mod_cast (show 1 ≤ p + 1 by omega)) hU_open.uniqueDiffOn
    have hEqOn : Set.EqOn (densityAt ν)
        (iteratedDerivWithin 1
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (interior (MeasureTheory.Measure.support ν) ∩
            Set.Ioo (x - δ₀) (x + δ₀)))
        (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) := by
      intro z hz
      have hU_mem_z : (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) ∈ nhds z :=
        hU_open.mem_nhds hz
      have hS_mem_z : MeasureTheory.Measure.support ν ∈ nhds z :=
        Filter.mem_of_superset hU_mem_z (by
          intro w hw
          exact interior_subset hw.1)
      unfold densityAt
      rw [iteratedDerivWithin_one, iteratedDerivWithin_one,
        derivWithin_of_mem_nhds hS_mem_z, derivWithin_of_mem_nhds hU_mem_z]
    exact (hContIter.congr hEqOn) y hy
  · intro a b hab ha hb hsub
    have hU_open : IsOpen
        (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) :=
      isOpen_interior.inter isOpen_Ioo
    have hsubU : Set.Icc a b ⊆
        interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀) := by
      intro y hy
      refine ⟨hsub hy, ?_⟩
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsubUIcc : Set.uIcc a b ⊆
        interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀) := by
      rw [Set.uIcc_of_le hab.le]
      exact hsubU
    have hderiv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (densityAt ν y) y := by
      intro y hy
      have hyIcc : y ∈ Set.Icc a b := by
        simpa [Set.uIcc_of_le hab.le] using hy
      have hyU := hsubU hyIcc
      have hU_mem_y : (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) ∈ nhds y :=
        hU_open.mem_nhds hyU
      have hT_mem_y : (MeasureTheory.Measure.support ν ∩
          Set.Ioo (x - δ₀) (x + δ₀)) ∈ nhds y :=
        Filter.mem_of_superset hU_mem_y (by
          intro z hz
          exact ⟨interior_subset hz.1, hz.2⟩)
      have hS_mem_y : MeasureTheory.Measure.support ν ∈ nhds y :=
        Filter.mem_of_superset hT_mem_y (by
          intro z hz
          exact hz.1)
      have hFcd : ContDiffAt ℝ (p + 1)
          (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
        h_support_smooth.contDiffAt hT_mem_y
      have hFcd2 : ContDiffAt ℝ 2
          (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
        hFcd.of_le (by exact_mod_cast (show 2 ≤ p + 1 by omega))
      have hFcd1 : ContDiffAt ℝ (1 : WithTop ℕ∞)
          (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
        hFcd2.of_le (by norm_num)
      have hFdiff : DifferentiableAt ℝ
          (Statlib.StatFoundation.Convergence.populationCDF ν) y :=
        hFcd1.differentiableAt (by norm_num)
      have hFderiv : HasDerivAt
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (deriv (Statlib.StatFoundation.Convergence.populationCDF ν) y) y :=
        hFdiff.hasDerivAt
      have hdensity_eq : densityAt ν y =
          deriv (Statlib.StatFoundation.Convergence.populationCDF ν) y := by
        unfold densityAt
        rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hS_mem_y]
      rw [hdensity_eq]
      exact hFderiv
    have hContU : ContinuousOn (densityAt ν)
        (interior (MeasureTheory.Measure.support ν) ∩
          Set.Ioo (x - δ₀) (x + δ₀)) := by
      have hSmoothU : ContDiffOn ℝ (p + 1)
          (Statlib.StatFoundation.Convergence.populationCDF ν)
          (interior (MeasureTheory.Measure.support ν) ∩
            Set.Ioo (x - δ₀) (x + δ₀)) :=
        h_support_smooth.mono (by
          intro z hz
          exact ⟨interior_subset hz.1, hz.2⟩)
      have hContIter : ContinuousOn
          (iteratedDerivWithin 1
            (Statlib.StatFoundation.Convergence.populationCDF ν)
            (interior (MeasureTheory.Measure.support ν) ∩
              Set.Ioo (x - δ₀) (x + δ₀)))
          (interior (MeasureTheory.Measure.support ν) ∩
            Set.Ioo (x - δ₀) (x + δ₀)) :=
        hSmoothU.continuousOn_iteratedDerivWithin
          (by exact_mod_cast (show 1 ≤ p + 1 by omega)) hU_open.uniqueDiffOn
      have hEqOn : Set.EqOn (densityAt ν)
          (iteratedDerivWithin 1
            (Statlib.StatFoundation.Convergence.populationCDF ν)
            (interior (MeasureTheory.Measure.support ν) ∩
              Set.Ioo (x - δ₀) (x + δ₀)))
          (interior (MeasureTheory.Measure.support ν) ∩
            Set.Ioo (x - δ₀) (x + δ₀)) := by
        intro z hz
        have hU_mem_z : (interior (MeasureTheory.Measure.support ν) ∩
            Set.Ioo (x - δ₀) (x + δ₀)) ∈ nhds z :=
          hU_open.mem_nhds hz
        have hS_mem_z : MeasureTheory.Measure.support ν ∈ nhds z :=
          Filter.mem_of_superset hU_mem_z (by
            intro w hw
            exact interior_subset hw.1)
        unfold densityAt
        rw [iteratedDerivWithin_one, iteratedDerivWithin_one,
          derivWithin_of_mem_nhds hS_mem_z, derivWithin_of_mem_nhds hU_mem_z]
      exact hContIter.congr hEqOn
    have hcontIcc : ContinuousOn (densityAt ν) (Set.uIcc a b) :=
      hContU.mono hsubUIcc
    have hIntegrable : IntervalIntegrable (densityAt ν) volume a b :=
      hcontIcc.intervalIntegrable
    have hFTC : ∫ y in a..b, densityAt ν y =
        Statlib.StatFoundation.Convergence.populationCDF ν b -
          Statlib.StatFoundation.Convergence.populationCDF ν a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hIntegrable
    have hCDFmass : (ν (Set.Ioc a b)).toReal =
        Statlib.StatFoundation.Convergence.populationCDF ν b -
          Statlib.StatFoundation.Convergence.populationCDF ν a := by
      unfold Statlib.StatFoundation.Convergence.populationCDF
      have hUnion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
        ext y
        constructor
        · intro hy
          by_cases hya : y ≤ a
          · exact Or.inl hya
          · exact Or.inr ⟨lt_of_not_ge hya, hy⟩
        · rintro (hy | hy)
          · exact le_trans hy hab.le
          · exact hy.2
      have hDisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
        rw [Set.disjoint_left]
        intro y hya hyb
        exact (not_le_of_gt hyb.1) hya
      have hMeasureUnion : ν (Set.Iic b) =
          ν (Set.Iic a) + ν (Set.Ioc a b) := by
        rw [hUnion]
        exact MeasureTheory.measure_union hDisj measurableSet_Ioc
      have hA_ne_top : ν (Set.Iic a) ≠ ⊤ := measure_ne_top ν _
      have hC_ne_top : ν (Set.Ioc a b) ≠ ⊤ := measure_ne_top ν _
      have hToReal := congrArg ENNReal.toReal hMeasureUnion
      rw [ENNReal.toReal_add hA_ne_top hC_ne_top] at hToReal
      linarith
    rw [hCDFmass, hFTC]
  /- @proof-region region.target-node.session.b58016f7dbd6076a end -/

end Statlib.Imported

