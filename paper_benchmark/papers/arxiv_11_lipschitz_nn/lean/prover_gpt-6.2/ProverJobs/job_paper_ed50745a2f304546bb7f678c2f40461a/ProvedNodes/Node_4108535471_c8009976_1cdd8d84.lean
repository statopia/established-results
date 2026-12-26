import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Vocabulary
import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Base

open scoped BigOperators
open MeasureTheory
open Statlib.Imported
open Statlib.Imported.MaskedTent
open Statlib.Imported.MaskedTent.ReLUNet
open MaskedTent

open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Statlib.Imported
open MaskedTent

set_option autoImplicit false in
theorem tent_linf_pointwise_c8009976 : ∀ (c t h B : ℝ) (hB : 0 ≤ B)
    (hLInf : MaskedTent.positiveTentLInf c t h ≤ ENNReal.ofReal B),
    ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      MaskedTent.relu (MaskedTent.tentProfile c t h x) ≤ B := by
  /- @proof-region region.target-node.session.e80a6595303da7b1 begin -/
  intro c t h B hB hLInf x hx
  let f : ℝ → ℝ := fun y => MaskedTent.relu (MaskedTent.tentProfile c t h y)
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  change eLpNorm f ⊤ μ ≤ ENNReal.ofReal B at hLInf
  rw [eLpNorm_exponent_top] at hLInf
  have hae : ∀ᵐ y ∂μ, f y ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with y hy
    have hnonneg : 0 ≤ f y := by
      change 0 ≤ max (MaskedTent.tentProfile c t h y) 0
      exact le_max_right _ _
    rw [Real.enorm_eq_ofReal hnonneg] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp (hy.trans hLInf)
  have hf : Continuous f := by
    dsimp [f, MaskedTent.relu, MaskedTent.tentProfile]
    fun_prop
  change f x ≤ B
  by_contra! hxB
  have hopen : IsOpen {y | B < f y} := isOpen_lt continuous_const hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxB
  let a := max 0 (x - ε)
  let b := min 1 (x + ε)
  have hab : a < b := by
    change max 0 (x - ε) < min 1 (x + ε)
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    apply lt_min
    · apply max_lt <;> linarith
    · apply max_lt <;> linarith
  have hIcc : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨(le_max_left 0 (x - ε)).trans hy.1.le,
      hy.2.le.trans (min_le_left 1 (x + ε))⟩
  have hsub : Set.Ioo a b ⊆ {y | ¬ f y ≤ B} := by
    intro y hy
    have hleft : x - ε < y := (le_max_right 0 (x - ε)).trans_lt hy.1
    have hright : y < x + ε := hy.2.trans_le (min_le_right 1 (x + ε))
    have hyball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact not_le_of_gt (hball hyball)
  have hnull : μ {y | ¬ f y ≤ B} = 0 := MeasureTheory.ae_iff.mp hae
  have hle : μ (Set.Ioo a b) ≤ 0 := (measure_mono hsub).trans_eq hnull
  have hpos : 0 < μ (Set.Ioo a b) := by
    change 0 < (volume : Measure ℝ).restrict (Set.Icc 0 1) (Set.Ioo a b)
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIcc, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (not_lt_of_ge hle) hpos
  /- @proof-region region.target-node.session.e80a6595303da7b1 end -/

end Statlib.Imported

end
