import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_4034375513_61e121a2_6f7eb6fd
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_4062033778_8861e180_a6e80e19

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
theorem cdf_increment_le_density_times_support_measure_7439a080 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (x z : ℝ)
    (hx : x ∈ MeasureTheory.Measure.support ν)
    (hz : z ∈ MeasureTheory.Measure.support ν)
    (hxz : x ≤ z)
    (M : ℝ) (hM : 0 ≤ M)
    (hderiv : ∀ y ∈ MeasureTheory.Measure.support ν ∩ Set.Icc x z,
      ∃ d : ℝ, HasDerivWithinAt
        (Statlib.StatFoundation.Convergence.populationCDF ν) d
        (MeasureTheory.Measure.support ν) y ∧ d ≤ M),
    Statlib.StatFoundation.Convergence.populationCDF ν z -
        Statlib.StatFoundation.Convergence.populationCDF ν x ≤
      M * (volume.real (MeasureTheory.Measure.support ν ∩ Set.Icc x z)) := by
  /- @proof-region region.target-node.session.b2aa1972b228f8f0 begin -/
  intro ν inst hF_cont x z hx hz hxz M hM hderiv
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  have hF_mono : Monotone F := Statlib.StatFoundation.Convergence.populationCDF_mono ν
  have hF_apply : ∀ t : ℝ, F t = (ν (Set.Iic t)).toReal := by
    intro t
    rfl
  have hS_closed : IsClosed S := MeasureTheory.Measure.isClosed_support
  have hS_compl : ν Sᶜ = 0 := MeasureTheory.Measure.measure_compl_support
  have hF_diff : ∀ u v : ℝ, u ≤ v → F v - F u = (ν (Set.Ioc u v)).toReal := by
    intro u v huv
    have hIic : Set.Iic u ⊆ Set.Iic v := Set.Iic_subset_Iic.mpr huv
    have hsub : ν (Set.Iic u) ≤ ν (Set.Iic v) := MeasureTheory.measure_mono hIic
    have hne : ν (Set.Iic v) ≠ ⊤ := MeasureTheory.measure_ne_top ν (Set.Iic v)
    have hdiff : ν (Set.Ioc u v) = ν (Set.Iic v) - ν (Set.Iic u) := by
      have h := MeasureTheory.measure_diff hIic
        (isClosed_Iic.measurableSet.nullMeasurableSet)
        (MeasureTheory.measure_ne_top ν (Set.Iic u))
      rw [Set.Iic_diff_Iic] at h
      exact h
    rw [hF_apply v, hF_apply u, hdiff, ENNReal.toReal_sub_of_le hsub hne]
  have hlocal_off : ∀ y : ℝ, y ∉ S →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : ℝ, 0 < h → h < ρ → F (y + h) - F y = 0 := by
    intro y hy
    have hOpen : IsOpen Sᶜ := hS_closed.isOpen_compl
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hOpen y hy
    refine ⟨ρ, hρ, ?_⟩
    intro h hh hhρ
    have hsub : Set.Ioc y (y + h) ⊆ Metric.ball y ρ := by
      intro t ht
      rw [Metric.mem_ball]
      have h1 : 0 < t - y := by linarith [ht.1]
      have h2 : t - y ≤ h := by linarith [ht.2]
      rw [Real.dist_eq, abs_of_pos h1]
      linarith
    have hsubsetS : Set.Ioc y (y + h) ⊆ Sᶜ := fun t ht => hball (hsub ht)
    have hzero : ν (Set.Ioc y (y + h)) = 0 :=
      MeasureTheory.measure_mono_null hsubsetS hS_compl
    rw [hF_diff y (y + h) (le_add_of_nonneg_right hh.le), hzero]
    simp
  have hderiv_bound : ∀ y ∈ S ∩ Set.Icc x z, ∀ η : ℝ, 0 < η →
      ∃ ρd : ℝ, 0 < ρd ∧ ∀ t ∈ S, y < t → t < y + ρd →
        F t - F y ≤ (M + η) * (t - y) := by
    intro y hy η hη
    obtain ⟨d, hd, hdM⟩ := hderiv y hy
    have hT : Filter.Tendsto (slope F y) (nhdsWithin y (S \ {y})) (nhds d) :=
      (hasDerivWithinAt_iff_tendsto_slope).mp hd
    have hT' : Filter.Tendsto (slope F y) (nhdsWithin y (S \ {y})) (nhdsWithin d Set.univ) := by
      simpa using hT
    rw [Metric.tendsto_nhdsWithin_nhdsWithin] at hT'
    obtain ⟨ρd, hρd, hball⟩ := hT' (M + η - d) (by linarith)
    refine ⟨ρd, hρd, ?_⟩
    intro t htS hyt hty
    have htne : t ≠ y := ne_of_gt hyt
    have hdist_ty : dist t y < ρd := by
      rw [Real.dist_eq, abs_of_pos (by linarith : 0 < t - y)]
      linarith
    have hinfo := hball (x := t) ⟨htS, htne⟩ hdist_ty
    have hdist_slope : dist (slope F y t) d < M + η - d := hinfo.2
    have hslope_lt : slope F y t < M + η := by
      rw [Real.dist_eq] at hdist_slope
      have h2 := (abs_lt.mp hdist_slope).2
      linarith
    rw [slope_def_field] at hslope_lt
    have hpos : 0 < t - y := by linarith
    have := (div_lt_iff₀ hpos).mp hslope_lt
    exact le_of_lt this
  have hlocal_S : ∀ y ∈ S, y ∈ Set.Ico x z → ∀ η : ℝ, 0 < η →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : ℝ, 0 < h → h < ρ →
        F (y + h) - F y ≤ (M + η) * h := by
    intro y hyS hyIco η hη
    have hy_mem : y ∈ S ∩ Set.Icc x z := ⟨hyS, hyIco.1, le_of_lt hyIco.2⟩
    obtain ⟨ρd, hρd, hbound⟩ := hderiv_bound y hy_mem η hη
    refine ⟨ρd, hρd, ?_⟩
    intro h hh hhρ
    have hyh_nonneg : y ≤ y + h := by linarith
    have hK0 : IsCompact (Set.uIcc y (y + h)) := isCompact_uIcc
    have hK1 : IsCompact (Set.uIcc y (y + h) ∩ S) := hK0.inter_right hS_closed
    rw [Set.uIcc_of_le hyh_nonneg] at hK1
    have hK : IsCompact (S ∩ Set.Icc y (y + h)) := by
      simpa [Set.inter_comm] using hK1
    have hne : (S ∩ Set.Icc y (y + h)).Nonempty :=
      ⟨y, hyS, le_rfl, by linarith⟩
    obtain ⟨u, hu_mem, hu_max⟩ := hK.exists_isMaxOn hne continuousOn_id
    have huS : u ∈ S := hu_mem.1
    have huIcc : u ∈ Set.Icc y (y + h) := hu_mem.2
    have hu_le : u ≤ y + h := huIcc.2
    have hsubS : Set.Ioc u (y + h) ⊆ Sᶜ := by
      intro t ht
      simp only [Set.mem_compl_iff]
      intro htS
      have htIcc : t ∈ Set.Icc y (y + h) :=
        ⟨le_trans huIcc.1 (le_of_lt ht.1), ht.2⟩
      have hle : t ≤ u := by
        have := hu_max ⟨htS, htIcc⟩
        simpa using this
      exact absurd ht.1 (not_lt_of_ge hle)
    have hzero : ν (Set.Ioc u (y + h)) = 0 :=
      MeasureTheory.measure_mono_null hsubS hS_compl
    have hFeq : F (y + h) = F u := by
      have hdiff := hF_diff u (y + h) hu_le
      rw [hzero] at hdiff
      simp at hdiff
      linarith
    have hkey : F u - F y ≤ (M + η) * h := by
      by_cases huy : u = y
      · rw [huy]
        simp only [sub_self]
        have hpos : 0 < M + η := by linarith
        exact le_of_lt (mul_pos hpos hh)
      · have hlt : y < u := lt_of_le_of_ne huIcc.1 (Ne.symm huy)
        have hlt_ρ : u < y + ρd := by linarith
        have hb := hbound u huS hlt hlt_ρ
        have hle : (M + η) * (u - y) ≤ (M + η) * h := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
        linarith
    rw [hFeq]
    exact hkey
  have hloc : ∀ η : ℝ, 0 < η → ∀ y : ℝ, y ∈ Set.Ico x z →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : ℝ, 0 < h → h < ρ → y + h ≤ z →
        F (y + h) - F y ≤ (M + η) * h := by
    intro η hη y hy
    by_cases hyS : y ∈ S
    · obtain ⟨ρ, hρ, hb⟩ := hlocal_S y hyS hy η hη
      exact ⟨ρ, hρ, fun h hh hhρ _ => hb h hh hhρ⟩
    · obtain ⟨ρ, hρ, hz⟩ := hlocal_off y hyS
      refine ⟨ρ, hρ, ?_⟩
      intro h hh hhρ _
      rw [hz h hh hhρ]
      have hpos : 0 < M + η := by linarith
      exact le_of_lt (mul_pos hpos hh)
  have hInc : ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ z →
      F b - F a ≤ M * (b - a) := by
    intro a b hxa hab hbz
    have hcont : ContinuousOn F (Set.Icc a b) := hF_cont.continuousOn
    have hright : ∀ η : ℝ, 0 < η → ∀ y : ℝ, y ∈ Set.Ico a b →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : ℝ, 0 < h → h < ρ → y + h ≤ b →
          F (y + h) - F y ≤ (M + η) * h := by
      intro η hη y hyab
      have hyxz : y ∈ Set.Ico x z :=
        ⟨le_trans hxa hyab.1, lt_of_lt_of_le hyab.2 hbz⟩
      obtain ⟨ρ, hρ, hb⟩ := hloc η hη y hyxz
      refine ⟨ρ, hρ, ?_⟩
      intro h hh hhρ hyb
      exact hb h hh hhρ (le_trans hyb hbz)
    exact dini_mean_value_right_slope_le_8861e180 F a b M hab hcont hright
  have hfinal := cdf_increment_support_volume_bound_61e121a2 ν x z M hxz hM hInc
  simpa [F, S] using hfinal
  /- @proof-region region.target-node.session.b2aa1972b228f8f0 end -/

end Statlib.Imported

