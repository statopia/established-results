import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_4045707028_2791eb3d_0aa7c627
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_407053610_7439a080_a76387b9
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_510088183_a00cf959_6aec0307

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
theorem right_missing_support_volume_ratio_zero_88862c48 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hF_smooth : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x)
    (hf_pos : 0 < densityAt ν x)
    (h_right_acc : ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ MeasureTheory.Measure.support ν, x < y ∧ y < x + ε),
    Filter.Tendsto
      (fun r : ℝ =>
        (volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν)) / r)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (0 : ℝ)) := by
  /- @proof-region region.target-node.session.50bd1b4de4abdc92 begin -/
  classical
  intro ν _ p hp x hx_support hF_cont hF_smooth hf_pos h_right_acc
  let f : ℝ := densityAt ν x
  have hf_has : HasDerivWithinAt
      (Statlib.StatFoundation.Convergence.populationCDF ν) f
      (MeasureTheory.Measure.support ν) x := by
    have hdiff : DifferentiableWithinAt ℝ
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν) x :=
      hF_smooth.differentiableWithinAt (by simp)
    have hf_eq : f = derivWithin
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν) x := by
      simp [f, densityAt, iteratedDerivWithin_one]
    rw [hf_eq]
    exact hdiff.hasDerivWithinAt
  have h_first := within_support_first_order_local_estimate_a00cf959
    ν p hp x hx_support f hF_cont hF_smooth hf_has (by simpa [f] using hf_pos)
  obtain ⟨_h_linear, h_deriv_close, h_rem_close⟩ := h_first
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hf_pos' : 0 < f := by simpa [f] using hf_pos
  let γ : ℝ := min (f / 4) (f * ε / 16)
  have hγ_pos : 0 < γ :=
    lt_min (div_pos hf_pos' (by norm_num))
      (div_pos (mul_pos hf_pos' hε) (by norm_num))
  have hγ_le_four : γ ≤ f / 4 := min_le_left _ _
  have hγ_le_eps : γ ≤ f * ε / 16 := min_le_right _ _
  rcases h_deriv_close γ hγ_pos with ⟨δd, hδd_pos, hδd⟩
  rcases h_rem_close γ hγ_pos with ⟨δr, hδr_pos, hδr⟩
  have hθ_pos : (0 : ℝ) < 1 := by norm_num
  rcases right_interval_endpoint_in_support_2791eb3d
      ν x hx_support f hf_pos' hF_cont h_right_acc h_rem_close 1 hθ_pos with
    ⟨r₀, hr₀_pos, hr₀⟩
  let σ : ℝ := min δd δr
  have hσ_pos : 0 < σ := lt_min hδd_pos hδr_pos
  let R : ℝ := min r₀ (σ / 2)
  have hR_pos : 0 < R := lt_min hr₀_pos (half_pos hσ_pos)
  refine ⟨R, hR_pos, ?_⟩
  intro r hr_in hr_dist
  have hr_pos : 0 < r := hr_in
  have hr_abs_lt : |r| < R := by simpa using hr_dist
  have hr_lt_R : r < R := by
    simpa [abs_of_pos hr_pos] using hr_abs_lt
  have hr_lt_r₀ : r < r₀ := lt_of_lt_of_le hr_lt_R (min_le_left _ _)
  have hr_lt_halfσ : r < σ / 2 := lt_of_lt_of_le hr_lt_R (min_le_right _ _)
  rcases hr₀ r hr_pos hr_lt_r₀ with ⟨z, hzS, hz_ge, hz_le⟩
  have hz_le' : z - x ≤ 2 * r := by
    nlinarith
  have hxz : x ≤ z := by linarith
  have hzx_nonneg : 0 ≤ z - x := by linarith
  have hz_abs_lt_σ : |z - x| < σ := by
    rw [abs_of_nonneg hzx_nonneg]
    linarith
  have hz_abs_lt_d : |z - x| < δd :=
    lt_of_lt_of_le hz_abs_lt_σ (min_le_left _ _)
  have hz_abs_lt_r : |z - x| < δr :=
    lt_of_lt_of_le hz_abs_lt_σ (min_le_right _ _)
  have hz_dx_lt_d : z - x < δd := by
    simpa [abs_of_nonneg hzx_nonneg] using hz_abs_lt_d
  have hz_rem := hδr z hzS hz_abs_lt_r
  have hz_rem' : |Statlib.StatFoundation.Convergence.populationCDF ν z -
      Statlib.StatFoundation.Convergence.populationCDF ν x -
      f * (z - x)| ≤ γ * (z - x) := by
    simpa [abs_of_nonneg hzx_nonneg] using hz_rem
  have h_lower :
      (f - γ) * (z - x) ≤
        Statlib.StatFoundation.Convergence.populationCDF ν z -
          Statlib.StatFoundation.Convergence.populationCDF ν x := by
    have hlow := (abs_le.mp hz_rem').1
    linarith
  have hM_nonneg : 0 ≤ f + γ := by linarith
  have hderiv : ∀ y ∈ MeasureTheory.Measure.support ν ∩ Set.Icc x z,
      ∃ d : ℝ, HasDerivWithinAt
          (Statlib.StatFoundation.Convergence.populationCDF ν) d
          (MeasureTheory.Measure.support ν) y ∧ d ≤ f + γ := by
    intro y hy
    have hyS : y ∈ MeasureTheory.Measure.support ν := hy.1
    have hyx_nonneg : 0 ≤ y - x := by linarith [hy.2.1]
    have hyx_le : y - x ≤ z - x := by linarith [hy.2.2]
    have hy_abs_lt_d : |y - x| < δd := by
      rw [abs_of_nonneg hyx_nonneg]
      exact lt_of_le_of_lt hyx_le hz_dx_lt_d
    have hy_info := hδd y hyS hy_abs_lt_d
    refine ⟨derivWithin
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) y, hy_info.1, ?_⟩
    have hy_bound := (abs_le.mp hy_info.2).2
    linarith
  have h_cdf := cdf_increment_le_density_times_support_measure_7439a080
    ν hF_cont x z hx_support hzS hxz (f + γ) hM_nonneg hderiv
  have h_union :
      (MeasureTheory.Measure.support ν ∩ Set.Icc x z) ∪
          (Set.Icc x z \ MeasureTheory.Measure.support ν) = Set.Icc x z := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff]
    tauto
  have h_disj : Disjoint
      (MeasureTheory.Measure.support ν ∩ Set.Icc x z)
      (Set.Icc x z \ MeasureTheory.Measure.support ν) := by
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    exact ht₂.2 ht₁.1
  have hB_meas : MeasurableSet
      (Set.Icc x z \ MeasureTheory.Measure.support ν) := by
    have hcomp : MeasurableSet (MeasureTheory.Measure.support ν)ᶜ :=
      (MeasureTheory.Measure.isOpen_compl_support (μ := ν)).measurableSet
    have hIcc : MeasurableSet (Set.Icc x z) := measurableSet_Icc
    simpa [Set.diff_eq] using hIcc.inter hcomp
  have hIcc_vol_lt_top : volume (Set.Icc x z) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hs1_sub :
      MeasureTheory.Measure.support ν ∩ Set.Icc x z ⊆ Set.Icc x z :=
    fun _ ht => ht.2
  have hs2_sub :
      Set.Icc x z \ MeasureTheory.Measure.support ν ⊆ Set.Icc x z :=
    fun _ ht => ht.1
  have hs1_ne_top :
      volume (MeasureTheory.Measure.support ν ∩ Set.Icc x z) ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hs1_sub)
      hIcc_vol_lt_top)
  have hs2_ne_top :
      volume (Set.Icc x z \ MeasureTheory.Measure.support ν) ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hs2_sub)
      hIcc_vol_lt_top)
  have hvol_sum :
      volume.real (MeasureTheory.Measure.support ν ∩ Set.Icc x z) +
          volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν) = z - x := by
    rw [← MeasureTheory.measureReal_union (μ := (volume : Measure ℝ))
      h_disj hB_meas hs1_ne_top hs2_ne_top]
    rw [h_union]
    exact Real.volume_real_Icc_of_le hxz
  have hvol_support :
      volume.real (MeasureTheory.Measure.support ν ∩ Set.Icc x z) =
        (z - x) -
          volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν) := by
    linarith
  have h_cdf' :
      Statlib.StatFoundation.Convergence.populationCDF ν z -
          Statlib.StatFoundation.Convergence.populationCDF ν x ≤
        (f + γ) *
          ((z - x) -
            volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν)) := by
    simpa [hvol_support] using h_cdf
  have h_gap_mul :
      (f + γ) *
          volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν) ≤
        (2 * γ) * (z - x) := by
    have hcmp := le_trans h_lower h_cdf'
    have h_exp :
        (f + γ) *
            ((z - x) -
              volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν)) =
          (f + γ) * (z - x) -
            (f + γ) *
              volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν) := by
      ring
    rw [h_exp] at hcmp
    linarith
  have hsubset :
      Set.Icc x (x + r) \ MeasureTheory.Measure.support ν ⊆
        Set.Icc x z \ MeasureTheory.Measure.support ν := by
    intro t ht
    exact ⟨(Set.Icc_subset_Icc (le_refl x) hz_ge) ht.1, ht.2⟩
  have hA_le_gap :
      volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) ≤
        volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν) :=
    MeasureTheory.measureReal_mono hsubset
  have h_A_mul :
      (f + γ) *
          volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) ≤
        4 * γ * r := by
    have h1 :
        (f + γ) *
            volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) ≤
          (f + γ) *
            volume.real (Set.Icc x z \ MeasureTheory.Measure.support ν) :=
      mul_le_mul_of_nonneg_left hA_le_gap (by linarith)
    have h2 : (2 * γ) * (z - x) ≤ (2 * γ) * (2 * r) :=
      mul_le_mul_of_nonneg_left hz_le' (by linarith)
    nlinarith [h1, h_gap_mul, h2]
  have h_mul_r :
      ((f + γ) *
          (volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) / r)) *
          r ≤ (4 * γ) * r := by
    have hrew :
        ((f + γ) *
            (volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) / r)) *
            r =
          (f + γ) *
            volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) := by
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
    rw [hrew]
    exact h_A_mul
  have hA_div_bound :
      (f + γ) *
          (volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) / r) ≤
        4 * γ :=
    le_of_mul_le_mul_right h_mul_r hr_pos
  have hratio_le :
      volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) / r ≤
        (4 * γ) / (f + γ) := by
    rw [le_div_iff₀ (by linarith : 0 < f + γ)]
    simpa [mul_comm] using hA_div_bound
  have hratio_le_eps : (4 * γ) / (f + γ) ≤ ε / 4 := by
    rw [div_le_iff₀ (by linarith : 0 < f + γ)]
    have h4γ : 4 * γ ≤ f * ε / 4 := by nlinarith [hγ_le_eps]
    have hγε_nonneg : 0 ≤ γ * ε / 4 := by positivity
    have hrhs : (ε / 4) * (f + γ) = f * ε / 4 + γ * ε / 4 := by ring
    nlinarith [h4γ, hγε_nonneg, hrhs]
  have hratio_lt_eps :
      volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) / r <
        ε := by
    have hle :
        volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) / r ≤
          ε / 4 := le_trans hratio_le hratio_le_eps
    nlinarith [hε]
  have hratio_nonneg :
      0 ≤ volume.real (Set.Icc x (x + r) \ MeasureTheory.Measure.support ν) / r :=
    div_nonneg MeasureTheory.measureReal_nonneg (le_of_lt hr_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
  exact hratio_lt_eps
  /- @proof-region region.target-node.session.50bd1b4de4abdc92 end -/

end Statlib.Imported

