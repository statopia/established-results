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
theorem derivative_exists_nonneg_bounded_on_shrunk_313a5bf3 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 2 ≤ m)
    (h_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h_smooth : ContDiffOn ℝ (m : ℕ)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))),
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ t : ℝ,
        t ∈ MeasureTheory.Measure.support ν ∩
          Set.Ioo (x - δ / 2) (x + δ / 2) →
        0 ≤ derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) t ∧
          |derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) t| ≤ M ∧
          DifferentiableWithinAt ℝ
            (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) t := by
  /- @proof-region region.target-node.session.bf83ab8e5b4e7f47 begin -/
  classical
  intro ν inst hF_cont x hx_support δ hδ m hm h_ord h_smooth
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let A : Set ℝ := S ∩ Set.Ioo (x - δ) (x + δ)
  let W : Set ℝ := S ∩ Set.Ioo (x - δ / 2) (x + δ / 2)
  let K : Set ℝ := S ∩ Set.Icc (x - δ / 2) (x + δ / 2)
  have hx_Ioo : x ∈ Set.Ioo (x - δ) (x + δ) := by
    constructor <;> linarith
  have hxA : x ∈ A := ⟨hx_support, hx_Ioo⟩
  have hW_subset_K : W ⊆ K := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    constructor <;> linarith [ht.2.1, ht.2.2]
  have hK_subset_A : K ⊆ A := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    constructor <;> linarith [ht.2.1, ht.2.2, hδ]
  have hxW : x ∈ W := by
    refine ⟨hx_support, ?_⟩
    constructor <;> linarith
  have hxK : x ∈ K := hW_subset_K hxW
  have hν_compl : ν Sᶜ = 0 := by
    simpa [S] using (MeasureTheory.Measure.measure_compl_support (μ := ν))
  have hF_unfold : ∀ y : ℝ,
      Statlib.StatFoundation.Convergence.populationCDF ν y =
        (ν (Set.Iic y)).toReal := by
    intro y
    rfl
  have hF_mono : Monotone (Statlib.StatFoundation.Convergence.populationCDF ν) :=
    Statlib.StatFoundation.Convergence.populationCDF_mono ν
  have hA_other : ∃ y ∈ A, y ≠ x := by
    by_contra h
    push_neg at h
    let U : Set ℝ := Set.Ioo (x - δ) (x + δ)
    have hU_pos : 0 < ν U := by
      have hxf : ∃ᶠ u in (nhds x).smallSets, 0 < ν u := by
        exact MeasureTheory.Measure.mem_support_iff.mp (by simpa [S] using hx_support)
      have hU_nhds : U ∈ nhds x := (isOpen_Ioo).mem_nhds hx_Ioo
      have hev : ∀ᶠ u in (nhds x).smallSets, u ⊆ U := by
        rw [Filter.eventually_smallSets]
        exact ⟨U, hU_nhds, fun t ht => ht⟩
      rcases (hxf.and_eventually hev).exists with ⟨u, hu0, hsub⟩
      exact lt_of_lt_of_le hu0 (measure_mono hsub)
    have hU_subset : U ⊆ Sᶜ ∪ {x} := by
      intro y hy
      by_cases hyS : y ∈ S
      · exact Or.inr (h y ⟨hyS, hy⟩)
      · exact Or.inl hyS
    have hScompl_disj : Disjoint Sᶜ ({x} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]
      simpa [S] using hx_support
    have hsing_meas : MeasurableSet ({x} : Set ℝ) := measurableSet_singleton x
    have hU_le : ν U ≤ ν ({x}) := by
      calc
        ν U ≤ ν (Sᶜ ∪ {x}) := measure_mono hU_subset
        _ = ν Sᶜ + ν {x} := MeasureTheory.measure_union hScompl_disj hsing_meas
        _ = ν {x} := by rw [hν_compl, zero_add]
    have hx_atom_pos : 0 < ν ({x}) := lt_of_lt_of_le hU_pos hU_le
    have hsing_ne_top : ν ({x}) ≠ ⊤ := by
      exact ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))
    let c : ℝ := (ν ({x})).toReal
    have hc_pos : 0 < c := by
      exact ENNReal.toReal_pos hx_atom_pos.ne' hsing_ne_top
    have hcont : ContinuousAt (Statlib.StatFoundation.Convergence.populationCDF ν) x :=
      hF_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨η, hηpos, hη⟩ := hcont (c / 2) (half_pos hc_pos)
    let y : ℝ := x - η / 2
    have hy_lt : y < x := by
      dsimp [y]
      linarith
    have hy_dist : dist y x < η := by
      rw [Real.dist_eq]
      have hyx : y - x = -(η / 2) := by dsimp [y]; ring
      rw [hyx, abs_neg, abs_of_pos (half_pos hηpos)]
      linarith
    have hclose : |Statlib.StatFoundation.Convergence.populationCDF ν y -
        Statlib.StatFoundation.Convergence.populationCDF ν x| < c / 2 := by
      have := hη hy_dist
      simpa [Real.dist_eq] using this
    have hdiff_lt :
        Statlib.StatFoundation.Convergence.populationCDF ν x -
          Statlib.StatFoundation.Convergence.populationCDF ν y < c / 2 := by
      have hy_le : Statlib.StatFoundation.Convergence.populationCDF ν y ≤
          Statlib.StatFoundation.Convergence.populationCDF ν x := hF_mono hy_lt.le
      rw [← abs_of_nonneg (sub_nonneg.mpr hy_le)]
      have hneg : Statlib.StatFoundation.Convergence.populationCDF ν x -
          Statlib.StatFoundation.Convergence.populationCDF ν y =
          -(Statlib.StatFoundation.Convergence.populationCDF ν y -
            Statlib.StatFoundation.Convergence.populationCDF ν x) := by ring
      rw [hneg, abs_neg]
      exact hclose
    have hIic_union_subset : Set.Iic y ∪ ({x} : Set ℝ) ⊆ Set.Iic x := by
      intro z hz
      rcases hz with hzy | hzx
      · exact le_trans (Set.mem_Iic.mp hzy) hy_lt.le
      · rw [Set.mem_singleton_iff.mp hzx]
        exact Set.mem_Iic.mpr (le_refl x)
    have hIic_disj : Disjoint (Set.Iic y) ({x} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]
      exact not_le.mpr hy_lt
    have hmeas_le : ν (Set.Iic y) + ν ({x}) ≤ ν (Set.Iic x) := by
      rw [← MeasureTheory.measure_union hIic_disj (measurableSet_singleton x)]
      exact measure_mono hIic_union_subset
    have hIicy_ne_top : ν (Set.Iic y) ≠ ⊤ := by
      exact ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))
    have hIicx_ne_top : ν (Set.Iic x) ≠ ⊤ := by
      exact ne_top_of_le_ne_top (by simp) (measure_mono (Set.subset_univ _))
    have hreal_le : (ν (Set.Iic y)).toReal + (ν ({x})).toReal ≤
        (ν (Set.Iic x)).toReal := by
      have htmp : (ν (Set.Iic y) + ν ({x})).toReal ≤ (ν (Set.Iic x)).toReal :=
        ENNReal.toReal_mono hIicx_ne_top hmeas_le
      rwa [ENNReal.toReal_add hIicy_ne_top hsing_ne_top] at htmp
    have hlow : c ≤ Statlib.StatFoundation.Convergence.populationCDF ν x -
        Statlib.StatFoundation.Convergence.populationCDF ν y := by
      dsimp [c]
      rw [hF_unfold x, hF_unfold y]
      linarith
    linarith
  obtain ⟨y0, hy0A, hy0_ne_x⟩ := hA_other
  have hAccA : ∀ t ∈ A, AccPt t (Filter.principal A) := by
    intro t ht
    rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff]
    intro U hU
    obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hU
    let r : ℝ := if t = x then y0 else x
    have hrA : r ∈ A := by
      by_cases ht_x : t = x
      · simp [r, ht_x, hy0A]
      · simp [r, ht_x, hxA]
    have hrt : r ≠ t := by
      by_cases ht_x : t = x
      · simp [r, ht_x, hy0_ne_x]
      · simp [r, ht_x, Ne.symm ht_x]
    obtain ⟨N, hN⟩ := exists_nat_gt (|r - t| / ε + 2)
    let den : ℝ := (N : ℝ) + 2
    have hden_pos : 0 < den := by
      dsimp [den]
      positivity
    have hden_ge1 : 1 ≤ den := by
      dsimp [den]
      have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    let z : ℝ := t + (r - t) / den
    have hz_dist : dist z t < ε := by
      rw [Real.dist_eq]
      have hz_sub : z - t = (r - t) / den := by
        dsimp [z]
        ring
      rw [hz_sub, abs_div, abs_of_pos hden_pos]
      have hNle : |r - t| / ε < den := by
        dsimp [den]
        linarith
      have hrt_lt : |r - t| < ε * den := by
        simpa [mul_comm] using (div_lt_iff₀ hεpos).mp hNle
      exact (div_lt_iff₀ hden_pos).mpr hrt_lt
    have hzU : z ∈ U := hball (Metric.mem_ball.mpr hz_dist)
    have hzA : z ∈ A := by
      by_cases htr : t ≤ r
      · have hsub : 0 ≤ r - t := sub_nonneg.mpr htr
        have hdiv_nonneg : 0 ≤ (r - t) / den := div_nonneg hsub hden_pos.le
        have hdiv_le : (r - t) / den ≤ r - t := by
          rw [div_le_iff₀ hden_pos]
          simpa using mul_le_mul_of_nonneg_left hden_ge1 hsub
        have htz : t ≤ z := by
          dsimp [z]
          linarith
        have hzr : z ≤ r := by
          dsimp [z]
          linarith
        exact h_ord.out ht hrA (Set.mem_Icc.mpr ⟨htz, hzr⟩)
      · have htr' : r ≤ t := le_of_not_ge htr
        have hsub : 0 ≤ t - r := sub_nonneg.mpr htr'
        have hdiv_nonneg : 0 ≤ (t - r) / den := div_nonneg hsub hden_pos.le
        have hdiv_le : (t - r) / den ≤ t - r := by
          rw [div_le_iff₀ hden_pos]
          simpa using mul_le_mul_of_nonneg_left hden_ge1 hsub
        have hrz : r ≤ z := by
          have hz_eq : z = t - (t - r) / den := by
            dsimp [z]
            ring
          rw [hz_eq]
          linarith
        have hzt : z ≤ t := by
          dsimp [z]
          have hle : (r - t) / den ≤ 0 := by
            have hrle : r - t ≤ 0 := sub_nonpos.mpr htr'
            exact div_nonpos_of_nonpos_of_nonneg hrle hden_pos.le
          linarith
        exact h_ord.out hrA ht (Set.mem_Icc.mpr ⟨hrz, hzt⟩)
    have hz_ne_t : z ≠ t := by
      intro hzt
      have hzero : z - t = 0 := sub_eq_zero.mpr hzt
      have hz_sub : z - t = (r - t) / den := by
        dsimp [z]
        ring
      rw [hz_sub] at hzero
      exact (div_ne_zero (sub_ne_zero.mpr hrt) hden_pos.ne') hzero
    refine ⟨z, hzU, ?_⟩
    refine ⟨hzA, ?_⟩
    simpa [Set.mem_singleton_iff] using hz_ne_t
  have hUniqueA : UniqueDiffOn ℝ A := by
    intro t ht
    exact uniqueDiffWithinAt_iff_accPt.mpr (hAccA t ht)
  have hm_one : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast (show 1 ≤ m by omega)
  have hderivA_cont : ContinuousOn (derivWithin
      (Statlib.StatFoundation.Convergence.populationCDF ν) A) A :=
    h_smooth.continuousOn_derivWithin hUniqueA hm_one
  have hSclosed : IsClosed S := by
    simpa [S] using (MeasureTheory.Measure.isClosed_support (μ := ν))
  have hK_compact : IsCompact K := by
    have h := (isCompact_Icc (a := x - δ / 2) (b := x + δ / 2)).inter_right hSclosed
    simpa [K, S, Set.inter_comm] using h
  have hcontK : ContinuousOn (derivWithin
      (Statlib.StatFoundation.Convergence.populationCDF ν) A) K :=
    hderivA_cont.mono hK_subset_A
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hcontK
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t htW
  have htW' : t ∈ W := htW
  have htK : t ∈ K := hW_subset_K htW'
  have htA : t ∈ A := hK_subset_A htK
  have htU : t ∈ Set.Ioo (x - δ) (x + δ) := by
    constructor <;> linarith [htW'.2.1, htW'.2.2, hδ]
  let U : Set ℝ := Set.Ioo (x - δ) (x + δ)
  have hU_nhds : U ∈ nhds t := (isOpen_Ioo).mem_nhds htU
  have hA_mem_nhdsWithin : A ∈ nhdsWithin t S := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨U, hU_nhds, ?_⟩
    rintro y ⟨hyU, hyS⟩
    exact ⟨hyS, hyU⟩
  have hUniqueS : UniqueDiffWithinAt ℝ S t :=
    UniqueDiffWithinAt.mono (hUniqueA t htA) (by intro y hy; exact hy.1)
  have hm_ne_zero : (m : WithTop ℕ∞) ≠ 0 := by
    have hm_pos : (0 : WithTop ℕ∞) < (m : WithTop ℕ∞) := by
      exact_mod_cast (show 0 < m by omega)
    exact ne_of_gt hm_pos
  have hdiffA : DifferentiableWithinAt ℝ
      (Statlib.StatFoundation.Convergence.populationCDF ν) A t :=
    (h_smooth.contDiffWithinAt htA).differentiableWithinAt hm_ne_zero
  have hdiffS : DifferentiableWithinAt ℝ
      (Statlib.StatFoundation.Convergence.populationCDF ν) S t :=
    hdiffA.mono_of_mem_nhdsWithin hA_mem_nhdsWithin
  have hderiv_eq : derivWithin
      (Statlib.StatFoundation.Convergence.populationCDF ν) S t =
      derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν) A t :=
    derivWithin_of_mem_nhdsWithin hA_mem_nhdsWithin hUniqueS hdiffA
  have habsA : |derivWithin
      (Statlib.StatFoundation.Convergence.populationCDF ν) A t| ≤ C := by
    have hbound := hC t htK
    simpa [Real.norm_eq_abs] using hbound
  have habsS : |derivWithin
      (Statlib.StatFoundation.Convergence.populationCDF ν) S t| ≤ max C 0 := by
    rw [hderiv_eq]
    exact le_trans habsA (le_max_left _ _)
  have hnonnegS : 0 ≤ derivWithin
      (Statlib.StatFoundation.Convergence.populationCDF ν) S t := by
    have hmonoOn : MonotoneOn
        (Statlib.StatFoundation.Convergence.populationCDF ν) S :=
      hF_mono.monotoneOn S
    exact hmonoOn.derivWithin_nonneg
  exact ⟨hnonnegS, habsS, hdiffS⟩
  /- @proof-region region.target-node.session.bf83ab8e5b4e7f47 end -/

end Statlib.Imported

