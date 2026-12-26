import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1886611353_313a5bf3_a180b8e9
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_535114332_80d07bbc_e877d31b

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory
open Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem restrict_support_window_eq_with_density_deriv_16c1c4a3 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 2 ≤ m)
    (h_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h_smooth : ContDiffOn ℝ (m : ℕ)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))),
    Measure.restrict ν
        (MeasureTheory.Measure.support ν ∩
          Set.Ioo (x - δ / 2) (x + δ / 2)) =
      MeasureTheory.volume.withDensity
        (Set.indicator
          (MeasureTheory.Measure.support ν ∩
            Set.Ioo (x - δ / 2) (x + δ / 2))
          (fun t : ℝ =>
            ENNReal.ofReal
              (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) t))) := by
  /- @proof-region region.target-node.session.878100ae1a76c460 begin -/
  intro ν hprob hF_cont x hx_support δ hδ m hm h_ord h_smooth
  haveI := hprob
  obtain ⟨M, hM_nonneg, hM⟩ :=
    derivative_exists_nonneg_bounded_on_shrunk_313a5bf3 ν hF_cont x hx_support δ hδ m hm h_ord h_smooth
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let D : ℝ → ℝ := fun t : ℝ => derivWithin F S t
  let A : Set ℝ := S ∩ Set.Ioo (x - δ) (x + δ)
  let L : ℝ := x - δ / 2
  let U : ℝ := x + δ / 2
  let W : Set ℝ := S ∩ Set.Ioo L U
  have h_ordA : Set.OrdConnected A := by
    simpa [A, S] using h_ord
  have hF_eq : ∀ t : ℝ, F t = (ν (Set.Iic t)).toReal := by
    intro t
    rfl
  have h_compl_S : ν Sᶜ = 0 := by
    simpa [S] using MeasureTheory.Measure.measure_compl_support (μ := ν)
  have h_noAtoms : NoAtoms ν := by
    refine ⟨fun u => ?_⟩
    have hreal_bound : ∀ ε > 0, (ν {u}).toReal ≤ ε := by
      intro ε hε
      have ha_tend : Filter.Tendsto (fun n : ℕ => u - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 u) := by
        have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub hdiv
      have hFa_tend : Filter.Tendsto
          (fun n : ℕ => F (u - 1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 (F u)) :=
        hF_cont.continuousAt.tendsto.comp ha_tend
      rw [Metric.tendsto_atTop] at hFa_tend
      obtain ⟨N, hN⟩ := hFa_tend ε hε
      set a : ℝ := u - 1 / ((N : ℝ) + 1)
      have ha_lt : a < u := by
        have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
        dsimp [a]
        linarith
      have hsub : ({u} : Set ℝ) ⊆ Set.Ioc a u := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨ha_lt, le_rfl⟩
      have hle_enn : ν {u} ≤ ν (Set.Ioc a u) := measure_mono hsub
      have hle_real : (ν {u}).toReal ≤ (ν (Set.Ioc a u)).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν _) hle_enn
      have hIic_union : Set.Iic u = Set.Iic a ∪ Set.Ioc a u := by
        ext z
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hzu
          by_cases hza : z ≤ a
          · exact Or.inl hza
          · exact Or.inr ⟨lt_of_not_ge hza, hzu⟩
        · rintro (hza | ⟨haz, hzu⟩)
          · linarith
          · exact hzu
      have hdisj : Disjoint (Set.Iic a) (Set.Ioc a u) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact (not_lt_of_ge hz1) hz2.1
      have hmeasure_add : ν (Set.Iic u) = ν (Set.Iic a) + ν (Set.Ioc a u) := by
        rw [hIic_union]
        exact measure_union hdisj measurableSet_Ioc
      have hmeasure_add_real : (ν (Set.Iic u)).toReal =
          (ν (Set.Iic a)).toReal + (ν (Set.Ioc a u)).toReal := by
        rw [hmeasure_add, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
      have hdiff : (ν (Set.Ioc a u)).toReal = F u - F a := by
        have hu := hF_eq u
        have ha := hF_eq a
        linarith
      have habs := hN N le_rfl
      have hdist : F u - F a < ε := by
        have h1 : F u - F a ≤ |F a - F u| := by
          rw [abs_sub_comm]
          exact le_abs_self (F u - F a)
        have h2 : |F a - F u| < ε := by
          simpa [a, one_div, Real.dist_eq, abs_sub_comm] using habs
        linarith
      exact hle_real.trans (hdiff.symm ▸ hdist.le)
    have hzero_real : (ν {u}).toReal = 0 := by
      apply le_antisymm
      · apply le_of_forall_pos_le_add
        intro ε hε
        simpa using hreal_bound ε hε
      · exact ENNReal.toReal_nonneg
    have hne_top : ν {u} ≠ ⊤ := measure_ne_top ν _
    rcases (ENNReal.toReal_eq_zero_iff (ν {u})).mp hzero_real with h | h
    · exact h
    · exact (hne_top h).elim
  haveI : NoAtoms ν := h_noAtoms
  have h_nonisolated_A : ∀ t ∈ A, ∃ y ∈ A, y ≠ t := by
    intro t ht
    have htS : t ∈ S := ht.1
    have ht_win : t ∈ Set.Ioo (x - δ) (x + δ) := ht.2
    obtain ⟨r, hr, hball_sub⟩ :=
      Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht_win)
    have hball_pos : 0 < ν (Metric.ball t r) := by
      have hbasis := (Filter.HasBasis.mem_measureSupport (μ := ν)
        (Metric.nhds_basis_ball (x := t))).mp htS
      exact hbasis r hr
    by_contra h
    have hno : ∀ y, y ∈ A → y = t := by
      intro y hy
      by_contra hne
      exact h ⟨y, hy, hne⟩
    let U₀ : Set ℝ := Metric.ball t r \ {t}
    have hU_sub : U₀ ⊆ Sᶜ := by
      intro y hy
      have hyball : y ∈ Metric.ball t r := hy.1
      have hyne : y ≠ t := by simpa using hy.2
      have hywin : y ∈ Set.Ioo (x - δ) (x + δ) := hball_sub hyball
      intro hyS
      exact hyne (hno y ⟨hyS, hywin⟩)
    have hU_zero : ν U₀ = 0 := measure_mono_null hU_sub h_compl_S
    have hsingle_zero : ν {t} = 0 := MeasureTheory.NoAtoms.measure_singleton t
    have hball_sub_union : Metric.ball t r ⊆ U₀ ∪ {t} := by
      intro y hy
      by_cases hyt : y = t
      · exact Or.inr (by simpa using hyt)
      · exact Or.inl ⟨hy, by simpa using hyt⟩
    have hball_le : ν (Metric.ball t r) ≤ ν (U₀ ∪ {t}) := measure_mono hball_sub_union
    have h_union_zero : ν (U₀ ∪ {t}) = 0 := by
      have hle := measure_union_le (μ := ν) U₀ ({t} : Set ℝ)
      have : ν (U₀ ∪ {t}) ≤ 0 := by simpa [hU_zero, hsingle_zero] using hle
      exact le_antisymm this (zero_le _)
    have hball_zero : ν (Metric.ball t r) = 0 := by
      have := hball_le.trans_eq h_union_zero
      exact le_antisymm this (zero_le _)
    exact (ne_of_gt hball_pos) hball_zero
  have h_uniqueA : UniqueDiffOn ℝ A := by
    intro t ht
    obtain ⟨y, hyA, hyne⟩ := h_nonisolated_A t ht
    rcases lt_or_gt_of_ne hyne with hyt | hty
    · have hsub : Set.Icc y t ⊆ A := h_ordA.out hyA ht
      exact ((uniqueDiffOn_Icc hyt).uniqueDiffWithinAt (x := t) ⟨hyt.le, le_rfl⟩).mono hsub
    · have hsub : Set.Icc t y ⊆ A := h_ordA.out ht hyA
      exact ((uniqueDiffOn_Icc hty).uniqueDiffWithinAt (x := t) ⟨le_rfl, hty.le⟩).mono hsub
  have hW_sub_A : W ⊆ A := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    have htL := ht.2.1
    have htU := ht.2.2
    dsimp [L, U] at htL htU
    constructor <;> linarith
  have hD_eq : ∀ t ∈ W, D t = derivWithin F A t := by
    intro t ht
    have htA : t ∈ A := hW_sub_A ht
    have ht_window : t ∈ Set.Ioo (x - δ) (x + δ) := htA.2
    have h_event : S =ᶠ[nhds t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_window] with y hy
      dsimp [A]
      apply propext
      constructor
      · intro hS
        exact ⟨hS, hy⟩
      · intro h
        exact h.1
    exact derivWithin_congr_set (f := F) h_event
  have h_cont_derivA : ContinuousOn (derivWithin F A) A := by
    have h_smooth' : ContDiffOn ℝ (m : WithTop ℕ∞) F A := by
      simpa [F, A, S] using h_smooth
    have hm1 : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
      have hm1' : 1 ≤ m := by omega
      exact_mod_cast hm1'
    exact h_smooth'.continuousOn_derivWithin h_uniqueA hm1
  have hS_meas : MeasurableSet S := MeasureTheory.Measure.isClosed_support.measurableSet
  have hW_meas : MeasurableSet W := by
    simpa [W] using hS_meas.inter measurableSet_Ioo
  have h_cont_D_W : ContinuousOn D W :=
    (h_cont_derivA.mono hW_sub_A).congr (fun t ht => hD_eq t ht)
  let h : ℝ → ℝ := W.indicator D
  have hW_bound : ∀ t ∈ W, 0 ≤ D t ∧ |D t| ≤ M := by
    intro t ht
    have htmp := hM t (by simpa [W, S, L, U] using ht)
    constructor
    · simpa [D, F, S] using htmp.1
    · simpa [D, F, S] using htmp.2.1
  have h_nonneg : ∀ t : ℝ, 0 ≤ h t := by
    intro t
    by_cases ht : t ∈ W
    · rw [show h t = D t from Set.indicator_of_mem ht D]
      exact (hW_bound t ht).1
    · rw [show h t = 0 from Set.indicator_of_notMem ht D]
  have h_abs_bound : ∀ t : ℝ, |h t| ≤ M := by
    intro t
    by_cases ht : t ∈ W
    · rw [show h t = D t from Set.indicator_of_mem ht D]
      exact (hW_bound t ht).2
    · rw [show h t = 0 from Set.indicator_of_notMem ht D]
      simpa using hM_nonneg
  have h_aemeas_D_W : AEMeasurable D (volume.restrict W) :=
    h_cont_D_W.aemeasurable hW_meas
  have h_ind_aemeas : AEMeasurable h volume := by
    simpa [h] using
      (aemeasurable_indicator_iff (f := D) (μ := volume) hW_meas).mpr h_aemeas_D_W
  have h_ind_aestrong : AEStronglyMeasurable h volume :=
    h_ind_aemeas.aestronglyMeasurable
  apply MeasureTheory.Measure.ext_of_Ioc (μ := Measure.restrict ν W)
  intro a b hab
  have h_right :
      (MeasureTheory.volume.withDensity
        (Set.indicator W (fun t : ℝ => ENNReal.ofReal (D t)))) (Set.Ioc a b) =
        ENNReal.ofReal (∫ t in Set.Ioc a b, h t ∂volume) := by
    have h_aemeas_restrict : AEMeasurable h (volume.restrict (Set.Ioc a b)) :=
      h_ind_aemeas.mono_measure Measure.restrict_le_self
    have h_int_on : IntegrableOn h (Set.Ioc a b) volume := by
      refine IntegrableOn.of_bound (μ := volume) (s := Set.Ioc a b) (f := h)
        measure_Ioc_lt_top ?_ M ?_
      · exact h_aemeas_restrict.aestronglyMeasurable
      · filter_upwards with x
        simpa [Real.norm_eq_abs] using h_abs_bound x
    have h_nonneg_ae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc a b))] h :=
      Filter.Eventually.of_forall h_nonneg
    have hconv := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (μ := volume.restrict (Set.Ioc a b)) h_int_on h_nonneg_ae
    rw [MeasureTheory.withDensity_apply _ measurableSet_Ioc]
    have hfun : (fun t : ℝ =>
        (Set.indicator W (fun t : ℝ => ENNReal.ofReal (D t))) t) =
        fun t : ℝ => ENNReal.ofReal (h t) := by
      funext t
      by_cases ht : t ∈ W
      · simp [ht, h, Set.indicator_of_mem]
      · simp [ht, h, Set.indicator_of_notMem]
    simp_rw [hfun]
    exact hconv.symm
  rw [h_right, MeasureTheory.Measure.restrict_apply measurableSet_Ioc]
  let c : ℝ := max a L
  let d : ℝ := min b U
  by_cases hcd : c < d
  · have hsub1 : Set.Ioc a b ∩ W ⊆ Set.Ioc c d := by
      rintro t ⟨ht_ab, htW⟩
      have hta : a < t := ht_ab.1
      have htb : t ≤ b := ht_ab.2
      have htL : L < t := htW.2.1
      have htU : t < U := htW.2.2
      have hct : c < t := max_lt_iff.mpr ⟨hta, htL⟩
      have htd : t ≤ d := le_min_iff.mpr ⟨htb, htU.le⟩
      exact ⟨hct, htd⟩
    have hsub2 : Set.Ioc c d ⊆ (Set.Ioc a b ∩ W) ∪ (Sᶜ ∪ {U}) := by
      intro t ht
      have hct : c < t := ht.1
      have htd : t ≤ d := ht.2
      have hta : a < t := lt_of_le_of_lt (le_max_left a L) hct
      have htL : L < t := lt_of_le_of_lt (le_max_right a L) hct
      have htb : t ≤ b := le_trans htd (min_le_left b U)
      have htU : t ≤ U := le_trans htd (min_le_right b U)
      by_cases htS : t ∈ S
      · by_cases htUeq : t = U
        · exact Or.inr (Or.inr (by simpa [htUeq]))
        · have htW : t ∈ W := ⟨htS, htL, lt_of_le_of_ne htU htUeq⟩
          exact Or.inl ⟨⟨hta, htb⟩, htW⟩
      · exact Or.inr (Or.inl htS)
    have h_extra_zero : ν (Sᶜ ∪ {U}) = 0 := by
      have hle := measure_union_le (μ := ν) (Sᶜ) ({U} : Set ℝ)
      have hsingle : ν {U} = 0 := MeasureTheory.NoAtoms.measure_singleton U
      have : ν (Sᶜ ∪ {U}) ≤ 0 := by simpa [h_compl_S, hsingle] using hle
      exact le_antisymm this (zero_le _)
    have h_extra_zero' : ν (insert U Sᶜ) = 0 := by
      rw [Set.insert_eq, Set.union_comm]
      exact h_extra_zero
    have h_measure_left : ν (Set.Ioc a b ∩ W) = ν (Set.Ioc c d) := by
      apply le_antisymm
      · exact measure_mono hsub1
      · have hle1 : ν (Set.Ioc c d) ≤ ν ((Set.Ioc a b ∩ W) ∪ (Sᶜ ∪ {U})) :=
          measure_mono hsub2
        have hle2 : ν ((Set.Ioc a b ∩ W) ∪ (Sᶜ ∪ {U})) ≤
            ν (Set.Ioc a b ∩ W) + ν (Sᶜ ∪ {U}) :=
          measure_union_le (μ := ν) _ _
        have hle3 : ν (Set.Ioc c d) ≤ ν (Set.Ioc a b ∩ W) := by
          have := hle1.trans hle2
          simpa [h_extra_zero'] using this
        exact hle3
    have h_toReal_Ioc : (ν (Set.Ioc c d)).toReal = F d - F c := by
      have hIic_union : Set.Iic d = Set.Iic c ∪ Set.Ioc c d := by
        ext z
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hzd
          by_cases hzc : z ≤ c
          · exact Or.inl hzc
          · exact Or.inr ⟨lt_of_not_ge hzc, hzd⟩
        · rintro (hzc | ⟨hcz, hzd⟩)
          · linarith
          · exact hzd
      have hdisj : Disjoint (Set.Iic c) (Set.Ioc c d) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact (not_lt_of_ge hz1) hz2.1
      have hmeasure_add : ν (Set.Iic d) = ν (Set.Iic c) + ν (Set.Ioc c d) := by
        rw [hIic_union]
        exact measure_union hdisj measurableSet_Ioc
      have hreal_add : (ν (Set.Iic d)).toReal =
          (ν (Set.Iic c)).toReal + (ν (Set.Ioc c d)).toReal := by
        rw [hmeasure_add, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
      have hdF := hF_eq d
      have hcF := hF_eq c
      linarith
    have h_measure_ofReal : ν (Set.Ioc c d) = ENNReal.ofReal (F d - F c) := by
      rw [← h_toReal_Ioc]
      exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    have hc_window : c ∈ Set.Ioo (x - δ) (x + δ) := by
      have hL_pos : x - δ < L := by dsimp [L]; linarith
      have hc_ge_L : L ≤ c := le_max_right a L
      have hd_le_U : d ≤ U := min_le_right b U
      have hU_lt : U < x + δ := by dsimp [U]; linarith
      constructor <;> linarith
    have hd_window : d ∈ Set.Ioo (x - δ) (x + δ) := by
      have hL_pos : x - δ < L := by dsimp [L]; linarith
      have hc_ge_L : L ≤ c := le_max_right a L
      have hd_le_U : d ≤ U := min_le_right b U
      have hU_lt : U < x + δ := by dsimp [U]; linarith
      constructor <;> linarith
    have h_interval := interval_cdf_integral_deriv_within_support_80d07bbc
      ν hF_cont x hx_support δ hδ m hm h_ord h_smooth c d hc_window hd_window hcd
    have h_interval' : F d - F c = ∫ t in c..d, (S.indicator D) t := by
      simpa [F, S, D, Set.indicator] using h_interval
    have h_ae_gh : ∀ᵐ x : ℝ ∂volume,
        x ∈ Set.Ioc c d → (S.indicator D) x = h x := by
      have hneU : ∀ᵐ x : ℝ ∂volume, x ≠ U := by
        rw [MeasureTheory.ae_iff]
        simpa using Real.volume_singleton (a := U)
      filter_upwards [hneU] with x hxne hxIoc
      have hxL : L < x := lt_of_le_of_lt (le_max_right a L) hxIoc.1
      have hxleU : x ≤ U := le_trans hxIoc.2 (min_le_right b U)
      have hxU : x < U := lt_of_le_of_ne hxleU hxne
      by_cases hxS : x ∈ S
      · have hxW : x ∈ W := ⟨hxS, hxL, hxU⟩
        rw [Set.indicator_of_mem hxS D]
        exact (Set.indicator_of_mem hxW D).symm
      · rw [Set.indicator_of_notMem hxS D]
        have hxnotW : x ∉ W := by
          intro hxW
          exact hxS hxW.1
        exact (Set.indicator_of_notMem hxnotW D).symm
    have h_int_cd_gh :
        ∫ x in Set.Ioc c d, (S.indicator D) x ∂volume =
          ∫ x in Set.Ioc c d, h x ∂volume :=
      MeasureTheory.setIntegral_congr_ae (μ := volume) measurableSet_Ioc h_ae_gh
    have h_ind_eq :
        (Set.Ioc c d).indicator h = (Set.Ioc a b).indicator h := by
      funext x
      by_cases hxcd : x ∈ Set.Ioc c d
      · have hxab : x ∈ Set.Ioc a b := by
          have hxa : a < x := lt_of_le_of_lt (le_max_left a L) hxcd.1
          have hxb : x ≤ b := le_trans hxcd.2 (min_le_left b U)
          exact ⟨hxa, hxb⟩
        rw [Set.indicator_of_mem hxcd h, Set.indicator_of_mem hxab h]
      · have hzero_ab : (Set.Ioc a b).indicator h x = 0 := by
          by_cases hxab : x ∈ Set.Ioc a b
          · have hnotW : x ∉ W := by
              intro hxW
              have hxa : a < x := hxab.1
              have hxb : x ≤ b := hxab.2
              have hxL : L < x := hxW.2.1
              have hxU : x < U := hxW.2.2
              have hcx : c < x := max_lt_iff.mpr ⟨hxa, hxL⟩
              have hxd : x ≤ d := le_min_iff.mpr ⟨hxb, hxU.le⟩
              exact hxcd ⟨hcx, hxd⟩
            rw [Set.indicator_of_mem hxab h]
            rw [show h x = 0 from Set.indicator_of_notMem hnotW D]
          · exact Set.indicator_of_notMem hxab h
        rw [Set.indicator_of_notMem hxcd h, hzero_ab]
    have h_int_support :
        ∫ x in Set.Ioc c d, h x ∂volume =
          ∫ x in Set.Ioc a b, h x ∂volume := by
      calc
        ∫ x in Set.Ioc c d, h x ∂volume
            = ∫ x, (Set.Ioc c d).indicator h x ∂volume := by
                exact (MeasureTheory.integral_indicator measurableSet_Ioc).symm
        _ = ∫ x, (Set.Ioc a b).indicator h x ∂volume := by rw [h_ind_eq]
        _ = ∫ x in Set.Ioc a b, h x ∂volume :=
              MeasureTheory.integral_indicator measurableSet_Ioc
    have h_interval_set :
        F d - F c = ∫ t in Set.Ioc c d, (S.indicator D) t ∂volume := by
      rw [h_interval', intervalIntegral.integral_of_le hcd.le]
    have h_diff_eq_int :
        F d - F c = ∫ t in Set.Ioc a b, h t ∂volume := by
      rw [h_interval_set, h_int_cd_gh, h_int_support]
    rw [h_measure_left, h_measure_ofReal, h_diff_eq_int]
  · have h_h_zero : ∀ t ∈ Set.Ioc a b, h t = 0 := by
      intro t ht
      have hnotW : t ∉ W := by
        intro htW
        have hta : a < t := ht.1
        have htb : t ≤ b := ht.2
        have htL : L < t := htW.2.1
        have htU : t < U := htW.2.2
        have hct : c < t := max_lt_iff.mpr ⟨hta, htL⟩
        have htd : t ≤ d := le_min_iff.mpr ⟨htb, htU.le⟩
        exact hcd (lt_of_lt_of_le hct htd)
      rw [show h t = 0 from Set.indicator_of_notMem hnotW D]
    have h_inter_empty : Set.Ioc a b ∩ W = ∅ := by
      ext t
      constructor
      · rintro ⟨ht_ab, htW⟩
        have hta : a < t := ht_ab.1
        have htb : t ≤ b := ht_ab.2
        have htL : L < t := htW.2.1
        have htU : t < U := htW.2.2
        have hct : c < t := max_lt_iff.mpr ⟨hta, htL⟩
        have htd : t ≤ d := le_min_iff.mpr ⟨htb, htU.le⟩
        exact (hcd (lt_of_lt_of_le hct htd)).elim
      · simp
    have h_int_zero : ∫ t in Set.Ioc a b, h t ∂volume = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        (fun t ht => h_h_zero t ht)]
      simp
    rw [h_inter_empty, h_int_zero]
    simp
  /- @proof-region region.target-node.session.878100ae1a76c460 end -/

end Statlib.Imported

