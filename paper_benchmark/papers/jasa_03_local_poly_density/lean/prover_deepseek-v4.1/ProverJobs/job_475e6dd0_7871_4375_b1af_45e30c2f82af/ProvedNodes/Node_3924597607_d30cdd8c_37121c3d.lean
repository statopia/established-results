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
theorem cdf_increment_le_mul_volume_support_d30cdd8c : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (z x C : ℝ)
    (hzx : z < x)
    (hzS : z ∈ MeasureTheory.Measure.support ν)
    (hxS : x ∈ MeasureTheory.Measure.support ν)
    (hC : 0 < C)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_inc : ∀ u v : ℝ,
      u ∈ MeasureTheory.Measure.support ν →
      v ∈ MeasureTheory.Measure.support ν →
      z ≤ u → u < v → v ≤ x →
      Statlib.StatFoundation.Convergence.populationCDF ν v -
          Statlib.StatFoundation.Convergence.populationCDF ν u ≤
        C * (v - u)),
    Statlib.StatFoundation.Convergence.populationCDF ν x -
        Statlib.StatFoundation.Convergence.populationCDF ν z ≤
      C * (volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν)).toReal := by
  /- @proof-region region.target-node.session.2d0002236906d6aa begin -/
  intro ν hν z x C hzx hzS hxS hC hF_cont h_inc
  have hzx' : z ≤ x := le_of_lt hzx
  have hS_closed : IsClosed (MeasureTheory.Measure.support ν) :=
    MeasureTheory.Measure.isClosed_support
  have hS_compl_meas : ν (MeasureTheory.Measure.support ν)ᶜ = 0 :=
    MeasureTheory.Measure.measure_compl_support
  have hcdf_def : ∀ t : ℝ,
      Statlib.StatFoundation.Convergence.populationCDF ν t =
        (ν (Set.Iic t)).toReal := by
    intro t
    rfl
  let U : Set ℝ := Set.Ioo z x \ MeasureTheory.Measure.support ν
  have hU_open : IsOpen U :=
    isOpen_Ioo.inter MeasureTheory.Measure.isOpen_compl_support
  have hz_not_U : z ∉ U := by simp [U]
  have hx_not_U : x ∉ U := by simp [U]
  have uIcc_subset_union : ∀ a b c : ℝ,
      Set.uIcc a c ⊆ Set.uIcc a b ∪ Set.uIcc b c := by
    intro a b c t ht
    simp only [Set.mem_uIcc, Set.mem_union] at ht ⊢
    rcases ht with ⟨hat, htc⟩ | ⟨hct, hta⟩
    · by_cases htb : t ≤ b
      · exact Or.inl (Or.inl ⟨hat, htb⟩)
      · have hbt : b ≤ t := le_of_lt (lt_of_not_ge htb)
        exact Or.inr (Or.inl ⟨hbt, htc⟩)
    · by_cases htb : t ≤ b
      · exact Or.inr (Or.inr ⟨hct, htb⟩)
      · have hbt : b ≤ t := le_of_lt (lt_of_not_ge htb)
        exact Or.inl (Or.inr ⟨hbt, hta⟩)
  have ordComp_open : ∀ y ∈ U, IsOpen (U.ordConnectedComponent y) := by
    intro y hy
    rw [Metric.isOpen_iff]
    intro t ht
    have htU : t ∈ U := Set.ordConnectedComponent_subset ht
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hU_open t htU
    refine ⟨ε, hεpos, ?_⟩
    intro s hs
    have hts : Set.uIcc t s ⊆ U := by
      intro v hv
      apply hball
      rw [Metric.mem_ball]
      have hst_abs : |s - t| < ε := by
        simpa [Real.dist_eq] using Metric.mem_ball.mp hs
      have hs_bounds : t - ε < s ∧ s < t + ε := by
        have habs := abs_lt.mp hst_abs
        constructor <;> linarith
      rw [Real.dist_eq, abs_lt]
      rw [Set.mem_uIcc] at hv
      rcases hv with ⟨htv, hvs⟩ | ⟨hsv, hvt⟩
      · constructor <;> linarith [hs_bounds.1, hs_bounds.2]
      · constructor <;> linarith [hs_bounds.1, hs_bounds.2]
    apply (Set.mem_ordConnectedComponent).mpr
    intro v hv
    rcases uIcc_subset_union y t s hv with h1 | h2
    · exact Set.mem_ordConnectedComponent.mp ht h1
    · exact hts h2
  let ι := Set.range (Set.ordConnectedProj U)
  let rep : ι → ℝ := fun i => i.1
  let comp : ι → Set ℝ := fun i => U.ordConnectedComponent (rep i)
  have rep_mem_U : ∀ i : ι, rep i ∈ U := by
    intro i
    rcases i.2 with ⟨x, hxeq⟩
    dsimp [rep]
    rw [← hxeq]
    exact Set.ordConnectedComponent_subset
      (Set.ordConnectedProj_mem_ordConnectedComponent U x)
  have comp_subset_U : ∀ i : ι, comp i ⊆ U := by
    intro i
    exact Set.ordConnectedComponent_subset
  have comp_nonempty : ∀ i : ι, (comp i).Nonempty := by
    intro i
    refine ⟨rep i, ?_⟩
    apply Set.mem_ordConnectedComponent.mpr
    intro t ht
    have ht' : t = rep i := by
      simpa [Set.uIcc, Set.mem_Icc] using ht
    simpa [ht'] using rep_mem_U i
  have comp_open : ∀ i : ι, IsOpen (comp i) := by
    intro i
    exact ordComp_open (rep i) (rep_mem_U i)
  have proj_self_on_range : ∀ i : ι,
      Set.ordConnectedProj U (⟨rep i, rep_mem_U i⟩ : U) = rep i := by
    intro i
    rcases i.2 with ⟨xi, hxi⟩
    have hmem : rep i ∈ U.ordConnectedComponent (xi : ℝ) := by
      have hmem0 := Set.ordConnectedProj_mem_ordConnectedComponent U xi
      simpa [rep, hxi] using hmem0
    have hsub := Set.mem_ordConnectedComponent.mp hmem
    have hsub' : Set.uIcc (rep i) (xi : ℝ) ⊆ U := by
      simpa [Set.uIcc_comm] using hsub
    have hproj : U.ordConnectedProj (⟨rep i, rep_mem_U i⟩ : U) =
        U.ordConnectedProj xi :=
      (Set.ordConnectedProj_eq).mpr hsub'
    exact hproj.trans hxi
  have comp_disjoint : Pairwise (Function.onFun Disjoint comp) := by
    intro i j hij
    change Disjoint (comp i) (comp j)
    rw [Set.disjoint_iff]
    intro t ht
    have hti : t ∈ comp i := ht.1
    have htj : t ∈ comp j := ht.2
    have hri_t : Set.uIcc (rep i) t ⊆ U :=
      Set.mem_ordConnectedComponent.mp hti
    have hrj_t : Set.uIcc (rep j) t ⊆ U :=
      Set.mem_ordConnectedComponent.mp htj
    have hrirj : Set.uIcc (rep i) (rep j) ⊆ U := by
      intro v hv
      rcases uIcc_subset_union (rep i) t (rep j) hv with h1 | h2
      · exact hri_t h1
      · exact hrj_t (by simpa [Set.uIcc_comm] using h2)
    have hproj_eq : U.ordConnectedProj (⟨rep i, rep_mem_U i⟩ : U) =
        U.ordConnectedProj (⟨rep j, rep_mem_U j⟩ : U) :=
      (Set.ordConnectedProj_eq).mpr hrirj
    have hrep_eq : rep i = rep j := by
      calc
        rep i = U.ordConnectedProj (⟨rep i, rep_mem_U i⟩ : U) :=
          (proj_self_on_range i).symm
        _ = U.ordConnectedProj (⟨rep j, rep_mem_U j⟩ : U) := hproj_eq
        _ = rep j := proj_self_on_range j
    exact hij (Subtype.ext hrep_eq)
  haveI : Countable ι :=
    Pairwise.countable_of_isOpen_disjoint comp_disjoint comp_open comp_nonempty
  have comp_cover : ∀ t : ℝ, t ∈ U ↔ ∃ i : ι, t ∈ comp i := by
    intro t
    constructor
    · intro ht
      let x : U := ⟨t, ht⟩
      let i : ι := ⟨U.ordConnectedProj x, ⟨x, rfl⟩⟩
      refine ⟨i, ?_⟩
      exact Set.mem_ordConnectedComponent_ordConnectedProj U x
    · rintro ⟨i, hti⟩
      exact comp_subset_U i hti
  let a : ι → ℝ := fun i => sInf (comp i)
  let b : ι → ℝ := fun i => sSup (comp i)
  have comp_bddBelow : ∀ i : ι, BddBelow (comp i) := by
    intro i
    refine ⟨z, ?_⟩
    intro t ht
    exact le_of_lt (comp_subset_U i ht).1.1
  have comp_bddAbove : ∀ i : ι, BddAbove (comp i) := by
    intro i
    refine ⟨x, ?_⟩
    intro t ht
    exact le_of_lt (comp_subset_U i ht).1.2
  have comp_eq_Ioo : ∀ i : ι, comp i = Set.Ioo (a i) (b i) := by
    intro i
    ext t
    constructor
    · intro ht
      have ha_le : a i ≤ t := csInf_le (comp_bddBelow i) ht
      have ht_le_b : t ≤ b i := le_csSup (comp_bddAbove i) ht
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp (comp_open i) t ht
      have hminus : t - ε / 2 ∈ comp i := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        have hrewrite : t - ε / 2 - t = -(ε / 2) := by ring
        rw [hrewrite, abs_neg, abs_of_pos (by linarith)]
        linarith
      have hplus : t + ε / 2 ∈ comp i := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        have hrewrite : t + ε / 2 - t = ε / 2 := by ring
        rw [hrewrite, abs_of_pos (by linarith)]
        linarith
      have ha_lt : a i < t := by
        have hale := csInf_le (comp_bddBelow i) hminus
        linarith
      have hlt_b : t < b i := by
        have hleb := le_csSup (comp_bddAbove i) hplus
        linarith
      exact ⟨ha_lt, hlt_b⟩
    · intro ht
      rcases ht with ⟨hat, htb⟩
      have hne : (comp i).Nonempty := comp_nonempty i
      obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt hne hat
      obtain ⟨v, hv, htv⟩ := exists_lt_of_lt_csSup hne htb
      have hIcc_uv_subset_U : Set.Icc u v ⊆ U := by
        intro q hq
        have hq_uIcc : q ∈ Set.uIcc u v := Set.mem_uIcc.mpr (Or.inl hq)
        rcases uIcc_subset_union u (rep i) v hq_uIcc with h1 | h2
        · have h1' : q ∈ Set.uIcc (rep i) u := by
            simpa [Set.uIcc_comm] using h1
          exact Set.mem_ordConnectedComponent.mp hu h1'
        · exact Set.mem_ordConnectedComponent.mp hv h2
      apply Set.mem_ordConnectedComponent.mpr
      intro w hw
      rcases uIcc_subset_union (rep i) u t hw with h1 | h2
      · exact Set.mem_ordConnectedComponent.mp hu h1
      · have h2Icc : w ∈ Set.Icc u t := by
          simpa [Set.uIcc_of_le (le_of_lt hut)] using h2
        exact hIcc_uv_subset_U ⟨h2Icc.1, le_trans h2Icc.2 (le_of_lt htv)⟩
  have a_lt_b : ∀ i : ι, a i < b i := by
    intro i
    obtain ⟨u, hu⟩ := comp_nonempty i
    rw [comp_eq_Ioo i] at hu
    exact lt_trans hu.1 hu.2
  have z_le_a : ∀ i : ι, z ≤ a i := by
    intro i
    exact le_csInf (comp_nonempty i)
      (fun t ht => le_of_lt (comp_subset_U i ht).1.1)
  have b_le_x : ∀ i : ι, b i ≤ x := by
    intro i
    exact csSup_le (comp_nonempty i)
      (fun t ht => le_of_lt (comp_subset_U i ht).1.2)
  have a_not_U : ∀ i : ι, a i ∉ U := by
    intro i haU
    obtain ⟨j, haj⟩ := (comp_cover (a i)).mp haU
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp (comp_open j) (a i) haj
    let δ : ℝ := min ((b i - a i) / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (by linarith [a_lt_b i]) (by linarith)
    let t : ℝ := a i + δ
    have ht_a : a i < t := by dsimp [t]; linarith
    have hδ_le_b : δ ≤ (b i - a i) / 2 := min_le_left _ _
    have ht_b : t < b i := by dsimp [t]; linarith [a_lt_b i]
    have hδ_le_e : δ ≤ ε / 2 := min_le_right _ _
    have ht_ball : t ∈ Metric.ball (a i) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hrewrite : t - a i = δ := by dsimp [t]; ring
      rw [hrewrite, abs_of_pos hδpos]
      linarith
    have hti : t ∈ comp i := by
      rw [comp_eq_Ioo i]
      exact ⟨ht_a, ht_b⟩
    have htj : t ∈ comp j := hball ht_ball
    have hji : j = i := by
      by_contra hne
      have hd := comp_disjoint hne
      change Disjoint (comp j) (comp i) at hd
      have htinter : t ∈ comp j ∩ comp i := ⟨htj, hti⟩
      exact (Set.disjoint_iff.mp hd) htinter
    have hai_comp : a i ∈ comp i := by simpa [hji] using haj
    rw [comp_eq_Ioo i] at hai_comp
    exact (lt_irrefl (a i)) hai_comp.1
  have b_not_U : ∀ i : ι, b i ∉ U := by
    intro i hbU
    obtain ⟨j, hbj⟩ := (comp_cover (b i)).mp hbU
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp (comp_open j) (b i) hbj
    let δ : ℝ := min ((b i - a i) / 2) (ε / 2)
    have hδpos : 0 < δ := lt_min (by linarith [a_lt_b i]) (by linarith)
    let t : ℝ := b i - δ
    have ht_b : t < b i := by dsimp [t]; linarith
    have hδ_le_b : δ ≤ (b i - a i) / 2 := min_le_left _ _
    have ht_a : a i < t := by dsimp [t]; linarith [a_lt_b i]
    have hδ_le_e : δ ≤ ε / 2 := min_le_right _ _
    have ht_ball : t ∈ Metric.ball (b i) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hrewrite : t - b i = -δ := by dsimp [t]; ring
      rw [hrewrite, abs_neg, abs_of_pos hδpos]
      linarith
    have hti : t ∈ comp i := by
      rw [comp_eq_Ioo i]
      exact ⟨ht_a, ht_b⟩
    have htj : t ∈ comp j := hball ht_ball
    have hji : j = i := by
      by_contra hne
      have hd := comp_disjoint hne
      change Disjoint (comp j) (comp i) at hd
      have htinter : t ∈ comp j ∩ comp i := ⟨htj, hti⟩
      exact (Set.disjoint_iff.mp hd) htinter
    have hbi_comp : b i ∈ comp i := by simpa [hji] using hbj
    rw [comp_eq_Ioo i] at hbi_comp
    exact (lt_irrefl (b i)) hbi_comp.2
  have a_mem_S : ∀ i : ι, a i ∈ MeasureTheory.Measure.support ν := by
    intro i
    by_contra haS
    have haz_lt : z < a i := by
      rcases lt_or_eq_of_le (z_le_a i) with h | h
      · exact h
      · exfalso
        have : a i ∈ MeasureTheory.Measure.support ν := by simpa [h] using hzS
        exact haS this
    have hax_lt : a i < x := lt_of_lt_of_le (a_lt_b i) (b_le_x i)
    exact a_not_U i ⟨⟨haz_lt, hax_lt⟩, haS⟩
  have b_mem_S : ∀ i : ι, b i ∈ MeasureTheory.Measure.support ν := by
    intro i
    by_contra hbS
    have hbz_lt : z < b i := lt_of_le_of_lt (z_le_a i) (a_lt_b i)
    have hbx_lt : b i < x := by
      rcases lt_or_eq_of_le (b_le_x i) with h | h
      · exact h
      · exfalso
        have : b i ∈ MeasureTheory.Measure.support ν := by simpa [h] using hxS
        exact hbS this
    exact b_not_U i ⟨⟨hbz_lt, hbx_lt⟩, hbS⟩
  have comp_meas_zero : ∀ i : ι, ν (comp i) = 0 := by
    intro i
    have hsub : comp i ⊆ (MeasureTheory.Measure.support ν)ᶜ := by
      intro t ht
      exact (comp_subset_U i ht).2
    have hle : ν (comp i) ≤ ν (MeasureTheory.Measure.support ν)ᶜ :=
      measure_mono hsub
    have hle0 : ν (comp i) ≤ 0 := by simpa [hS_compl_meas] using hle
    exact le_antisymm hle0 (zero_le _)
  have hIic_eq_of_subset : ∀ (i : ι) {s t : ℝ}, s < t →
      Set.Ioc s t ⊆ comp i → ν (Set.Iic s) = ν (Set.Iic t) := by
    intro i s t hst hsub
    have hnull : ν (Set.Ioc s t) = 0 := by
      have hle : ν (Set.Ioc s t) ≤ ν (comp i) := measure_mono hsub
      have hle0 : ν (Set.Ioc s t) ≤ 0 := by simpa [comp_meas_zero i] using hle
      exact le_antisymm hle0 (zero_le _)
    have hdisj : Disjoint (Set.Iic s) (Set.Ioc s t) := by
      rw [Set.disjoint_iff]
      intro x hx
      rcases hx with ⟨hxs, hsx, _⟩
      exact (not_lt_of_ge hxs) hsx
    have hset : Set.Iic t = Set.Iic s ∪ Set.Ioc s t := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hxt
        by_cases hxs : x ≤ s
        · exact Or.inl hxs
        · exact Or.inr ⟨lt_of_not_ge hxs, hxt⟩
      · rintro (hxs | ⟨hsx, hxt⟩)
        · exact le_trans hxs (le_of_lt hst)
        · exact hxt
    have hcalc : ν (Set.Iic t) = ν (Set.Iic s) := by
      calc
        ν (Set.Iic t) = ν (Set.Iic s ∪ Set.Ioc s t) := by rw [hset]
        _ = ν (Set.Iic s) + ν (Set.Ioc s t) :=
          measure_union hdisj measurableSet_Ioc
        _ = ν (Set.Iic s) + 0 := by rw [hnull]
        _ = ν (Set.Iic s) := add_zero _
    exact hcalc.symm
  have F_const_on_Ioo : ∀ i : ι, ∀ t ∈ Set.Ioo (a i) (b i),
      Statlib.StatFoundation.Convergence.populationCDF ν t =
        Statlib.StatFoundation.Convergence.populationCDF ν ((a i + b i) / 2) := by
    intro i t ht
    let m : ℝ := (a i + b i) / 2
    have ham : a i < m := by dsimp [m]; linarith [ht.1, ht.2, a_lt_b i]
    have hmb : m < b i := by dsimp [m]; linarith [ht.1, ht.2, a_lt_b i]
    have hmeas : ν (Set.Iic t) = ν (Set.Iic m) := by
      rcases lt_trichotomy t m with htm | htm | hmt
      · apply hIic_eq_of_subset i htm
        intro x hx
        rw [comp_eq_Ioo i]
        exact ⟨lt_trans ht.1 hx.1, lt_of_le_of_lt hx.2 hmb⟩
      · subst htm
        rfl
      · apply (hIic_eq_of_subset i hmt ?_).symm
        intro x hx
        rw [comp_eq_Ioo i]
        exact ⟨lt_trans ham hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    rw [hcdf_def t, hcdf_def m, hmeas]
  have F_ab : ∀ i : ι,
      Statlib.StatFoundation.Convergence.populationCDF ν (a i) =
        Statlib.StatFoundation.Convergence.populationCDF ν (b i) := by
    intro i
    let m : ℝ := (a i + b i) / 2
    have ham : a i < m := by dsimp [m]; linarith [a_lt_b i]
    have hmb : m < b i := by dsimp [m]; linarith [a_lt_b i]
    have hmem_m : m ∈ Set.Ioo (a i) (b i) := ⟨ham, hmb⟩
    have hF_m : Statlib.StatFoundation.Convergence.populationCDF ν m =
        Statlib.StatFoundation.Convergence.populationCDF ν m := rfl
    let fb : Filter ℝ := nhdsWithin (b i) (Set.Iio (b i))
    let fa : Filter ℝ := nhdsWithin (a i) (Set.Ioi (a i))
    have hev_b : ∀ᶠ t in fb, t ∈ Set.Ioo (a i) (b i) := by
      have hgt : Set.Ioi (a i) ∈ nhds (b i) := Ioi_mem_nhds (a_lt_b i)
      have hgt' : Set.Ioi (a i) ∈ fb := nhdsWithin_le_nhds hgt
      have hlt' : Set.Iio (b i) ∈ fb := self_mem_nhdsWithin
      simpa [Set.Ioo] using Filter.inter_mem hgt' hlt'
    have heq_b : (fun t : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν t)
        =ᶠ[fb] (fun _ : ℝ =>
          Statlib.StatFoundation.Convergence.populationCDF ν m) := by
      filter_upwards [hev_b] with t ht
      exact F_const_on_Ioo i t ht
    have htend_b : Filter.Tendsto
        (fun t : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν t)
        fb
        (nhds (Statlib.StatFoundation.Convergence.populationCDF ν (b i))) := by
      dsimp [fb]
      exact (hF_cont.tendsto (b i)).mono_left nhdsWithin_le_nhds
    have htend_const_b : Filter.Tendsto
        (fun _ : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν m)
        fb
        (nhds (Statlib.StatFoundation.Convergence.populationCDF ν (b i))) :=
      Filter.Tendsto.congr' heq_b htend_b
    have hFb_eq : Statlib.StatFoundation.Convergence.populationCDF ν (b i) =
        Statlib.StatFoundation.Convergence.populationCDF ν m :=
      tendsto_nhds_unique htend_const_b tendsto_const_nhds
    have hev_a : ∀ᶠ t in fa, t ∈ Set.Ioo (a i) (b i) := by
      have hlt : Set.Iio (b i) ∈ nhds (a i) := Iio_mem_nhds (a_lt_b i)
      have hlt' : Set.Iio (b i) ∈ fa := nhdsWithin_le_nhds hlt
      have hgt' : Set.Ioi (a i) ∈ fa := self_mem_nhdsWithin
      simpa [Set.Ioo] using Filter.inter_mem hgt' hlt'
    have heq_a : (fun t : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν t)
        =ᶠ[fa] (fun _ : ℝ =>
          Statlib.StatFoundation.Convergence.populationCDF ν m) := by
      filter_upwards [hev_a] with t ht
      exact F_const_on_Ioo i t ht
    have htend_a : Filter.Tendsto
        (fun t : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν t)
        fa
        (nhds (Statlib.StatFoundation.Convergence.populationCDF ν (a i))) := by
      dsimp [fa]
      exact (hF_cont.tendsto (a i)).mono_left nhdsWithin_le_nhds
    have htend_const_a : Filter.Tendsto
        (fun _ : ℝ => Statlib.StatFoundation.Convergence.populationCDF ν m)
        fa
        (nhds (Statlib.StatFoundation.Convergence.populationCDF ν (a i))) :=
      Filter.Tendsto.congr' heq_a htend_a
    have hFa_eq : Statlib.StatFoundation.Convergence.populationCDF ν (a i) =
        Statlib.StatFoundation.Convergence.populationCDF ν m :=
      tendsto_nhds_unique htend_const_a tendsto_const_nhds
    exact hFa_eq.trans hFb_eq.symm
  have hU_union : U = ⋃ i : ι, comp i := by
    ext t
    rw [Set.mem_iUnion]
    exact comp_cover t
  have hU_vol : volume U = ∑' i : ι, ENNReal.ofReal (b i - a i) := by
    rw [hU_union]
    calc
      volume (⋃ i : ι, comp i) = ∑' i : ι, volume (comp i) :=
        measure_iUnion comp_disjoint (fun i => (comp_open i).measurableSet)
      _ = ∑' i : ι, ENNReal.ofReal (b i - a i) := by
        apply tsum_congr
        intro i
        rw [comp_eq_Ioo i, Real.volume_Ioo]
  have hslice_eq : Set.Icc z x ∩ MeasureTheory.Measure.support ν =
      Set.Icc z x \ U := by
    ext t
    constructor
    · intro ht
      refine ⟨ht.1, ?_⟩
      intro htU
      exact htU.2 ht.2
    · intro ht
      rcases ht with ⟨htIcc, htU⟩
      refine ⟨htIcc, ?_⟩
      by_contra htS
      have ht_ne_z : t ≠ z := by
        intro h
        apply htS
        simpa [h] using hzS
      have ht_ne_x : t ≠ x := by
        intro h
        apply htS
        simpa [h] using hxS
      have hz_lt : z < t := lt_of_le_of_ne htIcc.1 (Ne.symm ht_ne_z)
      have ht_lt_x : t < x := lt_of_le_of_ne htIcc.2 ht_ne_x
      exact htU ⟨⟨hz_lt, ht_lt_x⟩, htS⟩
  have hU_subset_Icc : U ⊆ Set.Icc z x := by
    intro t ht
    exact ⟨le_of_lt ht.1.1, le_of_lt ht.1.2⟩
  have hvolIcc_ne : volume (Set.Icc z x) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hU_ne_top : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top hvolIcc_ne (measure_mono hU_subset_Icc)
  have hslice_vol : volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν) =
      ENNReal.ofReal (x - z) - volume U := by
    rw [hslice_eq,
      measure_diff hU_subset_Icc hU_open.measurableSet.nullMeasurableSet hU_ne_top,
      Real.volume_Icc]
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  have F_ab' : ∀ i : ι, F (a i) = F (b i) := F_ab
  have finite_gap_bound_aux : ∀ n : ℕ, ∀ (E : Finset ι) (v : ℝ),
      E.card = n → v ∈ MeasureTheory.Measure.support ν → z ≤ v → v ≤ x →
      (∀ j ∈ E, z ≤ a j ∧ b j ≤ v) →
      F v - F z ≤ C * ((v - z) - ∑ j ∈ E, (b j - a j)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro E v hcard hv hvz hvx hgaps
      by_cases hE : E = ∅
      · subst E
        simp only [Finset.sum_empty]
        rcases lt_or_eq_of_le hvz with hlt | heq
        · simpa [F] using h_inc z v hzS hv le_rfl hlt hvx
        · subst v
          simp
      · have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
        obtain ⟨i, hiE, himax⟩ := Finset.exists_max_image E b hne
        let E' := E.erase i
        have hi_not_E' : i ∉ E' := Finset.notMem_erase i E
        have hE_insert : E = insert i E' := by
          dsimp [E']
          exact (Finset.insert_erase hiE).symm
        have hcard' : E'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hiE
        have hbj_le_ai : ∀ j ∈ E', b j ≤ a i := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjE : j ∈ E := (Finset.mem_erase.mp hj).2
          by_contra hle
          have haij_lt_bj : a i < b j := lt_of_not_ge hle
          have hbj_le_bi : b j ≤ b i := himax j hjE
          have haj_lt_bj : a j < b j := a_lt_b j
          have hm_lt_bj : max (a i) (a j) < b j := max_lt haij_lt_bj haj_lt_bj
          let t : ℝ := (max (a i) (a j) + b j) / 2
          have ht_gt_max : max (a i) (a j) < t := by dsimp [t]; linarith
          have ht_lt_bj : t < b j := by dsimp [t]; linarith
          have hti : t ∈ comp i := by
            rw [comp_eq_Ioo i]
            exact ⟨lt_of_le_of_lt (le_max_left _ _) ht_gt_max,
              lt_of_lt_of_le ht_lt_bj hbj_le_bi⟩
          have htj : t ∈ comp j := by
            rw [comp_eq_Ioo j]
            exact ⟨lt_of_le_of_lt (le_max_right _ _) ht_gt_max, ht_lt_bj⟩
          have hd := comp_disjoint hji
          change Disjoint (comp j) (comp i) at hd
          have htinter : t ∈ comp j ∩ comp i := ⟨htj, hti⟩
          exact (Set.disjoint_iff.mp hd) htinter
        have hleft := ih E'.card hcard' E' (a i) rfl (a_mem_S i) (z_le_a i)
          (le_of_lt (lt_of_lt_of_le (a_lt_b i) (b_le_x i)))
          (by
            intro j hj
            exact ⟨(hgaps j (Finset.mem_erase.mp hj).2).1, hbj_le_ai j hj⟩)
        have hsumE : ∑ j ∈ E, (b j - a j) =
            (b i - a i) + ∑ j ∈ E', (b j - a j) := by
          rw [hE_insert, Finset.sum_insert hi_not_E']
        have hbi_le_v : b i ≤ v := (hgaps i hiE).2
        rcases lt_or_eq_of_le hbi_le_v with hbi_lt_v | hbi_eq_v
        · have hright := h_inc (b i) v (b_mem_S i) hv
            (le_trans (z_le_a i) (le_of_lt (a_lt_b i))) hbi_lt_v hvx
          have hgap0 : F (b i) - F (a i) = 0 := sub_eq_zero.mpr (F_ab' i).symm
          have hdecomp : F v - F z =
              (F v - F (b i)) + (F (b i) - F (a i)) + (F (a i) - F z) := by
            ring
          have hbound : F v - F z ≤
              C * (v - b i) + C * ((a i - z) - ∑ j ∈ E', (b j - a j)) := by
            linarith
          have hRHS : C * (v - b i) + C * ((a i - z) - ∑ j ∈ E', (b j - a j)) =
              C * ((v - z) - ∑ j ∈ E, (b j - a j)) := by
            rw [hsumE]
            ring
          rw [hRHS] at hbound
          exact hbound
        · have hFv : F v = F (a i) := by
            rw [← hbi_eq_v]
            exact (F_ab' i).symm
          have hbound : F v - F z ≤ C * ((a i - z) - ∑ j ∈ E', (b j - a j)) := by
            simpa [hFv] using hleft
          have hinner : (a i - z) - ∑ j ∈ E', (b j - a j) =
              (v - z) - ∑ j ∈ E, (b j - a j) := by
            rw [hsumE, ← hbi_eq_v]
            ring
          rw [hinner] at hbound
          exact hbound
  have finite_gap_bound : ∀ E : Finset ι,
      F x - F z ≤ C * ((x - z) - ∑ i ∈ E, (b i - a i)) := by
    intro E
    exact finite_gap_bound_aux E.card E x rfl hxS hzx' le_rfl
      (fun j _ => ⟨z_le_a j, b_le_x j⟩)
  have hvol_iSup : volume U =
      ⨆ s : Finset ι, ∑ i ∈ s, ENNReal.ofReal (b i - a i) := by
    rw [hU_vol, ENNReal.tsum_eq_iSup_sum]
  have approx : ∀ δ : ℝ, 0 < δ →
      ∃ E : Finset ι, (volume U).toReal - δ ≤ ∑ i ∈ E, (b i - a i) := by
    intro δ hδ
    by_cases hsmall : (volume U).toReal ≤ δ
    · refine ⟨∅, ?_⟩
      simp
      linarith
    · have hpos : 0 < (volume U).toReal - δ := sub_pos.mpr (lt_of_not_ge hsmall)
      have hlt_en : ENNReal.ofReal ((volume U).toReal - δ) < volume U := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hU_ne_top]
        apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
        linarith
      have hlt_iSup : ENNReal.ofReal ((volume U).toReal - δ) <
          ⨆ s : Finset ι, ∑ i ∈ s, ENNReal.ofReal (b i - a i) := by
        rwa [← hvol_iSup]
      obtain ⟨E, hEgt⟩ := lt_iSup_iff.mp hlt_iSup
      have hsum_en : ∑ i ∈ E, ENNReal.ofReal (b i - a i) =
          ENNReal.ofReal (∑ i ∈ E, (b i - a i)) :=
        (ENNReal.ofReal_sum_of_nonneg
          (fun i _ => sub_nonneg.mpr (le_of_lt (a_lt_b i)))).symm
      rw [hsum_en] at hEgt
      have hreal : (volume U).toReal - δ < ∑ i ∈ E, (b i - a i) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hpos)).mp hEgt
      refine ⟨E, ?_⟩
      linarith
  have hU_le_Icc_vol : volume U ≤ ENNReal.ofReal (x - z) := by
    have hle : volume U ≤ volume (Set.Icc z x) := measure_mono hU_subset_Icc
    simpa [Real.volume_Icc] using hle
  have hslice_toReal :
      (volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν)).toReal =
        (x - z) - (volume U).toReal := by
    rw [hslice_vol]
    rw [ENNReal.toReal_sub_of_le hU_le_Icc_vol ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal (by linarith)]
  have hfinal_eps : ∀ ε : ℝ, 0 < ε →
      F x - F z ≤ C * (volume (Set.Icc z x ∩
        MeasureTheory.Measure.support ν)).toReal + ε := by
    intro ε hε
    have hδpos : 0 < ε / C := div_pos hε hC
    obtain ⟨E, hEapprox⟩ := approx (ε / C) hδpos
    have hfin := finite_gap_bound E
    have hsum_le : (x - z) - ∑ i ∈ E, (b i - a i) ≤
        (volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν)).toReal + ε / C := by
      rw [hslice_toReal]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hC)
    have hmul2 : C * ((volume (Set.Icc z x ∩
        MeasureTheory.Measure.support ν)).toReal + ε / C) =
        C * (volume (Set.Icc z x ∩ MeasureTheory.Measure.support ν)).toReal + ε := by
      field_simp [ne_of_gt hC]
    rw [hmul2] at hmul
    linarith
  change F x - F z ≤ C * (volume (Set.Icc z x ∩
    MeasureTheory.Measure.support ν)).toReal
  exact le_of_forall_pos_le_add hfinal_eps
  /- @proof-region region.target-node.session.2d0002236906d6aa end -/

end Statlib.Imported

