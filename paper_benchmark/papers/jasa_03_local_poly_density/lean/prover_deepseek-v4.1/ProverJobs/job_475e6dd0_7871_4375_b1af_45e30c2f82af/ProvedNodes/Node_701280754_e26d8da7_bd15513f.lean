import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1422229596_0d94180f_fec77d99
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3420828146_2cdef432_4927278c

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
theorem density_at_local_measurability_integrability_e26d8da7 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ))),
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ y : ℝ, y ∉ MeasureTheory.Measure.support ν → densityAt ν y = 0) ∧
      Measurable (Set.indicator (Set.Ioo (x - ρ) (x + ρ))
        (fun y : ℝ => ENNReal.ofReal (densityAt ν y))) ∧
      (∀ᵐ y ∂(volume : Measure ℝ),
        y ∈ Set.Ioo (x - ρ) (x + ρ) → 0 ≤ densityAt ν y) ∧
      (∫⁻ y in Set.Ioo (x - ρ) (x + ρ),
          ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) < ⊤ ∧
      IntegrableOn (densityAt ν) (Set.Ioo (x - ρ) (x + ρ)) (volume : Measure ℝ) := by
  /- @proof-region region.target-node.session.64e96a934d25dafa begin -/
  intro ν hprob p hp x hx_support hF_cont h_support_smooth
  rcases h_support_smooth with ⟨δ₀, hδ₀_pos, h_support_ord, h_smooth⟩
  rcases local_cdf_derivative_interval_mass_2cdef432 ν p hp x hx_support hF_cont
      δ₀ hδ₀_pos h_support_ord h_smooth with
    ⟨δ, hδ_pos, hδ_le, hreg, hcont, hinter⟩
  rcases local_interval_mass_all_support_positions_0d94180f ν p hp x hx_support hF_cont
      δ₀ hδ₀_pos h_support_ord h_smooth with
    ⟨ε, hε_pos, hatom, hmass⟩
  let ρ : ℝ := min δ ε / 2
  have hρ_pos : 0 < ρ := by
    unfold ρ
    exact half_pos (lt_min hδ_pos hε_pos)
  have hρ_le_δ : ρ ≤ δ := by
    unfold ρ
    have hmin : min δ ε ≤ δ := min_le_left _ _
    linarith
  have hρ_le_ε : ρ ≤ ε := by
    unfold ρ
    have hmin : min δ ε ≤ ε := min_le_right _ _
    linarith
  have hS_closed : IsClosed (MeasureTheory.Measure.support ν) :=
    MeasureTheory.Measure.isClosed_support
  have hzero : ∀ y : ℝ, y ∉ MeasureTheory.Measure.support ν → densityAt ν y = 0 := by
    intro y hy
    have hyc : y ∉ closure (MeasureTheory.Measure.support ν) := by
      intro hmem
      rw [hS_closed.closure_eq] at hmem
      exact hy hmem
    unfold densityAt
    rw [iteratedDerivWithin_one]
    exact derivWithin_zero_of_notMem_closure hyc
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let J : Set ℝ := Set.Ioo (x - ρ) (x + ρ)
  let B : Set ℝ := (S ∩ J) \ interior S
  have hρ_le_δ₀ : ρ ≤ δ₀ := le_trans hρ_le_δ hδ_le
  have hJ_sub_big : J ⊆ Set.Ioo (x - δ₀) (x + δ₀) := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxJ : x ∈ J := by
    exact ⟨by linarith, by linarith⟩
  have hSJ_ord : Set.OrdConnected (S ∩ J) := by
    rw [Set.ordConnected_def]
    intro a ha b hb c hc
    have ha' : a ∈ S ∩ Set.Ioo (x - δ₀) (x + δ₀) :=
      ⟨ha.1, hJ_sub_big ha.2⟩
    have hb' : b ∈ S ∩ Set.Ioo (x - δ₀) (x + δ₀) :=
      ⟨hb.1, hJ_sub_big hb.2⟩
    have hcS : c ∈ S := (Set.OrdConnected.out h_support_ord ha' hb' hc).1
    have hcJ : c ∈ J := by
      have haJ : x - ρ < a := ha.2.1
      have hbJ : b < x + ρ := hb.2.2
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    exact ⟨hcS, hcJ⟩
  have hinter_of_between : ∀ {u y v : ℝ}, u ∈ S ∩ J → v ∈ S ∩ J →
      u < y → y < v → y ∈ interior S := by
    intro u y v hu hv huy hyv
    have hsubIcc : Set.Icc u v ⊆ S ∩ J :=
      Set.OrdConnected.out hSJ_ord hu hv
    have hIoo_sub_S : Set.Ioo u v ⊆ S := by
      intro z hz
      exact (hsubIcc ⟨le_of_lt hz.1, le_of_lt hz.2⟩).1
    let r : ℝ := min (y - u) (v - y) / 2
    have hr_pos : 0 < r := by
      dsimp [r]
      exact half_pos (lt_min (by linarith) (by linarith))
    have hleft_lt : u < y - r := by
      dsimp [r]
      have hmin := min_le_left (y - u) (v - y)
      linarith
    have hright_gt : y + r < v := by
      dsimp [r]
      have hmin := min_le_right (y - u) (v - y)
      linarith
    have hball_sub : Set.Ioo (y - r) (y + r) ⊆ S := by
      intro z hz
      apply hIoo_sub_S
      exact ⟨by linarith [hz.1, hleft_lt], by linarith [hz.2, hright_gt]⟩
    have hball_sub_int : Set.Ioo (y - r) (y + r) ⊆ interior S :=
      interior_maximal hball_sub isOpen_Ioo
    exact hball_sub_int ⟨by linarith, by linarith⟩
  let B_below : Set ℝ := {y | y ∈ B ∧ y < x}
  let B_above : Set ℝ := {y | y ∈ B ∧ x < y}
  have hBbelow_sub : B_below.Subsingleton := by
    intro y hy z hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hyz | hzy
    · have hzint : z ∈ interior S :=
        hinter_of_between hy.1.1 ⟨hx_support, hxJ⟩ hyz hz.2
      exact hz.1.2 hzint
    · have hyint : y ∈ interior S :=
        hinter_of_between hz.1.1 ⟨hx_support, hxJ⟩ hzy hy.2
      exact hy.1.2 hyint
  have hBabove_sub : B_above.Subsingleton := by
    intro y hy z hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hyz | hzy
    · have hyint : y ∈ interior S :=
        hinter_of_between ⟨hx_support, hxJ⟩ hz.1.1 hy.2 hyz
      exact hy.1.2 hyint
    · have hzint : z ∈ interior S :=
        hinter_of_between ⟨hx_support, hxJ⟩ hy.1.1 hz.2 hzy
      exact hz.1.2 hzint
  have hB_sub : B ⊆ (B_below ∪ B_above) ∪ {x} := by
    intro y hy
    rcases lt_trichotomy y x with hyx | hyx | hyx
    · exact Or.inl (Or.inl ⟨hy, hyx⟩)
    · exact Or.inr (by simpa [hyx])
    · exact Or.inl (Or.inr ⟨hy, hyx⟩)
  have hB_finite : B.Finite := by
    have h1 : B_below.Finite := hBbelow_sub.finite
    have h2 : B_above.Finite := hBabove_sub.finite
    have h3 : ({x} : Set ℝ).Finite := Set.finite_singleton x
    exact ((h1.union h2).union h3).subset hB_sub
  have hJ_sub_δ : J ⊆ Set.Ioo (x - δ) (x + δ) := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hnonneg_off_B : ∀ y : ℝ, y ∈ J → y ∉ B → 0 ≤ densityAt ν y := by
    intro y hyJ hyB
    by_cases hyS : y ∈ S
    · have hyint : y ∈ interior S := by
        by_contra h
        exact hyB ⟨⟨hyS, hyJ⟩, h⟩
      have hyReg : y ∈ interior S ∩ Set.Ioo (x - δ) (x + δ) :=
        ⟨hyint, hJ_sub_δ hyJ⟩
      exact (hreg y hyReg).2.2
    · simp [hzero y hyS]
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ J → 0 ≤ densityAt ν y := by
    rw [MeasureTheory.ae_iff]
    have hsub : {y : ℝ | ¬ (y ∈ J → 0 ≤ densityAt ν y)} ⊆ B := by
      intro y hy
      have hy' : y ∈ J ∧ ¬ 0 ≤ densityAt ν y := _root_.not_imp.mp hy
      by_contra hyB
      exact hy'.2 (hnonneg_off_B y hy'.1 hyB)
    exact MeasureTheory.measure_mono_null hsub
      (hB_finite.measure_zero (volume : Measure ℝ))
  let g : ℝ → ENNReal := fun y => ENNReal.ofReal (densityAt ν y)
  let H : ℝ → ENNReal := J.indicator g
  let B' : Set ℝ := (B ∪ {x - ρ}) ∪ {x + ρ}
  have hB'_finite : B'.Finite := by
    have h1 : (B ∪ {x - ρ} : Set ℝ).Finite :=
      hB_finite.union (Set.finite_singleton (x - ρ))
    have h2 : ({x + ρ} : Set ℝ).Finite := Set.finite_singleton (x + ρ)
    exact h1.union h2
  have hH_cont : ContinuousOn H B'ᶜ := by
    intro y hy
    have hyB : y ∉ B := by
      intro h
      exact hy (by
        dsimp [B']
        exact Or.inl (Or.inl h))
    have hy_ne_left : y ≠ x - ρ := by
      intro h
      exact hy (by
        dsimp [B']
        exact Or.inl (Or.inr h))
    have hy_ne_right : y ≠ x + ρ := by
      intro h
      exact hy (by
        dsimp [B']
        exact Or.inr h)
    have hH_point : ContinuousAt H y := by
      by_cases hyJ : y ∈ J
      · have hdcont : ContinuousAt (densityAt ν) y := by
          by_cases hyS : y ∈ S
          · have hyint : y ∈ interior S := by
              by_contra h
              exact hyB ⟨⟨hyS, hyJ⟩, h⟩
            have hyU : y ∈ interior S ∩ Set.Ioo (x - δ) (x + δ) :=
              ⟨hyint, hJ_sub_δ hyJ⟩
            have hU_open : IsOpen (interior S ∩ Set.Ioo (x - δ) (x + δ)) :=
              isOpen_interior.inter isOpen_Ioo
            exact hcont.continuousAt (hU_open.mem_nhds hyU)
          · have hev0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds y] (densityAt ν) := by
              filter_upwards [hS_closed.isOpen_compl.mem_nhds hyS] with z hz
              exact (hzero z hz).symm
            exact continuousAt_const.congr hev0
        have hgcont : ContinuousAt g y :=
          ENNReal.continuous_ofReal.continuousAt.comp hdcont
        have hev : g =ᶠ[nhds y] H := by
          filter_upwards [isOpen_Ioo.mem_nhds hyJ] with z hz
          exact (Set.indicator_of_mem hz g).symm
        exact hgcont.congr hev
      · have hy_out : y < x - ρ ∨ x + ρ < y := by
          have hnot : ¬ (x - ρ < y ∧ y < x + ρ) := hyJ
          rcases not_and_or.mp hnot with hle | hge
          · exact Or.inl (lt_of_le_of_ne (le_of_not_gt hle) hy_ne_left)
          · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hge) hy_ne_right.symm)
        have hev0 : (fun _ : ℝ => (0 : ENNReal)) =ᶠ[nhds y] H := by
          rcases hy_out with hleft | hright
          · filter_upwards [isOpen_Iio.mem_nhds hleft] with z hz
            have hzlt : z < x - ρ := hz
            have hznotJ : z ∉ J := by
              intro hzJ
              linarith [hzlt, hzJ.1]
            simp [H, Set.indicator, hznotJ]
          · filter_upwards [isOpen_Ioi.mem_nhds hright] with z hz
            have hzgt : x + ρ < z := hz
            have hznotJ : z ∉ J := by
              intro hzJ
              linarith [hzgt, hzJ.2]
            simp [H, Set.indicator, hznotJ]
        exact continuousAt_const.congr hev0
    exact hH_point.continuousWithinAt
  have hH_meas : Measurable H := by
    have hrestrict_cont : Continuous (B'ᶜ.restrict H) :=
      continuousOn_iff_continuous_restrict.mp hH_cont
    exact measurable_of_measurable_on_compl_finite B' hB'_finite
      hrestrict_cont.measurable
  have hgap_bound : ∀ (a b : ℝ), a < b →
      Set.Ioo a b ⊆ J →
      (∀ y ∈ Set.Ioo a b, ContinuousAt (densityAt ν) y) →
      (∀ y ∈ Set.Ioo a b, 0 ≤ densityAt ν y) →
      (∫⁻ y in Set.Ioo a b,
          ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) ≤ 1 := by
    intro a b hab habJ hcontgap hnonneggap
    let l : ℕ → ℝ := fun n => a + 1 / ((n : ℝ) + 1)
    let r : ℕ → ℝ := fun n => b - 1 / ((n : ℝ) + 1)
    let K : ℕ → Set ℝ := fun n => Set.Ioc (l n) (r n)
    let Fn : ℕ → ℝ → ENNReal := fun n => (K n).indicator H
    have hrec_le : ∀ {n m : ℕ}, n ≤ m →
        1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      intro n m hnm
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hnm 1
    have hFn_mono : Monotone Fn := by
      intro n m hnm y
      by_cases hy : y ∈ K n
      · have hleft : l m ≤ l n := by
          dsimp [l]
          linarith [hrec_le hnm]
        have hright : r n ≤ r m := by
          dsimp [r]
          linarith [hrec_le hnm]
        have hyK : y ∈ K m := ⟨lt_of_le_of_lt hleft hy.1, le_trans hy.2 hright⟩
        dsimp [Fn]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hyK]
      · dsimp [Fn]
        simp [Set.indicator, hy]
    have hK_sub_Ioo : ∀ n, K n ⊆ Set.Ioo a b := by
      intro n z hz
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hlgt : a < l n := by dsimp [l]; linarith
      have hrlt : r n < b := by dsimp [r]; linarith
      exact ⟨lt_of_lt_of_le hlgt hz.1.le, lt_of_le_of_lt hz.2 hrlt⟩
    have hFn_meas : ∀ n, Measurable (Fn n) := by
      intro n
      exact hH_meas.indicator measurableSet_Ioc
    have hsup : (fun y : ℝ => ⨆ n, Fn n y) = (Set.Ioo a b).indicator g := by
      funext y
      by_cases hy : y ∈ Set.Ioo a b
      · have h_event : ∃ N : ℕ, ∀ n ≥ N, y ∈ K n := by
          have hd1 : 0 < y - a := sub_pos.mpr hy.1
          have hd2 : 0 < b - y := sub_pos.mpr hy.2
          let M : ℝ := max (1 / (y - a)) (1 / (b - y))
          rcases exists_nat_gt M with ⟨N, hNgt⟩
          refine ⟨N, ?_⟩
          intro n hNn
          have hNge : (N : ℝ) ≤ n := by exact_mod_cast hNn
          have hden : M < (n : ℝ) + 1 := by linarith
          have h1M : 1 / (y - a) < (n : ℝ) + 1 :=
            lt_of_le_of_lt (le_max_left _ _) hden
          have h2M : 1 / (b - y) < (n : ℝ) + 1 :=
            lt_of_le_of_lt (le_max_right _ _) hden
          have hden_pos : 0 < (n : ℝ) + 1 := by positivity
          have hsmall1 : 1 / ((n : ℝ) + 1) < y - a := by
            have hmul : 1 < ((n : ℝ) + 1) * (y - a) :=
              (div_lt_iff₀ hd1).mp h1M
            rw [div_lt_iff₀ hden_pos]
            simpa [mul_comm] using hmul
          have hsmall2 : 1 / ((n : ℝ) + 1) < b - y := by
            have hmul : 1 < ((n : ℝ) + 1) * (b - y) :=
              (div_lt_iff₀ hd2).mp h2M
            rw [div_lt_iff₀ hden_pos]
            simpa [mul_comm] using hmul
          refine ⟨?_, ?_⟩
          · dsimp [l]
            linarith
          · dsimp [r]
            linarith
        rcases h_event with ⟨N, hN⟩
        refine le_antisymm ?_ ?_
        · rw [Set.indicator_of_mem hy]
          refine iSup_le ?_
          intro n
          by_cases hyn : y ∈ K n
          · have hymem := hK_sub_Ioo n hyn
            have hyJ : y ∈ J := habJ hymem
            dsimp [Fn]
            rw [Set.indicator_of_mem hyn]
            have hHyd : H y = g y := by
              dsimp [H]
              exact Set.indicator_of_mem hyJ g
            rw [hHyd]
          · dsimp [Fn]
            simp [Set.indicator, hyn]
        · rw [Set.indicator_of_mem hy]
          have hNmem : Fn N y = g y := by
            have hyN : y ∈ K N := hN N le_rfl
            have hyJ : y ∈ J := habJ hy
            dsimp [Fn]
            rw [Set.indicator_of_mem hyN]
            dsimp [H]
            exact Set.indicator_of_mem hyJ g
          have hle : Fn N y ≤ ⨆ n, Fn n y := le_iSup (fun n => Fn n y) N
          simpa [hNmem] using hle
      · have hFn_zero : ∀ n, Fn n y = 0 := by
          intro n
          have hyK : y ∉ K n := fun h => hy (hK_sub_Ioo n h)
          dsimp [Fn]
          simp [Set.indicator, hyK]
        have hsup_zero : (⨆ n, Fn n y) = 0 := by simp [hFn_zero]
        rw [hsup_zero]
        simp [Set.indicator, hy]
    have hterm : ∀ n, (∫⁻ y, Fn n y ∂(volume : Measure ℝ)) ≤ 1 := by
      intro n
      by_cases hlr : l n < r n
      · let l0 : ℝ := l n
        let r0 : ℝ := r n
        have hpos_n : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have ha_l0 : a < l0 := by dsimp [l0, l]; linarith
        have hr0_b : r0 < b := by dsimp [r0, r]; linarith
        have hl0_r0 : l0 < r0 := hlr
        have hIoc_sub : Set.Ioc l0 r0 ⊆ Set.Ioo a b := by
          intro y hy
          exact ⟨by linarith [ha_l0, hy.1], by linarith [hr0_b, hy.2]⟩
        have hIcc_sub : Set.Icc l0 r0 ⊆ Set.Ioo a b := by
          intro y hy
          exact ⟨by linarith [ha_l0, hy.1], by linarith [hr0_b, hy.2]⟩
        have hcontIcc : ContinuousOn (densityAt ν) (Set.Icc l0 r0) := by
          intro y hy
          exact (hcontgap y (hIcc_sub hy)).continuousWithinAt
        have hIntIcc : IntegrableOn (densityAt ν) (Set.Icc l0 r0)
            (volume : Measure ℝ) :=
          hcontIcc.integrableOn_compact isCompact_Icc
        have hIntIoc : IntegrableOn (densityAt ν) (Set.Ioc l0 r0)
            (volume : Measure ℝ) :=
          hIntIcc.mono_set Set.Ioc_subset_Icc_self
        have hnonneg_ae : 0 ≤ᶠ[ae (volume.restrict (Set.Ioc l0 r0))]
            (densityAt ν) := by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with y hy
          exact hnonneggap y (hIoc_sub hy)
        have hFn_eq : Fn n = (Set.Ioc l0 r0).indicator g := by
          funext y
          by_cases hy : y ∈ Set.Ioc l0 r0
          · have hyK : y ∈ K n := by simpa [K, l0, r0] using hy
            have hyIoo : y ∈ Set.Ioo a b := hIoc_sub hy
            have hyJ : y ∈ J := habJ hyIoo
            dsimp [Fn]
            rw [Set.indicator_of_mem hyK, Set.indicator_of_mem hy]
            dsimp [H]
            exact Set.indicator_of_mem hyJ g
          · have hyK : y ∉ K n := by simpa [K, l0, r0] using hy
            dsimp [Fn]
            rw [Set.indicator_of_notMem hyK, Set.indicator_of_notMem hy]
        have hL_eq_set : (∫⁻ y, Fn n y ∂(volume : Measure ℝ)) =
            ∫⁻ y in Set.Ioc l0 r0,
              ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ) := by
          rw [hFn_eq, MeasureTheory.lintegral_indicator measurableSet_Ioc]
        have hS_ind_eq : S.indicator (densityAt ν) = densityAt ν := by
          funext y
          by_cases hyS : y ∈ S
          · simp [Set.indicator, hyS]
          · simp [Set.indicator, hyS, hzero y hyS]
        have hl0_Ioo : l0 ∈ Set.Ioo a b := ⟨ha_l0, by linarith⟩
        have hr0_Ioo : r0 ∈ Set.Ioo a b := ⟨by linarith, hr0_b⟩
        have hl0_J : l0 ∈ J := habJ hl0_Ioo
        have hr0_J : r0 ∈ J := habJ hr0_Ioo
        have hm0 := hmass l0 r0 (by linarith [hl0_J.1]) hl0_r0
          (by linarith [hr0_J.2])
        rw [hS_ind_eq] at hm0
        have hint_eq : (∫ y in l0..r0, densityAt ν y) =
            ∫ y, densityAt ν y ∂(volume.restrict (Set.Ioc l0 r0)) := by
          rw [intervalIntegral.integral_of_le hl0_r0.le]
        have hm_real : (ν (Set.Ioc l0 r0)).toReal =
            ∫ y, densityAt ν y ∂(volume.restrict (Set.Ioc l0 r0)) :=
          hm0.trans hint_eq
        have hm_le_one : (ν (Set.Ioc l0 r0)).toReal ≤ 1 := by
          have hmeas_le : ν (Set.Ioc l0 r0) ≤ (1 : ENNReal) := by
            have hle_univ := MeasureTheory.measure_mono
              (μ := ν) (Set.subset_univ (Set.Ioc l0 r0) : Set.Ioc l0 r0 ⊆ Set.univ)
            simpa using hle_univ
          have h1_ne_top : (1 : ENNReal) ≠ ⊤ := ENNReal.one_ne_top
          simpa using ENNReal.toReal_mono h1_ne_top hmeas_le
        have hconv :=
          Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.lintegral_toReal_eq_integral_of_nonneg
            hnonneg_ae hIntIoc
        have hL_toReal : (∫⁻ y, Fn n y ∂(volume : Measure ℝ)).toReal ≤ 1 := by
          rw [hL_eq_set]
          change (∫⁻ y, ENNReal.ofReal (densityAt ν y)
              ∂(volume.restrict (Set.Ioc l0 r0))).toReal ≤ 1
          rw [hconv, ← hm_real]
          exact hm_le_one
        have hL_ne_top : (∫⁻ y, Fn n y ∂(volume : Measure ℝ)) ≠ ⊤ := by
          have hL_lt : (∫⁻ y in Set.Ioc l0 r0,
              ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) < ⊤ :=
            (MeasureTheory.hasFiniteIntegral_iff_ofReal hnonneg_ae).mp
              hIntIoc.hasFiniteIntegral
          rw [hL_eq_set]
          exact ne_of_lt hL_lt
        apply (ENNReal.toReal_le_toReal hL_ne_top ENNReal.one_ne_top).mp
        simpa using hL_toReal
      · have hle : r n ≤ l n := le_of_not_gt hlr
        have hK_empty : K n = ∅ := by
          ext y
          constructor
          · rintro ⟨hy1, hy2⟩
            linarith
          · intro hy
            exact False.elim hy
        have hFn_zero : Fn n = 0 := by
          funext y
          simp [Fn, hK_empty]
        rw [hFn_zero]
        simp
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
    calc
      (∫⁻ y, (Set.Ioo a b).indicator g y ∂(volume : Measure ℝ))
          = (∫⁻ y, ⨆ n, Fn n y ∂(volume : Measure ℝ)) := by rw [hsup]
      _ = ⨆ n, (∫⁻ y, Fn n y ∂(volume : Measure ℝ)) :=
        MeasureTheory.lintegral_iSup hFn_meas hFn_mono
      _ ≤ 1 := iSup_le hterm
  have hcont_off_B : ∀ y : ℝ, y ∈ J → y ∉ B →
      ContinuousAt (densityAt ν) y := by
    intro y hyJ hyB
    by_cases hyS : y ∈ S
    · have hyint : y ∈ interior S := by
        by_contra h
        exact hyB ⟨⟨hyS, hyJ⟩, h⟩
      have hyU : y ∈ interior S ∩ Set.Ioo (x - δ) (x + δ) :=
        ⟨hyint, hJ_sub_δ hyJ⟩
      have hU_open : IsOpen (interior S ∩ Set.Ioo (x - δ) (x + δ)) :=
        isOpen_interior.inter isOpen_Ioo
      exact hcont.continuousAt (hU_open.mem_nhds hyU)
    · have hev0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds y] (densityAt ν) := by
        filter_upwards [hS_closed.isOpen_compl.mem_nhds hyS] with z hz
        exact (hzero z hz).symm
      exact continuousAt_const.congr hev0
  classical
  let a0 : ℝ := if h : B_below.Nonempty then Classical.choose h else x - ρ
  let b0 : ℝ := if h : B_above.Nonempty then Classical.choose h else x + ρ
  have ha0_lt_x : a0 < x := by
    dsimp [a0]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · linarith
  have hx_lt_b0 : x < b0 := by
    dsimp [b0]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · linarith
  have hlower_le_a0 : x - ρ ≤ a0 := by
    dsimp [a0]
    split_ifs with h
    · have hmem : Classical.choose h ∈ B ∧ Classical.choose h < x :=
        Classical.choose_spec h
      have hJmem : Classical.choose h ∈ J := hmem.1.1.2
      exact le_of_lt hJmem.1
    · exact le_rfl
  have hb0_le_upper : b0 ≤ x + ρ := by
    dsimp [b0]
    split_ifs with h
    · have hmem : Classical.choose h ∈ B ∧ x < Classical.choose h :=
        Classical.choose_spec h
      have hJmem : Classical.choose h ∈ J := hmem.1.1.2
      exact le_of_lt hJmem.2
    · exact le_rfl
  have hB_cover : B ⊆ ({a0} ∪ {x}) ∪ {b0} := by
    intro y hy
    rcases hB_sub hy with (hbelow | habove) | hxpt
    · have hne : B_below.Nonempty := ⟨y, hbelow⟩
      have hyeq : y = Classical.choose hne :=
        hBbelow_sub hbelow (Classical.choose_spec hne)
      have ha0eq : a0 = Classical.choose hne := by
        dsimp [a0]
        rw [dif_pos hne]
      left
      left
      exact Set.mem_singleton_iff.mpr (hyeq.trans ha0eq.symm)
    · have hne : B_above.Nonempty := ⟨y, habove⟩
      have hyeq : y = Classical.choose hne :=
        hBabove_sub habove (Classical.choose_spec hne)
      have hb0eq : b0 = Classical.choose hne := by
        dsimp [b0]
        rw [dif_pos hne]
      right
      exact Set.mem_singleton_iff.mpr (hyeq.trans hb0eq.symm)
    · left
      right
      exact hxpt
  have hnoB_of_ne : ∀ y : ℝ, y ≠ a0 → y ≠ x → y ≠ b0 → y ∉ B := by
    intro y hne_a hne_x hne_b hyB
    rcases hB_cover hyB with (ha_mem | hx_mem) | hb_mem
    · exact hne_a (Set.mem_singleton_iff.mp ha_mem)
    · exact hne_x (Set.mem_singleton_iff.mp hx_mem)
    · exact hne_b (Set.mem_singleton_iff.mp hb_mem)
  let I1 : Set ℝ := Set.Ioo (x - ρ) a0
  let I2 : Set ℝ := Set.Ioo a0 x
  let I3 : Set ℝ := Set.Ioo x b0
  let I4 : Set ℝ := Set.Ioo b0 (x + ρ)
  have hI1_subJ : I1 ⊆ J := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2, ha0_lt_x]⟩
  have hI2_subJ : I2 ⊆ J := by
    intro y hy
    exact ⟨by linarith [hy.1, hlower_le_a0], by linarith [hy.2, hρ_pos]⟩
  have hI3_subJ : I3 ⊆ J := by
    intro y hy
    exact ⟨by linarith [hy.1, hρ_pos], by linarith [hy.2, hb0_le_upper]⟩
  have hI4_subJ : I4 ⊆ J := by
    intro y hy
    exact ⟨by linarith [hy.1, hx_lt_b0], by linarith [hy.2]⟩
  have hI1_noB : ∀ y ∈ I1, y ∉ B := by
    intro y hy
    apply hnoB_of_ne y
    · intro h
      linarith [hy.2, h]
    · intro h
      linarith [hy.2, h, ha0_lt_x]
    · intro h
      linarith [hy.2, h, hx_lt_b0]
  have hI2_noB : ∀ y ∈ I2, y ∉ B := by
    intro y hy
    apply hnoB_of_ne y
    · intro h
      linarith [hy.1, h]
    · intro h
      linarith [hy.2, h]
    · intro h
      linarith [hy.2, h, hx_lt_b0]
  have hI3_noB : ∀ y ∈ I3, y ∉ B := by
    intro y hy
    apply hnoB_of_ne y
    · intro h
      linarith [hy.1, h, ha0_lt_x]
    · intro h
      linarith [hy.1, h]
    · intro h
      linarith [hy.2, h]
  have hI4_noB : ∀ y ∈ I4, y ∉ B := by
    intro y hy
    apply hnoB_of_ne y
    · intro h
      linarith [hy.1, h, ha0_lt_x]
    · intro h
      linarith [hy.1, h, hx_lt_b0]
    · intro h
      linarith [hy.1, h]
  have hI1_bound : (∫⁻ y in I1,
      ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) ≤ 1 := by
    by_cases hlt : x - ρ < a0
    · exact hgap_bound (x - ρ) a0 hlt hI1_subJ
        (fun y hy => hcont_off_B y (hI1_subJ hy) (hI1_noB y hy))
        (fun y hy => hnonneg_off_B y (hI1_subJ hy) (hI1_noB y hy))
    · have hempty : I1 = ∅ := by
        ext y
        constructor
        · intro hy
          linarith [hy.1, hy.2, le_of_not_gt hlt]
        · intro hy
          exact False.elim hy
      simp [hempty]
  have hI2_bound : (∫⁻ y in I2,
      ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) ≤ 1 :=
    hgap_bound a0 x ha0_lt_x hI2_subJ
      (fun y hy => hcont_off_B y (hI2_subJ hy) (hI2_noB y hy))
      (fun y hy => hnonneg_off_B y (hI2_subJ hy) (hI2_noB y hy))
  have hI3_bound : (∫⁻ y in I3,
      ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) ≤ 1 :=
    hgap_bound x b0 hx_lt_b0 hI3_subJ
      (fun y hy => hcont_off_B y (hI3_subJ hy) (hI3_noB y hy))
      (fun y hy => hnonneg_off_B y (hI3_subJ hy) (hI3_noB y hy))
  have hI4_bound : (∫⁻ y in I4,
      ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) ≤ 1 := by
    by_cases hlt : b0 < x + ρ
    · exact hgap_bound b0 (x + ρ) hlt hI4_subJ
        (fun y hy => hcont_off_B y (hI4_subJ hy) (hI4_noB y hy))
        (fun y hy => hnonneg_off_B y (hI4_subJ hy) (hI4_noB y hy))
    · have hempty : I4 = ∅ := by
        ext y
        constructor
        · intro hy
          linarith [hy.1, hy.2, le_of_not_gt hlt]
        · intro hy
          exact False.elim hy
      simp [hempty]
  let f1 : ℝ → ENNReal := I1.indicator H
  let f2 : ℝ → ENNReal := I2.indicator H
  let f3 : ℝ → ENNReal := I3.indicator H
  let f4 : ℝ → ENNReal := I4.indicator H
  have hf1_meas : Measurable f1 := by
    dsimp [f1]
    exact hH_meas.indicator measurableSet_Ioo
  have hf2_meas : Measurable f2 := by
    dsimp [f2]
    exact hH_meas.indicator measurableSet_Ioo
  have hf3_meas : Measurable f3 := by
    dsimp [f3]
    exact hH_meas.indicator measurableSet_Ioo
  have hf4_meas : Measurable f4 := by
    dsimp [f4]
    exact hH_meas.indicator measurableSet_Ioo
  have hf1_bound : (∫⁻ y, f1 y ∂(volume : Measure ℝ)) ≤ 1 := by
    dsimp [f1]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
    have heq : (∫⁻ y in I1, H y ∂(volume : Measure ℝ)) =
        (∫⁻ y in I1,
          ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
      dsimp [H]
      exact Set.indicator_of_mem (hI1_subJ hy) g
    rw [heq]
    exact hI1_bound
  have hf2_bound : (∫⁻ y, f2 y ∂(volume : Measure ℝ)) ≤ 1 := by
    dsimp [f2]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
    have heq : (∫⁻ y in I2, H y ∂(volume : Measure ℝ)) =
        (∫⁻ y in I2,
          ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
      dsimp [H]
      exact Set.indicator_of_mem (hI2_subJ hy) g
    rw [heq]
    exact hI2_bound
  have hf3_bound : (∫⁻ y, f3 y ∂(volume : Measure ℝ)) ≤ 1 := by
    dsimp [f3]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
    have heq : (∫⁻ y in I3, H y ∂(volume : Measure ℝ)) =
        (∫⁻ y in I3,
          ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
      dsimp [H]
      exact Set.indicator_of_mem (hI3_subJ hy) g
    rw [heq]
    exact hI3_bound
  have hf4_bound : (∫⁻ y, f4 y ∂(volume : Measure ℝ)) ≤ 1 := by
    dsimp [f4]
    rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
    have heq : (∫⁻ y in I4, H y ∂(volume : Measure ℝ)) =
        (∫⁻ y in I4,
          ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) := by
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
      dsimp [H]
      exact Set.indicator_of_mem (hI4_subJ hy) g
    rw [heq]
    exact hI4_bound
  let G : ℝ → ENNReal := fun y => ((f1 y + f2 y) + f3 y) + f4 y
  have hf12_meas : Measurable (fun y => f1 y + f2 y) :=
    hf1_meas.add hf2_meas
  have hf123_meas : Measurable (fun y => (f1 y + f2 y) + f3 y) :=
    hf12_meas.add hf3_meas
  have hG_meas : Measurable G := by
    dsimp [G]
    exact hf123_meas.add hf4_meas
  have ha0_mem_B' : a0 ∈ B' := by
    dsimp [a0]
    split_ifs with h
    · have hmem : Classical.choose h ∈ B := (Classical.choose_spec h).1
      dsimp [B']
      exact Or.inl (Or.inl hmem)
    · dsimp [B']
      exact Or.inl (Or.inr rfl)
  have hb0_mem_B' : b0 ∈ B' := by
    dsimp [b0]
    split_ifs with h
    · have hmem : Classical.choose h ∈ B := (Classical.choose_spec h).1
      dsimp [B']
      exact Or.inl (Or.inl hmem)
    · dsimp [B']
      exact Or.inr rfl
  let B'' : Set ℝ := B' ∪ {x}
  have hB''_finite : B''.Finite :=
    hB'_finite.union (Set.finite_singleton x)
  have hdom_ae : H ≤ᵐ[volume] G := by
    have hae_notB'' : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ B'' := by
      rw [MeasureTheory.ae_iff]
      have hset : {a : ℝ | ¬ a ∉ B''} = B'' := by
        ext a
        simp
      rw [hset]
      exact hB''_finite.measure_zero (volume : Measure ℝ)
    filter_upwards [hae_notB''] with y hy
    have hyB' : y ∉ B' := fun h => hy (by dsimp [B'']; exact Or.inl h)
    have hyx : y ≠ x := by
      intro h
      exact hy (by dsimp [B'']; exact Or.inr (Set.mem_singleton_iff.mpr h))
    have hya : y ≠ a0 := by
      intro h
      exact hyB' (by rw [h]; exact ha0_mem_B')
    have hyb : y ≠ b0 := by
      intro h
      exact hyB' (by rw [h]; exact hb0_mem_B')
    by_cases hyJ : y ∈ J
    · rw [show H y = g y by dsimp [H]; exact Set.indicator_of_mem hyJ g]
      rcases lt_trichotomy y a0 with hya_lt | hya_eq | ha0_y
      · have hyI1 : y ∈ I1 := ⟨hyJ.1, hya_lt⟩
        have hn2 : y ∉ I2 := by intro h; linarith [h.1, hya_lt]
        have hn3 : y ∉ I3 := by intro h; linarith [h.1, hya_lt, ha0_lt_x]
        have hn4 : y ∉ I4 := by
          intro h
          linarith [h.1, hya_lt, ha0_lt_x, hx_lt_b0]
        dsimp [G, f1, f2, f3, f4]
        rw [Set.indicator_of_mem hyI1 H, Set.indicator_of_notMem hn2 H,
          Set.indicator_of_notMem hn3 H, Set.indicator_of_notMem hn4 H]
        simp [show H y = g y by dsimp [H]; exact Set.indicator_of_mem hyJ g]
      · exact False.elim (hya hya_eq)
      · rcases lt_trichotomy y x with hyx_lt | hyx_eq | hx_y
        · have hyI2 : y ∈ I2 := ⟨ha0_y, hyx_lt⟩
          have hn1 : y ∉ I1 := by intro h; linarith [h.2, ha0_y]
          have hn3 : y ∉ I3 := by intro h; linarith [h.1, hyx_lt]
          have hn4 : y ∉ I4 := by
            intro h
            linarith [h.1, hyx_lt, hx_lt_b0]
          dsimp [G, f1, f2, f3, f4]
          rw [Set.indicator_of_notMem hn1 H, Set.indicator_of_mem hyI2 H,
            Set.indicator_of_notMem hn3 H, Set.indicator_of_notMem hn4 H]
          simp [show H y = g y by dsimp [H]; exact Set.indicator_of_mem hyJ g]
        · exact False.elim (hyx hyx_eq)
        · rcases lt_trichotomy y b0 with hyb_lt | hyb_eq | hb_y
          · have hyI3 : y ∈ I3 := ⟨hx_y, hyb_lt⟩
            have hn1 : y ∉ I1 := by
              intro h; linarith [h.2, ha0_lt_x, hx_y]
            have hn2 : y ∉ I2 := by intro h; linarith [h.2, hx_y]
            have hn4 : y ∉ I4 := by intro h; linarith [h.1, hyb_lt]
            dsimp [G, f1, f2, f3, f4]
            rw [Set.indicator_of_notMem hn1 H, Set.indicator_of_notMem hn2 H,
              Set.indicator_of_mem hyI3 H, Set.indicator_of_notMem hn4 H]
            simp [show H y = g y by dsimp [H]; exact Set.indicator_of_mem hyJ g]
          · exact False.elim (hyb hyb_eq)
          · have hyI4 : y ∈ I4 := ⟨hb_y, hyJ.2⟩
            have hn1 : y ∉ I1 := by
              intro h; linarith [h.2, ha0_lt_x, hx_lt_b0, hb_y]
            have hn2 : y ∉ I2 := by
              intro h; linarith [h.2, hx_lt_b0, hb_y]
            have hn3 : y ∉ I3 := by intro h; linarith [h.2, hb_y]
            dsimp [G, f1, f2, f3, f4]
            rw [Set.indicator_of_notMem hn1 H, Set.indicator_of_notMem hn2 H,
              Set.indicator_of_notMem hn3 H, Set.indicator_of_mem hyI4 H]
            simp [show H y = g y by dsimp [H]; exact Set.indicator_of_mem hyJ g]
    · dsimp [H]
      rw [Set.indicator_of_notMem hyJ]
      exact zero_le _
  have hG_bound : (∫⁻ y, G y ∂(volume : Measure ℝ)) ≤ 4 := by
    dsimp [G]
    rw [MeasureTheory.lintegral_add_left hf123_meas f4]
    rw [MeasureTheory.lintegral_add_left hf12_meas f3]
    rw [MeasureTheory.lintegral_add_left hf1_meas f2]
    have hle := add_le_add (add_le_add (add_le_add hf1_bound hf2_bound)
      hf3_bound) hf4_bound
    norm_num at hle
    simpa using hle
  have hH_bound : (∫⁻ y, H y ∂(volume : Measure ℝ)) ≤ 4 :=
    (MeasureTheory.lintegral_mono_ae hdom_ae).trans hG_bound
  have hJ_lint_le : (∫⁻ y in J,
      ENNReal.ofReal (densityAt ν y) ∂(volume : Measure ℝ)) ≤ 4 := by
    rw [← MeasureTheory.lintegral_indicator (s := J) measurableSet_Ioo]
    exact hH_bound
  let D : ℝ → ℝ := J.indicator (densityAt ν)
  have hD_cont : ContinuousOn D B'ᶜ := by
    intro y hy
    have hyB : y ∉ B := by
      intro h
      exact hy (by dsimp [B']; exact Or.inl (Or.inl h))
    have hy_ne_left : y ≠ x - ρ := by
      intro h
      exact hy (by dsimp [B']; exact Or.inl (Or.inr h))
    have hy_ne_right : y ≠ x + ρ := by
      intro h
      exact hy (by dsimp [B']; exact Or.inr h)
    have hD_point : ContinuousAt D y := by
      by_cases hyJ : y ∈ J
      · have hdc := hcont_off_B y hyJ hyB
        have hev : (densityAt ν) =ᶠ[nhds y] D := by
          filter_upwards [isOpen_Ioo.mem_nhds hyJ] with z hz
          dsimp [D]
          exact (Set.indicator_of_mem hz (densityAt ν)).symm
        exact hdc.congr hev
      · have hy_out : y < x - ρ ∨ x + ρ < y := by
          have hnot : ¬ (x - ρ < y ∧ y < x + ρ) := hyJ
          rcases not_and_or.mp hnot with hle | hge
          · exact Or.inl (lt_of_le_of_ne (le_of_not_gt hle) hy_ne_left)
          · exact Or.inr (lt_of_le_of_ne (le_of_not_gt hge) hy_ne_right.symm)
        have hev0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds y] D := by
          rcases hy_out with hleft | hright
          · filter_upwards [isOpen_Iio.mem_nhds hleft] with z hz
            have hzlt : z < x - ρ := hz
            have hznotJ : z ∉ J := by
              intro hzJ
              linarith [hzlt, hzJ.1]
            dsimp [D]
            rw [Set.indicator_of_notMem hznotJ]
          · filter_upwards [isOpen_Ioi.mem_nhds hright] with z hz
            have hzgt : x + ρ < z := hz
            have hznotJ : z ∉ J := by
              intro hzJ
              linarith [hzgt, hzJ.2]
            dsimp [D]
            rw [Set.indicator_of_notMem hznotJ]
        exact continuousAt_const.congr hev0
    exact hD_point.continuousWithinAt
  have hD_meas : Measurable D := by
    have hrestrict_cont : Continuous (B'ᶜ.restrict D) :=
      continuousOn_iff_continuous_restrict.mp hD_cont
    exact measurable_of_measurable_on_compl_finite B' hB'_finite
      hrestrict_cont.measurable
  refine ⟨ρ, hρ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact hzero
  · simpa [H, g, J] using hH_meas
  · exact hae
  · simpa [J, g] using lt_of_le_of_lt hJ_lint_le (by norm_num : (4 : ENNReal) < ⊤)
  · constructor
    · have hD_ae : AEStronglyMeasurable D (volume.restrict J) :=
        hD_meas.aestronglyMeasurable
      have hD_eq : D =ᶠ[ae (volume.restrict J)] (densityAt ν) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
        dsimp [D]
        exact Set.indicator_of_mem hy (densityAt ν)
      exact hD_ae.congr hD_eq
    · have hnonneg_ae_J : ∀ᵐ y ∂(volume.restrict J), 0 ≤ densityAt ν y :=
        (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr hae
      have hlint_fin :
          (∫⁻ y, ENNReal.ofReal (densityAt ν y)
            ∂(volume.restrict J)) < ⊤ := by
        simpa [J] using lt_of_le_of_lt hJ_lint_le
          (by norm_num : (4 : ENNReal) < ⊤)
      exact (MeasureTheory.hasFiniteIntegral_iff_ofReal hnonneg_ae_J).mpr hlint_fin
  /- @proof-region region.target-node.session.64e96a934d25dafa end -/

end Statlib.Imported

