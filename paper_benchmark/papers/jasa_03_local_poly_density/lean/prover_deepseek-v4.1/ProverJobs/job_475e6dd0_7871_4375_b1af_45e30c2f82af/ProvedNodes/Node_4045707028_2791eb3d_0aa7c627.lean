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
theorem right_interval_endpoint_in_support_2791eb3d : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (f : ℝ) (hf_pos : 0 < f)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_right_acc : ∀ η : ℝ, 0 < η →
      ∃ y : ℝ, y ∈ MeasureTheory.Measure.support ν ∧ x < y ∧ y < x + η)
    (h_first_order : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ y : ℝ, y ∈ MeasureTheory.Measure.support ν → |y - x| < δ →
          |Statlib.StatFoundation.Convergence.populationCDF ν y -
              Statlib.StatFoundation.Convergence.populationCDF ν x -
              f * (y - x)| ≤ ε * |y - x|)
    (θ : ℝ) (hθ : 0 < θ),
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ z : ℝ, z ∈ MeasureTheory.Measure.support ν ∧
          x + r ≤ z ∧ z - x ≤ (1 + θ) * r := by
  /- @proof-region region.target-node.session.3ad78494fdc0736f begin -/
  intro ν hprob x hx_support f hf_pos hF_cont h_right_acc h_first_order θ hθ
  let ε : ℝ := f * θ / (4 + 2 * θ)
  have hden : 0 < 4 + 2 * θ := by nlinarith
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact div_pos (mul_pos hf_pos hθ) hden
  have hε_ineq : 2 * ε < θ * (f - ε) := by
    dsimp [ε]
    field_simp
    nlinarith [mul_pos hf_pos hθ, sq_nonneg θ]
  have hε_lt_f : ε < f := by
    by_contra h
    push_neg at h
    have hprod : θ * (f - ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr h)
    linarith
  have hfε_pos : 0 < f - ε := sub_pos.mpr hε_lt_f
  obtain ⟨δ, hδ_pos, hfirstδ⟩ := h_first_order ε hε_pos
  obtain ⟨y0, hy0S, hxy0, hy0xδ⟩ := h_right_acc δ hδ_pos
  let r0 : ℝ := y0 - x
  have hr0_pos : 0 < r0 := sub_pos.mpr hxy0
  refine ⟨r0, hr0_pos, ?_⟩
  intro r hr_pos hr_lt
  have hxr_lt_y0 : x + r < y0 := by
    dsimp [r0] at hr_lt
    linarith
  by_cases hxr : x + r ∈ MeasureTheory.Measure.support ν
  · refine ⟨x + r, hxr, le_rfl, ?_⟩
    nlinarith [mul_pos hθ hr_pos]
  · let S : Set ℝ := MeasureTheory.Measure.support ν
    let A : Set ℝ := S ∩ Set.Iic (x + r)
    let B : Set ℝ := S ∩ Set.Ici (x + r)
    have hA_closed : IsClosed A := by
      dsimp [A, S]
      exact MeasureTheory.Measure.isClosed_support.inter isClosed_Iic
    have hB_closed : IsClosed B := by
      dsimp [B, S]
      exact MeasureTheory.Measure.isClosed_support.inter isClosed_Ici
    have hA_nonempty : A.Nonempty :=
      ⟨x, hx_support, by simp only [Set.mem_Iic]; linarith⟩
    have hA_bdd : BddAbove A := ⟨x + r, fun y hy => hy.2⟩
    let a : ℝ := sSup A
    have haA : a ∈ A := by
      dsimp [a]
      exact hA_closed.csSup_mem hA_nonempty hA_bdd
    have haS : a ∈ S := haA.1
    have ha_le : a ≤ x + r := by
      dsimp [a]
      exact csSup_le hA_nonempty (fun y hy => hy.2)
    have ha_ne : a ≠ x + r := by
      intro h
      apply hxr
      rw [← h]
      exact haS
    have ha_lt : a < x + r := lt_of_le_of_ne ha_le ha_ne
    have ha_ge_x : x ≤ a := by
      dsimp [a]
      exact le_csSup hA_bdd ⟨hx_support, by simp only [Set.mem_Iic]; linarith⟩
    have hB_nonempty : B.Nonempty :=
      ⟨y0, hy0S, by simp only [Set.mem_Ici]; linarith⟩
    have hB_bdd : BddBelow B := ⟨x + r, fun y hy => hy.2⟩
    let b : ℝ := sInf B
    have hbB : b ∈ B := by
      dsimp [b]
      exact hB_closed.csInf_mem hB_nonempty hB_bdd
    have hbS : b ∈ S := hbB.1
    have hb_ge : x + r ≤ b := by
      dsimp [b]
      exact le_csInf hB_nonempty (fun y hy => hy.2)
    have hb_ne : b ≠ x + r := by
      intro h
      apply hxr
      rw [← h]
      exact hbS
    have hb_gt : x + r < b := lt_of_le_of_ne hb_ge (Ne.symm hb_ne)
    have hb_le_y0 : b ≤ y0 := by
      dsimp [b]
      exact csInf_le hB_bdd ⟨hy0S, by simp only [Set.mem_Ici]; linarith⟩
    have hIoo_subset : Set.Ioo a b ⊆ (MeasureTheory.Measure.support ν)ᶜ := by
      intro t ht
      simp only [Set.mem_compl_iff]
      intro htS
      by_cases htx : t ≤ x + r
      · have htA : t ∈ A := ⟨htS, htx⟩
        have hta : t ≤ a := le_csSup hA_bdd htA
        linarith [ht.1]
      · have hxrt : x + r < t := lt_of_not_ge htx
        have htB : t ∈ B := ⟨htS, by simp only [Set.mem_Ici]; linarith⟩
        have hbt : b ≤ t := csInf_le hB_bdd htB
        linarith [ht.2]
    have hIoo_null : ν (Set.Ioo a b) = 0 :=
      measure_mono_null hIoo_subset MeasureTheory.Measure.measure_compl_support
    let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
    have hF_contF : Continuous F := by
      dsimp [F]
      exact hF_cont
    have hcdf : ∀ t : ℝ, F t = (ν (Set.Iic t)).toReal := by
      intro t
      rfl
    have hab : a < b := lt_trans ha_lt hb_gt
    have hF_const : ∀ y ∈ Set.Ioo a b, F y = F a := by
      intro y hy
      have hIoc_subset : Set.Ioc a y ⊆ Set.Ioo a b := by
        intro t ht
        exact ⟨ht.1, lt_of_le_of_lt ht.2 hy.2⟩
      have hIoc_null : ν (Set.Ioc a y) = 0 :=
        measure_mono_null hIoc_subset hIoo_null
      have hset : Set.Iic y \ Set.Ioc a y = Set.Iic a := by
        ext t
        simp only [Set.mem_diff, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · intro ht
          have ht1 : t ≤ y := ht.1
          have ht2 : ¬ (a < t ∧ t ≤ y) := ht.2
          by_contra hta
          exact ht2 ⟨lt_of_not_ge hta, ht1⟩
        · intro hta
          refine ⟨le_trans hta (le_of_lt hy.1), ?_⟩
          rintro ⟨hat, _⟩
          exact not_lt_of_ge hta hat
      have hIic_eq : ν (Set.Iic y) = ν (Set.Iic a) := by
        rw [← measure_diff_null hIoc_null, hset]
      rw [hcdf y, hcdf a, hIic_eq]
    have hFaFb : F a = F b := by
      have hev : F =ᶠ[nhdsWithin b (Set.Iio b)] fun _ => F a := by
        filter_upwards [Ioo_mem_nhdsLT hab] with y hy
        exact hF_const y hy
      have h_tend_const : Filter.Tendsto F (nhdsWithin b (Set.Iio b)) (nhds (F a)) :=
        Filter.Tendsto.congr' hev.symm tendsto_const_nhds
      have h_tend_Fb : Filter.Tendsto F (nhdsWithin b (Set.Iio b)) (nhds (F b)) :=
        (hF_contF.tendsto b).mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique h_tend_const h_tend_Fb
    have ha_delta : |a - x| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha_ge_x)]
      linarith [ha_lt, hxr_lt_y0, hy0xδ]
    have hb_delta : |b - x| < δ := by
      have hbx_nonneg : 0 ≤ b - x := by linarith [hb_gt, hr_pos]
      rw [abs_of_nonneg hbx_nonneg]
      linarith [hb_le_y0, hy0xδ]
    have ha_est := hfirstδ a haS ha_delta
    have hb_est := hfirstδ b hbS hb_delta
    have ha_abs : |a - x| = a - x := abs_of_nonneg (sub_nonneg.mpr ha_ge_x)
    have hb_abs : |b - x| = b - x := by
      exact abs_of_nonneg (by linarith [hb_gt, hr_pos])
    rw [ha_abs] at ha_est
    rw [hb_abs] at hb_est
    have htri := abs_sub (F b - F x - f * (b - x)) (F a - F x - f * (a - x))
    have hlhs :
        |(F b - F x - f * (b - x)) - (F a - F x - f * (a - x))| = f * (b - a) := by
      rw [← hFaFb]
      have hnum : (F a - F x - f * (b - x)) - (F a - F x - f * (a - x)) =
          -(f * (b - a)) := by ring
      rw [hnum, abs_neg, abs_of_nonneg]
      exact mul_nonneg (le_of_lt hf_pos) (le_of_lt (sub_pos.mpr hab))
    have hmain_bound : f * (b - a) ≤ ε * (b - x) + ε * (a - x) := by
      rw [← hlhs]
      exact le_trans htri (add_le_add hb_est ha_est)
    have hbound2 : (f - ε) * (b - a) ≤ 2 * ε * (a - x) := by
      nlinarith [hmain_bound]
    have haxr : a - x < r := by linarith [ha_lt]
    have hmul1 : (f - ε) * (b - a) ≤ 2 * ε * (a - x) := hbound2
    have hmul2 : 2 * ε * (a - x) < 2 * ε * r := by
      exact mul_lt_mul_of_pos_left haxr (by linarith [hε_pos])
    have hmul3 : 2 * ε * r < θ * (f - ε) * r :=
      mul_lt_mul_of_pos_right hε_ineq hr_pos
    have hmul12 : (f - ε) * (b - a) < θ * (f - ε) * r :=
      lt_of_le_of_lt hmul1 (lt_trans hmul2 hmul3)
    have hmul12' : (f - ε) * (b - a) < (f - ε) * (θ * r) := by
      linarith
    have hba_lt : b - a < θ * r :=
      (mul_lt_mul_iff_of_pos_left hfε_pos).mp hmul12'
    have hz_lt : b - x < (1 + θ) * r := by
      nlinarith [hba_lt, haxr]
    exact ⟨b, hbS, hb_ge, le_of_lt hz_lt⟩
  /- @proof-region region.target-node.session.3ad78494fdc0736f end -/

end Statlib.Imported

