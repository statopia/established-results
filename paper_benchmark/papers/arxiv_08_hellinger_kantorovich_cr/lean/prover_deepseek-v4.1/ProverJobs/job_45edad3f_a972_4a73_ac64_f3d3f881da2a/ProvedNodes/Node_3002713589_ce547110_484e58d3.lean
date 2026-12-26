import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem inverse_cumulative_derivative_and_action_bound_ce547110 : ∀ (s t eta : ℝ) (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) (heta : 0 < eta)
    (h : ℝ → ℝ)
    (hh_meas : AEMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_nonneg : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h u)
    (hh_sq_int : Integrable (fun u : ℝ => (h u) ^ 2)
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (L : ℝ)
    (hL_def : L = ∫ u in s..t, (h u + eta))
    (hq_int : Integrable (fun u : ℝ => h u + eta)
      (volume.restrict (Set.Icc s t)))
    (hL_pos : 0 < L)
    (tau c : ℝ → ℝ)
    (htau0 : tau 0 = s)
    (htau1 : tau 1 = t)
    (htau_maps : tau '' Set.Icc (0 : ℝ) 1 = Set.Icc s t)
    (htau_cont : ContinuousOn tau (Set.Icc (0 : ℝ) 1))
    (htau_strict : ∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ r2 ∈ Set.Icc (0 : ℝ) 1,
      r1 < r2 → tau r1 < tau r2)
    (htau_lip : ∀ r1 ∈ Set.Icc (0 : ℝ) 1, ∀ r2 ∈ Set.Icc (0 : ℝ) 1,
      |tau r1 - tau r2| ≤ (L / eta) * |r1 - r2|)
    (hc_meas : AEMeasurable c (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hc_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      c r = L / (h (tau r) + eta) ∧ 0 ≤ h (tau r))
    (htau_null : ∀ N : Set ℝ, volume N = 0 →
      volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ tau r ∈ N} = 0)
    (hinv_cum : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (1 / L) * ∫ v in s..(tau r), (h v + eta) = r),
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt tau (c r) r) ∧
    (∫⁻ r, ENNReal.ofReal ((c r) ^ 2 * (h (tau r)) ^ 2)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (L * ∫ u in s..t, (h u) ^ 2 / (h u + eta))) ∧
    (∫⁻ r, ENNReal.ofReal ((c r) ^ 2 * (h (tau r)) ^ 2)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal (((∫ u in s..t, h u) + eta * (t - s)) *
        (∫ u in s..t, h u))) := by
  /- @proof-region region.target-node.session.1626bf555e7a896c begin -/
  intro s t eta hs0 hst ht1 heta h hh_meas hh_nonneg hh_sq_int L hL_def hq_int hL_pos tau c
    htau0 htau1 htau_maps htau_cont htau_strict htau_lip hc_meas hc_ae htau_null hinv_cum
  let q : ℝ → ℝ := fun u => h u + eta
  have hIcc_sub : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hs0 ht1
  have hq_integrable_uIcc : IntegrableOn q (Set.uIcc s t) volume := by
    simpa [q, MeasureTheory.IntegrableOn, Set.uIcc_of_le hst.le] using hq_int
  have hq_interval : IntervalIntegrable q volume s t := hq_integrable_uIcc.intervalIntegrable
  let Φ : ℝ → ℝ := fun u => (1 / L) * ∫ v in s..u, q v
  have hΦ_deriv_ae : ∀ᵐ u : ℝ ∂volume,
      u ∈ Set.Icc s t → HasDerivAt Φ ((1 / L) * q u) u := by
    filter_upwards [hq_interval.ae_hasDerivAt_integral] with u hu hmem
    have huI : u ∈ Set.uIcc s t := by simpa [Set.uIcc_of_le hst.le] using hmem
    have hsI : s ∈ Set.uIcc s t := by
      simp [hst.le]
    have hd := hu huI s hsI
    simpa [Φ, q, mul_comm] using hd.const_mul (1 / L)
  let NU : Set ℝ := {u : ℝ | u ∈ Set.Icc s t ∧
    ¬ (0 ≤ h u ∧ HasDerivAt Φ ((1 / L) * q u) u)}
  have hbad_nonneg : volume ({u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ 0 ≤ h u}) = 0 := by
    simpa [Set.inter_comm] using (MeasureTheory.ae_iff.mp hh_nonneg)
  have hbad_deriv : volume {u : ℝ |
      ¬ (u ∈ Set.Icc s t → HasDerivAt Φ ((1 / L) * q u) u)} = 0 :=
    MeasureTheory.ae_iff.mp hΦ_deriv_ae
  have hNU_sub : NU ⊆ ({u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ 0 ≤ h u} ∪
      {u : ℝ | ¬ (u ∈ Set.Icc s t → HasDerivAt Φ ((1 / L) * q u) u)}) := by
    intro u hu
    rcases hu with ⟨huI, hng⟩
    by_cases hneg : 0 ≤ h u
    · right
      exact fun hd => hng ⟨hneg, hd huI⟩
    · left
      exact ⟨hIcc_sub huI, hneg⟩
  have hNU_zero : volume NU = 0 :=
    measure_mono_null hNU_sub (measure_union_null hbad_nonneg hbad_deriv)
  have hev_tau_good : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), tau r ∉ NU := by
    rw [MeasureTheory.ae_iff]
    have hset : {r : ℝ | ¬ tau r ∉ NU} = {r : ℝ | tau r ∈ NU} := by
      ext r
      simp
    rw [hset]
    simpa [Set.inter_comm] using htau_null NU hNU_zero
  have hev_int : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), r ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : ({r : ℝ | r ∈ Set.Icc (0 : ℝ) 1} ∩ {r : ℝ | ¬ r ∈ Set.Ioo (0 : ℝ) 1}) =
        ({0, 1} : Set ℝ) := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioo,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, hnot⟩
        have hle : r ≤ 0 ∨ 1 ≤ r := by
          by_contra h
          push_neg at h
          exact hnot ⟨h.1, h.2⟩
        rcases hle with hle | hge
        · left; linarith
        · right; linarith
      · rintro (rfl | rfl)
        · exact ⟨⟨le_refl 0, by norm_num⟩, by norm_num⟩
        · exact ⟨⟨by norm_num, le_refl 1⟩, by norm_num⟩
    have h0 : volume ({0} : Set ℝ) = 0 := measure_singleton 0
    have h1 : volume ({1} : Set ℝ) = 0 := measure_singleton 1
    have h01 : volume ({0, 1} : Set ℝ) = 0 := by
      rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} by ext x; simp [or_comm]]
      exact measure_union_null h0 h1
    have hset2 : Set.Icc (0 : ℝ) 1 ∩ {r : ℝ | 0 < r → 1 ≤ r} = ({0, 1} : Set ℝ) := by
      simpa using hset
    have hIcc_bad_zero : volume (Set.Icc (0 : ℝ) 1 ∩ {r : ℝ | 0 < r → 1 ≤ r}) = 0 := by
      rw [hset2]
      exact h01
    simpa [Set.inter_comm] using hIcc_bad_zero
  have hderiv : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt tau (c r) r := by
    filter_upwards [hc_ae, hev_tau_good, hev_int] with r hcr hnot hrIoo
    have hrI : r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hrIoo.1, le_of_lt hrIoo.2⟩
    have htau_mem : tau r ∈ Set.Icc s t := by
      have : tau r ∈ tau '' Set.Icc (0 : ℝ) 1 := ⟨r, hrI, rfl⟩
      simpa [htau_maps] using this
    have hgood_u : 0 ≤ h (tau r) ∧ HasDerivAt Φ ((1 / L) * q (tau r)) (tau r) := by
      by_contra hng
      exact hnot ⟨htau_mem, hng⟩
    have hq_pos : 0 < q (tau r) := by
      dsimp [q]
      linarith [hcr.2, heta]
    have hf' : (1 / L) * q (tau r) ≠ 0 := by
      exact ne_of_gt (mul_pos (one_div_pos.mpr hL_pos) hq_pos)
    have hcont_at : ContinuousAt tau r :=
      htau_cont.continuousAt (Icc_mem_nhds hrIoo.1 hrIoo.2)
    have hef : ∀ᶠ y : ℝ in nhds r, Φ (tau y) = y := by
      refine Filter.Eventually.mono (Icc_mem_nhds hrIoo.1 hrIoo.2) ?_
      intro y hy
      simpa [Φ, q] using hinv_cum y hy
    have hd_inv : HasDerivAt tau (((1 / L) * q (tau r))⁻¹) r :=
      HasDerivAt.of_local_left_inverse hcont_at hgood_u.2 hf' hef
    have hqne : h (tau r) + eta ≠ 0 := by linarith [hcr.2, heta]
    have hd_inv' : HasDerivAt tau ((q (tau r))⁻¹ * L) r := by
      simpa using hd_inv
    have heq_inv : (q (tau r))⁻¹ * L = c r := by
      rw [hcr.1]
      dsimp [q]
      field_simp [hqne]
    simpa [heq_inv] using hd_inv'
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let Bderiv : Set ℝ := {r : ℝ | ¬ HasDerivAt tau (c r) r}
  have hBderiv_zero : μ0 Bderiv = 0 := MeasureTheory.ae_iff.mp hderiv
  let Nderiv : Set ℝ := toMeasurable μ0 Bderiv
  have hNderiv_meas : MeasurableSet Nderiv :=
    MeasureTheory.measurableSet_toMeasurable μ0 Bderiv
  have hNderiv_zero : μ0 Nderiv = 0 := by
    rw [MeasureTheory.measure_toMeasurable]
    exact hBderiv_zero
  have hBderiv_subset : Bderiv ⊆ Nderiv := subset_toMeasurable μ0 Bderiv
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 \ Nderiv
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff hNderiv_meas
  have hS_sub_Icc : S ⊆ Set.Icc (0 : ℝ) 1 := Set.diff_subset
  have hS_deriv : ∀ x ∈ S, HasDerivAt tau (c x) x := by
    intro x hx
    by_contra hnot
    exact hx.2 (hBderiv_subset hnot)
  have hS_derivWithin : ∀ x ∈ S, HasDerivWithinAt tau (c x) S x :=
    fun x hx => (hS_deriv x hx).hasDerivWithinAt
  have hS_mono : MonotoneOn tau S := by
    intro x hx y hy hxy
    rcases lt_or_eq_of_le hxy with hlt | heq
    · exact le_of_lt (htau_strict x (hS_sub_Icc hx) y (hS_sub_Icc hy) hlt)
    · exact le_of_eq (by rw [heq])
  have hIcc_diff_S_zero : volume (Set.Icc (0 : ℝ) 1 \ S) = 0 := by
    have hset : Set.Icc (0 : ℝ) 1 \ S = Set.Icc (0 : ℝ) 1 ∩ Nderiv := by
      ext x
      simp [S]
    rw [hset]
    simpa [μ0, Set.inter_comm] using hNderiv_zero
  have hS_ae_Icc : S =ᶠ[ae volume] Set.Icc (0 : ℝ) 1 := by
    apply MeasureTheory.ae_eq_set.mpr
    constructor
    · have hempty : S \ Set.Icc (0 : ℝ) 1 = ∅ := Set.diff_eq_empty.mpr hS_sub_Icc
      rw [hempty]
      simp
    · exact hIcc_diff_S_zero
  have hLip_bad : LipschitzOnWith (L / eta).toNNReal tau (Set.Icc (0 : ℝ) 1 \ S) := by
    refine LipschitzOnWith.of_dist_le' (K := L / eta) ?_
    intro x hx y hy
    simpa [Real.dist_eq] using htau_lip x hx.1 y hy.1
  have himage_Nbad_le : volume (tau '' (Set.Icc (0 : ℝ) 1 \ S)) ≤
      ((L / eta).toNNReal : ENNReal) * volume (Set.Icc (0 : ℝ) 1 \ S) := by
    have h := hLip_bad.hausdorffMeasure_image_le (d := (1 : ℝ)) (by norm_num)
    simpa [MeasureTheory.hausdorffMeasure_real] using h
  have himage_Nbad_zero : volume (tau '' (Set.Icc (0 : ℝ) 1 \ S)) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    simpa [hIcc_diff_S_zero] using himage_Nbad_le
  have himage_sub : tau '' S ⊆ tau '' Set.Icc (0 : ℝ) 1 :=
    Set.image_subset _ (by intro x hx; exact hx.1)
  have himage_diff_left_zero : volume ((tau '' S) \ (tau '' Set.Icc (0 : ℝ) 1)) = 0 := by
    have hempty : (tau '' S) \ (tau '' Set.Icc (0 : ℝ) 1) = ∅ :=
      Set.diff_eq_empty.mpr himage_sub
    rw [hempty]
    simp
  have himage_diff_right_zero : volume ((tau '' Set.Icc (0 : ℝ) 1) \ (tau '' S)) = 0 := by
    refine measure_mono_null ?_ himage_Nbad_zero
    rintro y ⟨⟨x, hx, rfl⟩, hnotS⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro hxS
    exact hnotS ⟨x, hxS, rfl⟩
  have himage_ae_S_Icc : (tau '' S) =ᶠ[ae volume] (tau '' Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.ae_eq_set.mpr ⟨himage_diff_left_zero, himage_diff_right_zero⟩
  have himage_ae_target : (tau '' S) =ᶠ[ae volume] Set.Icc s t := by
    simpa [htau_maps] using himage_ae_S_Icc
  have h_nonneg_st : ∀ᵐ u ∂(volume.restrict (Set.Icc s t)), 0 ≤ h u := by
    rw [MeasureTheory.ae_iff]
    have hbad_st : volume (Set.Icc s t ∩ {u : ℝ | ¬ 0 ≤ h u}) = 0 := by
      refine measure_mono_null ?_ hbad_nonneg
      intro u hu
      exact ⟨hIcc_sub hu.1, hu.2⟩
    simpa [Set.inter_comm] using hbad_st
  have hsq_st : Integrable (fun u : ℝ => (h u) ^ 2)
      (volume.restrict (Set.Icc s t)) :=
    MeasureTheory.IntegrableOn.mono_set hh_sq_int hIcc_sub
  have hq_aesm : AEStronglyMeasurable (fun u : ℝ => h u + eta)
      (volume.restrict (Set.Icc s t)) := hq_int.aestronglyMeasurable
  have hsq_aesm : AEStronglyMeasurable (fun u : ℝ => (h u) ^ 2)
      (volume.restrict (Set.Icc s t)) := hsq_st.aestronglyMeasurable
  let F : ℝ → ℝ := fun u => L * ((h u) ^ 2 / (h u + eta))
  have hsq_aem : AEMeasurable (fun u : ℝ => (h u) ^ 2)
      (volume.restrict (Set.Icc s t)) :=
    aestronglyMeasurable_iff_aemeasurable.mp hsq_aesm
  have hq_aem : AEMeasurable (fun u : ℝ => h u + eta)
      (volume.restrict (Set.Icc s t)) :=
    aestronglyMeasurable_iff_aemeasurable.mp hq_aesm
  have hF_aesm : AEStronglyMeasurable F
      (volume.restrict (Set.Icc s t)) := by
    dsimp [F]
    exact ((hsq_aem.div hq_aem).const_mul L).aestronglyMeasurable
  have hF_nonneg_st : ∀ᵐ u ∂(volume.restrict (Set.Icc s t)), 0 ≤ F u := by
    filter_upwards [h_nonneg_st] with u hu
    dsimp [F]
    exact mul_nonneg hL_pos.le
      (div_nonneg (sq_nonneg (h u)) (by linarith [hu, heta]))
  have hF_bound_ae : ∀ᵐ u ∂(volume.restrict (Set.Icc s t)),
      ‖F u‖ ≤ (L / eta) * (h u) ^ 2 := by
    filter_upwards [h_nonneg_st] with u hu
    have hFu_nonneg : 0 ≤ F u := by
      dsimp [F]
      exact mul_nonneg hL_pos.le
        (div_nonneg (sq_nonneg (h u)) (by linarith [hu, heta]))
    rw [Real.norm_eq_abs, abs_of_nonneg hFu_nonneg]
    dsimp [F]
    have hdiv : (h u) ^ 2 / (h u + eta) ≤ (h u) ^ 2 / eta := by
      gcongr
      linarith [hu, heta]
    calc
      L * ((h u) ^ 2 / (h u + eta)) ≤ L * ((h u) ^ 2 / eta) :=
        mul_le_mul_of_nonneg_left hdiv hL_pos.le
      _ = (L / eta) * (h u) ^ 2 := by
        field_simp [heta.ne'] <;> ring
  have hscaled_sq_int : Integrable (fun u : ℝ => (L / eta) * (h u) ^ 2)
      (volume.restrict (Set.Icc s t)) := hsq_st.const_mul (L / eta)
  have hF_int : Integrable F (volume.restrict (Set.Icc s t)) :=
    hscaled_sq_int.mono' hF_aesm hF_bound_ae
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      hS_meas hS_derivWithin hS_mono (fun u => ENNReal.ofReal (F u))
  have hc_on_S : ∀ᵐ x ∂volume, x ∈ S →
      c x = L / (h (tau x) + eta) ∧ 0 ≤ h (tau x) := by
    rw [MeasureTheory.ae_iff]
    have hbadc : volume (Set.Icc (0 : ℝ) 1 ∩
        {x : ℝ | ¬ (c x = L / (h (tau x) + eta) ∧ 0 ≤ h (tau x))}) = 0 := by
      simpa [μ0, Set.inter_comm] using (MeasureTheory.ae_iff.mp hc_ae)
    refine measure_mono_null ?_ hbadc
    intro x hx
    have hxS : x ∈ S := by
      by_contra hnot
      exact hx (fun hin => (hnot hin).elim)
    have hnp : ¬ (c x = L / (h (tau x) + eta) ∧ 0 ≤ h (tau x)) :=
      fun hp => hx (fun _ => hp)
    exact ⟨hS_sub_Icc hxS, hnp⟩
  have hRHS_eq : (∫⁻ x in S, ENNReal.ofReal (c x) * ENNReal.ofReal (F (tau x))) =
      ∫⁻ x in S, ENNReal.ofReal ((c x) ^ 2 * (h (tau x)) ^ 2) := by
    refine MeasureTheory.setLIntegral_congr_fun_ae hS_meas ?_
    filter_upwards [hc_on_S] with x hxprop hxS
    have hp := hxprop hxS
    have hc_nonneg : 0 ≤ c x := by
      rw [hp.1]
      exact div_nonneg hL_pos.le (by linarith [hp.2, heta])
    rw [← ENNReal.ofReal_mul hc_nonneg]
    congr 1
    dsimp [F]
    have hqne : h (tau x) + eta ≠ 0 := by linarith [hp.2, heta]
    rw [hp.1]
    field_simp [hqne] <;> ring
  have hchange : (∫⁻ x in Set.Icc s t, ENNReal.ofReal (F x)) =
      ∫⁻ r in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((c r) ^ 2 * (h (tau r)) ^ 2) := by
    rw [← MeasureTheory.setLIntegral_congr himage_ae_target, hcov, hRHS_eq,
      MeasureTheory.setLIntegral_congr hS_ae_Icc]
  have hF_lint_eq : ENNReal.ofReal (∫ u, F u ∂(volume.restrict (Set.Icc s t))) =
      ∫⁻ u, ENNReal.ofReal (F u) ∂(volume.restrict (Set.Icc s t)) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF_int hF_nonneg_st
  have hint_eq : (∫ u, F u ∂(volume.restrict (Set.Icc s t))) =
      L * ∫ u in s..t, (h u) ^ 2 / (h u + eta) := by
    calc
      ∫ u, F u ∂(volume.restrict (Set.Icc s t)) = ∫ u in Set.Icc s t, F u := rfl
      _ = ∫ u in Set.Ioc s t, F u := MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ u in s..t, F u := (intervalIntegral.integral_of_le hst.le).symm
      _ = L * ∫ u in s..t, (h u) ^ 2 / (h u + eta) := by
        dsimp [F]
        rw [intervalIntegral.integral_const_mul]
  have hact : (∫⁻ r, ENNReal.ofReal ((c r) ^ 2 * (h (tau r)) ^ 2)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (L * ∫ u in s..t, (h u) ^ 2 / (h u + eta))) := by
    rw [← hchange, ← hF_lint_eq, hint_eq]
  have hbound : (∫⁻ r, ENNReal.ofReal ((c r) ^ 2 * (h (tau r)) ^ 2)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal (((∫ u in s..t, h u) + eta * (t - s)) *
        (∫ u in s..t, h u))) := by
    have hg_int : Integrable (fun u : ℝ => (h u) ^ 2 / (h u + eta))
        (volume.restrict (Set.Icc s t)) := by
      have hscaled := hF_int.const_mul (1 / L)
      have hfun : (fun u : ℝ => (1 / L) * F u) =
          fun u : ℝ => (h u) ^ 2 / (h u + eta) := by
        funext u
        dsimp [F]
        field_simp [hL_pos.ne']
      rwa [hfun] at hscaled
    have hg_int_uIcc : IntegrableOn (fun u : ℝ => (h u) ^ 2 / (h u + eta))
        (Set.uIcc s t) volume := by
      simpa [MeasureTheory.IntegrableOn, Set.uIcc_of_le hst.le] using hg_int
    have hg_ii : IntervalIntegrable (fun u : ℝ => (h u) ^ 2 / (h u + eta))
        volume s t := hg_int_uIcc.intervalIntegrable
    have hconst_ii : IntervalIntegrable (fun _ : ℝ => eta) volume s t :=
      intervalIntegral.intervalIntegrable_const
    have hh_ii : IntervalIntegrable h volume s t := by
      simpa [q] using hq_interval.sub hconst_ii
    have hg_le_h_ae : (fun u : ℝ => (h u) ^ 2 / (h u + eta)) ≤ᶠ[ae (volume.restrict (Set.Icc s t))] h := by
      filter_upwards [h_nonneg_st] with u hu
      have hdenpos : 0 < h u + eta := by linarith [hu, heta]
      rw [div_le_iff₀ hdenpos]
      nlinarith [mul_nonneg heta.le hu]
    have hI2_le_Ih : (∫ u in s..t, (h u) ^ 2 / (h u + eta)) ≤
        ∫ u in s..t, h u :=
      intervalIntegral.integral_mono_ae_restrict hst.le hg_ii hh_ii hg_le_h_ae
    have hL_eq : L = (∫ u in s..t, h u) + eta * (t - s) := by
      rw [hL_def]
      have hsum : (∫ u in s..t, (h u + eta)) =
          (∫ u in s..t, h u) + (∫ u in s..t, eta) :=
        intervalIntegral.integral_add hh_ii hconst_ii
      rw [hsum, intervalIntegral.integral_const]
      simp [smul_eq_mul, mul_comm]
    have hreal_le : L * ∫ u in s..t, (h u) ^ 2 / (h u + eta) ≤
        ((∫ u in s..t, h u) + eta * (t - s)) * ∫ u in s..t, h u := by
      have hmul := mul_le_mul_of_nonneg_left hI2_le_Ih hL_pos.le
      have hrew : L * ∫ u in s..t, h u =
          ((∫ u in s..t, h u) + eta * (t - s)) * ∫ u in s..t, h u := by
        rw [hL_eq]
      rwa [hrew] at hmul
    rw [hact]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine ⟨hderiv, hact, hbound⟩
  /- @proof-region region.target-node.session.1626bf555e7a896c end -/

end Statlib.Imported

