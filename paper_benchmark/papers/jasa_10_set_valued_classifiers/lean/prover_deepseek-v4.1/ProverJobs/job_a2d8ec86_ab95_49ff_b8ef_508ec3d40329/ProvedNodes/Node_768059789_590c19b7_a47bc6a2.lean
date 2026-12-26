import Lean
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Vocabulary
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Base

namespace PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Statlib.Imported
open MeasureTheory
open Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory

set_option autoImplicit false in
theorem det_quantile_symmdiff_lemma_590c19b7 : ∀ (c1 c2 s0 gamma : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hs0 : 0 < s0) (hgamma : 0 < gamma)
    (alpha : ℝ) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (F : ℝ → ℝ)
    (hF_mono : Monotone F)
    (hF_range : ∀ t : ℝ, 0 ≤ F t ∧ F t ≤ 1)
    (hF_right : ∀ t : ℝ, ContinuousWithinAt F (Set.Ici t) t)
    (hF_bot : Tendsto F atBot (𝓝 0))
    (hF_top : Tendsto F atTop (𝓝 1))
    (tau : ℝ) (htau : tau = sInf {t : ℝ | alpha ≤ F t})
    (hmargin : ∀ s : ℝ, s ∈ Set.Icc (-s0) s0 →
      c1 * |s| ^ gamma ≤ |F (tau + s) - F tau| ∧
      |F (tau + s) - F tau| ≤ c2 * |s| ^ gamma)
    (m : ℕ) (hm : 1 ≤ m)
    (zseq wseq : Fin m → ℝ)
    (epsilon rho : ℝ) (hepsilon : 0 ≤ epsilon) (hrho : 0 ≤ rho)
    (hclose_seq : ∀ i : Fin m, |wseq i - zseq i| ≤ epsilon)
    (hsup : ∀ t : ℝ,
      |(1 / (m : ℝ)) * ∑ i : Fin m, (if zseq i ≤ t then (1 : ℝ) else 0) - F t| ≤ rho)
    (hR : 2 * epsilon + (2 * rho / c1) ^ ((1 : ℝ) / gamma) < s0)
    (tauhat : ℝ)
    (htauhat : tauhat = sSup {t : ℝ | 1 - alpha ≤
      (1 / (m : ℝ)) * ∑ i : Fin m, (if t ≤ wseq i then (1 : ℝ) else 0)})
    {Omega : Type*}
    [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (Z W : Omega → ℝ)
    (hZ_meas : Measurable Z) (hW_meas : Measurable W)
    (hZ_dist : ∀ t : ℝ, mu.real {omega : Omega | Z omega ≤ t} = F t)
    (hW_close : ∀ omega : Omega, |W omega - Z omega| ≤ epsilon),
    mu.real (symmDiff {omega : Omega | W omega ≥ tauhat}
        {omega : Omega | Z omega ≥ tau})
      ≤ 2 * c2 * ((2 : ℝ) ^ (2 * gamma) + (2 : ℝ) ^ (gamma + 1) / c1)
          * (epsilon ^ gamma + rho) := by
  /- @proof-region region.target-node.session.c59b56dd7b4afd61 begin -/
  intro c1 c2 s0 gamma hc1 hc2 hs0 hgamma alpha halpha0 halpha1
    F hF_mono hF_range hF_right hF_bot hF_top tau htau hmargin
    m hm zseq wseq epsilon rho hepsilon hrho hclose_seq hsup hR tauhat htauhat
    Omega instOmega mu instMu Z W hZ_meas hW_meas hZ_dist hW_close
  set s : ℝ := (2 * rho / c1) ^ ((1 : ℝ) / gamma) with hs_def
  have hbase_nonneg : 0 ≤ 2 * rho / c1 :=
    div_nonneg (mul_nonneg (by norm_num) hrho) hc1.le
  have hs_nonneg : 0 ≤ s := by
    rw [hs_def]
    exact Real.rpow_nonneg hbase_nonneg _
  have hs_pow : s ^ gamma = 2 * rho / c1 := by
    rw [hs_def, ← Real.rpow_mul hbase_nonneg]
    have h1 : (1 : ℝ) / gamma * gamma = 1 := by
      field_simp [ne_of_gt hgamma]
    rw [h1, Real.rpow_one]
  have hFtau : F tau = alpha := by
    have hA_nonempty : Set.Nonempty {t : ℝ | alpha ≤ F t} := by
      have hEv := hF_top.eventually (isOpen_Ioi.mem_nhds halpha1)
      rw [Filter.eventually_atTop] at hEv
      rcases hEv with ⟨a, ha⟩
      exact ⟨a, (ha a le_rfl).le⟩
    have hA_bddBelow : BddBelow {t : ℝ | alpha ≤ F t} := by
      have hEv := hF_bot.eventually (isOpen_Iio.mem_nhds halpha0)
      rw [Filter.eventually_atBot] at hEv
      rcases hEv with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      intro t ht
      exact le_of_not_gt (fun hta => (not_le_of_gt (ha t hta.le)) ht)
    have hlt_tau : ∀ t : ℝ, t < tau → F t < alpha := by
      intro t ht
      refine lt_of_not_ge ?_
      intro hge
      have hsInf_le : sInf {u : ℝ | alpha ≤ F u} ≤ t :=
        csInf_le hA_bddBelow hge
      have htau_le_t : tau ≤ t := by
        simpa [htau] using hsInf_le
      exact (not_le_of_gt ht) htau_le_t
    have hge_right : ∀ η : ℝ, 0 < η → alpha ≤ F (tau + η) := by
      intro η hη
      have hex : ∃ a : ℝ, alpha ≤ F a ∧ a < tau + η := by
        by_contra h
        push_neg at h
        have hlb : (tau + η) ∈ lowerBounds {t : ℝ | alpha ≤ F t} := by
          intro a ha
          exact h a ha
        have hle_inf : tau + η ≤ sInf {t : ℝ | alpha ≤ F t} :=
          le_csInf hA_nonempty hlb
        have hle_tau : tau + η ≤ tau := by
          simpa [htau] using hle_inf
        linarith
      rcases hex with ⟨a, ha, hlt⟩
      exact le_trans ha (hF_mono hlt.le)
    have hexists_eta : ∀ {d : ℝ}, 0 < d →
        ∃ η : ℝ, 0 < η ∧ η ≤ s0 ∧ c2 * η ^ gamma < d := by
      intro d hd
      set q : ℝ := (d / (2 * c2)) ^ ((1 : ℝ) / gamma) with hq_def
      have hq_base_pos : 0 < d / (2 * c2) := by positivity
      have hq_nonneg : 0 ≤ q := by
        rw [hq_def]
        exact Real.rpow_nonneg hq_base_pos.le _
      have hq_pos : 0 < q := by
        rw [hq_def]
        exact Real.rpow_pos_of_pos hq_base_pos _
      have hq_pow : q ^ gamma = d / (2 * c2) := by
        rw [hq_def, ← Real.rpow_mul hq_base_pos.le]
        have h1 : (1 : ℝ) / gamma * gamma = 1 := by
          field_simp [ne_of_gt hgamma]
        rw [h1, Real.rpow_one]
      let η : ℝ := min (s0 / 2) q
      have hη_pos : 0 < η := lt_min (by linarith) hq_pos
      have hη_s0 : η ≤ s0 := by
        have hle : η ≤ s0 / 2 := min_le_left _ _
        linarith
      have hη_q : η ≤ q := min_le_right _ _
      have hη_pow_le : η ^ gamma ≤ d / (2 * c2) := by
        calc
          η ^ gamma ≤ q ^ gamma := Real.rpow_le_rpow hη_pos.le hη_q hgamma.le
          _ = d / (2 * c2) := hq_pow
      have hbound : c2 * η ^ gamma < d := by
        have hmul : c2 * η ^ gamma ≤ c2 * (d / (2 * c2)) :=
          mul_le_mul_of_nonneg_left hη_pow_le hc2.le
        have hhalf : c2 * (d / (2 * c2)) = d / 2 := by
          field_simp [ne_of_gt hc2]
        rw [hhalf] at hmul
        linarith
      exact ⟨η, hη_pos, hη_s0, hbound⟩
    have hα_le : alpha ≤ F tau := by
      by_contra hnot
      have hFlt : F tau < alpha := lt_of_not_ge hnot
      have hd : 0 < alpha - F tau := sub_pos.mpr hFlt
      rcases hexists_eta hd with ⟨η, hη_pos, hη_s0, hη_bound⟩
      have hη_mem : η ∈ Set.Icc (-s0) s0 := ⟨by linarith, hη_s0⟩
      have hm := (hmargin η hη_mem).2
      have hm' : |F (tau + η) - F tau| ≤ c2 * η ^ gamma := by
        simpa [abs_of_nonneg hη_pos.le] using hm
      have habs_lt : |F (tau + η) - F tau| < alpha - F tau :=
        lt_of_le_of_lt hm' hη_bound
      have hupper : F (tau + η) - F tau < alpha - F tau := (abs_lt.mp habs_lt).2
      have hlt : F (tau + η) < alpha := by linarith
      exact (not_le_of_gt hlt) (hge_right η hη_pos)
    have hle_alpha : F tau ≤ alpha := by
      by_contra hnot
      have hgt : alpha < F tau := lt_of_not_ge hnot
      have hd : 0 < F tau - alpha := sub_pos.mpr hgt
      rcases hexists_eta hd with ⟨η, hη_pos, hη_s0, hη_bound⟩
      have hneg_mem : -η ∈ Set.Icc (-s0) s0 := ⟨by linarith, by linarith⟩
      have hm := (hmargin (-η) hneg_mem).2
      have hm' : |F (tau - η) - F tau| ≤ c2 * η ^ gamma := by
        simpa [sub_eq_add_neg, abs_neg, abs_of_nonneg hη_pos.le] using hm
      have habs_lt : |F (tau - η) - F tau| < F tau - alpha :=
        lt_of_le_of_lt hm' hη_bound
      have hlower : -(F tau - alpha) < F (tau - η) - F tau :=
        (abs_lt.mp habs_lt).1
      have hgt_alpha : alpha < F (tau - η) := by linarith
      have hlt_tau_minus : tau - η < tau := by linarith
      exact (not_lt_of_gt hgt_alpha) (hlt_tau (tau - η) hlt_tau_minus)
    exact le_antisymm hle_alpha hα_le
  have hrho_pos : 0 < rho := by
    classical
    by_contra hnot
    have hrho_zero : rho = 0 := le_antisymm (le_of_not_gt hnot) hrho
    have hEmp : ∀ t : ℝ,
        (1 / (m : ℝ)) * ∑ i : Fin m, (if zseq i ≤ t then (1 : ℝ) else 0) = F t := by
      intro t
      have hle0 :
          |(1 / (m : ℝ)) * ∑ i : Fin m,
              (if zseq i ≤ t then (1 : ℝ) else 0) - F t| ≤ 0 := by
        simpa [hrho_zero] using hsup t
      have habs_zero :
          |(1 / (m : ℝ)) * ∑ i : Fin m,
              (if zseq i ≤ t then (1 : ℝ) else 0) - F t| = 0 :=
        le_antisymm hle0 (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
    let S : Finset ℝ :=
      (Finset.univ.filter (fun i : Fin m => tau < zseq i)).image (fun i => zseq i - tau)
    have hno_gap : ∃ δ : ℝ, 0 < δ ∧ δ ≤ s0 ∧
        ∀ i : Fin m, tau < zseq i → tau + δ < zseq i := by
      by_cases hS : S.Nonempty
      · let dmin : ℝ := S.min' hS
        have hdmin_mem : dmin ∈ S := Finset.min'_mem S hS
        rcases Finset.mem_image.mp hdmin_mem with ⟨i0, hi0, hi0_eq⟩
        have hi0_gt : tau < zseq i0 := (Finset.mem_filter.mp hi0).2
        have hdmin_pos : 0 < dmin := by
          rw [← hi0_eq]
          linarith
        let δ : ℝ := min (s0 / 2) (dmin / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_s0 : δ ≤ s0 := by
          have hle : δ ≤ s0 / 2 := min_le_left _ _
          linarith
        have hδ_dmin : δ < dmin := by
          have hle : δ ≤ dmin / 2 := min_le_right _ _
          linarith
        refine ⟨δ, hδ_pos, hδ_s0, ?_⟩
        intro i hi_gt
        have hmem_filter : i ∈ Finset.univ.filter (fun i : Fin m => tau < zseq i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_gt⟩
        have hmem_image : zseq i - tau ∈ S :=
          Finset.mem_image.mpr ⟨i, hmem_filter, rfl⟩
        have hmin_le : dmin ≤ zseq i - tau := Finset.min'_le S (zseq i - tau) hmem_image
        linarith
      · refine ⟨s0 / 2, by linarith, by linarith, ?_⟩
        intro i hi_gt
        exfalso
        apply hS
        refine ⟨zseq i - tau, ?_⟩
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_gt⟩, rfl⟩
    rcases hno_gap with ⟨δ, hδ_pos, hδ_s0, hno_gap⟩
    have hδ_mem : δ ∈ Set.Icc (-s0) s0 := ⟨by linarith, hδ_s0⟩
    have hF_ge : F tau ≤ F (tau + δ) := hF_mono (by linarith)
    have hF_ne : F (tau + δ) ≠ F tau := by
      intro heq
      have hpos : 0 < c1 * δ ^ gamma :=
        mul_pos hc1 (Real.rpow_pos_of_pos hδ_pos gamma)
      have hlow := (hmargin δ hδ_mem).1
      have hlow' : c1 * δ ^ gamma ≤ |F (tau + δ) - F tau| := by
        simpa [abs_of_pos hδ_pos] using hlow
      have habs_zero : |F (tau + δ) - F tau| = 0 := by simp [heq]
      linarith
    have hF_gt : F tau < F (tau + δ) :=
      lt_of_le_of_ne hF_ge (Ne.symm hF_ne)
    have hEmp_eq :
        (1 / (m : ℝ)) * ∑ i : Fin m,
            (if zseq i ≤ tau + δ then (1 : ℝ) else 0) =
          (1 / (m : ℝ)) * ∑ i : Fin m,
            (if zseq i ≤ tau then (1 : ℝ) else 0) := by
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hile : zseq i ≤ tau
      · have hile' : zseq i ≤ tau + δ := by linarith
        simp [hile, hile']
      · have hi_gt : tau < zseq i := lt_of_not_ge hile
        have hi_gt' : ¬ zseq i ≤ tau + δ := by
          have := hno_gap i hi_gt
          linarith
        simp [hile, hi_gt']
    have hF_eq : F (tau + δ) = F tau := by
      rw [← hEmp (tau + δ), hEmp_eq, hEmp tau]
    linarith
  have htaux : |tauhat - tau| ≤ epsilon + s := by
    have hm_pos_nat : 0 < m := lt_of_lt_of_le (by norm_num) hm
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm_pos_nat
    have hinv_nonneg : 0 ≤ 1 / (m : ℝ) := by positivity
    have hs_pos : 0 < s := by
      rw [hs_def]
      exact Real.rpow_pos_of_pos
        (div_pos (mul_pos (by norm_num) hrho_pos) hc1) _
    have hs_lt_s0 : s < s0 := by
      have hle : s ≤ 2 * epsilon + s := by linarith
      linarith
    have hs_mem : s ∈ Set.Icc (-s0) s0 := ⟨by linarith, hs_lt_s0.le⟩
    have hns_mem : -s ∈ Set.Icc (-s0) s0 := ⟨by linarith, by linarith⟩
    have hc1_s_pow : c1 * s ^ gamma = 2 * rho := by
      rw [hs_pow]
      field_simp [ne_of_gt hc1]
    have hF_plus : alpha + 2 * rho ≤ F (tau + s) := by
      have hlin := (hmargin s hs_mem).1
      have hnonneg : 0 ≤ F (tau + s) - F tau :=
        sub_nonneg.mpr (hF_mono (by linarith))
      have hlin' : c1 * s ^ gamma ≤ F (tau + s) - F tau := by
        simpa [abs_of_pos hs_pos, abs_of_nonneg hnonneg] using hlin
      linarith
    have hF_minus : F (tau - s) ≤ alpha - 2 * rho := by
      have hlin := (hmargin (-s) hns_mem).1
      have hnonpos : F (tau + (-s)) - F tau ≤ 0 :=
        sub_nonpos.mpr (hF_mono (by linarith))
      have habs : |F (tau + (-s)) - F tau| = F tau - F (tau + (-s)) := by
        rw [abs_of_nonpos hnonpos]
        ring
      have hlin' : c1 * s ^ gamma ≤ F tau - F (tau + (-s)) := by
        simpa [abs_neg, abs_of_pos hs_pos, habs] using hlin
      have hrewrite : tau + (-s) = tau - s := by ring
      rw [hrewrite] at hlin'
      linarith
    let Ez : ℝ → ℝ := fun t =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if zseq i ≤ t then (1 : ℝ) else 0)
    let Cw : ℝ → ℝ := fun t =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if t ≤ wseq i then (1 : ℝ) else 0)
    have hEz : ∀ t : ℝ, |Ez t - F t| ≤ rho := by
      intro t
      simpa [Ez] using hsup t
    have htauhat' : tauhat = sSup {t : ℝ | 1 - alpha ≤ Cw t} := by
      simpa [Cw] using htauhat
    let tmin : ℝ := tau - epsilon - s
    have hCw_lower : 1 - alpha < Cw tmin := by
      have hpoint1 : ∀ i : Fin m,
          (if tau - s ≤ zseq i then (1 : ℝ) else 0) ≤
            (if tmin ≤ wseq i then (1 : ℝ) else 0) := by
        intro i
        by_cases hzi : tau - s ≤ zseq i
        · have hwi : tmin ≤ wseq i := by
            have hlow_close := (abs_le.mp (hclose_seq i)).1
            have hwi_ge : zseq i - epsilon ≤ wseq i := by linarith
            have htmin_eq : tmin = tau - s - epsilon := by
              simp [tmin]
              ring
            linarith
          simp [hzi, hwi]
        · simp [hzi]
          split <;> norm_num
      have hsum1 : ∑ i : Fin m, (if tau - s ≤ zseq i then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, (if tmin ≤ wseq i then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun i _ => hpoint1 i)
      have hpoint2 : ∀ i : Fin m,
          (1 : ℝ) - (if zseq i ≤ tau - s then (1 : ℝ) else 0) ≤
            (if tau - s ≤ zseq i then (1 : ℝ) else 0) := by
        intro i
        by_cases hle : zseq i ≤ tau - s
        · by_cases hge : tau - s ≤ zseq i
          · simp [hle, hge]
          · simp [hle, hge]
        · have hgt : tau - s < zseq i := lt_of_not_ge hle
          have hge : tau - s ≤ zseq i := hgt.le
          simp [hle, hge]
      have hsum2 : ∑ i : Fin m,
            ((1 : ℝ) - (if zseq i ≤ tau - s then (1 : ℝ) else 0)) ≤
          ∑ i : Fin m, (if tau - s ≤ zseq i then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun i _ => hpoint2 i)
      have hsum2' : (m : ℝ) -
            ∑ i : Fin m, (if zseq i ≤ tau - s then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, (if tau - s ≤ zseq i then (1 : ℝ) else 0) := by
        simpa [Finset.sum_sub_distrib] using hsum2
      have hmain : (m : ℝ) -
            ∑ i : Fin m, (if zseq i ≤ tau - s then (1 : ℝ) else 0) ≤
          ∑ i : Fin m, (if tmin ≤ wseq i then (1 : ℝ) else 0) :=
        le_trans hsum2' hsum1
      have hmul := mul_le_mul_of_nonneg_left hmain hinv_nonneg
      have hleft : (1 / (m : ℝ)) * ((m : ℝ) -
            ∑ i : Fin m, (if zseq i ≤ tau - s then (1 : ℝ) else 0)) =
          1 - Ez (tau - s) := by
        simp only [Ez]
        field_simp [ne_of_gt hm_pos]
      have hright : (1 / (m : ℝ)) *
            ∑ i : Fin m, (if tmin ≤ wseq i then (1 : ℝ) else 0) = Cw tmin := rfl
      rw [hleft, hright] at hmul
      have hEz_upper : Ez (tau - s) ≤ F (tau - s) + rho := by
        have h := (abs_le.mp (hEz (tau - s))).2
        linarith
      have : 1 - alpha + rho ≤ Cw tmin := by linarith
      linarith
    have hnonempty_feasible : Set.Nonempty {t : ℝ | 1 - alpha ≤ Cw t} :=
      ⟨tmin, hCw_lower.le⟩
    have hCw_upper_all : ∀ t : ℝ, 1 - alpha ≤ Cw t → t ≤ tau + epsilon + s := by
      intro t ht
      by_contra hnotle
      have htgt : tau + epsilon + s < t := lt_of_not_ge hnotle
      have hpoint : ∀ i : Fin m,
          (if t ≤ wseq i then (1 : ℝ) else 0) ≤
            (1 : ℝ) - (if zseq i ≤ tau + s then (1 : ℝ) else 0) := by
        intro i
        by_cases hwi : t ≤ wseq i
        · have hzi_gt : tau + s < zseq i := by
            have hupper_close := (abs_le.mp (hclose_seq i)).2
            have hzi_ge : wseq i - epsilon ≤ zseq i := by linarith
            linarith
          have hzinot : ¬ zseq i ≤ tau + s := by linarith
          simp [hwi, hzinot]
        · simp [hwi]
          split <;> norm_num
      have hsumw : ∑ i : Fin m, (if t ≤ wseq i then (1 : ℝ) else 0) ≤
          ∑ i : Fin m,
            ((1 : ℝ) - (if zseq i ≤ tau + s then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      have hsumw' : ∑ i : Fin m, (if t ≤ wseq i then (1 : ℝ) else 0) ≤
          (m : ℝ) - ∑ i : Fin m, (if zseq i ≤ tau + s then (1 : ℝ) else 0) := by
        simpa [Finset.sum_sub_distrib] using hsumw
      have hmul := mul_le_mul_of_nonneg_left hsumw' hinv_nonneg
      have hleft : (1 / (m : ℝ)) *
            ∑ i : Fin m, (if t ≤ wseq i then (1 : ℝ) else 0) = Cw t := rfl
      have hright : (1 / (m : ℝ)) * ((m : ℝ) -
            ∑ i : Fin m, (if zseq i ≤ tau + s then (1 : ℝ) else 0)) =
          1 - Ez (tau + s) := by
        simp only [Ez]
        field_simp [ne_of_gt hm_pos]
      rw [hleft, hright] at hmul
      have hEz_lower : F (tau + s) - rho ≤ Ez (tau + s) := by
        have h := (abs_le.mp (hEz (tau + s))).1
        linarith
      have hCw_lt : Cw t < 1 - alpha := by
        linarith
      exact (not_lt_of_ge ht) hCw_lt
    have hbddAbove_feasible : BddAbove {t : ℝ | 1 - alpha ≤ Cw t} := by
      refine ⟨tau + epsilon + s, ?_⟩
      intro t ht
      exact hCw_upper_all t ht
    have htauhat_ge_tmin : tmin ≤ tauhat := by
      rw [htauhat']
      exact le_csSup hbddAbove_feasible hCw_lower.le
    have htauhat_le_upper : tauhat ≤ tau + epsilon + s := by
      rw [htauhat']
      exact csSup_le hnonempty_feasible (fun t ht => hCw_upper_all t ht)
    exact abs_le.mpr ⟨by linarith [htauhat_ge_tmin, htauhat_le_upper],
      by linarith [htauhat_ge_tmin, htauhat_le_upper]⟩
  have hmeas_bound :
      mu.real (symmDiff {omega : Omega | W omega ≥ tauhat}
          {omega : Omega | Z omega ≥ tau}) ≤
        2 * c2 * (2 * epsilon + s) ^ gamma := by
    let R : ℝ := 2 * epsilon + s
    have hR_lt : R < s0 := by simpa [R] using hR
    have hR_nonneg : 0 ≤ R := by
      change 0 ≤ 2 * epsilon + s
      exact add_nonneg (by positivity) hs_nonneg
    let Clow : Set Omega := {omega : Omega | tau - R ≤ Z omega ∧ Z omega < tau}
    let Chigh : Set Omega := {omega : Omega | tau ≤ Z omega ∧ Z omega < tau + R}
    have hsymm_subset :
        symmDiff {omega : Omega | W omega ≥ tauhat}
            {omega : Omega | Z omega ≥ tau} ⊆ Clow ∪ Chigh := by
      intro omega homega
      rw [symmDiff_eq] at homega
      rcases homega with ⟨hW, hZnot⟩ | ⟨hZ, hWnot⟩
      · have hZlt : Z omega < tau := by
          by_contra h
          exact hZnot (le_of_not_gt h)
        have hZge : tau - R ≤ Z omega := by
          have htauhat_low : tau - epsilon - s ≤ tauhat := by
            have := htaux
            rw [abs_le] at this
            linarith
          have hWge : tauhat ≤ W omega := hW
          have hZ_ge_Wsub : tauhat - epsilon ≤ Z omega := by
            have hclose_up : W omega - epsilon ≤ Z omega := by
              have hl := (abs_le.mp (hW_close omega)).2
              linarith
            linarith
          have htmp : tau - epsilon - s - epsilon ≤ Z omega := by linarith
          have hReq : tau - R = tau - epsilon - s - epsilon := by
            simp [R]
            ring
          linarith
        exact Or.inl ⟨hZge, hZlt⟩
      · have hZge : tau ≤ Z omega := hZ
        have hWlt : W omega < tauhat := by
          by_contra h
          exact hWnot (le_of_not_gt h)
        have hZlt_upper : Z omega < tau + R := by
          have htauhat_high : tauhat ≤ tau + epsilon + s := by
            have := htaux
            rw [abs_le] at this
            linarith
          have hZ_le_Wplus : Z omega ≤ W omega + epsilon := by
            have hclose_low : -epsilon ≤ W omega - Z omega :=
              (abs_le.mp (hW_close omega)).1
            linarith
          have htmp : Z omega < tauhat + epsilon := by linarith
          have htmp2 : tauhat + epsilon ≤ tau + epsilon + s + epsilon := by linarith
          have hReq : tau + R = tau + epsilon + s + epsilon := by
            simp [R]
            ring
          linarith
        exact Or.inr ⟨hZge, hZlt_upper⟩
    have hsymm_le_union :
        mu.real (symmDiff {omega : Omega | W omega ≥ tauhat}
            {omega : Omega | Z omega ≥ tau}) ≤ mu.real (Clow ∪ Chigh) := by
      apply measureReal_mono
      · exact hsymm_subset
      · exact measure_ne_top _ _
    have hunion_le : mu.real (Clow ∪ Chigh) ≤ mu.real Clow + mu.real Chigh :=
      measureReal_union_le Clow Chigh
    have hClow_bound : mu.real Clow ≤ c2 * R ^ gamma := by
      have hfor : ∀ η : ℝ, 0 < η → R + η < s0 →
          mu.real Clow ≤ c2 * (R + η) ^ gamma := by
        intro η hη hRη
        have hset_sub : Clow ⊆
            {omega : Omega | Z omega ≤ tau} \
              {omega : Omega | Z omega ≤ tau - R - η} := by
          intro omega hc
          refine ⟨?_, ?_⟩
          · exact le_of_lt hc.2
          · intro hlow
            have hlow' : Z omega ≤ tau - R - η := hlow
            linarith [hc.1]
        have hmeas_le : {omega : Omega | Z omega ≤ tau - R - η} ⊆
            {omega : Omega | Z omega ≤ tau} := by
          intro omega hz
          have : tau - R - η ≤ tau := by linarith [hR_nonneg, hη.le]
          exact le_trans hz this
        have hdiff_val :
            mu.real ({omega : Omega | Z omega ≤ tau} \
              {omega : Omega | Z omega ≤ tau - R - η}) =
              F tau - F (tau - R - η) := by
          rw [measureReal_diff hmeas_le (hZ_meas (measurableSet_Iic :
            MeasurableSet (Set.Iic (tau - R - η)))) (measure_ne_top _ _)]
          rw [hZ_dist tau, hZ_dist (tau - R - η)]
        have hmono1 : mu.real Clow ≤ mu.real ({omega : Omega | Z omega ≤ tau} \
              {omega : Omega | Z omega ≤ tau - R - η}) :=
          measureReal_mono hset_sub (measure_ne_top _ _)
        have hdiff_le : F tau - F (tau - R - η) ≤
            c2 * (R + η) ^ gamma := by
          have hs_mem : -(R + η) ∈ Set.Icc (-s0) s0 := by
            refine ⟨by linarith, ?_⟩
            linarith [hRη]
          have hlin := (hmargin (-(R + η)) hs_mem).2
          have hnonpos : F (tau + (-(R + η))) - F tau ≤ 0 :=
            sub_nonpos.mpr (hF_mono (by linarith))
          have hrewrite : tau + (-(R + η)) = tau - R - η := by ring
          have habs : |F (tau - R - η) - F tau| = F tau - F (tau - R - η) := by
            rw [hrewrite] at hnonpos
            rw [abs_of_nonpos hnonpos]
            ring
          have hlin' : |F (tau - R - η) - F tau| ≤ c2 * (R + η) ^ gamma := by
            have habsarg : |-(R + η)| = R + η := by
              rw [abs_neg, abs_of_pos (by linarith [hR_nonneg, hη])]
            rw [hrewrite, habsarg] at hlin
            exact hlin
          rw [habs] at hlin'
          exact hlin'
        calc
          mu.real Clow ≤ mu.real ({omega : Omega | Z omega ≤ tau} \
                {omega : Omega | Z omega ≤ tau - R - η}) := hmono1
          _ = F tau - F (tau - R - η) := hdiff_val
          _ ≤ c2 * (R + η) ^ gamma := hdiff_le
      have hcont_rpow : ContinuousAt (fun η : ℝ => (R + η) ^ gamma) 0 := by
        have hcont_add : ContinuousAt (fun η : ℝ => R + η) 0 := by
          fun_prop
        exact hcont_add.rpow_const (Or.inr hgamma.le)
      have hcont_mul : ContinuousAt (fun η : ℝ => c2 * (R + η) ^ gamma) 0 :=
        continuousAt_const.mul hcont_rpow
      have htend_rpow : Tendsto (fun η : ℝ => c2 * (R + η) ^ gamma)
          (𝓝[>] (0 : ℝ)) (𝓝 (c2 * R ^ gamma)) := by
        have hler : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) :=
          nhdsWithin_le_nhds
        have h := hcont_mul.tendsto.mono_left hler
        simpa using h
      have hball_event : Metric.ball (0 : ℝ) (s0 - R) ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hR_lt))
      have hevent : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
          mu.real Clow ≤ c2 * (R + η) ^ gamma := by
        filter_upwards [self_mem_nhdsWithin, hball_event] with η hη_pos hball
        have hη_pos' : 0 < η := hη_pos
        have hdist : dist η 0 < s0 - R := by simpa using hball
        have hRη : R + η < s0 := by
          have : η < s0 - R := by simpa [Real.dist_eq, abs_of_pos hη_pos'] using hball
          linarith
        exact hfor η hη_pos' hRη
      have hlim : mu.real Clow ≤ c2 * R ^ gamma :=
        ge_of_tendsto htend_rpow hevent
      simpa [R] using hlim
    have hChigh_bound : mu.real Chigh ≤ c2 * R ^ gamma := by
      have hfor : ∀ η : ℝ, 0 < η →
          mu.real Chigh ≤ F (tau + R) - F (tau - η) := by
        intro η hη
        have hset_sub : Chigh ⊆
            {omega : Omega | Z omega ≤ tau + R} \
              {omega : Omega | Z omega ≤ tau - η} := by
          intro omega hc
          refine ⟨le_of_lt hc.2, ?_⟩
          intro hlow
          have hlow' : Z omega ≤ tau - η := hlow
          have hle : tau - η ≤ tau := by linarith
          linarith [hc.1]
        have hmeas_le : {omega : Omega | Z omega ≤ tau - η} ⊆
            {omega : Omega | Z omega ≤ tau + R} := by
          intro omega hz
          have hle : tau - η ≤ tau + R := by linarith [hR_nonneg, hη.le]
          exact le_trans hz hle
        have hdiff_val :
            mu.real ({omega : Omega | Z omega ≤ tau + R} \
              {omega : Omega | Z omega ≤ tau - η}) =
              F (tau + R) - F (tau - η) := by
          rw [measureReal_diff hmeas_le (hZ_meas (measurableSet_Iic :
            MeasurableSet (Set.Iic (tau - η)))) (measure_ne_top _ _)]
          rw [hZ_dist (tau + R), hZ_dist (tau - η)]
        have hmono2 : mu.real Chigh ≤ mu.real ({omega : Omega | Z omega ≤ tau + R} \
              {omega : Omega | Z omega ≤ tau - η}) :=
          measureReal_mono hset_sub (measure_ne_top _ _)
        exact le_trans hmono2 (by rw [hdiff_val])
      have hF_R_le : F (tau + R) - F tau ≤ c2 * R ^ gamma := by
        have hR_mem : R ∈ Set.Icc (-s0) s0 := ⟨by linarith, hR_lt.le⟩
        have hlin := (hmargin R hR_mem).2
        have habsR : |R| = R := abs_of_nonneg hR_nonneg
        have hlin' : |F (tau + R) - F tau| ≤ c2 * R ^ gamma := by
          simpa [habsR] using hlin
        exact le_trans (le_abs_self _) hlin'
      by_contra hnot
      have hgt : c2 * R ^ gamma < mu.real Chigh := lt_of_not_ge hnot
      have hdiff_lt : F (tau + R) - F tau < mu.real Chigh :=
        lt_of_le_of_lt hF_R_le hgt
      let d : ℝ := mu.real Chigh - (F (tau + R) - F tau)
      have hd : 0 < d := by
        simp only [d]
        exact sub_pos.mpr hdiff_lt
      set q : ℝ := (d / (2 * c2)) ^ ((1 : ℝ) / gamma) with hq_def
      have hq_base_pos : 0 < d / (2 * c2) := by positivity
      have hq_pos : 0 < q := by
        rw [hq_def]
        exact Real.rpow_pos_of_pos hq_base_pos _
      have hq_pow : q ^ gamma = d / (2 * c2) := by
        rw [hq_def, ← Real.rpow_mul hq_base_pos.le]
        have h1 : (1 : ℝ) / gamma * gamma = 1 := by
          field_simp [ne_of_gt hgamma]
        rw [h1, Real.rpow_one]
      let η : ℝ := min (s0 / 2) q
      have hη_pos : 0 < η := lt_min (by linarith) hq_pos
      have hη_s0 : η ≤ s0 := by
        have hle : η ≤ s0 / 2 := min_le_left _ _
        linarith
      have hη_q : η ≤ q := min_le_right _ _
      have hη_pow_le : η ^ gamma ≤ d / (2 * c2) := by
        calc
          η ^ gamma ≤ q ^ gamma := Real.rpow_le_rpow hη_pos.le hη_q hgamma.le
          _ = d / (2 * c2) := hq_pow
      have hη_bound : c2 * η ^ gamma < d := by
        have hmul : c2 * η ^ gamma ≤ c2 * (d / (2 * c2)) :=
          mul_le_mul_of_nonneg_left hη_pow_le hc2.le
        have hhalf : c2 * (d / (2 * c2)) = d / 2 := by
          field_simp [ne_of_gt hc2]
        rw [hhalf] at hmul
        linarith
      have hmargin_neg : F tau - F (tau - η) ≤ c2 * η ^ gamma := by
        have hneg_mem : -η ∈ Set.Icc (-s0) s0 := ⟨by linarith, by linarith⟩
        have hlin := (hmargin (-η) hneg_mem).2
        have hrewrite : tau + (-η) = tau - η := by ring
        rw [hrewrite] at hlin
        have habsarg : |-η| = η := by rw [abs_neg, abs_of_pos hη_pos]
        rw [habsarg] at hlin
        have hnonpos : F (tau - η) - F tau ≤ 0 :=
          sub_nonpos.mpr (hF_mono (by linarith))
        have habs : |F (tau - η) - F tau| = F tau - F (tau - η) := by
          rw [abs_of_nonpos hnonpos]
          ring
        simpa [habs] using hlin
      have hmid : mu.real Chigh ≤ (F (tau + R) - F tau) + c2 * η ^ gamma :=
        le_trans (hfor η hη_pos) (by linarith)
      have hlt : (F (tau + R) - F tau) + c2 * η ^ gamma < mu.real Chigh := by
        have : (F (tau + R) - F tau) + c2 * η ^ gamma <
            (F (tau + R) - F tau) + d := by linarith
        simpa [d] using this
      exact (not_lt_of_ge hmid) hlt
    calc
      mu.real (symmDiff {omega : Omega | W omega ≥ tauhat}
          {omega : Omega | Z omega ≥ tau}) ≤ mu.real (Clow ∪ Chigh) := hsymm_le_union
      _ ≤ mu.real Clow + mu.real Chigh := hunion_le
      _ ≤ c2 * R ^ gamma + c2 * R ^ gamma := by linarith
      _ = 2 * c2 * R ^ gamma := by ring
      _ = 2 * c2 * (2 * epsilon + s) ^ gamma := by simp [R]
  have hpow_bound :
      (2 * epsilon + s) ^ gamma ≤
        (2 : ℝ) ^ (2 * gamma) * epsilon ^ gamma +
          (2 : ℝ) ^ (gamma + 1) / c1 * rho := by
    have h2e_nonneg : 0 ≤ 2 * epsilon := by positivity
    have h2gamma_nonneg : 0 ≤ (2 : ℝ) ^ gamma := Real.rpow_nonneg (by norm_num) gamma
    have hsum_bound :
        (2 * epsilon + s) ^ gamma ≤
          (2 : ℝ) ^ gamma * ((2 * epsilon) ^ gamma + s ^ gamma) := by
      rcases le_total (2 * epsilon) s with hle | hle
      · have hsum_le : 2 * epsilon + s ≤ 2 * s := by linarith
        have hsum_nonneg : 0 ≤ 2 * epsilon + s := add_nonneg h2e_nonneg hs_nonneg
        calc
          (2 * epsilon + s) ^ gamma ≤ (2 * s) ^ gamma :=
            Real.rpow_le_rpow hsum_nonneg hsum_le hgamma.le
          _ = (2 : ℝ) ^ gamma * s ^ gamma :=
            Real.mul_rpow (by norm_num) hs_nonneg
          _ ≤ (2 : ℝ) ^ gamma * ((2 * epsilon) ^ gamma + s ^ gamma) := by
            gcongr
            linarith [Real.rpow_nonneg h2e_nonneg gamma]
      · have hsum_le : 2 * epsilon + s ≤ 2 * (2 * epsilon) := by linarith
        have hsum_nonneg : 0 ≤ 2 * epsilon + s := add_nonneg h2e_nonneg hs_nonneg
        calc
          (2 * epsilon + s) ^ gamma ≤ (2 * (2 * epsilon)) ^ gamma :=
            Real.rpow_le_rpow hsum_nonneg hsum_le hgamma.le
          _ = (2 : ℝ) ^ gamma * (2 * epsilon) ^ gamma :=
            Real.mul_rpow (by norm_num) h2e_nonneg
          _ ≤ (2 : ℝ) ^ gamma * ((2 * epsilon) ^ gamma + s ^ gamma) := by
            gcongr
            linarith [Real.rpow_nonneg hs_nonneg gamma]
    have h22 : (2 : ℝ) ^ (2 * gamma) = (2 : ℝ) ^ gamma * (2 : ℝ) ^ gamma := by
      rw [show 2 * gamma = gamma + gamma by ring, Real.rpow_add (by norm_num)]
    have h21 : (2 : ℝ) ^ (gamma + 1) = (2 : ℝ) ^ gamma * 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    calc
      (2 * epsilon + s) ^ gamma ≤
          (2 : ℝ) ^ gamma * ((2 * epsilon) ^ gamma + s ^ gamma) := hsum_bound
      _ = (2 : ℝ) ^ (2 * gamma) * epsilon ^ gamma +
            (2 : ℝ) ^ (gamma + 1) / c1 * rho := by
        rw [Real.mul_rpow (by norm_num) hepsilon, hs_pow, h22, h21]
        field_simp [ne_of_gt hc1]
  calc
    mu.real (symmDiff {omega : Omega | W omega ≥ tauhat}
        {omega : Omega | Z omega ≥ tau})
        ≤ 2 * c2 * (2 * epsilon + s) ^ gamma := hmeas_bound
    _ ≤ 2 * c2 * ((2 : ℝ) ^ (2 * gamma) * epsilon ^ gamma +
          (2 : ℝ) ^ (gamma + 1) / c1 * rho) := by
          gcongr
    _ ≤ 2 * c2 * ((2 : ℝ) ^ (2 * gamma) +
          (2 : ℝ) ^ (gamma + 1) / c1) * (epsilon ^ gamma + rho) := by
          have hA : 0 ≤ (2 : ℝ) ^ (2 * gamma) := by positivity
          have hB : 0 ≤ (2 : ℝ) ^ (gamma + 1) / c1 := by positivity
          have he : 0 ≤ epsilon ^ gamma := Real.rpow_nonneg hepsilon gamma
          have hinner : (2 : ℝ) ^ (2 * gamma) * epsilon ^ gamma +
                (2 : ℝ) ^ (gamma + 1) / c1 * rho ≤
              ((2 : ℝ) ^ (2 * gamma) + (2 : ℝ) ^ (gamma + 1) / c1) *
                (epsilon ^ gamma + rho) := by
            nlinarith [mul_nonneg hA hrho, mul_nonneg hB he]
          simpa only [mul_assoc] using
            mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 2 * c2)
  /- @proof-region region.target-node.session.c59b56dd7b4afd61 end -/

end Statlib.Imported

