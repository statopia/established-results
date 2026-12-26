import AppendixC5

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Relating (C.1) and (C.4) -/

lemma EetaSq_eq_two_gFun {α : ℝ} (hα : 0 < α) : EetaSq α = 2 * gFun α := by
  rw [EetaSq_eq hα]
  unfold gFun
  ring

lemma Feps_of_C4a {α z : ℝ} (hα : 0 < α) :
    (1 - z) * EetaSq α + z * (1 + α ^ 2) = Feps z α := by
  rw [EetaSq_eq_two_gFun hα, Feps_eq_two_g_add]
  unfold hFun
  ring

lemma Feps_strictMono_eps {t : ℝ} (ht : 0 < t) {ε1 ε2 : ℝ} (h12 : ε1 < ε2) :
    Feps ε1 t < Feps ε2 t := by
  rw [Feps_eq_two_g_add, Feps_eq_two_g_add]
  have hh : 0 < hFun t := hFun_pos ht
  nlinarith

lemma FepsD_strictMono_of_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictMono (FepsD ε) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(FepsD_hasDerivAt ε t).deriv]
  have hPhi : 0 < Phi (-t) := Phi_pos (-t)
  have h1e : 0 < 1 - ε := by linarith
  positivity

lemma Feps_epsStar_gt_of_ne_tCrit {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : 0 < t) (hne : t ≠ tCrit δ) :
    δ < Feps (epsStar δ) t := by
  have hes0 : 0 < epsStar δ := epsStar_pos hδ0 hδ1
  have hes1 : epsStar δ < 1 := epsStar_lt_one hδ0 hδ1
  have hDmono := FepsD_strictMono_of_lt_one hes0 hes1
  have hcritD : FepsD (epsStar δ) (tCrit δ) = 0 := FepsD_epsStar_tCrit hδ1
  have hcont : Continuous (Feps (epsStar δ)) :=
    continuous_iff_continuousAt.mpr fun x => (Feps_hasDerivAt (epsStar δ) x).continuousAt
  have htcritpos : 0 < tCrit δ := tCrit_pos hδ0 hδ1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (Feps (epsStar δ)) (Set.Icc 0 (tCrit δ)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(Feps_hasDerivAt (epsStar δ) x).deriv]
      have hltD : FepsD (epsStar δ) x < FepsD (epsStar δ) (tCrit δ) :=
        hDmono hx.2
      rwa [hcritD] at hltD
    have := hanti (Set.mem_Icc.mpr ⟨ht.le, hlt.le⟩)
      (Set.mem_Icc.mpr ⟨htcritpos.le, le_refl _⟩) hlt
    rwa [Feps_epsStar_tCrit hδ0 hδ1] at this
  · have hmono : StrictMonoOn (Feps (epsStar δ)) (Set.Icc (tCrit δ) t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(Feps_hasDerivAt (epsStar δ) x).deriv]
      have hgtD : FepsD (epsStar δ) (tCrit δ) < FepsD (epsStar δ) x :=
        hDmono hx.1
      rwa [hcritD] at hgtD
    have := hmono (Set.mem_Icc.mpr ⟨le_refl _, hgt.le⟩)
      (Set.mem_Icc.mpr ⟨hgt.le, le_refl _⟩) hgt
    rwa [Feps_epsStar_tCrit hδ0 hδ1] at this

lemma Feps_epsStar_ge {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht : 0 < t) :
    δ ≤ Feps (epsStar δ) t := by
  rcases eq_or_ne t (tCrit δ) with rfl | hne
  · rw [Feps_epsStar_tCrit hδ0 hδ1]
  · exact (Feps_epsStar_gt_of_ne_tCrit hδ0 hδ1 ht hne).le

lemma C2_algebra_bound {δ ε x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hx0 : 0 ≤ x) (hxlt : x < epsStar δ / ε)
    (hESlt : epsStar δ < ε) :
    1 - (1 - x) * (1 - δ) / (1 - ε * x) < uStar δ ε := by
  have hes1 : epsStar δ < 1 := epsStar_lt_one hδ0 hδ1
  have hes0 : 0 < epsStar δ := epsStar_pos hδ0 hδ1
  have hxlt' : ε * x < epsStar δ := by
    rw [lt_div_iff₀ hε0] at hxlt
    simpa [mul_comm] using hxlt
  have h1ex : 0 < 1 - ε * x := by
    have hdivlt : epsStar δ / ε < 1 := (div_lt_one hε0).mpr hESlt
    have hx1 : x < 1 := lt_trans hxlt hdivlt
    have h1 : ε * x < ε * 1 := mul_lt_mul_of_pos_left hx1 hε0
    linarith
  have h1es : 0 < 1 - epsStar δ := by linarith
  have hεm : 0 < ε - epsStar δ := by linarith
  have hnumpos : 0 < 1 - δ := by linarith
  rw [uStar, if_pos ⟨hδ1, hESlt⟩]
  have hlt : (1 - δ) * (ε - epsStar δ) / (ε * (1 - epsStar δ)) <
      (1 - x) * (1 - δ) / (1 - ε * x) := by
    rw [div_lt_div_iff₀ (mul_pos hε0 h1es) h1ex]
    -- (1-δ)(ε-s)(1-εx) < (1-x)(1-δ)ε(1-s)
    have hcore : (ε - epsStar δ) * (1 - ε * x) <
        (1 - x) * (ε * (1 - epsStar δ)) := by
      have hdiff : (1 - x) * (ε * (1 - epsStar δ)) -
          (ε - epsStar δ) * (1 - ε * x) = (1 - ε) * (epsStar δ - ε * x) := by ring
      have hpos : 0 < (1 - ε) * (epsStar δ - ε * x) :=
        mul_pos (by linarith) (by linarith)
      linarith
    nlinarith [mul_lt_mul_of_pos_left hcore hnumpos]
  linarith

lemma C2_tpp_lt_uStar {δ ε α ε0 : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (hε00 : 0 ≤ ε0) (hε01 : ε0 < 1)
    (hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ)
    (hC4b : (1 - ε * ε0) * (2 * Phi (-α)) + (ε * ε0) < min δ 1) :
    2 * (1 - ε0) * Phi (-α) + ε0 < uStar δ ε := by
  by_cases hDT : δ < 1 ∧ epsStar δ < ε
  · have hδ1 : δ < 1 := hDT.1
    have hzlt : ε * ε0 < epsStar δ := by
      by_contra hge
      push_neg at hge
      have hFlt : Feps (ε * ε0) α < δ := by
        rw [← Feps_of_C4a hα0]
        exact hC4a
      have hFle : Feps (epsStar δ) α ≤ Feps (ε * ε0) α := by
        rcases eq_or_lt_of_le hge with heq | hlt'
        · rw [heq]
        · exact (Feps_strictMono_eps hα0 hlt').le
      have hgeδ : δ ≤ Feps (epsStar δ) α := Feps_epsStar_ge hδ0 hδ1 hα0
      linarith
    have hε0lt : ε0 < epsStar δ / ε := by
      rw [lt_div_iff₀ hε0]
      simpa [mul_comm] using hzlt
    have h1zpos : 0 < 1 - ε * ε0 := by
      have h1 : ε * ε0 < 1 := by
        have := mul_lt_mul_of_pos_left hε01 hε0
        rw [mul_one] at this
        linarith
      linarith
    have hPbound : 2 * Phi (-α) < (δ - ε * ε0) / (1 - ε * ε0) := by
      have hmin : (1 - ε * ε0) * (2 * Phi (-α)) + (ε * ε0) < δ :=
        lt_of_lt_of_le hC4b (min_le_left _ _)
      rw [lt_div_iff₀ h1zpos]
      linarith
    have htpp_lt : 2 * (1 - ε0) * Phi (-α) + ε0 <
        1 - (1 - ε0) * (1 - δ) / (1 - ε * ε0) := by
      have h1ε0pos : 0 < 1 - ε0 := by linarith
      have hmul := mul_lt_mul_of_pos_left hPbound h1ε0pos
      have heq : (1 - ε0) * ((δ - ε * ε0) / (1 - ε * ε0)) + ε0 =
          1 - (1 - ε0) * (1 - δ) / (1 - ε * ε0) := by
        have h1zpos' : 1 - ε0 * ε ≠ 0 := by
          rw [mul_comm ε0 ε]
          exact h1zpos.ne'
        field_simp [h1zpos.ne', h1zpos']
        ring
      linarith
    have hltu := C2_algebra_bound hδ0 hδ1 hε0 hε1 hε00 hε0lt hDT.2
    linarith
  · have hus : uStar δ ε = 1 := by unfold uStar; rw [if_neg hDT]
    rw [hus]
    have hP : 2 * Phi (-α) < 1 := by
      have h := Phi_strictMono (show -α < (0 : ℝ) by linarith)
      rw [Phi_zero] at h
      linarith
    have h1ε0pos : 0 < 1 - ε0 := by linarith
    have h1 : (1 - ε0) * (2 * Phi (-α)) < (1 - ε0) * 1 :=
      mul_lt_mul_of_pos_left hP h1ε0pos
    nlinarith

/-! ### The branch parametrization of `Ueq` and Lemma C.3 -/

lemma tRoot_phiDelta_right_inv_lt_one {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : tCrit δ < t) : tRoot δ (phiDelta δ t) = t := by
  have htpos : 0 < t := lt_trans (tCrit_pos hδ0 hδ1) ht
  have hz0 : 0 < phiDelta δ t := phiDelta_pos_of_gt_tCrit hδ0 ht
  have hzlt : phiDelta δ t < epsStar δ :=
    phiDelta_lt_epsStar_of_gt_tCrit hδ0 hδ1 ht
  have hspec := Classical.choose_spec
    (exists_unique_phiDelta_gt_tCrit hδ0 hδ1 hz0 hzlt)
  have huniq : t = Classical.choose
      (exists_unique_phiDelta_gt_tCrit hδ0 hδ1 hz0 hzlt) :=
    hspec.2 t ⟨ht, rfl⟩
  unfold tRoot
  rw [dif_pos hδ0, dif_pos hδ1, dif_pos ⟨hz0, hzlt⟩]
  exact huniq.symm

lemma tRoot_phiDelta_right_inv_one_le {δ t : ℝ} (hδ0 : 0 < δ) (hδ : 1 ≤ δ)
    (ht0 : 0 < t) (hphilt : phiDelta δ t < 1) :
    tRoot δ (phiDelta δ t) = t := by
  have htcrit : tCrit δ < t := by
    rw [tCrit_eq_zero_of_one_le hδ]
    exact ht0
  have hz0 : 0 < phiDelta δ t := phiDelta_pos_of_gt_tCrit hδ0 htcrit
  have hnlt : ¬ δ < 1 := not_lt.mpr hδ
  have hspec := Classical.choose_spec
    (exists_unique_phiDelta_pos_of_one_le hδ hz0 hphilt)
  have huniq : t = Classical.choose
      (exists_unique_phiDelta_pos_of_one_le hδ hz0 hphilt) :=
    hspec.2 t ⟨ht0, rfl⟩
  unfold tRoot
  rw [dif_pos hδ0, dif_neg hnlt, dif_pos ⟨hz0, hphilt⟩]
  exact huniq.symm

lemma tCrit_le_tRoot {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    tCrit δ ≤ tRoot δ ε := by
  by_cases hδ1 : δ < 1
  · by_cases hεlt : ε < epsStar δ
    · exact (tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε0 hεlt).le
    · unfold tRoot
      rw [dif_pos hδ0, dif_pos hδ1]
      rw [dif_neg (by rintro ⟨_, hlt⟩; exact hεlt hlt)]
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    rw [tCrit_eq_zero_of_one_le hδ]
    by_cases hε1 : ε < 1
    · have hpos := tRoot_pos_of_one_le hδ0 hδ hε0 hε1
      linarith
    · have hnlt : ¬ δ < 1 := not_lt.mpr hδ
      unfold tRoot
      rw [dif_pos hδ0, dif_neg hnlt]
      rw [dif_neg (by rintro ⟨_, hlt⟩; exact hε1 hlt)]

lemma tRoot_eq_tCrit_of_ge {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hge : epsStar δ ≤ ε) : tRoot δ ε = tCrit δ := by
  unfold tRoot
  rw [dif_pos hδ0, dif_pos hδ1, dif_neg (by rintro ⟨_, hlt⟩; linarith)]

lemma tRoot_lt_tStar {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    tRoot δ ε < tStar δ ε u := by
  have hzs := zetaStar_spec hδ0 hε0 hε1 hu0 hult
  have hζpos : 0 < zetaStar δ ε u := hzs.1.1
  have hζlt : zetaStar δ ε u < zetaMax δ ε := hzs.1.2
  have hζlt1 : zetaStar δ ε u < 1 := lt_of_lt_of_le hζlt (zetaMax_le_one δ ε)
  have hsig_lt : ε * zetaStar δ ε u < ε := by
    have := mul_lt_mul_of_pos_left hζlt1 hε0
    simpa using this
  have hsig_lt_es : ε * zetaStar δ ε u < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 hζlt
  by_cases hεlt : ε < epsStar δ
  · have hpos1 : 0 < ε * zetaStar δ ε u := mul_pos hε0 hζpos
    have hlt := tRoot_strictAnti_branch hδ0 hpos1 hsig_lt_es hε0 hεlt hsig_lt
    simpa [tStar] using hlt
  · have hδ1 : δ < 1 := by
      by_contra h
      have hδge : 1 ≤ δ := le_of_not_gt h
      have hes : epsStar δ = 1 := by simp [epsStar, h]
      rw [hes] at hεlt
      exact hεlt hε1
    have hge : epsStar δ ≤ ε := le_of_not_gt hεlt
    rw [tRoot_eq_tCrit_of_ge hδ0 hδ1 hge]
    exact tStar_gt_tCrit hδ0 hε0 hε1 hu0 hult

lemma Ueq_strictAntiOn_branch {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    StrictAntiOn (fun t => Ueq δ ε t) (Set.Ioi (max (tCrit δ) (tRoot δ ε))) := by
  have hphi_lt_eps : ∀ {t : ℝ}, tCrit δ < t → tRoot δ ε < t → phiDelta δ t < ε := by
    intro t htcrit htroot
    by_cases hδ1 : δ < 1
    · by_cases hεlt : ε < epsStar δ
      · have ht0crit : tCrit δ < tRoot δ ε := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε0 hεlt
        have hanti := phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 ht0crit htcrit htroot
        have hphi0 := tRoot_phiDelta_of_lt_one hδ0 hδ1 hε0 hεlt
        linarith
      · have hphies : phiDelta δ t < epsStar δ :=
          phiDelta_lt_epsStar_of_gt_tCrit hδ0 hδ1 htcrit
        have hle : epsStar δ ≤ ε := le_of_not_gt hεlt
        linarith
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      have ht0pos : 0 < tRoot δ ε := tRoot_pos_of_one_le hδ0 hδ hε0 hε1
      have htpos : 0 < t := lt_of_le_of_lt (tCrit_nonneg hδ0) htcrit
      have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ ht0pos htpos htroot
      have hphi0 := tRoot_phiDelta_of_one_le hδ0 hδ hε0 hε1
      linarith
  have hphi_lt_es : ∀ {t : ℝ}, tCrit δ < t → tRoot δ ε < t → phiDelta δ t < epsStar δ := by
    intro t htcrit htroot
    by_cases hδ1 : δ < 1
    · exact phiDelta_lt_epsStar_of_gt_tCrit hδ0 hδ1 htcrit
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
      rw [hes]
      exact lt_trans (hphi_lt_eps htcrit htroot) hε1
  have hzeta_aux : ∀ {t : ℝ}, tCrit δ < t → tRoot δ ε < t →
      0 < phiDelta δ t / ε ∧ phiDelta δ t / ε < zetaMax δ ε ∧
        Ueq δ ε t = Uzeta δ ε (phiDelta δ t / ε) := by
    intro t htcrit htroot
    have hphipos : 0 < phiDelta δ t := phiDelta_pos_of_gt_tCrit hδ0 htcrit
    have hphieps : phiDelta δ t < ε := hphi_lt_eps htcrit htroot
    have hphies : phiDelta δ t < epsStar δ := hphi_lt_es htcrit htroot
    have hζ0 : 0 < phiDelta δ t / ε := div_pos hphipos hε0
    have hζ1 : phiDelta δ t / ε < 1 := by
      rw [div_lt_one hε0]
      exact hphieps
    have hζes : phiDelta δ t / ε < epsStar δ / ε :=
      div_lt_div_of_pos_right hphies hε0
    have hζlt : phiDelta δ t / ε < zetaMax δ ε := by
      unfold zetaMax
      exact lt_min hζ1 hζes
    have hprod : ε * (phiDelta δ t / ε) = phiDelta δ t := by
      field_simp [hε0.ne']
    have htroot_eq : tRoot δ (ε * (phiDelta δ t / ε)) = t := by
      rw [hprod]
      by_cases hδ1 : δ < 1
      · exact tRoot_phiDelta_right_inv_lt_one hδ0 hδ1 htcrit
      · have hδ : 1 ≤ δ := le_of_not_gt hδ1
        have htpos : 0 < t := lt_of_le_of_lt (tCrit_nonneg hδ0) htcrit
        have hphi1 : phiDelta δ t < 1 := lt_trans hphieps hε1
        exact tRoot_phiDelta_right_inv_one_le hδ0 hδ htpos hphi1
    have hU : Ueq δ ε t = Uzeta δ ε (phiDelta δ t / ε) := by
      have h := Uzeta_eq_Ueq hδ0 hε0 hζ0 hζlt
      rw [htroot_eq] at h
      exact h.symm
    exact ⟨hζ0, hζlt, hU⟩
  intro t1 ht1 t2 ht2 h12
  have ht1crit : tCrit δ < t1 := lt_of_le_of_lt (le_max_left _ _) ht1
  have ht2crit : tCrit δ < t2 := lt_of_le_of_lt (le_max_left _ _) ht2
  have ht1pos : 0 < t1 := lt_of_le_of_lt (tCrit_nonneg hδ0) ht1crit
  have ht2pos : 0 < t2 := lt_of_le_of_lt (tCrit_nonneg hδ0) ht2crit
  have ht1root : tRoot δ ε < t1 := lt_of_le_of_lt (le_max_right _ _) ht1
  have ht2root : tRoot δ ε < t2 := lt_of_le_of_lt (le_max_right _ _) ht2
  have h1 := hzeta_aux ht1crit ht1root
  have h2 := hzeta_aux ht2crit ht2root
  have hphi12 : phiDelta δ t2 < phiDelta δ t1 := by
    by_cases hδ1 : δ < 1
    · exact phiDelta_strictAntiOn_Ioi_tCrit hδ0 hδ1 ht1crit ht2crit h12
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      exact phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ ht1pos ht2pos h12
  have hζ12 : phiDelta δ t2 / ε < phiDelta δ t1 / ε :=
    div_lt_div_of_pos_right hphi12 hε0
  have hU12 := Uzeta_strictMonoOn hδ0 hε0 ⟨h2.1, h2.2.1⟩ ⟨h1.1, h1.2.1⟩ hζ12
  change Ueq δ ε t2 < Ueq δ ε t1
  rw [h2.2.2, h1.2.2]
  exact hU12

end
end LassoFDR
