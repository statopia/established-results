import AppendixC3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Inverting the parametric curve `xFn` -/

lemma xInv_xFn {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) : xInv α (xFn α t) = t := by
  unfold xInv
  apply le_antisymm
  · exact csInf_le (xInv_set_bddBelow _ _) ⟨ht, le_refl _⟩
  · apply le_csInf
    · exact ⟨t, ht, le_refl _⟩
    · intro s hs
      by_contra hnot
      have hst : s < t := lt_of_not_ge hnot
      have hmono := xFn_strictMonoOn hα
      have hlt : xFn α s < xFn α t :=
        hmono (Set.mem_Ici.mpr hs.1) (Set.mem_Ici.mpr ht) hst
      linarith [hs.2]

lemma yOfX_xFn {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) : yOfX α (xFn α t) = yFn α t := by
  unfold yOfX
  rw [xInv_xFn hα ht]

lemma xInv_x0 {α : ℝ} (hα : 0 < α) : xInv α (2 * Phi (-α)) = 0 := by
  have h := xInv_xFn (α := α) (t := 0) hα (le_refl 0)
  rwa [xFn_zero] at h

lemma yOfX_x0 {α : ℝ} (hα : 0 < α) : yOfX α (2 * Phi (-α)) = EetaSq α := by
  unfold yOfX
  rw [xInv_x0 hα, yFn_zero]

lemma x0_pos {α : ℝ} : 0 < 2 * Phi (-α) := by
  have := Phi_pos (-α)
  positivity

lemma x0_lt_one {α : ℝ} (hα : 0 < α) : 2 * Phi (-α) < 1 := by
  have h : Phi (-α) < Phi (0 : ℝ) := Phi_strictMono (by linarith)
  rw [Phi_zero] at h
  linarith

lemma tendsto_xInv_x0 {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x => xInv α x) (𝓝[>] (2 * Phi (-α))) (𝓝 0) := by
  have hx0p : 0 < 2 * Phi (-α) := x0_pos
  have hx0l : 2 * Phi (-α) < 1 := x0_lt_one hα
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT hx0l] with x hx
    have hnonneg : 0 ≤ xInv α x := xInv_nonneg hα hx
    linarith
  · intro a ha
    have hxpos : 0 < xFn α a := (xFn_pos_range hα ha.le).1
    have hxlt1 : xFn α a < 1 := (xFn_pos_range hα ha.le).2
    have hx0lt : 2 * Phi (-α) < xFn α a := by
      rw [← xFn_zero α]
      exact xFn_strictMonoOn hα (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ha.le) ha
    filter_upwards [Ioo_mem_nhdsGT hx0lt] with x hx
    have hxx0 : 2 * Phi (-α) < x := hx.1
    have hxlt : x < xFn α a := hx.2
    have hxrange : x ∈ xRange α := ⟨hxx0, lt_trans hxlt hxlt1⟩
    by_contra hnot
    have hge : a ≤ xInv α x := le_of_not_gt hnot
    have ht0 : 0 ≤ xInv α x := xInv_nonneg hα hxrange
    have hane : a ≠ xInv α x := by
      intro heq
      have hxeq : xFn α (xInv α x) = x := xFn_xInv hα hxrange
      have : x = xFn α a := by rw [heq, hxeq]
      linarith
    have halt : a < xInv α x := lt_of_le_of_ne hge hane
    have hle : xFn α a ≤ xFn α (xInv α x) :=
      (xFn_strictMonoOn hα (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr ht0) halt).le
    have hxeq : xFn α (xInv α x) = x := xFn_xInv hα hxrange
    rw [hxeq] at hle
    linarith

lemma tendsto_xInv_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x => xInv α x) (𝓝[<] (1 : ℝ)) atTop := by
  have hx0l : 2 * Phi (-α) < 1 := x0_lt_one hα
  rw [tendsto_atTop]
  intro M
  by_cases hM : M ≤ 0
  · filter_upwards [Ioo_mem_nhdsLT hx0l] with x hx
    have hnonneg : 0 ≤ xInv α x := xInv_nonneg hα hx
    linarith
  · push_neg at hM
    have hMpos : 0 < xFn α M := (xFn_pos_range hα hM.le).1
    have hMlt1 : xFn α M < 1 := (xFn_pos_range hα hM.le).2
    have hmaxlt : max (xFn α M) (2 * Phi (-α)) < 1 := max_lt hMlt1 hx0l
    filter_upwards [Ioo_mem_nhdsLT hmaxlt] with x hx
    have hx0 : 2 * Phi (-α) < x := lt_of_le_of_lt (le_max_right _ _) hx.1
    have hxM : xFn α M < x := lt_of_le_of_lt (le_max_left _ _) hx.1
    have hxrange : x ∈ xRange α := ⟨hx0, hx.2⟩
    by_contra hnot
    have hlt : xInv α x < M := lt_of_not_ge hnot
    have ht0 : 0 ≤ xInv α x := xInv_nonneg hα hxrange
    have hle : xFn α (xInv α x) < xFn α M :=
      xFn_strictMonoOn hα (Set.mem_Ici.mpr ht0) (Set.mem_Ici.mpr hM.le) hlt
    have hxeq : xFn α (xInv α x) = x := xFn_xInv hα hxrange
    rw [hxeq] at hle
    linarith

lemma tendsto_yOfX_x0 {α : ℝ} (hα : 0 < α) :
    Tendsto (yOfX α) (𝓝[>] (2 * Phi (-α))) (𝓝 (EetaSq α)) := by
  have hcont : Tendsto (fun t => yFn α t) (𝓝 0) (𝓝 (EetaSq α)) := by
    rw [← yFn_zero α]
    exact (continuous_yFn hα).continuousAt.tendsto
  have h := hcont.comp (tendsto_xInv_x0 hα)
  simpa [yOfX, Function.comp_def] using h

lemma tendsto_yOfX_one {α : ℝ} (hα : 0 < α) :
    Tendsto (yOfX α) (𝓝[<] (1 : ℝ)) (𝓝 (1 + α ^ 2)) := by
  have h := (yFn_tendsto_atTop (α := α) hα).comp (tendsto_xInv_one hα)
  simpa [yOfX, Function.comp_def] using h

/-! ### Lemma C.1: Jensen reduction -/

lemma lemma_C1_jensen {α ε0 : ℝ} (hα : 0 < α) (hε0 : 0 < ε0) (hε1 : ε0 < 1) :
    (1 - ε0) * EetaSq α + ε0 * (1 + α ^ 2) ≤
      yOfX α ((1 - ε0) * (2 * Phi (-α)) + ε0) := by
  let x0 : ℝ := 2 * Phi (-α)
  let p : ℝ := (1 - ε0) * x0 + ε0
  have hx0p : 0 < x0 := x0_pos
  have hx0l : x0 < 1 := x0_lt_one hα
  have hp0 : x0 < p := by
    dsimp [p]
    nlinarith
  have hp1 : p < 1 := by
    dsimp [p]
    nlinarith
  let a : ℝ → ℝ := fun η => x0 + η
  let b : ℝ → ℝ := fun η => 1 - η
  let lam : ℝ → ℝ := fun η => (p - a η) / (b η - a η)
  have ha_tendsto : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝[>] x0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hid : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h : Tendsto (fun η : ℝ => x0 + η) (𝓝[>] (0 : ℝ)) (𝓝 (x0 + 0)) :=
        tendsto_const_nhds.add hid
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with η hη
      dsimp [a]
      exact Set.mem_Ioi.mpr (by have hη0 : 0 < η := hη; linarith)
  have hb_tendsto : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hid : Tendsto (fun η : ℝ => η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h : Tendsto (fun η : ℝ => 1 - η) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hid
      simpa using h
    · filter_upwards [self_mem_nhdsWithin] with η hη
      dsimp [b]
      exact Set.mem_Iio.mpr (by have hη0 : 0 < η := hη; linarith)
  have hlam_tendsto : Tendsto lam (𝓝[>] (0 : ℝ)) (𝓝 ε0) := by
    have ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 x0) :=
      ha_tendsto.mono_right nhdsWithin_le_nhds
    have hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      hb_tendsto.mono_right nhdsWithin_le_nhds
    have hnum : Tendsto (fun η => p - a η) (𝓝[>] (0 : ℝ)) (𝓝 (p - x0)) :=
      tendsto_const_nhds.sub ha
    have hden : Tendsto (fun η => b η - a η) (𝓝[>] (0 : ℝ)) (𝓝 (1 - x0)) := by
      simpa using hb.sub ha
    have hdenne : (1 - x0) ≠ 0 := by linarith
    have hdiv := hnum.div hden hdenne
    have hratio : (p - x0) / (1 - x0) = ε0 := by
      dsimp [p]
      field_simp [hdenne]
      ring
    have hdiv' : Tendsto (fun η => (p - a η) / (b η - a η)) (𝓝[>] (0 : ℝ))
        (𝓝 ((p - x0) / (1 - x0))) := by
      simpa using hdiv
    rw [hratio] at hdiv'
    simpa [lam] using hdiv'
  have hya_tendsto : Tendsto (fun η => yOfX α (a η)) (𝓝[>] (0 : ℝ)) (𝓝 (EetaSq α)) :=
    (tendsto_yOfX_x0 hα).comp ha_tendsto
  have hyb_tendsto : Tendsto (fun η => yOfX α (b η)) (𝓝[>] (0 : ℝ)) (𝓝 (1 + α ^ 2)) :=
    (tendsto_yOfX_one hα).comp hb_tendsto
  have hrhs_tendsto : Tendsto
      (fun η => (1 - lam η) * yOfX α (a η) + lam η * yOfX α (b η))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - ε0) * EetaSq α + ε0 * (1 + α ^ 2))) := by
    have h1 : Tendsto (fun η => 1 - lam η) (𝓝[>] (0 : ℝ)) (𝓝 (1 - ε0)) :=
      tendsto_const_nhds.sub hlam_tendsto
    exact (h1.mul hya_tendsto).add (hlam_tendsto.mul hyb_tendsto)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (1 - lam η) * yOfX α (a η) + lam η * yOfX α (b η) ≤ yOfX α p := by
    have hminpos : (0 : ℝ) < min ((1 - x0) / 2) (min (p - x0) (1 - p)) :=
      lt_min (by linarith) (lt_min (by linarith) (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hminpos]
      with η hη
    have hη0 : 0 < η := hη.1
    have hηle : η < min ((1 - x0) / 2) (min (p - x0) (1 - p)) := hη.2
    have hηx0 : η < (1 - x0) / 2 := lt_of_lt_of_le hηle (min_le_left _ _)
    have hηp : η < p - x0 := lt_of_lt_of_le hηle (le_trans (min_le_right _ _) (min_le_left _ _))
    have hη1p : η < 1 - p := lt_of_lt_of_le hηle (le_trans (min_le_right _ _) (min_le_right _ _))
    have ha_mem : a η ∈ xRange α := by
      refine ⟨?_, ?_⟩
      · dsimp [a]; linarith
      · dsimp [a]; linarith
    have hb_mem : b η ∈ xRange α := by
      refine ⟨?_, ?_⟩
      · dsimp [b]; linarith
      · dsimp [b]; linarith
    have hdenpos : 0 < b η - a η := by
      dsimp [a, b]; linarith
    have hlam_pos : 0 < lam η := by
      dsimp [lam]
      exact div_pos (by linarith) hdenpos
    have hlam_lt_one : lam η < 1 := by
      dsimp [lam]
      rw [div_lt_one hdenpos]
      dsimp [a, b]
      linarith
    have hcomb : (1 - lam η) * a η + lam η * b η = p := by
      dsimp [lam]
      field_simp [hdenpos.ne']
      ring
    have hstrict := (lemma_C1_strictConcaveOn hα).2 ha_mem hb_mem (show a η ≠ b η by dsimp [a, b]; linarith)
      (show 0 < 1 - lam η by linarith) hlam_pos (by ring)
    have hstrict' : (1 - lam η) * yOfX α (a η) + lam η * yOfX α (b η) <
        yOfX α ((1 - lam η) • a η + lam η • b η) := by
      simpa [smul_eq_mul] using hstrict
    rw [show (1 - lam η) • a η + lam η • b η = (1 - lam η) * a η + lam η * b η by
      simp [smul_eq_mul], hcomb] at hstrict'
    exact hstrict'.le
  exact le_of_tendsto hrhs_tendsto hev

/-! ### The branch parametrization of `Ueq` revisited -/

lemma phiDelta_lt_eps_of_gt_branch {δ ε t : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (htcrit : tCrit δ < t) (htroot : tRoot δ ε < t) : phiDelta δ t < ε := by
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
    have hphi0 := tRoot_phiDelta_of_one_le hδ0 hδ hε0 hε1
    have htpos : 0 < t := lt_of_le_of_lt (tCrit_nonneg hδ0) htcrit
    have hanti := phiDelta_strictAntiOn_Ioi_zero_of_one_le hδ ht0pos htpos htroot
    linarith

lemma zeta_phiDelta_spec {δ ε t : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (htcrit : tCrit δ < t) (htroot : tRoot δ ε < t) :
    0 < phiDelta δ t / ε ∧ phiDelta δ t / ε < zetaMax δ ε := by
  have hphipos : 0 < phiDelta δ t := phiDelta_pos_of_gt_tCrit hδ0 htcrit
  have hphieps : phiDelta δ t < ε :=
    phiDelta_lt_eps_of_gt_branch hδ0 hε0 hε1 htcrit htroot
  have hphies : phiDelta δ t < epsStar δ := by
    by_cases hδ1 : δ < 1
    · exact phiDelta_lt_epsStar_of_gt_tCrit hδ0 hδ1 htcrit
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
      rw [hes]
      linarith
  have hζ0 : 0 < phiDelta δ t / ε := div_pos hphipos hε0
  have hζ1 : phiDelta δ t / ε < 1 := by
    rw [div_lt_one hε0]
    exact hphieps
  have hζes : phiDelta δ t / ε < epsStar δ / ε :=
    div_lt_div_of_pos_right hphies hε0
  refine ⟨hζ0, ?_⟩
  unfold zetaMax
  exact lt_min hζ1 hζes

lemma Ueq_eq_Uzeta_phiDelta_div {δ ε t : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hε1 : ε < 1) (htcrit : tCrit δ < t) (htroot : tRoot δ ε < t) :
    Ueq δ ε t = Uzeta δ ε (phiDelta δ t / ε) := by
  have hspec := zeta_phiDelta_spec hδ0 hε0 hε1 htcrit htroot
  have hphipos : 0 < phiDelta δ t := phiDelta_pos_of_gt_tCrit hδ0 htcrit
  have hphieps : phiDelta δ t < ε := phiDelta_lt_eps_of_gt_branch hδ0 hε0 hε1 htcrit htroot
  have htpos : 0 < t := lt_of_le_of_lt (tCrit_nonneg hδ0) htcrit
  have hprod : ε * (phiDelta δ t / ε) = phiDelta δ t := by
    field_simp [hε0.ne']
  have htroot_eq : tRoot δ (ε * (phiDelta δ t / ε)) = t := by
    rw [hprod]
    by_cases hδ1 : δ < 1
    · exact tRoot_phiDelta_right_inv_lt_one hδ0 hδ1 htcrit
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      exact tRoot_phiDelta_right_inv_one_le hδ0 hδ htpos (lt_trans hphieps hε1)
  have h := Uzeta_eq_Ueq hδ0 hε0 hspec.1 hspec.2
  rw [htroot_eq] at h
  exact h.symm

/-! ### Lemma C.3: the trade-off bound -/

def fdpInf (ε α u : ℝ) : ℝ :=
  2 * (1 - ε) * Phi (-α) / (2 * (1 - ε) * Phi (-α) + ε * u)

lemma fdpInf_eq_of_tpp_eq {ε α ε0 u : ℝ}
    (htpp : 2 * (1 - ε0) * Phi (-α) + ε0 = u) :
    2 * (1 - ε) * Phi (-α) / (2 * (1 - ε * ε0) * Phi (-α) + ε * ε0) =
      fdpInf ε α u := by
  unfold fdpInf
  have hden : 2 * (1 - ε * ε0) * Phi (-α) + ε * ε0 =
      2 * (1 - ε) * Phi (-α) + ε * u := by
    rw [← htpp]
    ring
  rw [hden]

lemma Ueq_gt_of_C4a {δ ε α ε0 u : ℝ} (hε0 : 0 < ε)
    (hα0 : 0 < α)
    (htpp : 2 * (1 - ε0) * Phi (-α) + ε0 = u)
    (hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ) :
    u < Ueq δ ε α := by
  have hFδ : Feps (ε * ε0) α < δ := by
    rw [← Feps_of_C4a hα0]
    exact hC4a
  have hh : 0 < hFun α := hFun_pos hα0
  have hw : 0 < wFun α := wFun_pos hα0
  have hεh : 0 < ε * hFun α := mul_pos hε0 hh
  have hF1 : Feps (ε * ε0) α = 2 * gFun α + (ε * ε0) * hFun α :=
    Feps_eq_two_g_add _ _
  have hF2 : Feps ε α = 2 * gFun α + ε * hFun α := Feps_eq_two_g_add _ _
  have hineq : Feps ε α - δ < ε * (1 - ε0) * hFun α := by
    nlinarith
  have hdiv : (Feps ε α - δ) / (ε * hFun α) < 1 - ε0 := by
    rw [div_lt_iff₀ hεh]
    have : ε * (1 - ε0) * hFun α = (1 - ε0) * (ε * hFun α) := by ring
    linarith
  have hwdiv : wFun α * ((Feps ε α - δ) / (ε * hFun α)) < wFun α * (1 - ε0) :=
    mul_lt_mul_of_pos_left hdiv hw
  have hu_eq : 1 - wFun α * (1 - ε0) = u := by
    rw [← htpp]
    unfold wFun
    ring
  have hUeq_eq : Ueq δ ε α = 1 - wFun α * ((Feps ε α - δ) / (ε * hFun α)) := by
    unfold Ueq
    rw [mul_div_assoc]
  rw [hUeq_eq]
  linarith

lemma lemma_C3_boundary {δ ε α ε0 u : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (hε00 : 0 ≤ ε0) (hε01 : ε0 < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (htpp : 2 * (1 - ε0) * Phi (-α) + ε0 = u)
    (hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ) :
    fdpInf ε α u > qStar δ ε u := by
  have hUeq : u < Ueq δ ε α :=
    Ueq_gt_of_C4a hε0 hα0 htpp hC4a
  have htStarU : Ueq δ ε (tStar δ ε u) = u := Ueq_tStar hδ0 hε0 hε1 hu0 hult
  have htRoot_lt_tStar : tRoot δ ε < tStar δ ε u :=
    tRoot_lt_tStar hδ0 hε0 hε1 hu0 hult
  have htCrit_lt_tStar : tCrit δ < tStar δ ε u :=
    tStar_gt_tCrit hδ0 hε0 hε1 hu0 hult
  have hα_lt_tStar : α < tStar δ ε u := by
    by_cases hαroot : α ≤ tRoot δ ε
    · linarith
    · push_neg at hαroot
      have hαcrit : tCrit δ < α := lt_of_le_of_lt (tCrit_le_tRoot hδ0 hε0) hαroot
      have hα_in : α ∈ Set.Ioi (max (tCrit δ) (tRoot δ ε)) := by
        simp only [Set.mem_Ioi, max_lt_iff]
        exact ⟨hαcrit, hαroot⟩
      have hts_in : tStar δ ε u ∈ Set.Ioi (max (tCrit δ) (tRoot δ ε)) := by
        simp only [Set.mem_Ioi, max_lt_iff]
        exact ⟨htCrit_lt_tStar, htRoot_lt_tStar⟩
      have hanti := Ueq_strictAntiOn_branch hδ0 hε0 hε1
      have hltU : Ueq δ ε (tStar δ ε u) < Ueq δ ε α := by
        rw [htStarU]
        exact hUeq
      by_contra hnot
      have hle : tStar δ ε u ≤ α := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hlt' := hanti hts_in hα_in hlt
        linarith
      · subst heq
        exact lt_irrefl _ hltU
  have hPhi : Phi (-(tStar δ ε u)) < Phi (-α) :=
    Phi_strictMono (by linarith)
  have hApos : 0 < 2 * (1 - ε) := by linarith
  have hPpos : 0 < Phi (-α) := Phi_pos _
  have hP'pos : 0 < Phi (-(tStar δ ε u)) := Phi_pos _
  have hA : 0 < 2 * (1 - ε) * Phi (-α) := mul_pos hApos hPpos
  have hA' : 0 < 2 * (1 - ε) * Phi (-(tStar δ ε u)) := mul_pos hApos hP'pos
  have hB : 0 < ε * u := mul_pos hε0 hu0
  have hD : 0 < 2 * (1 - ε) * Phi (-α) + ε * u := by linarith
  have hD' : 0 < 2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u := by linarith
  have hnum : 2 * (1 - ε) * Phi (-(tStar δ ε u)) < 2 * (1 - ε) * Phi (-α) :=
    mul_lt_mul_of_pos_left hPhi hApos
  have hcross : (2 * (1 - ε) * Phi (-(tStar δ ε u))) *
      (2 * (1 - ε) * Phi (-α) + ε * u) <
      (2 * (1 - ε) * Phi (-α)) *
      (2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u) := by
    nlinarith
  unfold fdpInf qStar
  exact (div_lt_div_iff₀ hD' hD).mpr hcross

lemma lemma_C3 {δ ε α ε0 u u0 : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (hε00 : 0 ≤ ε0) (hε01 : ε0 < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε)
    (hu0pos : 0 < u0) (hu0lt : u0 < uStar δ ε)
    (huge : u ≤ u0)
    (htpp : 2 * (1 - ε0) * Phi (-α) + ε0 = u0)
    (hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ) :
    fdpInf ε α u0 > qStar δ ε u := by
  have hb := lemma_C3_boundary hδ0 hε0 hε1 hα0 hε00 hε01 hu0pos hu0lt htpp hC4a
  have hq : qStar δ ε u0 ≥ qStar δ ε u := by
    rcases eq_or_lt_of_le huge with heq | hlt
    · rw [← heq]
    · exact (qStar_strictMonoOn hδ0 hε0 hε1 ⟨hu0, hult⟩ ⟨hu0pos, hu0lt⟩ hlt).le
  linarith

lemma continuous_Phi_neg : Continuous (fun α : ℝ => Phi (-α)) :=
  continuous_Phi.comp continuous_neg

lemma lemma_C3_sharpness {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    ∀ η > 0, ∃ α ε0,
      0 < α ∧ 0 < ε0 ∧ ε0 < 1 ∧
      (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ ∧
      (∃ u0, u < u0 ∧ 2 * (1 - ε0) * Phi (-α) + ε0 = u0 ∧
        fdpInf ε α u0 < qStar δ ε u + η) := by
  intro η hη
  let α0 : ℝ := tStar δ ε u
  let ζ : ℝ := zetaStar δ ε u
  have hζspec := zetaStar_spec hδ0 hε0 hε1 hu0 hult
  have hζmem : ζ ∈ Set.Ioo 0 (zetaMax δ ε) := hζspec.1
  have hζ0 : 0 < ζ := hζmem.1
  have hζmax : ζ < zetaMax δ ε := hζmem.2
  have hUζ : Uzeta δ ε ζ = u := hζspec.2
  have hζ1 : ζ < 1 := lt_of_lt_of_le hζmax (zetaMax_le_one δ ε)
  have hα0pos : 0 < α0 := tStar_pos hδ0 hε0 hε1 hu0 hult
  have hα0crit : tCrit δ < α0 := tStar_gt_tCrit hδ0 hε0 hε1 hu0 hult
  have hz0 : 0 < ε * ζ := mul_pos hε0 hζ0
  have hzlt : ε * ζ < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 hζmax
  have hz1 : ε * ζ < 1 := lt_of_lt_of_le hzlt (epsStar_le_one hδ0)
  have hphi : phiDelta δ α0 = ε * ζ := by
    simpa [α0, ζ, tStar] using tStar_phiDelta hδ0 hε0 hε1 hu0 hult
  have hF : Feps (ε * ζ) α0 = δ := (phiDelta_eq_iff_Feps_eq hα0pos).mp hphi
  have hD : 0 < FepsD (ε * ζ) α0 := by
    have := FepsD_tRoot_pos hδ0 hz0 hzlt
    simpa [α0, ζ, tStar] using this
  have hDcont : ContinuousAt (FepsD (ε * ζ)) α0 := (FepsD_hasDerivAt _ _).continuousAt
  have hevD : ∀ᶠ x in 𝓝 α0, 0 < FepsD (ε * ζ) x :=
    hDcont.tendsto.eventually (Ioi_mem_nhds hD)
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hevD
  have hUadd := Uzeta_eq_zeta_add δ ε ζ
  have htRoot_eq : tRoot δ (ε * ζ) = α0 := by rfl
  rw [htRoot_eq] at hUadd
  have hu_eq : u = 2 * (1 - ζ) * Phi (-α0) + ζ := by
    rw [← hUζ]
    rw [hUadd]
    ring
  let ufun : ℝ → ℝ := fun α => 2 * (1 - ζ) * Phi (-α) + ζ
  let g : ℝ → ℝ := fun α => fdpInf ε α (ufun α)
  have hufun_cont : ContinuousAt ufun α0 := by
    dsimp [ufun]
    exact ((continuous_const.mul continuous_Phi_neg).continuousAt).add continuousAt_const
  have hnum_cont : ContinuousAt (fun α => 2 * (1 - ε) * Phi (-α)) α0 :=
    (continuous_const.mul continuous_Phi_neg).continuousAt
  have hden_cont : ContinuousAt
      (fun α => 2 * (1 - ε) * Phi (-α) + ε * ufun α) α0 :=
    hnum_cont.add (continuousAt_const.mul hufun_cont)
  have hden_pos : 0 < 2 * (1 - ε) * Phi (-α0) + ε * ufun α0 := by
    have hA : 0 < 2 * (1 - ε) * Phi (-α0) := by
      have : 0 < 2 * (1 - ε) := by linarith
      exact mul_pos this (Phi_pos _)
    have hB : 0 < ε * ufun α0 := by
      have huf : ufun α0 = u := by
        dsimp [ufun]
        linarith
      rw [huf]
      exact mul_pos hε0 hu0
    linarith
  have hg_cont : ContinuousAt g α0 := by
    dsimp [g, fdpInf]
    exact hnum_cont.div hden_cont (ne_of_gt hden_pos)
  have hg_val : g α0 = qStar δ ε u := by
    have huf : ufun α0 = u := by
      dsimp [ufun]
      linarith
    dsimp [g, fdpInf, qStar]
    rw [huf]
  have hevg : ∀ᶠ α in 𝓝 α0, g α < qStar δ ε u + η := by
    have hlim : Tendsto g (𝓝 α0) (𝓝 (qStar δ ε u)) := by
      simpa [hg_val] using hg_cont.tendsto
    exact hlim.eventually (Iio_mem_nhds (by linarith : qStar δ ε u < qStar δ ε u + η))
  obtain ⟨s, hspos, hs⟩ := Metric.eventually_nhds_iff.mp hevg
  have hgap : 0 < α0 - tCrit δ := sub_pos.mpr hα0crit
  let d : ℝ := min (min r s) (α0 - tCrit δ)
  have hdpos : 0 < d := lt_min (lt_min hrpos hspos) hgap
  let α : ℝ := α0 - d / 2
  have hα_eq : α = α0 - d / 2 := rfl
  have hαdist : dist α α0 < min r s := by
    have hd_le : d ≤ min r s := min_le_left _ _
    have hminpos : 0 < min r s := lt_min hrpos hspos
    rw [Real.dist_eq]
    have hm : |α - α0| = d / 2 := by
      rw [hα_eq, show α0 - d / 2 - α0 = -(d / 2) by ring, abs_neg,
        abs_of_pos (by linarith : 0 < d / 2)]
    rw [hm]
    linarith
  have hαr : dist α α0 < r := lt_of_lt_of_le hαdist (min_le_left _ _)
  have hαs : dist α α0 < s := lt_of_lt_of_le hαdist (min_le_right _ _)
  have hd_gap : d ≤ α0 - tCrit δ := min_le_right _ _
  have hαcrit : tCrit δ < α := by
    rw [hα_eq]
    linarith
  have hα0lt : α < α0 := by
    rw [hα_eq]
    linarith
  have hαpos : 0 < α := lt_of_le_of_lt (tCrit_nonneg hδ0) hαcrit
  have hFmono : StrictMonoOn (Feps (ε * ζ)) (Set.Icc α α0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc α α0)
    · exact (continuous_iff_continuousAt.mpr fun x => (Feps_hasDerivAt (ε * ζ) x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [Feps_deriv]
      change 0 < FepsD (ε * ζ) x
      apply hr
      have hd_le_r : d ≤ r := le_trans (min_le_left _ _) (min_le_left _ _)
      have hxα0 : α0 - x < d / 2 := by
        rw [hα_eq] at hx
        linarith [hx.1]
      rw [Real.dist_eq, abs_of_neg (by linarith [hx.2] : x - α0 < 0)]
      linarith
  have hFlt : Feps (ε * ζ) α < Feps (ε * ζ) α0 :=
    hFmono ⟨le_refl α, hα0lt.le⟩ ⟨hα0lt.le, le_refl α0⟩ hα0lt
  rw [hF] at hFlt
  have hC4a : (1 - ε * ζ) * EetaSq α + (ε * ζ) * (1 + α ^ 2) < δ := by
    rw [Feps_of_C4a hαpos]
    exact hFlt
  have hu0_lt_u0 : u < ufun α := by
    dsimp [ufun]
    have hPhilt : Phi (-α0) < Phi (-α) := Phi_strictMono (by linarith)
    have h1ζpos : 0 < 1 - ζ := by linarith
    have hmul := mul_lt_mul_of_pos_left hPhilt (by positivity : 0 < 2 * (1 - ζ))
    linarith
  have hgα : g α < qStar δ ε u + η := hs hαs
  refine ⟨α, ζ, hαpos, hζ0, hζ1, ?_, ?_⟩
  · simpa [mul_comm, mul_left_comm, mul_assoc] using hC4a
  · refine ⟨ufun α, hu0_lt_u0, rfl, ?_⟩
    simpa [g] using hgα

/-! ### The reduction (C.1) to (C.4), and Lemma C.2 sharpness -/

lemma epsStar_lt_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : epsStar δ < δ := by
  have h := one_sub_delta_tCrit_eq hδ0 hδ1
  have hwpos : 0 < 1 - 2 * Phi (-(tCrit δ)) := wFun_pos (tCrit_pos hδ0 hδ1)
  have hwlt : 1 - 2 * Phi (-(tCrit δ)) < 1 := by
    have := Phi_pos (-(tCrit δ))
    linarith
  have he1 : 0 < 1 - epsStar δ := sub_pos.mpr (epsStar_lt_one hδ0 hδ1)
  nlinarith

lemma C1_jensen_yFn {α π ε0 : ℝ} (hα : 0 < α) (hπ : 0 ≤ π)
    (hε0 : 0 < ε0) (hε1 : ε0 < 1)
    (hx : xFn α π = (1 - ε0) * (2 * Phi (-α)) + ε0) :
    (1 - ε0) * EetaSq α + ε0 * (1 + α ^ 2) ≤ yFn α π := by
  have h := lemma_C1_jensen hα hε0 hε1
  rw [← hx, yOfX_xFn hα hπ] at h
  exact h

lemma C1_reduction {δ ε α ε0 m x : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α)
    (hε00 : 0 ≤ ε0) (hε01 : ε0 < 1)
    (hx : x = (1 - ε0) * (2 * Phi (-α)) + ε0)
    (hm : (1 - ε0) * EetaSq α + ε0 * (1 + α ^ 2) ≤ m)
    (hC1a : (1 - ε) * EetaSq α + ε * m < δ)
    (hC1b : (1 - ε) * (2 * Phi (-α)) + ε * x < δ) :
    (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ ∧
      (1 - ε * ε0) * (2 * Phi (-α)) + ε * ε0 < min δ 1 := by
  have hz0 : 0 ≤ ε * ε0 := mul_nonneg hε0.le hε00
  have hz1 : ε * ε0 < 1 := by
    have h1 : ε * ε0 < ε * 1 := mul_lt_mul_of_pos_left hε01 hε0
    have h2 : ε * 1 < 1 := by simpa using hε1
    linarith
  have hC4a : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ := by
    have heq : (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) =
        (1 - ε) * EetaSq α + ε * ((1 - ε0) * EetaSq α + ε0 * (1 + α ^ 2)) := by ring
    rw [heq]
    nlinarith
  have hC4bδ : (1 - ε * ε0) * (2 * Phi (-α)) + ε * ε0 < δ := by
    have heq : (1 - ε * ε0) * (2 * Phi (-α)) + ε * ε0 =
        (1 - ε) * (2 * Phi (-α)) + ε * ((1 - ε0) * (2 * Phi (-α)) + ε0) := by ring
    rw [heq, ← hx]
    exact hC1b
  have hx1 : 2 * Phi (-α) < 1 := by
    have h : Phi (-α) < Phi (0 : ℝ) := Phi_strictMono (by linarith)
    rw [Phi_zero] at h
    linarith
  have hC4b1 : (1 - ε * ε0) * (2 * Phi (-α)) + ε * ε0 < 1 := by
    have h1 : (1 - ε * ε0) * (2 * Phi (-α)) < (1 - ε * ε0) * 1 :=
      mul_lt_mul_of_pos_left hx1 (by linarith)
    nlinarith
  exact ⟨hC4a, lt_min hC4bδ hC4b1⟩

lemma C4b_at_tCrit_epsStar {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - epsStar δ) * (2 * Phi (-(tCrit δ))) + epsStar δ = δ := by
  have h := one_sub_delta_tCrit_eq hδ0 hδ1
  have h' : 1 - δ = (1 - 2 * Phi (-(tCrit δ))) * (1 - epsStar δ) := h
  linarith

lemma B_eq_uStar_of_DT {δ ε e : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (hDT : epsStar δ < ε) (he : ε * e = epsStar δ) :
    2 * (1 - e) * Phi (-(tCrit δ)) + e = uStar δ ε := by
  have hes1 : epsStar δ < 1 := epsStar_lt_one hδ0 hδ1
  have h1δ : 1 - δ = (1 - 2 * Phi (-(tCrit δ))) * (1 - epsStar δ) :=
    one_sub_delta_tCrit_eq hδ0 hδ1
  have he1 : 1 - e = (ε - epsStar δ) / ε := by
    field_simp [hε0.ne']
    linarith
  unfold uStar
  rw [if_pos ⟨hδ1, hDT⟩]
  rw [he1]
  have hden : ε * (1 - epsStar δ) ≠ 0 := by
    have : 0 < 1 - epsStar δ := by linarith
    positivity
  field_simp [hε0.ne', show 1 - epsStar δ ≠ 0 by linarith, hden]
  nlinarith

lemma C2_sharpness {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ η > 0, ∃ α ε0,
      0 < α ∧ 0 < ε0 ∧ ε0 < 1 ∧
      (1 - ε * ε0) * EetaSq α + (ε * ε0) * (1 + α ^ 2) < δ ∧
      (1 - ε * ε0) * (2 * Phi (-α)) + (ε * ε0) < min δ 1 ∧
      uStar δ ε - η < 2 * (1 - ε0) * Phi (-α) + ε0 := by
  intro η hη
  by_cases hDT : δ < 1 ∧ epsStar δ < ε
  · have hδ1 : δ < 1 := hDT.1
    have hlt : epsStar δ < ε := hDT.2
    have hes0 : 0 < epsStar δ := epsStar_pos hδ0 hδ1
    have hes1 : epsStar δ < 1 := epsStar_lt_one hδ0 hδ1
    let estar : ℝ := epsStar δ / ε
    have hestar0 : 0 < estar := div_pos hes0 hε0
    have hestar1 : estar < 1 := (div_lt_one hε0).mpr hlt
    have hεestar : ε * estar = epsStar δ := by
      dsimp [estar]
      field_simp [hε0.ne']
    have hBstar : 2 * (1 - estar) * Phi (-(tCrit δ)) + estar = uStar δ ε :=
      B_eq_uStar_of_DT hδ0 hδ1 hε0 hlt hεestar
    have htcpos : 0 < tCrit δ := tCrit_pos hδ0 hδ1
    have hwpos : 0 < 1 - 2 * Phi (-(tCrit δ)) := wFun_pos htcpos
    let d : ℝ := min (estar / 2) (η / 2)
    have hdpos : 0 < d := lt_min (by linarith) (by linarith)
    let e0 : ℝ := estar - d / 2
    have he00 : 0 < e0 := by
      have hdle : d ≤ estar / 2 := min_le_left _ _
      dsimp [e0]
      linarith
    have he01 : e0 < 1 := by
      have hdpos' : 0 < d := hdpos
      dsimp [e0]
      linarith
    have he0lt : e0 < estar := by
      dsimp [e0]
      linarith
    have hzlt : ε * e0 < epsStar δ := by
      rw [← hεestar]
      exact mul_lt_mul_of_pos_left he0lt hε0
    have hFlt : Feps (ε * e0) (tCrit δ) < δ := by
      calc
        Feps (ε * e0) (tCrit δ) < Feps (epsStar δ) (tCrit δ) :=
          Feps_strictMono_eps htcpos hzlt
        _ = δ := Feps_epsStar_tCrit hδ0 hδ1
    have hC4a : (1 - ε * e0) * EetaSq (tCrit δ) + (ε * e0) * (1 + (tCrit δ) ^ 2) < δ := by
      rw [Feps_of_C4a htcpos]
      exact hFlt
    have hC4b_eq : (1 - epsStar δ) * (2 * Phi (-(tCrit δ))) + epsStar δ = δ :=
      C4b_at_tCrit_epsStar hδ0 hδ1
    have hC4bδ : (1 - ε * e0) * (2 * Phi (-(tCrit δ))) + (ε * e0) < δ := by
      have h1 : (1 - ε * e0) * (2 * Phi (-(tCrit δ))) + (ε * e0) =
          2 * Phi (-(tCrit δ)) + (ε * e0) * (1 - 2 * Phi (-(tCrit δ))) := by ring
      have h2 : (1 - epsStar δ) * (2 * Phi (-(tCrit δ))) + epsStar δ =
          2 * Phi (-(tCrit δ)) + epsStar δ * (1 - 2 * Phi (-(tCrit δ))) := by ring
      have hlt := mul_lt_mul_of_pos_right hzlt hwpos
      linarith [h1, h2, hC4b_eq, hlt]
    have hC4b1 : (1 - ε * e0) * (2 * Phi (-(tCrit δ))) + (ε * e0) < 1 := by
      have hz1 : ε * e0 < 1 := by
        have h1 : ε * e0 < ε * 1 := mul_lt_mul_of_pos_left he01 hε0
        have h2 : ε * 1 < 1 := by simpa using hε1
        linarith
      have hP : 2 * Phi (-(tCrit δ)) < 1 := by
        have h := Phi_strictMono (show -(tCrit δ) < (0 : ℝ) by linarith)
        rw [Phi_zero] at h
        linarith
      have hpos1 : 0 < 1 - ε * e0 := by linarith
      have hmul := mul_lt_mul_of_pos_left hP hpos1
      nlinarith
    have htpp : uStar δ ε - η < 2 * (1 - e0) * Phi (-(tCrit δ)) + e0 := by
      have hBdiff : (2 * (1 - estar) * Phi (-(tCrit δ)) + estar) -
          (2 * (1 - e0) * Phi (-(tCrit δ)) + e0) =
          (1 - 2 * Phi (-(tCrit δ))) * (estar - e0) := by ring
      have hdle : d ≤ η / 2 := min_le_right _ _
      have hestardiff : estar - e0 = d / 2 := by dsimp [e0]; ring
      have hdiffpos : estar - e0 < η := by
        rw [hestardiff]
        linarith
      have hwlt : 1 - 2 * Phi (-(tCrit δ)) < 1 := by
        have := Phi_pos (-(tCrit δ))
        linarith
      have hBlt : 2 * (1 - e0) * Phi (-(tCrit δ)) + e0 > uStar δ ε - η := by
        rw [← hBstar]
        have hmulpos : 0 < estar - e0 := by linarith
        nlinarith
      exact hBlt
    refine ⟨tCrit δ, e0, htcpos, he00, he01, ?_, ?_, htpp⟩
    · exact hC4a
    · exact lt_min hC4bδ hC4b1
  · have hus : uStar δ ε = 1 := by
      unfold uStar
      rw [if_neg hDT]
    let q : ℝ := min (1 / 2) (η / 2)
    have hqpos : 0 < q := lt_min (by norm_num) (by linarith)
    let e0 : ℝ := 1 - q
    have he00 : 0 < e0 := by
      have hqle : q ≤ 1 / 2 := min_le_left _ _
      dsimp [e0]
      linarith
    have he01 : e0 < 1 := by
      dsimp [e0]
      linarith
    have he0_gt : 1 - η < e0 := by
      have hqle : q ≤ η / 2 := min_le_right _ _
      dsimp [e0]
      linarith
    have hz1 : ε * e0 < 1 := by
      have h1 : ε * e0 < ε * 1 := mul_lt_mul_of_pos_left he01 hε0
      have h2 : ε * 1 < 1 := by simpa using hε1
      linarith
    have hz0 : 0 < ε * e0 := mul_pos hε0 he00
    by_cases hδ1 : δ < 1
    · have hle_es : ε ≤ epsStar δ := by
        by_contra hnot
        exact hDT ⟨hδ1, lt_of_not_ge hnot⟩
      have htcpos : 0 < tCrit δ := tCrit_pos hδ0 hδ1
      have hzlt : ε * e0 < epsStar δ := by
        have : ε * e0 < ε * 1 := mul_lt_mul_of_pos_left he01 hε0
        exact lt_of_lt_of_le (by simpa using this) hle_es
      have hFlt : Feps (ε * e0) (tCrit δ) < δ := by
        calc
          Feps (ε * e0) (tCrit δ) < Feps (epsStar δ) (tCrit δ) :=
            Feps_strictMono_eps htcpos hzlt
          _ = δ := Feps_epsStar_tCrit hδ0 hδ1
      have hC4a : (1 - ε * e0) * EetaSq (tCrit δ) + (ε * e0) * (1 + (tCrit δ) ^ 2) < δ := by
        rw [Feps_of_C4a htcpos]
        exact hFlt
      have hC4b_eq : (1 - epsStar δ) * (2 * Phi (-(tCrit δ))) + epsStar δ = δ :=
        C4b_at_tCrit_epsStar hδ0 hδ1
      have hwpos : 0 < 1 - 2 * Phi (-(tCrit δ)) := wFun_pos htcpos
      have hC4bδ : (1 - ε * e0) * (2 * Phi (-(tCrit δ))) + (ε * e0) < δ := by
        have h1 : (1 - ε * e0) * (2 * Phi (-(tCrit δ))) + (ε * e0) =
            2 * Phi (-(tCrit δ)) + (ε * e0) * (1 - 2 * Phi (-(tCrit δ))) := by ring
        have h2 : (1 - epsStar δ) * (2 * Phi (-(tCrit δ))) + epsStar δ =
            2 * Phi (-(tCrit δ)) + epsStar δ * (1 - 2 * Phi (-(tCrit δ))) := by ring
        have hlt := mul_lt_mul_of_pos_right hzlt hwpos
        linarith [h1, h2, hC4b_eq, hlt]
      have hC4b1 : (1 - ε * e0) * (2 * Phi (-(tCrit δ))) + (ε * e0) < 1 := by
        have hP : 2 * Phi (-(tCrit δ)) < 1 := by
          have h := Phi_strictMono (show -(tCrit δ) < (0 : ℝ) by linarith)
          rw [Phi_zero] at h
          linarith
        have hpos1 : 0 < 1 - ε * e0 := by linarith
        have hmul := mul_lt_mul_of_pos_left hP hpos1
        nlinarith
      have htpp : uStar δ ε - η < 2 * (1 - e0) * Phi (-(tCrit δ)) + e0 := by
        rw [hus]
        have hP : 0 < Phi (-(tCrit δ)) := Phi_pos _
        have h1ε : 0 < 1 - e0 := by linarith
        have hterm : 0 < 2 * (1 - e0) * Phi (-(tCrit δ)) := by positivity
        linarith
      refine ⟨tCrit δ, e0, htcpos, he00, he01, hC4a, lt_min hC4bδ hC4b1, htpp⟩
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      have hD0 : FepsD (ε * e0) 0 < 0 := by
        unfold FepsD rFun
        have hφ : 0 < phi 0 := phi_pos 0
        simp only [neg_zero, Phi_zero, mul_zero, sub_zero]
        have h1 : 0 < 1 - ε * e0 := by linarith
        nlinarith
      have hcont : ContinuousAt (FepsD (ε * e0)) 0 := (FepsD_hasDerivAt _ _).continuousAt
      have hev : ∀ᶠ x in 𝓝 (0 : ℝ), FepsD (ε * e0) x < 0 :=
        hcont.tendsto.eventually (Iio_mem_nhds hD0)
      obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      let α : ℝ := r / 2
      have hαpos : 0 < α := by dsimp [α]; linarith
      have hanti : StrictAntiOn (Feps (ε * e0)) (Set.Icc 0 r) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
        · exact (continuous_iff_continuousAt.mpr fun x => (Feps_hasDerivAt (ε * e0) x).continuousAt).continuousOn
        · intro x hx
          rw [interior_Icc] at hx
          rw [Feps_deriv]
          change FepsD (ε * e0) x < 0
          apply hr
          have hx0 : 0 ≤ x := hx.1.le
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
          linarith [hx.2]
      have hFlt1 : Feps (ε * e0) α < Feps (ε * e0) 0 := by
        apply hanti
        · exact ⟨le_refl 0, hrpos.le⟩
        · exact ⟨hαpos.le, by dsimp [α]; linarith⟩
        · exact hαpos
      rw [Feps_zero] at hFlt1
      have hC4a : (1 - ε * e0) * EetaSq α + (ε * e0) * (1 + α ^ 2) < δ := by
        rw [Feps_of_C4a hαpos]
        linarith
      have hC4b1 : (1 - ε * e0) * (2 * Phi (-α)) + (ε * e0) < 1 := by
        have hP : 2 * Phi (-α) < 1 := by
          have h := Phi_strictMono (show -α < (0 : ℝ) by linarith)
          rw [Phi_zero] at h
          linarith
        have hpos1 : 0 < 1 - ε * e0 := by linarith
        have hmul := mul_lt_mul_of_pos_left hP hpos1
        nlinarith
      have hC4bδ : (1 - ε * e0) * (2 * Phi (-α)) + (ε * e0) < δ := by
        nlinarith
      have htpp : uStar δ ε - η < 2 * (1 - e0) * Phi (-α) + e0 := by
        rw [hus]
        have hP : 0 < Phi (-α) := Phi_pos _
        have h1ε : 0 < 1 - e0 := by linarith
        have hterm : 0 < 2 * (1 - e0) * Phi (-α) := by positivity
        linarith
      refine ⟨α, e0, hαpos, he00, he01, hC4a, lt_min hC4bδ hC4b1, htpp⟩

end
end LassoFDR
