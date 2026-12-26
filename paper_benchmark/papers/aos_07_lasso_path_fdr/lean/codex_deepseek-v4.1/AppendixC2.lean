import Tradeoff

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Basic facts about `tCrit`, `tRoot`, and the restricted branch -/

lemma tCrit_eq_zero_of_one_le {δ : ℝ} (hδ : 1 ≤ δ) : tCrit δ = 0 := by
  apply le_antisymm ?_ (tCrit_nonneg (by linarith))
  have hmem : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ deltaCrit t ≤ δ} := by
    refine ⟨le_refl 0, ?_⟩
    rw [deltaCrit_zero]
    exact hδ
  exact csInf_le (tCrit_set_bddBelow δ) hmem

lemma tRoot_pos_of_lt_epsStar {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hεlt : ε < epsStar δ) : 0 < tRoot δ ε := by
  by_cases hδ1 : δ < 1
  · have hcrit := tCrit_pos hδ0 hδ1
    have hgt := tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε0 hεlt
    linarith
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
    rw [hes] at hεlt
    exact tRoot_pos_of_one_le hδ0 hδ hε0 hεlt

lemma tRoot_gt_tCrit_of_lt_epsStar {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hεlt : ε < epsStar δ) : tCrit δ < tRoot δ ε := by
  by_cases hδ1 : δ < 1
  · exact tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε0 hεlt
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
    rw [hes] at hεlt
    rw [tCrit_eq_zero_of_one_le hδ]
    exact tRoot_pos_of_one_le hδ0 hδ hε0 hεlt

lemma tRoot_phiDelta_branch {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hεlt : ε < epsStar δ) : phiDelta δ (tRoot δ ε) = ε := by
  by_cases hδ1 : δ < 1
  · exact tRoot_phiDelta_of_lt_one hδ0 hδ1 hε0 hεlt
  · have hδ : 1 ≤ δ := le_of_not_gt hδ1
    have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
    rw [hes] at hεlt
    exact tRoot_phiDelta_of_one_le hδ0 hδ hε0 hεlt

lemma tRoot_epsStar {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tRoot δ (epsStar δ) = tCrit δ := by
  unfold tRoot
  rw [dif_pos hδ0, dif_pos hδ1]
  have hnot : ¬ (0 < epsStar δ ∧ epsStar δ < epsStar δ) := by simp
  rw [dif_neg hnot]

lemma zetaMax_lt_epsStar_div {δ ε : ℝ} : zetaMax δ ε ≤ epsStar δ / ε := by
  unfold zetaMax
  exact min_le_right _ _

lemma eps_mul_lt_epsStar_of_lt_zetaMax {δ ε ζ : ℝ} (hε0 : 0 < ε)
    (hζ : ζ < zetaMax δ ε) : ε * ζ < epsStar δ := by
  by_cases hle : epsStar δ / ε ≤ 1
  · have hzm : zetaMax δ ε = epsStar δ / ε := min_eq_right hle
    rw [hzm] at hζ
    have := mul_lt_mul_of_pos_left hζ hε0
    rwa [mul_div_cancel₀ _ hε0.ne'] at this
  · push_neg at hle
    have hzm : zetaMax δ ε = 1 := min_eq_left hle.le
    rw [hzm] at hζ
    have hεlt : ε < epsStar δ := by
      have := (lt_div_iff₀ hε0).mp hle
      simpa using this
    have hthis : ζ * ε < ε := by
      have := mul_lt_mul_of_pos_right hζ hε0
      simpa using this
    have hεζ : ε * ζ < ε := by
      rw [mul_comm ε ζ]
      exact hthis
    linarith

lemma eps_mul_pos_of_pos {ε ζ : ℝ} (hε0 : 0 < ε) (hζ0 : 0 < ζ) : 0 < ε * ζ :=
  mul_pos hε0 hζ0

/-! ### Derivative and positivity facts for `tRoot` -/

lemma deltaCrit_lt_of_gt_tCrit {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht : tCrit δ < t) : deltaCrit t < δ := by
  have ht0 : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_trans (tCrit_nonneg hδ0) ht.le)
  have hcrit0 : tCrit δ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (tCrit_nonneg hδ0)
  have hanti := deltaCrit_strictAntiOn hcrit0 ht0 ht
  rwa [deltaCrit_tCrit_eq hδ0 hδ1] at hanti

lemma FepsD_tRoot_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hεlt : ε < epsStar δ) : 0 < FepsD ε (tRoot δ ε) := by
  have htpos : 0 < tRoot δ ε := tRoot_pos_of_lt_epsStar hδ0 hε0 hεlt
  have hphi : phiDelta δ (tRoot δ ε) = ε := tRoot_phiDelta_branch hδ0 hε0 hεlt
  have hFeq := FepsD_phiDelta_eq (δ := δ) htpos
  rw [hphi] at hFeq
  rw [hFeq]
  have hD : 0 < Dfun (tRoot δ ε) := Dfun_pos _
  have hh : 0 < hFun (tRoot δ ε) := hFun_pos htpos
  have hgap : 0 < δ - deltaCrit (tRoot δ ε) := by
    by_cases hδ1 : δ < 1
    · have := deltaCrit_lt_of_gt_tCrit hδ0 hδ1
        (tRoot_gt_tCrit_of_lt_one hδ0 hδ1 hε0 hεlt)
      linarith
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      have := deltaCrit_lt_one htpos
      linarith
  exact div_pos (mul_pos (by linarith) hgap) hh

lemma wFun_tendsto_atTop : Tendsto wFun atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 - 2 * Phi (-t)) atTop (𝓝 (1 - 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_neg_Phi_zero.const_mul 2)
  simpa [wFun] using h

lemma hasDerivAt_tRoot {δ ε0 : ℝ} (hδ0 : 0 < δ)
    (hε0 : 0 < ε0) (hεlt : ε0 < epsStar δ) :
    HasDerivAt (fun ε => tRoot δ ε) (- hFun (tRoot δ ε0) / FepsD ε0 (tRoot δ ε0)) ε0 := by
  set t0 : ℝ := tRoot δ ε0 with ht0def
  have ht0pos : 0 < t0 := tRoot_pos_of_lt_epsStar hδ0 hε0 hεlt
  have hh : hFun t0 ≠ 0 := (hFun_pos ht0pos).ne'
  have hphi : phiDelta δ t0 = ε0 := tRoot_phiDelta_branch hδ0 hε0 hεlt
  have hFpos : 0 < FepsD ε0 t0 := FepsD_tRoot_pos hδ0 hε0 hεlt
  have hfderiv : HasDerivAt (phiDelta δ) (-(FepsD ε0 t0) / hFun t0) t0 := by
    have h := phiDelta_hasDerivAt (δ := δ) ht0pos
    rwa [hphi] at h
  have hf' : (-(FepsD ε0 t0) / hFun t0) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hFpos.ne') hh
  have hcont : ContinuousAt (fun ε => tRoot δ ε) ε0 :=
    continuousAt_tRoot_branch hδ0 hε0 hεlt
  have hev : ∀ᶠ y in 𝓝 ε0, phiDelta δ (tRoot δ y) = y := by
    filter_upwards [Ioo_mem_nhds hε0 hεlt] with y hy
    exact tRoot_phiDelta_branch hδ0 hy.1 hy.2
  have hder := HasDerivAt.of_local_left_inverse hcont hfderiv hf' hev
  convert hder using 1
  field_simp [hh, hFpos.ne']

/-! ### The curve `U` and the `ζ`-parametrization of the larger-root branch -/

/-- The value of `u` for which `t` solves (C.6). -/
def Ueq (δ ε t : ℝ) : ℝ :=
  1 - wFun t * (Feps ε t - δ) / (ε * hFun t)

/-- On the larger-root branch `t = tRoot δ (ε ζ)`, this is the corresponding `u`. -/
def Uzeta (δ ε ζ : ℝ) : ℝ :=
  1 - (1 - ζ) * wFun (tRoot δ (ε * ζ))

lemma Uzeta_eq_zeta_add (δ ε ζ : ℝ) :
    Uzeta δ ε ζ = ζ + 2 * (1 - ζ) * Phi (-(tRoot δ (ε * ζ))) := by
  unfold Uzeta wFun
  ring

lemma Uzeta_eq_Ueq {δ ε ζ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hζ0 : 0 < ζ) (hζlt : ζ < zetaMax δ ε) :
    Uzeta δ ε ζ = Ueq δ ε (tRoot δ (ε * ζ)) := by
  have hsig0 : 0 < ε * ζ := mul_pos hε0 hζ0
  have hsiglt : ε * ζ < epsStar δ := eps_mul_lt_epsStar_of_lt_zetaMax hε0 hζlt
  have htpos : 0 < tRoot δ (ε * ζ) := tRoot_pos_of_lt_epsStar hδ0 hsig0 hsiglt
  have hh : hFun (tRoot δ (ε * ζ)) ≠ 0 := (hFun_pos htpos).ne'
  have hphi : phiDelta δ (tRoot δ (ε * ζ)) = ε * ζ :=
    tRoot_phiDelta_branch hδ0 hsig0 hsiglt
  have hF : Feps (ε * ζ) (tRoot δ (ε * ζ)) = δ :=
    (phiDelta_eq_iff_Feps_eq htpos).mp hphi
  have hFε : Feps ε (tRoot δ (ε * ζ)) =
      Feps (ε * ζ) (tRoot δ (ε * ζ)) +
        ε * (1 - ζ) * hFun (tRoot δ (ε * ζ)) := by
    rw [Feps_eq_two_g_add, Feps_eq_two_g_add]
    ring
  have hcalc : wFun (tRoot δ (ε * ζ)) *
      (ε * (1 - ζ) * hFun (tRoot δ (ε * ζ))) /
        (ε * hFun (tRoot δ (ε * ζ))) = (1 - ζ) * wFun (tRoot δ (ε * ζ)) := by
    field_simp [hε0.ne', hh]
  unfold Ueq Uzeta
  rw [hFε, hF]
  have hsub : δ + ε * (1 - ζ) * hFun (tRoot δ (ε * ζ)) - δ =
      ε * (1 - ζ) * hFun (tRoot δ (ε * ζ)) := by ring
  rw [hsub, hcalc]

lemma hasDerivAt_Uzeta {δ ε ζ0 : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hζ0 : 0 < ζ0) (hζlt : ζ0 < zetaMax δ ε) :
    HasDerivAt (fun ζ => Uzeta δ ε ζ)
      (wFun (tRoot δ (ε * ζ0)) +
        2 * (1 - ζ0) * phi (tRoot δ (ε * ζ0)) *
          (ε * hFun (tRoot δ (ε * ζ0)) / FepsD (ε * ζ0) (tRoot δ (ε * ζ0)))) ζ0 := by
  set s0 : ℝ := ε * ζ0 with hs0def
  set t0 : ℝ := tRoot δ s0 with ht0def
  have hs0 : 0 < s0 := mul_pos hε0 hζ0
  have hslt : s0 < epsStar δ := eps_mul_lt_epsStar_of_lt_zetaMax hε0 hζlt
  have ht0pos : 0 < t0 := tRoot_pos_of_lt_epsStar hδ0 hs0 hslt
  have hFpos : 0 < FepsD s0 t0 := FepsD_tRoot_pos hδ0 hs0 hslt
  have hhpos : 0 < hFun t0 := hFun_pos ht0pos
  -- affine map ζ ↦ ε * ζ
  have hlin : HasDerivAt (fun ζ : ℝ => ε * ζ) ε ζ0 := by
    simpa using (hasDerivAt_id ζ0).const_mul ε
  -- tRoot ∘ (ε * ·)
  have htroot : HasDerivAt (fun ζ : ℝ => tRoot δ (ε * ζ)) (ε * (- hFun t0 / FepsD s0 t0)) ζ0 := by
    have h := (hasDerivAt_tRoot hδ0 hs0 hslt).comp ζ0 hlin
    have hderiv : (- hFun t0 / FepsD s0 t0) * ε = ε * (- hFun t0 / FepsD s0 t0) := by ring
    rw [hderiv] at h
    simpa [Function.comp_def, hs0def, ht0def] using h
  -- wFun ∘ tRoot
  have hw : HasDerivAt (fun ζ : ℝ => wFun (tRoot δ (ε * ζ)))
      (2 * phi t0 * (ε * (- hFun t0 / FepsD s0 t0))) ζ0 := by
    have h := (wFun_hasDerivAt t0).comp ζ0 htroot
    simpa [Function.comp_def, ht0def] using h
  have hlin1 : HasDerivAt (fun ζ : ℝ => 1 - ζ) (-1) ζ0 := by
    simpa using (hasDerivAt_id ζ0).const_sub 1
  have hprod : HasDerivAt (fun ζ : ℝ => (1 - ζ) * wFun (tRoot δ (ε * ζ)))
      (-1 * wFun t0 + (1 - ζ0) * (2 * phi t0 * (ε * (- hFun t0 / FepsD s0 t0)))) ζ0 := by
    have h := hlin1.mul hw
    simpa [ht0def] using h
  have hU : HasDerivAt (fun ζ : ℝ => 1 - (1 - ζ) * wFun (tRoot δ (ε * ζ)))
      (0 - (-1 * wFun t0 + (1 - ζ0) * (2 * phi t0 * (ε * (- hFun t0 / FepsD s0 t0))))) ζ0 := by
    exact (hasDerivAt_const ζ0 (1 : ℝ)).sub hprod
  convert hU using 1
  field_simp [hFpos.ne']
  try ring

lemma Uzeta_deriv_pos {δ ε ζ0 : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε)
    (hζ0 : 0 < ζ0) (hζlt : ζ0 < zetaMax δ ε) :
    0 < wFun (tRoot δ (ε * ζ0)) +
        2 * (1 - ζ0) * phi (tRoot δ (ε * ζ0)) *
          (ε * hFun (tRoot δ (ε * ζ0)) / FepsD (ε * ζ0) (tRoot δ (ε * ζ0))) := by
  have hs0 : 0 < ε * ζ0 := mul_pos hε0 hζ0
  have hslt : ε * ζ0 < epsStar δ := eps_mul_lt_epsStar_of_lt_zetaMax hε0 hζlt
  have ht0pos : 0 < tRoot δ (ε * ζ0) := tRoot_pos_of_lt_epsStar hδ0 hs0 hslt
  have hwpos : 0 < wFun (tRoot δ (ε * ζ0)) := wFun_pos ht0pos
  have hphipos : 0 < phi (tRoot δ (ε * ζ0)) := phi_pos _
  have hhpos : 0 < hFun (tRoot δ (ε * ζ0)) := hFun_pos ht0pos
  have hFpos : 0 < FepsD (ε * ζ0) (tRoot δ (ε * ζ0)) := FepsD_tRoot_pos hδ0 hs0 hslt
  have h1z : 0 < 1 - ζ0 := by
    have hle : zetaMax δ ε ≤ 1 := zetaMax_le_one δ ε
    linarith
  have hfrac : 0 < ε * hFun (tRoot δ (ε * ζ0)) / FepsD (ε * ζ0) (tRoot δ (ε * ζ0)) :=
    div_pos (mul_pos hε0 hhpos) hFpos
  have hterm : 0 < 2 * (1 - ζ0) * phi (tRoot δ (ε * ζ0)) *
      (ε * hFun (tRoot δ (ε * ζ0)) / FepsD (ε * ζ0) (tRoot δ (ε * ζ0))) := by
    positivity
  linarith

lemma continuousOn_Uzeta {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    ContinuousOn (fun ζ => Uzeta δ ε ζ) (Set.Ioo 0 (zetaMax δ ε)) := by
  intro ζ0 hζ0
  exact (hasDerivAt_Uzeta hδ0 hε0 hζ0.1 hζ0.2).continuousAt.continuousWithinAt

lemma Uzeta_strictMonoOn {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    StrictMonoOn (fun ζ => Uzeta δ ε ζ) (Set.Ioo 0 (zetaMax δ ε)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (zetaMax δ ε)) (continuousOn_Uzeta hδ0 hε0)
  intro ζ hζ
  rw [interior_Ioo] at hζ
  have hder := (hasDerivAt_Uzeta hδ0 hε0 hζ.1 hζ.2).deriv
  rw [hder]
  exact Uzeta_deriv_pos hδ0 hε0 hζ.1 hζ.2

/-! ### Limits and monotonicity of `Uzeta` -/

lemma tRoot_comp_tendsto_atTop {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    Tendsto (fun ζ : ℝ => tRoot δ (ε * ζ)) (𝓝[>] (0 : ℝ)) atTop := by
  have hlin : Tendsto (fun ζ : ℝ => ε * ζ) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid0 : Tendsto (fun ζ : ℝ => ζ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using tendsto_id
      have h : Tendsto (fun ζ : ℝ => ε * ζ) (𝓝 (0 : ℝ)) (𝓝 (ε * 0)) :=
        (tendsto_const_nhds (x := ε)).mul hid0
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact mul_pos hε0 hζ
  have hcomp := (tRoot_tendsto_atTop hδ0).comp hlin
  simpa [Function.comp_def] using hcomp

lemma Uzeta_tendsto_zero {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    Tendsto (fun ζ => Uzeta δ ε ζ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have htr := tRoot_comp_tendsto_atTop hδ0 hε0
  have hw : Tendsto (fun ζ : ℝ => wFun (tRoot δ (ε * ζ))) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    wFun_tendsto_atTop.comp htr
  have h1z : Tendsto (fun ζ : ℝ => 1 - ζ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Tendsto (fun ζ : ℝ => 1 - ζ) (𝓝 (0 : ℝ)) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  have hprod := h1z.mul hw
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
  simpa [Uzeta] using h

lemma one_sub_zetaMax_mul_wFun_tCrit_eq_uStar {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hlt : epsStar δ < ε) :
    1 - (1 - zetaMax δ ε) * wFun (tCrit δ) = uStar δ ε := by
  have hes1 : epsStar δ < 1 := epsStar_lt_one hδ0 hδ1
  have h1e : 1 - epsStar δ ≠ 0 := (sub_pos.mpr hes1).ne'
  have hδeq : 1 - δ = (1 - 2 * Phi (-(tCrit δ))) * (1 - epsStar δ) :=
    one_sub_delta_tCrit_eq hδ0 hδ1
  have hwval : 1 - 2 * Phi (-(tCrit δ)) = (1 - δ) / (1 - epsStar δ) := by
    rw [eq_div_iff h1e]
    exact hδeq.symm
  rw [uStar, if_pos ⟨hδ1, hlt⟩, zetaMax_eq_of_DT hδ0 hδ1 hε0 hε1 hlt]
  unfold wFun
  rw [hwval]
  field_simp [hε0.ne', h1e]
  try ring

lemma Uzeta_tendsto_uStar_of_DT {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hlt : epsStar δ < ε) :
    Tendsto (fun ζ => Uzeta δ ε ζ) (𝓝[<] (zetaMax δ ε)) (𝓝 (uStar δ ε)) := by
  have hzm : zetaMax δ ε = epsStar δ / ε := zetaMax_eq_of_DT hδ0 hδ1 hε0 hε1 hlt
  rw [← one_sub_zetaMax_mul_wFun_tCrit_eq_uStar hδ0 hδ1 hε0 hε1 hlt, hzm]
  have ht : Tendsto (fun ζ : ℝ => tRoot δ (ε * ζ)) (𝓝[<] (epsStar δ / ε))
      (𝓝 (tCrit δ)) := tRoot_tendsto_tCrit hδ0 hδ1 hε0
  have hw : Tendsto (fun ζ : ℝ => wFun (tRoot δ (ε * ζ))) (𝓝[<] (epsStar δ / ε))
      (𝓝 (wFun (tCrit δ))) := (continuous_wFun.tendsto (tCrit δ)).comp ht
  have h1z : Tendsto (fun ζ : ℝ => 1 - ζ) (𝓝[<] (epsStar δ / ε))
      (𝓝 (1 - epsStar δ / ε)) := by
    have h : Tendsto (fun ζ : ℝ => 1 - ζ) (𝓝 (epsStar δ / ε))
        (𝓝 (1 - epsStar δ / ε)) := tendsto_const_nhds.sub tendsto_id
    exact h.mono_left nhdsWithin_le_nhds
  have hprod := h1z.mul hw
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
  simpa [Uzeta] using h

lemma Uzeta_tendsto_one_of_tRoot_tendsto {δ ε L : ℝ}
    (ht : Tendsto (fun ζ : ℝ => tRoot δ (ε * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    Tendsto (fun ζ => Uzeta δ ε ζ) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hw : Tendsto (fun ζ : ℝ => wFun (tRoot δ (ε * ζ))) (𝓝[<] (1 : ℝ))
      (𝓝 (wFun L)) := (continuous_wFun.tendsto L).comp ht
  have h1z : Tendsto (fun ζ : ℝ => 1 - ζ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ζ : ℝ => 1 - ζ) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  have hprod := h1z.mul hw
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hprod
  simpa [Uzeta] using h

lemma Uzeta_tendsto_uStar_of_not_DT {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnd : ¬ (δ < 1 ∧ epsStar δ < ε)) :
    Tendsto (fun ζ => Uzeta δ ε ζ) (𝓝[<] (zetaMax δ ε)) (𝓝 (uStar δ ε)) := by
  have hzm : zetaMax δ ε = 1 := zetaMax_eq_one_of_not_DT hδ0 hε0 hε1 hnd
  have hus : uStar δ ε = 1 := by unfold uStar; rw [if_neg hnd]
  rw [hzm, hus]
  have ht : Tendsto (fun ζ : ℝ => tRoot δ (ε * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 (tRoot δ ε)) := by
    by_cases hδ1 : δ < 1
    · have hle : ε ≤ epsStar δ := by
        by_contra hgt
        push_neg at hgt
        exact hnd ⟨hδ1, hgt⟩
      by_cases heq : ε = epsStar δ
      · have htr := tRoot_tendsto_tCrit hδ0 hδ1 hε0
        have hdiv : epsStar δ / ε = 1 := by rw [← heq, div_self hε0.ne']
        rw [hdiv] at htr
        have hroot : tRoot δ ε = tCrit δ := by rw [heq, tRoot_epsStar hδ0 hδ1]
        rw [hroot]
        exact htr
      · have hlt : ε < epsStar δ := lt_of_le_of_ne hle heq
        have hcont := continuousAt_tRoot_branch hδ0 hε0 hlt
        have hid1 : Tendsto (fun ζ : ℝ => ζ) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
          simpa using tendsto_id
        have hlin : Tendsto (fun ζ : ℝ => ε * ζ) (𝓝 (1 : ℝ)) (𝓝 ε) := by
          simpa using (tendsto_const_nhds (x := ε)).mul hid1
        exact (hcont.tendsto.comp hlin).mono_left nhdsWithin_le_nhds
    · have hδ : 1 ≤ δ := le_of_not_gt hδ1
      have hes : epsStar δ = 1 := by simp [epsStar, hδ1]
      have hlt : ε < epsStar δ := by rw [hes]; exact hε1
      have hcont := continuousAt_tRoot_branch hδ0 hε0 hlt
      have hid1 : Tendsto (fun ζ : ℝ => ζ) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa using tendsto_id
      have hlin : Tendsto (fun ζ : ℝ => ε * ζ) (𝓝 (1 : ℝ)) (𝓝 ε) := by
        simpa using (tendsto_const_nhds (x := ε)).mul hid1
      exact (hcont.tendsto.comp hlin).mono_left nhdsWithin_le_nhds
  exact Uzeta_tendsto_one_of_tRoot_tendsto ht

lemma Uzeta_tendsto_uStar {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun ζ => Uzeta δ ε ζ) (𝓝[<] (zetaMax δ ε)) (𝓝 (uStar δ ε)) := by
  by_cases hDT : δ < 1 ∧ epsStar δ < ε
  · exact Uzeta_tendsto_uStar_of_DT hδ0 hDT.1 hε0 hε1 hDT.2
  · exact Uzeta_tendsto_uStar_of_not_DT hδ0 hε0 hε1 hDT

/-! ### `tStar` and existence/uniqueness for (C.6) -/

lemma exists_Uzeta_lt {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hu : 0 < u) :
    ∃ a : ℝ, 0 < a ∧ a < zetaMax δ ε ∧ Uzeta δ ε a < u := by
  have hlim := Uzeta_tendsto_zero hδ0 hε0
  have h1 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), Uzeta δ ε ζ < u :=
    hlim.eventually (Iio_mem_nhds hu)
  have h2 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 0 < ζ := self_mem_nhdsWithin
  have h3 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ < zetaMax δ ε :=
    nhdsWithin_le_nhds (Iio_mem_nhds (zetaMax_pos hδ0 hε0))
  rcases (h1.and (h2.and h3)).exists with ⟨a, ha1, ha2, ha3⟩
  exact ⟨a, ha2, ha3, ha1⟩

lemma exists_Uzeta_gt {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu : u < uStar δ ε) :
    ∃ b : ℝ, 0 < b ∧ b < zetaMax δ ε ∧ u < Uzeta δ ε b := by
  have hlim := Uzeta_tendsto_uStar hδ0 hε0 hε1
  have h1 : ∀ᶠ ζ in 𝓝[<] (zetaMax δ ε), u < Uzeta δ ε ζ :=
    hlim.eventually (Ioi_mem_nhds hu)
  have h2 : ∀ᶠ ζ in 𝓝[<] (zetaMax δ ε), ζ < zetaMax δ ε := self_mem_nhdsWithin
  have h3 : ∀ᶠ ζ in 𝓝[<] (zetaMax δ ε), 0 < ζ :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (zetaMax_pos hδ0 hε0))
  rcases (h1.and (h2.and h3)).exists with ⟨b, hb1, hb2, hb3⟩
  exact ⟨b, hb3, hb2, hb1⟩

lemma existsUnique_Uzeta_eq {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    ∃! ζ : ℝ, ζ ∈ Set.Ioo 0 (zetaMax δ ε) ∧ Uzeta δ ε ζ = u := by
  rcases exists_Uzeta_lt hδ0 hε0 hu0 with ⟨a, ha0, ha_lt, hfa⟩
  rcases exists_Uzeta_gt hδ0 hε0 hε1 hult with ⟨b, hb0, hb_lt, hfb⟩
  have hab : a < b := by
    by_contra hnot
    push_neg at hnot
    have hle : Uzeta δ ε b ≤ Uzeta δ ε a := by
      rcases lt_or_eq_of_le hnot with hlt | heq
      · exact (Uzeta_strictMonoOn hδ0 hε0 ⟨hb0, hb_lt⟩ ⟨ha0, ha_lt⟩ hlt).le
      · rw [heq]
    linarith
  have hcont : ContinuousOn (fun ζ => Uzeta δ ε ζ) (Set.Icc a b) :=
    (continuousOn_Uzeta hδ0 hε0).mono
      (fun ζ hζ => ⟨lt_of_lt_of_le ha0 hζ.1, lt_of_le_of_lt hζ.2 hb_lt⟩)
  have hmem : u ∈ Set.Icc (Uzeta δ ε a) (Uzeta δ ε b) := ⟨hfa.le, hfb.le⟩
  rcases intermediate_value_Icc hab.le hcont hmem with ⟨c, hcIcc, hfc⟩
  have hfc' : Uzeta δ ε c = u := hfc
  have hca : a < c := by
    rcases lt_or_eq_of_le hcIcc.1 with hlt | heq
    · exact hlt
    · have : Uzeta δ ε a = u := by rw [heq]; exact hfc'
      linarith
  have hcb : c < b := by
    rcases lt_or_eq_of_le hcIcc.2 with hlt | heq
    · exact hlt
    · have : Uzeta δ ε b = u := by rw [← heq]; exact hfc'
      linarith
  have hcpos : 0 < c := lt_trans ha0 hca
  have hclt : c < zetaMax δ ε := lt_trans hcb hb_lt
  refine ⟨c, ⟨⟨hcpos, hclt⟩, hfc'⟩, ?_⟩
  intro y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := Uzeta_strictMonoOn hδ0 hε0 hy.1 ⟨hcpos, hclt⟩ hlt
    change Uzeta δ ε y < Uzeta δ ε c at hstrict
    rw [hy.2, hfc'] at hstrict
    exact (lt_irrefl u hstrict).elim
  · have hstrict := Uzeta_strictMonoOn hδ0 hε0 ⟨hcpos, hclt⟩ hy.1 hgt
    change Uzeta δ ε c < Uzeta δ ε y at hstrict
    rw [hy.2, hfc'] at hstrict
    exact (lt_irrefl u hstrict).elim

def zetaStar (δ ε u : ℝ) : ℝ :=
  if hδ : 0 < δ then
    if hε : 0 < ε ∧ ε < 1 then
      if hu : 0 < u ∧ u < uStar δ ε then
        Classical.choose (existsUnique_Uzeta_eq hδ hε.1 hε.2 hu.1 hu.2)
      else 0
    else 0
  else 0

lemma zetaStar_spec {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    zetaStar δ ε u ∈ Set.Ioo 0 (zetaMax δ ε) ∧
      Uzeta δ ε (zetaStar δ ε u) = u := by
  unfold zetaStar
  rw [dif_pos hδ0, dif_pos ⟨hε0, hε1⟩, dif_pos ⟨hu0, hult⟩]
  exact (Classical.choose_spec (existsUnique_Uzeta_eq hδ0 hε0 hε1 hu0 hult)).1

def tStar (δ ε u : ℝ) : ℝ :=
  tRoot δ (ε * zetaStar δ ε u)

lemma tStar_pos {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) : 0 < tStar δ ε u := by
  have h := (zetaStar_spec hδ0 hε0 hε1 hu0 hult).1
  have hs0 : 0 < ε * zetaStar δ ε u := mul_pos hε0 h.1
  have hslt : ε * zetaStar δ ε u < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 h.2
  exact tRoot_pos_of_lt_epsStar hδ0 hs0 hslt

lemma tStar_gt_tCrit {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) : tCrit δ < tStar δ ε u := by
  have h := (zetaStar_spec hδ0 hε0 hε1 hu0 hult).1
  have hs0 : 0 < ε * zetaStar δ ε u := mul_pos hε0 h.1
  have hslt : ε * zetaStar δ ε u < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 h.2
  exact tRoot_gt_tCrit_of_lt_epsStar hδ0 hs0 hslt

lemma tStar_phiDelta {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    phiDelta δ (tStar δ ε u) = ε * zetaStar δ ε u := by
  have h := (zetaStar_spec hδ0 hε0 hε1 hu0 hult).1
  have hs0 : 0 < ε * zetaStar δ ε u := mul_pos hε0 h.1
  have hslt : ε * zetaStar δ ε u < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 h.2
  exact tRoot_phiDelta_branch hδ0 hs0 hslt

lemma Feps_tStar {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    Feps (ε * zetaStar δ ε u) (tStar δ ε u) = δ := by
  have ht := tStar_pos hδ0 hε0 hε1 hu0 hult
  exact (phiDelta_eq_iff_Feps_eq ht).mp (tStar_phiDelta hδ0 hε0 hε1 hu0 hult)

lemma Ueq_tStar {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    Ueq δ ε (tStar δ ε u) = u := by
  have hzs := zetaStar_spec hδ0 hε0 hε1 hu0 hult
  have hζ0 : 0 < zetaStar δ ε u := hzs.1.1
  have hζlt : zetaStar δ ε u < zetaMax δ ε := hzs.1.2
  rw [tStar, ← Uzeta_eq_Ueq hδ0 hε0 hζ0 hζlt]
  exact hzs.2

lemma zetaStar_strictMono {δ ε u1 u2 : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu10 : 0 < u1) (hu1lt : u1 < uStar δ ε)
    (hu20 : 0 < u2) (hu2lt : u2 < uStar δ ε) (h12 : u1 < u2) :
    zetaStar δ ε u1 < zetaStar δ ε u2 := by
  have h1 := zetaStar_spec hδ0 hε0 hε1 hu10 hu1lt
  have h2 := zetaStar_spec hδ0 hε0 hε1 hu20 hu2lt
  by_contra hnot
  push_neg at hnot
  rcases lt_or_eq_of_le hnot with hlt | heq
  · have hstrict := Uzeta_strictMonoOn hδ0 hε0 h2.1 h1.1 hlt
    change Uzeta δ ε (zetaStar δ ε u2) < Uzeta δ ε (zetaStar δ ε u1) at hstrict
    rw [h2.2, h1.2] at hstrict
    linarith
  · have hsame : Uzeta δ ε (zetaStar δ ε u2) = u1 := by
      have hcong : Uzeta δ ε (zetaStar δ ε u2) = Uzeta δ ε (zetaStar δ ε u1) :=
        congrArg (fun z => Uzeta δ ε z) heq
      exact hcong.trans h1.2
    linarith [h2.2, hsame]

lemma tStar_strictAnti {δ ε u1 u2 : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu10 : 0 < u1) (hu1lt : u1 < uStar δ ε)
    (hu20 : 0 < u2) (hu2lt : u2 < uStar δ ε) (h12 : u1 < u2) :
    tStar δ ε u2 < tStar δ ε u1 := by
  have hz12 := zetaStar_strictMono hδ0 hε0 hε1 hu10 hu1lt hu20 hu2lt h12
  have h1 := (zetaStar_spec hδ0 hε0 hε1 hu10 hu1lt).1
  have h2 := (zetaStar_spec hδ0 hε0 hε1 hu20 hu2lt).1
  have hs1pos : 0 < ε * zetaStar δ ε u1 := mul_pos hε0 h1.1
  have hs2pos : 0 < ε * zetaStar δ ε u2 := mul_pos hε0 h2.1
  have hs1lt : ε * zetaStar δ ε u1 < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 h1.2
  have hs2lt : ε * zetaStar δ ε u2 < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 h2.2
  have hsig : ε * zetaStar δ ε u1 < ε * zetaStar δ ε u2 :=
    mul_lt_mul_of_pos_left hz12 hε0
  exact tRoot_strictAnti_branch hδ0 hs1pos hs1lt hs2pos hs2lt hsig

end
end LassoFDR
