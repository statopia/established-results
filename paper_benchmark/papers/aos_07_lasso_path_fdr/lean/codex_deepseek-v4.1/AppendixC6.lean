import AppendixC5

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-! ### Continuity of the inverse parametrization and `q*` -/

lemma continuousOn_zetaStar {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (fun u => zetaStar δ ε u) (Set.Ioo 0 (uStar δ ε)) := by
  intro u0 hu0
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  let ζ0 : ℝ := zetaStar δ ε u0
  have hspec0 := zetaStar_spec hδ0 hε0 hε1 hu0.1 hu0.2
  have hζ0_pos : 0 < ζ0 := hspec0.1.1
  have hζ0_lt : ζ0 < zetaMax δ ε := hspec0.1.2
  let r : ℝ := min (η / 2) (min (ζ0 / 2) ((zetaMax δ ε - ζ0) / 2))
  have hr_pos : 0 < r := by
    dsimp [r]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr_le_η : r ≤ η / 2 := by dsimp [r]; exact min_le_left _ _
  have hr_le_ζ : r ≤ ζ0 / 2 := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_top : r ≤ (zetaMax δ ε - ζ0) / 2 := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hlo_mem : ζ0 - r ∈ Set.Ioo 0 (zetaMax δ ε) := by
    constructor <;> linarith
  have hhi_mem : ζ0 + r ∈ Set.Ioo 0 (zetaMax δ ε) := by
    constructor <;> linarith
  have hmid_mem : ζ0 ∈ Set.Ioo 0 (zetaMax δ ε) := ⟨hζ0_pos, hζ0_lt⟩
  have hlo_lt_u0 : Uzeta δ ε (ζ0 - r) < u0 := by
    have hlt := Uzeta_strictMonoOn hδ0 hε0 hlo_mem hmid_mem (by linarith : ζ0 - r < ζ0)
    simpa [ζ0, hspec0.2] using hlt
  have hu0_lt_hi : u0 < Uzeta δ ε (ζ0 + r) := by
    have hlt := Uzeta_strictMonoOn hδ0 hε0 hmid_mem hhi_mem (by linarith : ζ0 < ζ0 + r)
    simpa [ζ0, hspec0.2] using hlt
  let δm : ℝ := min (u0 - Uzeta δ ε (ζ0 - r)) (Uzeta δ ε (ζ0 + r) - u0)
  have hδm : 0 < δm := lt_min (by linarith) (by linarith)
  refine ⟨δm, hδm, ?_⟩
  intro u hu hdist
  have hdist' : |u - u0| < δm := by simpa [Real.dist_eq] using hdist
  have hspecu := zetaStar_spec hδ0 hε0 hε1 hu.1 hu.2
  let ζ : ℝ := zetaStar δ ε u
  have hζmem : ζ ∈ Set.Ioo 0 (zetaMax δ ε) := hspecu.1
  have hζU : Uzeta δ ε ζ = u := hspecu.2
  have hlow : ζ0 - r < ζ := by
    by_contra hnot
    push_neg at hnot
    have hle : Uzeta δ ε ζ ≤ Uzeta δ ε (ζ0 - r) := by
      rcases lt_or_eq_of_le hnot with hlt | heq
      · exact (Uzeta_strictMonoOn hδ0 hε0 hζmem hlo_mem hlt).le
      · rw [heq]
    rw [hζU] at hle
    have hdist_lo : Uzeta δ ε (ζ0 - r) < u := by
      have hu0u : u0 - u < δm := by linarith [(abs_lt.mp hdist').1]
      have hmin := min_le_left (u0 - Uzeta δ ε (ζ0 - r))
        (Uzeta δ ε (ζ0 + r) - u0)
      linarith [hu0u, hmin]
    linarith
  have hhigh : ζ < ζ0 + r := by
    by_contra hnot
    push_neg at hnot
    have hle : Uzeta δ ε (ζ0 + r) ≤ Uzeta δ ε ζ := by
      rcases lt_or_eq_of_le hnot with hlt | heq
      · exact (Uzeta_strictMonoOn hδ0 hε0 hhi_mem hζmem hlt).le
      · rw [heq]
    rw [hζU] at hle
    have hdist_hi : u < Uzeta δ ε (ζ0 + r) := by
      have huu0 : u - u0 < δm := (abs_lt.mp hdist').2
      have hmin := min_le_right (u0 - Uzeta δ ε (ζ0 - r))
        (Uzeta δ ε (ζ0 + r) - u0)
      linarith [huu0, hmin, hle]
    linarith
  have habs : |ζ - ζ0| < η := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [Real.dist_eq, ζ, ζ0] using habs

lemma tendsto_zetaStar_nhdsGT_zero {δ ε : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun u => zetaStar δ ε u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · rw [Metric.tendsto_nhds]
    intro η hη
    let ζ0 : ℝ := min (η / 2) (zetaMax δ ε / 2)
    have hζ00 : 0 < ζ0 := lt_min (by linarith) (by linarith [zetaMax_pos hδ0 hε0])
    have hζ0lt_eta : ζ0 < η := by
      have hle : ζ0 ≤ η / 2 := min_le_left _ _
      linarith
    have hζ0lt_max : ζ0 < zetaMax δ ε := by
      have hle : ζ0 ≤ zetaMax δ ε / 2 := min_le_right _ _
      have hpos := zetaMax_pos hδ0 hε0
      linarith
    have hUpos : 0 < Uzeta δ ε ζ0 := by
      rw [Uzeta_eq_zeta_add]
      have hP : 0 < Phi (-(tRoot δ (ε * ζ0))) := Phi_pos _
      have h1 : 0 < 1 - ζ0 := by
        have hz := zetaMax_le_one δ ε
        linarith
      nlinarith
    filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (show (0 : ℝ) < min (Uzeta δ ε ζ0) (uStar δ ε) from
        lt_min hUpos (uStar_pos hδ0 hε0 hε1))] with u hu hIoo
    have hu0 : 0 < u := hu
    have hult : u < uStar δ ε := lt_of_lt_of_le hIoo.2 (min_le_right _ _)
    have huU : u < Uzeta δ ε ζ0 := lt_of_lt_of_le hIoo.2 (min_le_left _ _)
    have hζstar := zetaStar_spec hδ0 hε0 hε1 hu0 hult
    have hζlt : zetaStar δ ε u < ζ0 := by
      by_contra hnot
      push_neg at hnot
      have hle : Uzeta δ ε ζ0 ≤ Uzeta δ ε (zetaStar δ ε u) := by
        rcases lt_or_eq_of_le hnot with hlt | heq
        · exact (Uzeta_strictMonoOn hδ0 hε0 ⟨hζ00, hζ0lt_max⟩ hζstar.1 hlt).le
        · rw [heq]
      rw [hζstar.2] at hle
      linarith
    rw [Real.dist_eq, sub_zero]
    have hnonneg : 0 ≤ zetaStar δ ε u := (hζstar.1.1).le
    rw [abs_of_nonneg hnonneg]
    linarith
  · filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (show (0 : ℝ) < uStar δ ε from uStar_pos hδ0 hε0 hε1)] with u hu hult
    exact (zetaStar_spec hδ0 hε0 hε1 hu hult.2).1.1

lemma continuousOn_tStar {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (fun u => tStar δ ε u) (Set.Ioo 0 (uStar δ ε)) := by
  intro u0 hu0
  have hz := zetaStar_spec hδ0 hε0 hε1 hu0.1 hu0.2
  have hs0 : 0 < ε * zetaStar δ ε u0 := mul_pos hε0 hz.1.1
  have hslt : ε * zetaStar δ ε u0 < epsStar δ :=
    eps_mul_lt_epsStar_of_lt_zetaMax hε0 hz.1.2
  have hzcont : ContinuousWithinAt (fun u => zetaStar δ ε u) (Set.Ioo 0 (uStar δ ε)) u0 :=
    continuousOn_zetaStar hδ0 hε0 hε1 u0 hu0
  have hlin : ContinuousWithinAt (fun u => ε * zetaStar δ ε u) (Set.Ioo 0 (uStar δ ε)) u0 :=
    continuousWithinAt_const.mul hzcont
  have hg : ContinuousWithinAt (fun x : ℝ => tRoot δ x) Set.univ (ε * zetaStar δ ε u0) :=
    (continuousAt_tRoot_branch hδ0 hs0 hslt).continuousWithinAt
  have hroot := ContinuousWithinAt.comp (f := fun u => ε * zetaStar δ ε u) hg hlin
    (fun _ _ => Set.mem_univ _)
  simpa [tStar, Function.comp_def] using hroot

lemma continuousOn_qStar_Ioo {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContinuousOn (fun u => qStar δ ε u) (Set.Ioo 0 (uStar δ ε)) := by
  have ht := continuousOn_tStar hδ0 hε0 hε1
  have hPhi : ContinuousOn (fun u => Phi (-(tStar δ ε u))) (Set.Ioo 0 (uStar δ ε)) := by
    have hc : Continuous (fun x : ℝ => Phi (-x)) := continuous_Phi.comp continuous_neg
    exact hc.continuousOn.comp ht (fun _ _ => Set.mem_univ _)
  have hnum : ContinuousOn (fun u => 2 * (1 - ε) * Phi (-(tStar δ ε u)))
      (Set.Ioo 0 (uStar δ ε)) := continuousOn_const.mul hPhi
  have hden : ContinuousOn
      (fun u => 2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u) (Set.Ioo 0 (uStar δ ε)) :=
    hnum.add (continuousOn_const.mul continuousOn_id)
  have hdenne : ∀ u ∈ Set.Ioo 0 (uStar δ ε),
      2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u ≠ 0 := by
    intro u hu
    have hA : 0 < 2 * (1 - ε) * Phi (-(tStar δ ε u)) :=
      mul_pos (by linarith) (Phi_pos _)
    have hB : 0 < ε * u := mul_pos hε0 hu.1
    linarith
  have hformula : ContinuousOn
      (fun u => 2 * (1 - ε) * Phi (-(tStar δ ε u)) /
        (2 * (1 - ε) * Phi (-(tStar δ ε u)) + ε * u)) (Set.Ioo 0 (uStar δ ε)) :=
    hnum.div hden hdenne
  exact hformula.congr (fun u hu => by simp [qStar, hu.1.ne'])

lemma qStar_zero (δ ε : ℝ) : qStar δ ε 0 = 0 := by
  simp [qStar]

lemma tendsto_exp_neg_div_div_id {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ζ : ℝ => Real.exp (-(c / ζ)) / ζ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hcomp : Tendsto (fun x : ℝ => (c * x) * Real.exp (-(c * x))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hbase.comp hcx
  have hscaled : Tendsto (fun x : ℝ => (1 / c) * ((c * x) * Real.exp (-(c * x))))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul (1 / c)
  have heq : (fun x : ℝ => (1 / c) * ((c * x) * Real.exp (-(c * x)))) =
      fun x : ℝ => x * Real.exp (-(c * x)) := by
    funext x
    field_simp [hc.ne']
  rw [heq] at hscaled
  have hinv : Tendsto (fun ζ : ℝ => ζ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
  have hcomp2 : Tendsto (fun ζ : ℝ => ζ⁻¹ * Real.exp (-(c * ζ⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using hscaled.comp hinv
  refine hcomp2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  rw [div_eq_mul_inv]
  rw [mul_comm]
  congr 1

lemma tendsto_phi_tRoot_div_zeta {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) :
    Tendsto (fun ζ : ℝ => Phi (-(tRoot δ (ε * ζ))) / ζ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let c : ℝ := δ / (8 * ε)
  have hc : 0 < c := by dsimp [c]; positivity
  have hupper := tendsto_exp_neg_div_div_id hc
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact div_nonneg (Phi_nonneg _) hζ.le
  · have htTop := tRoot_comp_tendsto_atTop hδ0 hε0
    have htge : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 1 ≤ tRoot δ (ε * ζ) :=
      htTop.eventually (eventually_ge_atTop (1 : ℝ))
    have hg : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), 2 * gFun (tRoot δ (ε * ζ)) < δ / 2 := by
      have hlim : Tendsto (fun ζ => 2 * gFun (tRoot δ (ε * ζ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (gFun_tendsto_zero.const_mul (2 : ℝ)).comp htTop
        simpa [Function.comp_def] using h
      exact hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 2))
    have hzmax : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ < zetaMax δ ε := by
      filter_upwards [Ioo_mem_nhdsGT (zetaMax_pos hδ0 hε0)] with ζ hζ
      exact hζ.2
    have hzsmall : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ < c :=
      nhdsWithin_le_nhds (Iio_mem_nhds hc)
    filter_upwards [self_mem_nhdsWithin, htge, hg, hzmax, hzsmall] with ζ hζpos ht1 hgζ hζmax hζc
    set t : ℝ := tRoot δ (ε * ζ) with htdef
    have htpos : 0 < t := by linarith
    have hs0 : 0 < ε * ζ := mul_pos hε0 hζpos
    have hslt : ε * ζ < epsStar δ :=
      eps_mul_lt_epsStar_of_lt_zetaMax hε0 hζmax
    have hphieq : phiDelta δ t = ε * ζ := by
      simpa [htdef] using tRoot_phiDelta_branch hδ0 hs0 hslt
    have hhpos : 0 < hFun t := hFun_pos htpos
    have hmul : δ - 2 * gFun t = (ε * ζ) * hFun t := by
      have := (div_eq_iff hhpos.ne').mp (by simpa [phiDelta] using hphieq)
      linarith
    have hhalf : δ / 2 ≤ (ε * ζ) * hFun t := by linarith
    have hFunle : hFun t ≤ 1 + t ^ 2 := by
      unfold hFun
      have := gFun_pos t
      linarith
    have hcross : δ / 2 ≤ (ε * ζ) * (1 + t ^ 2) := by
      have hmulpos : 0 < ε * ζ := hs0
      nlinarith
    have hδeq : δ = 8 * ε * c := by
      dsimp [c]
      field_simp [hε0.ne']
    have h4c : 4 * c ≤ ζ * (1 + t ^ 2) := by
      have : ε * (4 * c) ≤ ε * (ζ * (1 + t ^ 2)) := by
        nlinarith
      exact (mul_le_mul_iff_of_pos_left hε0).mp this
    have hcratio : c / ζ ≤ (1 + t ^ 2) / 4 := by
      rw [div_le_iff₀ hζpos]
      linarith
    have hge1 : 1 ≤ c / ζ := (one_le_div hζpos).mpr hζc.le
    have ht2 : 2 * (c / ζ) ≤ t ^ 2 := by
      nlinarith
    have hPhile : Phi (-t) ≤ Real.exp (-(c / ζ)) := by
      have h1 := Phi_neg_le_phi_div htpos
      have h2 : phi t / t ≤ phi t := by
        rw [div_le_iff₀ htpos]
        have hp := phi_pos t
        nlinarith
      have h3 : phi t ≤ Real.exp (-(t ^ 2) / 2) := by
        rw [phi_eq_f0_mul]
        have hf : f0 ≤ 1 := le_trans f0_le (by norm_num)
        nlinarith [Real.exp_pos (-(t ^ 2) / 2)]
      have h4 : Real.exp (-(t ^ 2) / 2) ≤ Real.exp (-(c / ζ)) := by
        apply Real.exp_le_exp.mpr
        linarith
      linarith
    exact div_le_div_of_nonneg_right hPhile hζpos.le

lemma tendsto_phi_tStar_div_u {δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun u => Phi (-(tStar δ ε u)) / u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hζ := tendsto_zetaStar_nhdsGT_zero hδ0 hε0 hε1
  have hζphi := tendsto_phi_tRoot_div_zeta (δ := δ) (ε := ε) hδ0 hε0
  have hcomp : Tendsto
      (fun u => Phi (-(tRoot δ (ε * zetaStar δ ε u))) / zetaStar δ ε u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hζphi.comp hζ
  refine squeeze_zero' ?_ ?_ (by simpa [tStar] using hcomp)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact div_nonneg (Phi_nonneg _) hu.le
  · filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (show (0 : ℝ) < uStar δ ε from uStar_pos hδ0 hε0 hε1)] with u hu hult
    have hspec := zetaStar_spec hδ0 hε0 hε1 hu hult.2
    have hζpos : 0 < zetaStar δ ε u := hspec.1.1
    have hu_eq : u = Uzeta δ ε (zetaStar δ ε u) := hspec.2.symm
    have hle : zetaStar δ ε u ≤ u := by
      calc
        zetaStar δ ε u ≤ Uzeta δ ε (zetaStar δ ε u) := by
          rw [Uzeta_eq_zeta_add]
          have h1ζ : 0 ≤ 1 - zetaStar δ ε u := by
            have := zetaMax_le_one δ ε
            linarith [hspec.1.2]
          have hprod' : 0 ≤ 2 * (1 - zetaStar δ ε u) *
              Phi (-(tRoot δ (ε * zetaStar δ ε u))) :=
            mul_nonneg (mul_nonneg (by norm_num) h1ζ) (Phi_nonneg _)
          linarith
        _ = u := hspec.2
    exact div_le_div_of_nonneg_left (Phi_nonneg _) hζpos hle

lemma qStar_tendsto_nhdsGT_zero {δ ε : ℝ}
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun u => qStar δ ε u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hr := tendsto_phi_tStar_div_u hδ0 hε0 hε1
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hnum : Tendsto (fun u => 2 * (1 - ε) * (Phi (-(tStar δ ε u)) / u))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hr.const_mul (2 * (1 - ε))
    have hden : Tendsto (fun u => 2 * (1 - ε) * (Phi (-(tStar δ ε u)) / u) + ε)
        (𝓝[>] (0 : ℝ)) (𝓝 ε) := by
      simpa using hnum.add tendsto_const_nhds
    have hquot := hnum.div hden hε0.ne'
    have hlim : Tendsto
        (fun u => (2 * (1 - ε) * (Phi (-(tStar δ ε u)) / u)) /
          (2 * (1 - ε) * (Phi (-(tStar δ ε u)) / u) + ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hquot
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < uStar δ ε from uStar_pos hδ0 hε0 hε1)] with u hult
    rw [qStar, if_neg hult.1.ne']
    field_simp [hult.1.ne']
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < uStar δ ε from uStar_pos hδ0 hε0 hε1)] with u hult
    have hP : 0 < Phi (-(tStar δ ε u)) := Phi_pos _
    have hA : 0 < 2 * (1 - ε) := by linarith
    have hB : 0 < ε * u := mul_pos hε0 hult.1
    have hnum : 0 < 2 * (1 - ε) * Phi (-(tStar δ ε u)) := mul_pos hA hP
    rw [qStar, if_neg hult.1.ne']
    exact div_pos hnum (by linarith)

end
end LassoFDR
