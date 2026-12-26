import Scratch

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

/-! ### Basic derivatives of the parametric curve -/

lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (Phi_hasDerivAt x).continuousAt

lemma xFn_hasDerivAt (α t : ℝ) :
    HasDerivAt (fun s : ℝ => xFn α s) (phi (α - t) - phi (α + t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Phi (s - α)) (phi (t - α)) t := by
    have hsub : HasDerivAt (fun s : ℝ => s - α) 1 t := (hasDerivAt_id t).sub_const α
    simpa [Function.comp_def] using (Phi_hasDerivAt (t - α)).comp t hsub
  have h2 : HasDerivAt (fun s : ℝ => Phi (-α - s)) (-(phi (-α - t))) t := by
    have hneg : HasDerivAt (fun s : ℝ => -α - s) (-1) t := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (-α)
    have hc := (Phi_hasDerivAt (-α - t)).comp t hneg
    simpa [Function.comp_def] using hc
  have hsum := h1.add h2
  convert hsum using 1
  have h1' : t - α = -(α - t) := by ring
  have h2' : -α - t = -(α + t) := by ring
  rw [h1', h2', phi_even, phi_even]
  ring

lemma xFn_deriv (α t : ℝ) : deriv (fun s : ℝ => xFn α s) t = phi (α - t) - phi (α + t) :=
  (xFn_hasDerivAt α t).deriv

lemma phi_lt_phi_of_abs_lt {a b : ℝ} (h : |a| < |b|) : phi b < phi a := by
  rw [phi_eq, phi_eq]
  have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  apply mul_lt_mul_of_pos_left _ hc
  apply Real.exp_lt_exp.mpr
  have : a ^ 2 < b ^ 2 := sq_lt_sq.mpr h
  linarith

lemma xFn_hasDerivAt_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => xFn α s) (phi (α - t) - phi (α + t)) t ∧
      0 < phi (α - t) - phi (α + t) := by
  refine ⟨xFn_hasDerivAt α t, ?_⟩
  have h1 : |α - t| < |α + t| := by
    rw [abs_of_pos (by linarith : 0 < α + t), abs_lt]
    constructor <;> linarith
  exact sub_pos.mpr (phi_lt_phi_of_abs_lt h1)

lemma xFn_strictMonoOn {α : ℝ} (hα : 0 < α) : StrictMonoOn (fun t => xFn α t) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (by
      have hcont : Continuous (fun t : ℝ => xFn α t) := by
        unfold xFn
        exact (continuous_Phi.comp (continuous_id.sub continuous_const)).add
          (continuous_Phi.comp ((continuous_const.sub continuous_id)))
      exact hcont.continuousOn)
  · intro t ht
    rw [interior_Ici] at ht
    rw [xFn_deriv]
    exact (xFn_hasDerivAt_pos hα ht).2

lemma xFn_zero_val (α : ℝ) : xFn α 0 = 2 * Phi (-α) := xFn_zero α

lemma xFn_pos_range {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    0 < xFn α t ∧ xFn α t < 1 := by
  have h0 := xFn_zero α
  have hx0 : 0 < 2 * Phi (-α) := by
    have hPhi : 0 < Phi (-α) := Phi_pos (-α)
    positivity
  constructor
  · have hx0' : 0 < xFn α 0 := by
      rw [xFn_zero]
      exact hx0
    rcases eq_or_lt_of_le ht with rfl | htpos
    · exact hx0'
    · have hmono : xFn α 0 < xFn α t := xFn_strictMonoOn hα (by simp) ht htpos
      linarith
  · by_cases ht0 : t = 0
    · subst t
      rw [xFn_zero]
      have h : Phi (-α) < Phi 0 := Phi_strictMono (by linarith)
      rw [Phi_zero] at h
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hsym1 : Phi (t - α) = 1 - Phi (α - t) := by
        have h := Phi_neg_add_Phi (α - t)
        have hneg : -(α - t) = t - α := by ring
        rw [hneg] at h
        linarith
      have hsym2 : Phi (-α - t) = 1 - Phi (α + t) := by
        have h := Phi_neg_add_Phi (α + t)
        have hneg : -(α + t) = -α - t := by ring
        rw [hneg] at h
        linarith
      have hlt : Phi (α - t) < Phi (α + t) := Phi_strictMono (by linarith)
      have hsum : 1 < Phi (α - t) + Phi (α + t) := by
        have h := Phi_neg_add_Phi (α - t)
        have hneg : -(α - t) = t - α := by ring
        rw [hneg] at h
        have hlt2 : Phi (t - α) < Phi (α + t) := Phi_strictMono (by linarith)
        linarith
      unfold xFn
      rw [hsym1, hsym2]
      linarith

end
end LassoFDR

namespace LassoFDR
noncomputable section

lemma Phi_neg_le_phi_div {u : ℝ} (hu : 0 < u) : Phi (-u) ≤ phi u / u := by
  have hIoi : Phi (-u) = ∫ t in Set.Ioi u, phi t := by
    rw [← integral_Ioi_eq_Phi_neg u]
  rw [hIoi]
  have h1 : (∫ t in Set.Ioi u, phi t) ≤ ∫ t in Set.Ioi u, (t / u) * phi t := by
    refine setIntegral_mono_on integrable_phi.integrableOn
      ((integrable_x_mul_phi.integrableOn.const_mul (u⁻¹)) |>.congr (by
        filter_upwards with t; simp only [div_eq_mul_inv]; ring)) measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := lt_trans hu ht
    have htu : 1 ≤ t / u := (one_le_div hu).mpr ht.le
    calc
      phi t = 1 * phi t := (one_mul _).symm
      _ ≤ (t / u) * phi t := mul_le_mul_of_nonneg_right htu (phi_nonneg t)
  have h2 : (∫ t in Set.Ioi u, (t / u) * phi t) = phi u / u := by
    have hfun : (fun t : ℝ => t / u * phi t) = fun t => u⁻¹ * (t * phi t) := by
      funext t; ring
    rw [hfun, integral_const_mul, integral_Ioi_x_mul_phi u]
    ring
  exact h1.trans_eq h2

lemma xFn_one_sub_bound {α t : ℝ} (hα : 0 < α) (ht : α ≤ t) :
    1 - xFn α t ≤ Phi (α - t) := by
  unfold xFn
  have h1 : Phi (-α - t) = 1 - Phi (α + t) := by
    have h := Phi_neg_add_Phi (α + t)
    have hneg : -(α + t) = -α - t := by ring
    rw [hneg] at h
    linarith
  have hsym : Phi (t - α) = 1 - Phi (α - t) := by
    have h := Phi_neg_add_Phi (α - t)
    have hneg : -(α - t) = t - α := by ring
    rw [hneg] at h
    linarith
  have hle : Phi (α + t) ≤ 1 := Phi_le_one _
  rw [h1, hsym]
  linarith

lemma tendsto_t_sq_Phi_neg_atTop (α : ℝ) :
    Tendsto (fun t : ℝ => t ^ 2 * Phi (α - t)) atTop (𝓝 0) := by
  -- Bound `t^2 Φ(α-t)` by a constant multiple of `(t-α) φ(t-α)` once `t` is large.
  have hcore : Tendsto (fun s : ℝ => s * phi s) atTop (𝓝 0) := tendsto_x_mul_phi_zero
  have hshift : Tendsto (fun t : ℝ => t * phi (t - α)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => t - α) atTop atTop := tendsto_atTop_add_const_right _ (-α) tendsto_id
    have h1 : Tendsto (fun t : ℝ => (t - α) * phi (t - α)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using hcore.comp hcomp
    have hphi0 : Tendsto (fun t : ℝ => phi (t - α)) atTop (𝓝 0) :=
      phi_tendsto_atTop_zero.comp hcomp
    have hsum := h1.add (hphi0.const_mul α)
    have hsum0 : Tendsto (fun t : ℝ => (t - α) * phi (t - α) + α * phi (t - α)) atTop (𝓝 0) := by
      simpa using hsum
    refine hsum0.congr ?_
    intro t
    ring
  have hratio : Tendsto (fun t : ℝ => t / (t - α)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun t : ℝ => 1 + α / (t - α)) atTop (𝓝 (1 + 0)) := by
      have hcomp : Tendsto (fun t : ℝ => t - α) atTop atTop := tendsto_atTop_add_const_right _ (-α) tendsto_id
      have hinv : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have h2 := (hinv.comp hcomp).const_mul α
      simpa using h2.const_add (1 : ℝ)
    have hlim1 : Tendsto (fun t : ℝ => 1 + α / (t - α)) atTop (𝓝 1) := by
      simpa using hlim
    refine hlim1.congr' ?_
    filter_upwards [eventually_gt_atTop α] with t ht
    field_simp [sub_ne_zero.mpr ht.ne']
    ring
  have hmul : Tendsto (fun t : ℝ => (t / (t - α)) * (t * phi (t - α))) atTop (𝓝 (1 * 0)) :=
    hratio.mul hshift
  have hmul0 : Tendsto (fun t : ℝ => (t / (t - α)) * (t * phi (t - α))) atTop (𝓝 0) := by
    simpa using hmul
  refine squeeze_zero' ?_ ?_ hmul0
  · filter_upwards [eventually_ge_atTop (max α 0)] with t ht
    have htα : α ≤ t := le_trans (le_max_left α 0) ht
    have hpos : 0 ≤ t ^ 2 * Phi (α - t) := mul_nonneg (sq_nonneg t) (Phi_nonneg _)
    exact hpos
  · filter_upwards [eventually_gt_atTop (max α 1)] with t ht
    have htα : α < t := lt_of_le_of_lt (le_max_left α 1) ht
    have hsd : 0 < t - α := sub_pos.mpr htα
    have hαt : α - t = -(t - α) := by ring
    have hbound : Phi (α - t) ≤ phi (t - α) / (t - α) := by
      rw [hαt]
      exact Phi_neg_le_phi_div hsd
    calc
      t ^ 2 * Phi (α - t) ≤ t ^ 2 * (phi (t - α) / (t - α)) := by
        exact mul_le_mul_of_nonneg_left hbound (sq_nonneg t)
      _ = (t / (t - α)) * (t * phi (t - α)) := by
        field_simp [hsd.ne']

lemma xFn_tendsto_atTop {α : ℝ} : Tendsto (fun t : ℝ => xFn α t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => Phi (t - α)) atTop (𝓝 1) := by
    have hcomp : Tendsto (fun t : ℝ => t - α) atTop atTop := tendsto_atTop_add_const_right _ (-α) tendsto_id
    exact tendsto_Phi_atTop.comp hcomp
  have h2 : Tendsto (fun t : ℝ => Phi (-α - t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
    have hsum : Tendsto (fun t : ℝ => -α + (-t)) atTop atBot :=
      (tendsto_const_nhds (x := -α)).add_atBot hneg
    have hcomp : Tendsto (fun t : ℝ => -α - t) atTop atBot := by
      refine hsum.congr ?_
      intro t
      ring
    exact tendsto_Phi_atBot.comp hcomp
  simpa [xFn] using h1.add h2

lemma yFn_hasDerivAt {α t : ℝ} (hα : 0 < α) :
    HasDerivAt (fun s : ℝ => yFn α s) (2 * t * (1 - xFn α t)) t := by
  have hx := xFn_hasDerivAt α t
  have hphi1 : HasDerivAt (fun s : ℝ => phi (α - s)) ((α - t) * phi (α - t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => α - s) (-1) t := (hasDerivAt_id t).neg.const_add α
    simpa [Function.comp_def] using (phi_hasDerivAt (α - t)).comp t hlin
  have hphi2 : HasDerivAt (fun s : ℝ => phi (α + s)) (-((α + t) * phi (α + t))) t := by
    have hlin : HasDerivAt (fun s : ℝ => α + s) 1 t := (hasDerivAt_id t).const_add α
    simpa [Function.comp_def] using (phi_hasDerivAt (α + t)).comp t hlin
  have hterm1 : HasDerivAt (fun s : ℝ => (α + s) * phi (α - s))
      (1 * phi (α - t) + (α + t) * ((α - t) * phi (α - t))) t := by
    have hlin : HasDerivAt (fun s : ℝ => α + s) 1 t := (hasDerivAt_id t).const_add α
    exact hlin.mul hphi1
  have hterm2 : HasDerivAt (fun s : ℝ => (s - α) * phi (α + s))
      (1 * phi (α + t) + (t - α) * (-((α + t) * phi (α + t)))) t := by
    have hlin : HasDerivAt (fun s : ℝ => s - α) 1 t := (hasDerivAt_id t).sub_const α
    exact hlin.mul hphi2
  have hterm3 : HasDerivAt (fun s : ℝ => (1 + α ^ 2) * xFn α s + s ^ 2 * (1 - xFn α s))
      ((1 + α ^ 2) * (phi (α - t) - phi (α + t))
        + (2 * t * (1 - xFn α t) + t ^ 2 * (-(phi (α - t) - phi (α + t))))) t := by
    have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h1 : HasDerivAt (fun s : ℝ => (1 + α ^ 2) * xFn α s)
        ((1 + α ^ 2) * (phi (α - t) - phi (α + t))) t := hx.const_mul (1 + α ^ 2)
    have hsub : HasDerivAt (fun s : ℝ => 1 - xFn α s) (-(phi (α - t) - phi (α + t))) t :=
      hx.const_sub 1
    have h2 := ht2.mul hsub
    exact h1.add h2
  have hfull : HasDerivAt (fun s : ℝ =>
      ((1 + α ^ 2) * xFn α s + s ^ 2 * (1 - xFn α s)))
      ((1 + α ^ 2) * (phi (α - t) - phi (α + t))
        + (2 * t * (1 - xFn α t) + t ^ 2 * (-(phi (α - t) - phi (α + t))))) t := hterm3
  have hfun : (fun s : ℝ => yFn α s) = fun s =>
      ((1 + α ^ 2) * xFn α s + s ^ 2 * (1 - xFn α s)
        - (α + s) * phi (α - s) + (s - α) * phi (α + s)) := by
    funext s
    exact yFn_eq_formula hα
  rw [hfun]
  have hfinal := hfull.sub hterm1 |>.add hterm2
  convert hfinal using 1
  ring

end
end LassoFDR

namespace LassoFDR
noncomputable section

lemma yFn_zero (α : ℝ) : yFn α 0 = EetaSq α := by
  simp [yFn, EetaSq]

lemma yFn_deriv {α t : ℝ} (hα : 0 < α) :
    deriv (fun s : ℝ => yFn α s) t = 2 * t * (1 - xFn α t) :=
  (yFn_hasDerivAt hα).deriv

lemma yFn_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun t => yFn α t) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · have hcont : Continuous (fun t : ℝ => yFn α t) := by
      have hfun : (fun t : ℝ => yFn α t) = fun t =>
          (1 + α ^ 2) * xFn α t + t ^ 2 * (1 - xFn α t)
            - (α + t) * phi (α - t) + (t - α) * phi (α + t) := by
        funext t
        exact yFn_eq_formula hα
      rw [hfun]
      have hxcont : Continuous (fun t : ℝ => xFn α t) := by
        unfold xFn
        exact (continuous_Phi.comp (continuous_id.sub continuous_const)).add
          (continuous_Phi.comp (continuous_const.sub continuous_id))
      have hA : Continuous (fun t : ℝ => (1 + α ^ 2) * xFn α t) :=
        continuous_const.mul hxcont
      have hB : Continuous (fun t : ℝ => t ^ 2 * (1 - xFn α t)) :=
        (continuous_pow 2).mul (continuous_const.sub hxcont)
      have hC : Continuous (fun t : ℝ => (α + t) * phi (α - t)) :=
        (continuous_const.add continuous_id).mul
          (continuous_phi.comp (continuous_const.sub continuous_id))
      have hD : Continuous (fun t : ℝ => (t - α) * phi (α + t)) :=
        (continuous_id.sub continuous_const).mul
          (continuous_phi.comp (continuous_const.add continuous_id))
      exact ((hA.add hB).sub hC).add hD
    exact hcont.continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    rw [yFn_deriv hα]
    have hx := xFn_pos_range hα ht.le
    have : 0 < 1 - xFn α t := by linarith
    exact mul_pos (mul_pos (by norm_num) ht) this

lemma yFn_tendsto_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => yFn α t) atTop (𝓝 (1 + α ^ 2)) := by
  have hx := xFn_tendsto_atTop (α := α)
  have htx : Tendsto (fun t : ℝ => t ^ 2 * (1 - xFn α t)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_t_sq_Phi_neg_atTop α)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hxr := xFn_pos_range hα ht
      exact mul_nonneg (sq_nonneg t) (by linarith)
    · filter_upwards [eventually_ge_atTop α] with t ht
      have hbound := xFn_one_sub_bound hα ht
      exact mul_le_mul_of_nonneg_left hbound (sq_nonneg t)
  have hφshift : Tendsto (fun t : ℝ => (α + t) * phi (α - t)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => t - α) atTop atTop := tendsto_atTop_add_const_right _ (-α) tendsto_id
    have h1 : Tendsto (fun t : ℝ => (t - α) * phi (t - α)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_x_mul_phi_zero.comp hcomp
    have hphi0 : Tendsto (fun t : ℝ => phi (t - α)) atTop (𝓝 0) :=
      phi_tendsto_atTop_zero.comp hcomp
    have hsum := h1.add (hphi0.const_mul (2 * α))
    have hsum0 : Tendsto (fun t : ℝ => (t - α) * phi (t - α) + (2 * α) * phi (t - α)) atTop (𝓝 0) := by
      simpa using hsum
    have hfun : (fun t : ℝ => (α + t) * phi (α - t)) = fun t =>
        (t - α) * phi (t - α) + (2 * α) * phi (t - α) := by
      funext t
      have harg : α - t = -(t - α) := by ring
      rw [harg, phi_even]
      ring
    rw [hfun]
    exact hsum0
  have hφright : Tendsto (fun t : ℝ => (t - α) * phi (α + t)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => t - α) atTop atTop := tendsto_atTop_add_const_right _ (-α) tendsto_id
    have h1 : Tendsto (fun t : ℝ => (t - α) * phi (t - α)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using tendsto_x_mul_phi_zero.comp hcomp
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop α] with t ht
    have htα : 0 ≤ t - α := by linarith
    have hlt : |t - α| < |α + t| := by
      rw [abs_of_nonneg htα, abs_of_pos (by linarith : 0 < α + t)]
      linarith
    have hle : phi (α + t) ≤ phi (t - α) := (phi_lt_phi_of_abs_lt hlt).le
    rw [Real.norm_eq_abs]
    have hnonneg1 : 0 ≤ t - α := htα
    have hnonneg2 : 0 ≤ (t - α) * phi (α + t) := mul_nonneg hnonneg1 (phi_nonneg _)
    rw [abs_of_nonneg hnonneg2]
    exact mul_le_mul_of_nonneg_left hle hnonneg1
  have hformula : ∀ t : ℝ, yFn α t =
      (1 + α ^ 2) * xFn α t + t ^ 2 * (1 - xFn α t)
        - (α + t) * phi (α - t) + (t - α) * phi (α + t) := fun t => yFn_eq_formula hα
  have hlim : Tendsto (fun t : ℝ =>
      (1 + α ^ 2) * xFn α t + t ^ 2 * (1 - xFn α t)
        - (α + t) * phi (α - t) + (t - α) * phi (α + t)) atTop (𝓝 ((1 + α ^ 2) * 1 + 0 - 0 + 0)) :=
    (((hx.const_mul (1 + α ^ 2)).add htx).sub hφshift).add hφright
  have hlim' : Tendsto (fun t : ℝ =>
      (1 + α ^ 2) * xFn α t + t ^ 2 * (1 - xFn α t)
        - (α + t) * phi (α - t) + (t - α) * phi (α + t)) atTop (𝓝 (1 + α ^ 2)) := by
    simpa using hlim
  exact hlim'.congr (fun t => (hformula t).symm)

end
end LassoFDR

namespace LassoFDR
noncomputable section

def gFun (t : ℝ) : ℝ := (1 + t ^ 2) * Phi (-t) - t * phi t
def rFun (t : ℝ) : ℝ := t * Phi (-t) - phi t
def hFun (t : ℝ) : ℝ := 1 + t ^ 2 - 2 * gFun t
def Feps (ε t : ℝ) : ℝ := 2 * (1 - ε) * gFun t + ε * (1 + t ^ 2)

lemma gFun_eq_hFun (t : ℝ) : hFun t = (1 + t ^ 2) * (1 - 2 * Phi (-t)) + 2 * t * phi t := by
  unfold hFun gFun
  ring

lemma gFun_zero : gFun 0 = 1 / 2 := by
  simp [gFun, Phi_zero]

lemma hFun_zero : hFun 0 = 0 := by
  unfold hFun
  rw [gFun_zero]
  norm_num

lemma rFun_hasDerivAt (t : ℝ) : HasDerivAt rFun (Phi (-t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * Phi (-s))
      (1 * Phi (-t) + t * (-phi t)) t := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hphi : HasDerivAt (fun s : ℝ => Phi (-s)) (-phi t) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hc := (Phi_hasDerivAt (-t)).comp t hneg
      simpa [Function.comp_def, phi_even] using hc
    exact hid.mul hphi
  have h2 : HasDerivAt (fun s : ℝ => -phi s) (t * phi t) t := by
    simpa using (phi_hasDerivAt t).neg
  have hsum := h1.add h2
  unfold rFun
  convert hsum using 1
  ring

lemma gFun_hasDerivAt (t : ℝ) : HasDerivAt gFun (2 * rFun t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (1 + s ^ 2) * Phi (-s))
      (2 * t * Phi (-t) + (1 + t ^ 2) * (-phi t)) t := by
    have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1)
    have hphi : HasDerivAt (fun s : ℝ => Phi (-s)) (-phi t) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hc := (Phi_hasDerivAt (-t)).comp t hneg
      simpa [Function.comp_def, phi_even] using hc
    exact hpoly.mul hphi
  have h2 : HasDerivAt (fun s : ℝ => s * phi s) (phi t + t * (-(t * phi t))) t := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    simpa [Function.comp_def] using hid.mul (phi_hasDerivAt t)
  have hsub := h1.sub h2
  unfold gFun rFun
  convert hsub using 1
  ring

lemma gFun_deriv (t : ℝ) : deriv gFun t = 2 * rFun t := (gFun_hasDerivAt t).deriv

lemma hFun_hasDerivAt (t : ℝ) :
    HasDerivAt hFun (2 * t - 4 * rFun t) t := by
  have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  have hg := (gFun_hasDerivAt t).const_mul (2 : ℝ)
  have hsub := hpoly.sub hg
  unfold hFun
  convert hsub using 1
  ring

lemma hFun_deriv (t : ℝ) : deriv hFun t = 2 * t - 4 * rFun t := (hFun_hasDerivAt t).deriv

lemma strictAnti_pos_of_tendsto_zero {f : ℝ → ℝ} (hf : StrictAnti f)
    (hlim : Tendsto f atTop (𝓝 0)) (t : ℝ) : 0 < f t := by
  by_contra hnot
  have hle : f t ≤ 0 := le_of_not_gt hnot
  have hlt : f (t + 1) < 0 := lt_of_lt_of_le (hf (by linarith)) hle
  have hev : ∀ᶠ s in atTop, f s > f (t + 1) / 2 :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  let s := max N (t + 2)
  have hsN : N ≤ s := le_max_left _ _
  have hts : t + 1 < s := by
    have : t + 2 ≤ s := le_max_right _ _
    linarith
  have hanti : f s < f (t + 1) := hf hts
  have hlow : f s > f (t + 1) / 2 := hN s hsN
  linarith

def millsFun (t : ℝ) : ℝ := phi t - t * Phi (-t)

lemma millsFun_hasDerivAt (t : ℝ) : HasDerivAt millsFun (-Phi (-t)) t := by
  have hphi : HasDerivAt phi (-(t * phi t)) t := phi_hasDerivAt t
  have hprod : HasDerivAt (fun s : ℝ => s * Phi (-s)) (Phi (-t) - t * phi t) t := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hPhineg : HasDerivAt (fun s : ℝ => Phi (-s)) (-phi t) t := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have hc := (Phi_hasDerivAt (-t)).comp t hneg
      simpa [Function.comp_def, phi_even] using hc
    simpa [Function.comp_def] using hid.mul hPhineg
  have h := hphi.sub hprod
  unfold millsFun
  convert h using 1
  ring

lemma millsFun_strictAnti : StrictAnti millsFun := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(millsFun_hasDerivAt t).deriv]
  exact neg_lt_zero.mpr (Phi_pos (-t))

lemma millsFun_pos (t : ℝ) : 0 < millsFun t := by
  apply strictAnti_pos_of_tendsto_zero millsFun_strictAnti
  have htPhi : Tendsto (fun s : ℝ => s * Phi (-s)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ => s ^ 2 * Phi (-s)) atTop (𝓝 0) := by
      simpa using tendsto_t_sq_Phi_neg_atTop 0
    refine squeeze_zero' ?_ ?_ hsq
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact mul_nonneg hs (Phi_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hP : 0 ≤ Phi (-s) := Phi_nonneg _
      have hle : s ≤ s ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hle hP
  simpa [millsFun] using phi_tendsto_atTop_zero.sub htPhi

lemma rFun_neg (t : ℝ) : rFun t < 0 := by
  have h := millsFun_pos t
  unfold rFun
  linarith [show millsFun t = phi t - t * Phi (-t) by rfl]

lemma gFun_tendsto_zero : Tendsto gFun atTop (𝓝 0) := by
  have hPhi1 : Tendsto (fun s : ℝ => (1 + s ^ 2) * Phi (-s)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ => s ^ 2 * Phi (-s)) atTop (𝓝 0) := by
      simpa using tendsto_t_sq_Phi_neg_atTop 0
    have hsum : Tendsto (fun s : ℝ => Phi (-s) + s ^ 2 * Phi (-s)) atTop (𝓝 (0 + 0)) :=
      tendsto_neg_Phi_zero.add hsq
    have hsum0 : Tendsto (fun s : ℝ => Phi (-s) + s ^ 2 * Phi (-s)) atTop (𝓝 0) := by simpa using hsum
    refine hsum0.congr' ?_
    filter_upwards with s
    ring
  have htphi : Tendsto (fun s : ℝ => s * phi s) atTop (𝓝 0) := tendsto_x_mul_phi_zero
  simpa [gFun] using hPhi1.sub htphi

lemma gFun_strictAnti : StrictAnti gFun := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [gFun_deriv]
  have hr := rFun_neg t
  nlinarith

lemma gFun_pos (t : ℝ) : 0 < gFun t :=
  strictAnti_pos_of_tendsto_zero gFun_strictAnti gFun_tendsto_zero t

lemma hFun_strictMono : StrictMono hFun := by
  apply strictMono_of_deriv_pos
  intro t
  rw [hFun_deriv]
  by_cases ht : 0 ≤ t
  · have hPhi : Phi (-t) ≤ 1 / 2 := by
      rw [← Phi_zero]
      exact Phi_mono (by linarith)
    have hw : 0 ≤ 1 - 2 * Phi (-t) := by linarith
    have hr : rFun t = t * Phi (-t) - phi t := rfl
    unfold rFun at *
    have htw : 0 ≤ t * (1 - 2 * Phi (-t)) := mul_nonneg ht hw
    have hphi : 0 < phi t := phi_pos t
    have : 0 < 2 * t - 4 * (t * Phi (-t) - phi t) := by
      nlinarith
    exact this
  · push_neg at ht
    have hw : 1 - 2 * Phi (-t) < 0 := by
      have hPhi : 1 / 2 < Phi (-t) := by
        rw [← Phi_zero]
        exact Phi_strictMono (by linarith)
      linarith
    have htprod : 0 < t * (1 - 2 * Phi (-t)) := mul_pos_of_neg_of_neg ht hw
    have hphi : 0 < phi t := phi_pos t
    have : 0 < 2 * t - 4 * (t * Phi (-t) - phi t) := by
      nlinarith
    exact this

lemma hFun_pos {t : ℝ} (ht : 0 < t) : 0 < hFun t := by
  rw [← hFun_zero]
  exact hFun_strictMono ht

lemma hFun_nonneg {t : ℝ} (ht0 : 0 ≤ t) : 0 ≤ hFun t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rw [hFun_zero]
  · exact (hFun_pos hpos).le

lemma Feps_zero (ε : ℝ) : Feps ε 0 = 1 := by
  unfold Feps
  rw [gFun_zero]
  ring

lemma Feps_hasDerivAt (ε t : ℝ) :
    HasDerivAt (Feps ε) (2 * (1 - ε) * (2 * rFun t) + ε * (2 * t)) t := by
  have hg := (gFun_hasDerivAt t).const_mul (2 * (1 - ε))
  have hpoly : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  have h2 := hpoly.const_mul ε
  have hsum := hg.add h2
  unfold Feps
  convert hsum using 1

lemma Feps_deriv (ε t : ℝ) :
    deriv (Feps ε) t = 2 * (1 - ε) * (2 * rFun t) + ε * (2 * t) :=
  (Feps_hasDerivAt ε t).deriv

def FepsD (ε t : ℝ) : ℝ := 2 * (1 - ε) * (2 * rFun t) + ε * (2 * t)

lemma FepsD_hasDerivAt (ε t : ℝ) :
    HasDerivAt (FepsD ε) (4 * (1 - ε) * Phi (-t) + 2 * ε) t := by
  have hr := rFun_hasDerivAt t
  have h1 : HasDerivAt (fun s : ℝ => (4 * (1 - ε)) * rFun s)
      ((4 * (1 - ε)) * Phi (-t)) t := hr.const_mul (4 * (1 - ε))
  have h2 : HasDerivAt (fun s : ℝ => (2 * ε) * s) (2 * ε) t :=
    by simpa using (hasDerivAt_id t).const_mul (2 * ε)
  have hsum := h1.add h2
  have hfun : FepsD ε = fun s : ℝ => (4 * (1 - ε)) * rFun s + (2 * ε) * s := by
    funext s
    unfold FepsD
    ring
  rw [hfun]
  simpa [mul_add] using hsum

lemma Feps_strictConvexOn {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    StrictConvexOn ℝ (Set.Ici 0) (Feps ε) := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici 0)
  · have hcont : Continuous (Feps ε) := by
      unfold Feps
      have hgcont : Continuous gFun := continuous_iff_continuousAt.mpr fun x => (gFun_hasDerivAt x).continuousAt
      exact (continuous_const.mul hgcont).add (continuous_const.mul (continuous_const.add (continuous_pow 2)))
    exact hcont.continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    have hd1 : deriv (Feps ε) = FepsD ε := by
      funext x
      exact Feps_deriv ε x
    have hd2 : deriv (FepsD ε) t = 4 * (1 - ε) * Phi (-t) + 2 * ε :=
      (FepsD_hasDerivAt ε t).deriv
    have hiter : deriv^[2] (Feps ε) t = deriv (deriv (Feps ε)) t := rfl
    rw [hiter, hd1]
    rw [hd2]
    have hPhi : 0 < Phi (-t) := Phi_pos (-t)
    by_cases hε : ε = 0
    · subst ε
      norm_num
      positivity
    · have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε)
      have h1 : 0 ≤ 4 * (1 - ε) * Phi (-t) := by
        have : 0 ≤ 1 - ε := by linarith
        positivity
      have h2 : 0 < 2 * ε := by positivity
      linarith

lemma Feps_deriv_zero {ε : ℝ} (hε : ε < 1) :
    deriv (Feps ε) 0 = -4 * (1 - ε) * phi 0 := by
  rw [Feps_deriv]
  simp [rFun, Phi_zero]
  ring

lemma Feps_ge_quad {ε : ℝ} (hε0 : 0 ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    ε * t ^ 2 ≤ Feps ε t := by
  unfold Feps
  have hg0 := (gFun_pos t).le
  have hgle : gFun t ≤ 1 / 2 := by
    rw [← gFun_zero]
    exact gFun_strictAnti.antitone ht
  by_cases hε1 : ε ≤ 1
  · have hcoef : 0 ≤ 2 * (1 - ε) := by linarith
    have hterm : 0 ≤ 2 * (1 - ε) * gFun t := mul_nonneg hcoef hg0
    nlinarith
  · push_neg at hε1
    have hcoef : 0 ≤ 2 * (ε - 1) := by linarith
    have hterm : 2 * (1 - ε) * gFun t ≥ -(ε - 1) := by
      have h1 : 2 * (ε - 1) * gFun t ≤ 2 * (ε - 1) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hgle hcoef
      nlinarith
    nlinarith

lemma Feps_tendsto_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (Feps ε) atTop atTop := by
  have hquad : Tendsto (fun t : ℝ => ε * t ^ 2) atTop atTop := by
    have h2 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    exact h2.const_mul_atTop hε
  refine tendsto_atTop_mono' atTop ?_ hquad
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact Feps_ge_quad hε.le ht

end
end LassoFDR
