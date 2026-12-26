import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem inverse_integral_time_change_ed91e409 : ∀ (s t delta : ℝ) (hst : s < t) (hdelta : 0 < delta)
    (g : ℝ → ℝ) (hg_nonneg : ∀ r : ℝ, r ∈ Set.Icc s t → 0 ≤ g r)
    (hg_int : IntegrableOn g (Set.Icc s t) volume),
    let J : Set ℝ := Set.Icc s t
    let U : Set ℝ := Set.Icc 0 1
    let L : ℝ := ∫ r in s..t, g r + delta
    ∃ R : ℝ → ℝ,
      Measurable R ∧
      LipschitzWith (Real.toNNReal (L / delta)) R ∧
      StrictMono R ∧
      R 0 = s ∧ R 1 = t ∧
      Set.image R U = J ∧
      (Measure.map R (volume.restrict U)).AbsolutelyContinuous (volume.restrict J) ∧
      (∀ᵐ u : ℝ ∂(volume.restrict U), HasDerivAt R (L / (g (R u) + delta)) u) ∧
      (∀ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f s t →
        AbsolutelyContinuousOnInterval (f ∘ R) 0 1) := by
  /- @proof-region region.target-node.session.fa3fbc5976a5316d begin -/
  intro s t delta hst hdelta g hg_nonneg hg_int
  dsimp only
  let J := Set.Icc s t
  let U : Set ℝ := Set.Icc 0 1
  let L : ℝ := ∫ r in s..t, g r + delta
  change ∃ R : ℝ → ℝ, Measurable R ∧ LipschitzWith (Real.toNNReal (L / delta)) R ∧
    StrictMono R ∧ R 0 = s ∧ R 1 = t ∧ Set.image R U = J ∧
    (Measure.map R (volume.restrict U)).AbsolutelyContinuous (volume.restrict J) ∧
    (∀ᵐ u : ℝ ∂(volume.restrict U), HasDerivAt R (L / (g (R u) + delta)) u) ∧
    (∀ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f s t →
      AbsolutelyContinuousOnInterval (f ∘ R) 0 1)
  let G := J.indicator g
  let w : ℝ → ℝ := fun r => G r + delta
  have hG : Integrable G volume := (integrable_indicator_iff measurableSet_Icc).2 hg_int
  have hGnon : ∀ r, 0 ≤ G r := by
    intro r
    by_cases hr : r ∈ J
    · simpa [G, Set.indicator_of_mem hr] using hg_nonneg r hr
    · simp [G, Set.indicator_of_notMem hr]
  have hw : ∀ a b : ℝ, IntervalIntegrable w volume a b :=
    fun a b => hG.intervalIntegrable.add intervalIntegrable_const
  have hL : (∫ r in s..t, w r) = L := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hst.le]
    intro r hr
    simp [w, G, Set.indicator_of_mem (show r ∈ J from hr)]
  have hw_lower (a b : ℝ) (hab : a ≤ b) : delta * (b - a) ≤ ∫ r in a..b, w r := by
    change delta * (b - a) ≤ ∫ r in a..b, G r + delta
    rw [intervalIntegral.integral_add hG.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have h := intervalIntegral.integral_nonneg (μ := volume) hab (fun r _ => hGnon r)
    linarith
  have hLp : 0 < L := by
    have h := hw_lower s t hst.le
    rw [hL] at h
    exact (mul_pos hdelta (sub_pos.mpr hst)).trans_le h
  let F : ℝ → ℝ := fun x => (∫ r in s..x, w r) / L
  have hF_cont : Continuous F := (intervalIntegral.continuous_primitive hw s).div_const L
  have hFs : F s = 0 := by simp [F]
  have hFt : F t = 1 := by simp [F, hL, hLp.ne']
  have hF_lower (a b : ℝ) (hab : a ≤ b) : delta * (b - a) ≤ (F b - F a) * L := by
    have h := intervalIntegral.integral_add_adjacent_intervals (hw s a) (hw a b)
    have hd : (F b - F a) * L = ∫ r in a..b, w r := by
      dsimp [F]
      field_simp [hLp.ne']
      linarith
    rw [hd]
    exact hw_lower a b hab
  have hF_mono : StrictMono F := by
    intro a b hab
    have hp := (mul_pos hdelta (sub_pos.mpr hab)).trans_le (hF_lower a b hab.le)
    exact sub_pos.mp (pos_of_mul_pos_left hp hLp.le)
  have hF_surj : Function.Surjective F := by
    intro u
    let k := (L / delta) * |u| + 1
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hk' : delta * k = L * |u| + delta := by
      dsimp [k]
      field_simp [hdelta.ne']
      <;> ring
    have hlo := hF_lower (s - k) s (by linarith)
    have hhi := hF_lower s (s + k) (by linarith)
    rw [hFs, show s - (s - k) = k by ring, hk'] at hlo
    rw [hFs, show s + k - s = k by ring, hk'] at hhi
    have hu : u ∈ Set.Icc (F (s - k)) (F (s + k)) := by
      constructor
      · change F (s - k) ≤ u
        by_contra! hu
        have hm := mul_lt_mul_of_pos_right hu hLp
        nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le u) hLp.le]
      · change u ≤ F (s + k)
        by_contra! hu
        have hm := mul_lt_mul_of_pos_right hu hLp
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self u) hLp.le]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show s - k ≤ s + k by linarith)
      hF_cont.continuousOn hu
    exact ⟨x, hx⟩
  let R : ℝ → ℝ := fun u => Classical.choose (hF_surj u)
  have hFR (u : ℝ) : F (R u) = u := Classical.choose_spec (hF_surj u)
  have hRF (x : ℝ) : R (F x) = x := hF_mono.injective (hFR (F x))
  have hR_mono : StrictMono R := by
    intro u v huv
    by_contra! h
    have hh := hF_mono.monotone h
    rw [hFR, hFR] at hh
    exact (not_le_of_gt huv) hh
  have hR_lip : LipschitzWith (Real.toNNReal (L / delta)) R := by
    apply LipschitzWith.of_dist_le_mul
    have step (u v : ℝ) (huv : u ≤ v) : dist (R u) (R v) ≤ ↑(Real.toNNReal (L / delta)) * dist u v := by
      have hr := hR_mono.monotone huv
      have hh := hF_lower (R u) (R v) hr
      rw [hFR, hFR] at hh
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr),
        abs_of_nonpos (sub_nonpos.mpr huv), Real.coe_toNNReal _ (by positivity)]
      calc
        -(R u - R v) ≤ ((v - u) * L) / delta := (le_div_iff₀ hdelta).mpr (by linarith)
        _ = L / delta * -(u - v) := by ring
    intro u v
    rcases le_total u v with h | h
    · exact step u v h
    · simpa only [dist_comm] using step v u h
  have hR0 : R 0 = s := by rw [← hFs, hRF]
  have hR1 : R 1 = t := by rw [← hFt, hRF]
  have hRJ (u : ℝ) (hu : u ∈ U) : R u ∈ J := by
    change 0 ≤ u ∧ u ≤ 1 at hu
    exact ⟨hR0 ▸ hR_mono.monotone hu.1, hR1 ▸ hR_mono.monotone hu.2⟩
  have hR_image : R '' U = J := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact hRJ u hu
    · intro x hx
      have hx' : s ≤ x ∧ x ≤ t := hx
      refine ⟨F x, ⟨?_, ?_⟩, hRF x⟩
      · simpa only [hFs] using hF_mono.monotone hx'.1
      · simpa only [hFt] using hF_mono.monotone hx'.2
  have hR_meas : Measurable R := hR_lip.continuous.measurable
  have hwloc : LocallyIntegrable w volume := hG.locallyIntegrable.add (locallyIntegrable_const delta)
  have hF_deriv : ∀ᵐ x : ℝ ∂volume, HasDerivAt F (w x / L) x := by
    let V := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1
    filter_upwards [V.ae_tendsto_average hwloc] with x hx
    rw [hasDerivAt_iff_tendsto_slope, ← Set.Iio_union_Ioi, nhdsWithin_union,
      Filter.tendsto_sup]
    have havg (a b : ℝ) (hab : a ≤ b) :
        (⨍ r in Set.Icc a b, w r) = (∫ r in a..b, w r) / (b - a) := by
      rw [average_eq, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hab, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hslope (y : ℝ) : slope F x y = ((∫ r in x..y, w r) / (y - x)) / L := by
      rw [slope_def_field]
      have hh := intervalIntegral.integral_add_adjacent_intervals (hw s x) (hw x y)
      dsimp [F]
      rw [← hh]
      ring
    constructor
    · have ht := (hx.comp (Real.tendsto_Icc_vitaliFamily_left x)).div_const L
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin (a := x) (s := Set.Iio x)] with y hy
      change y < x at hy
      change (⨍ r in Set.Icc y x, w r) / L = slope F x y
      rw [havg y x hy.le, hslope, intervalIntegral.integral_symm y x]
      congr 1
      rw [show y - x = -(x - y) by ring]
      field_simp [ne_of_gt (sub_pos.mpr hy)]
    · have ht := (hx.comp (Real.tendsto_Icc_vitaliFamily_right x)).div_const L
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin (a := x) (s := Set.Ioi x)] with y hy
      change x < y at hy
      change (⨍ r in Set.Icc x y, w r) / L = slope F x y
      rw [havg x y hy.le, hslope]
  have hAC : (Measure.map R (volume.restrict U)).AbsolutelyContinuous (volume.restrict J) := by
    let d : ℝ → ℝ := fun x => w x / L
    have hd_nonneg (x : ℝ) : 0 ≤ d x :=
      div_nonneg (add_nonneg (hGnon x) hdelta.le) hLp.le
    have hpre (a b : ℝ) : R ⁻¹' Set.Ioc a b = Set.Ioc (F a) (F b) := by
      ext u
      change (a < R u ∧ R u ≤ b) ↔ (F a < u ∧ u ≤ F b)
      rw [← hF_mono.lt_iff_lt (a := a) (b := R u),
        ← hF_mono.le_iff_le (a := R u) (b := b), hFR]
    have hmap (a b : ℝ) : (Measure.map R volume) (Set.Ioc a b) =
        ENNReal.ofReal (F b - F a) := by
      rw [Measure.map_apply hR_meas measurableSet_Ioc, hpre, Real.volume_Ioc]
    have heq : Measure.map R volume = volume.withDensity (fun x => ENNReal.ofReal (d x)) := by
      apply Measure.ext_of_Ioc'
      · intro a b _
        rw [hmap]
        simp
      · intro a b hab
        have hd_int : IntegrableOn d (Set.Ioc a b) volume := (hw a b).1.div_const L
        have hdiff : F b - F a = ∫ x in Set.Ioc a b, d x := by
          rw [← intervalIntegral.integral_of_le hab.le]
          change F b - F a = ∫ x in a..b, w x / L
          rw [intervalIntegral.integral_div]
          dsimp [F]
          have hh := intervalIntegral.integral_add_adjacent_intervals (hw s a) (hw a b)
          rw [← hh]
          ring
        rw [hmap, withDensity_apply _ measurableSet_Ioc, hdiff,
          ofReal_integral_eq_lintegral_ofReal hd_int (Filter.Eventually.of_forall hd_nonneg)]
    have h_full : Measure.map R volume ≪ volume := by
      rw [heq]
      exact withDensity_absolutelyContinuous _ _
    have h_le : Measure.map R (volume.restrict U) ≤ Measure.map R volume :=
      Measure.map_mono Measure.restrict_le_self hR_meas
    have h_support : ∀ᵐ x ∂(Measure.map R (volume.restrict U)), x ∈ J := by
      apply (ae_map_iff hR_meas.aemeasurable (p := fun x => x ∈ J) measurableSet_Icc).mpr
      filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Icc] with u hu
      exact hRJ u hu
    have h_restrict := (Measure.absolutelyContinuous_of_le h_le).trans h_full |>.restrict J
    rw [Measure.restrict_eq_self_of_ae_mem h_support] at h_restrict
    exact h_restrict
  refine ⟨R, hR_meas, hR_lip, hR_mono, hR0, hR1, hR_image, hAC, ?_, ?_⟩
  · have hdJ := hF_deriv.filter_mono (ae_mono (Measure.restrict_le_self (s := J)))
    have hdR := ae_of_ae_map hR_meas.aemeasurable (hdJ.filter_mono hAC.ae_le)
    filter_upwards [hdR, ae_restrict_mem (μ := volume) (s := U) measurableSet_Icc] with u hu huU
    have hwpos : 0 < w (R u) := add_pos_of_nonneg_of_pos (hGnon _) hdelta
    have h := HasDerivAt.of_local_left_inverse hR_lip.continuous.continuousAt hu
      (div_pos hwpos hLp).ne' (Filter.Eventually.of_forall hFR)
    simpa [w, G, Set.indicator_of_mem (hRJ u huU)] using h
  · intro f hf
    rw [absolutelyContinuousOnInterval_iff] at hf ⊢
    intro ε hε
    obtain ⟨d, hd, hf⟩ := hf ε hε
    let K := L / delta
    have hK : 0 < K := div_pos hLp hdelta
    refine ⟨d / K, div_pos hd hK, ?_⟩
    intro E hE hsum
    let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i => (R (E.2 i).1, R (E.2 i).2))
    have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin s t := by
      unfold AbsolutelyContinuousOnInterval.disjWithin at hE ⊢
      rcases hE with ⟨hmem, hdisj⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        obtain ⟨h₁, h₂⟩ := hmem i hi
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h₁ h₂
        simpa only [E', Set.uIcc_of_le hst.le] using
          And.intro (hRJ _ h₁) (hRJ _ h₂)
      · intro i hi j hj hij
        apply Set.disjoint_left.mpr
        intro x hxi hxj
        have hp (k : ℕ) (hx : x ∈ Set.uIoc (E'.2 k).1 (E'.2 k).2) :
            F x ∈ Set.uIoc (E.2 k).1 (E.2 k).2 := by
          change x ∈ Set.uIoc (R (E.2 k).1) (R (E.2 k).2) at hx
          have hx' : R (F x) ∈ Set.uIoc (R (E.2 k).1) (R (E.2 k).2) := by
            rw [hRF]
            exact hx
          simpa only [Set.mem_uIoc, hR_mono.lt_iff_lt, hR_mono.le_iff_le] using hx'
        exact Set.disjoint_left.mp (hdisj hi hj hij) (hp i hxi) (hp j hxj)
    apply hf E' hE'
    calc
      ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 ≤
          ∑ i ∈ Finset.range E.1, K * dist (E.2 i).1 (E.2 i).2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [E', K, Real.coe_toNNReal _ hK.le] using
          hR_lip.dist_le_mul (E.2 i).1 (E.2 i).2
      _ = K * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by rw [Finset.mul_sum]
      _ < d := by
        have hh := (lt_div_iff₀ hK).mp hsum
        linarith
  /- @proof-region region.target-node.session.fa3fbc5976a5316d end -/

end

end Statlib.Imported

