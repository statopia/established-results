import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1345013827_821f706c_288ad6fc
import Statlib.HighDim.MatrixAnalysis.SvSoftThreshold

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem state_compactness_5d24d087 : ∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (prior : Measure ℝ)
    (hPrior : LassoPrior eps prior) (state : (ℝ≥0 × ℝ) → ℝ × ℝ),
    let normal : Measure ℝ := gaussianReal 0 1
    let joint : Measure (ℝ × ℝ) := prior.prod normal
    let soft := Statlib.HighDim.MatrixAnalysis.soft
    let risk := fun (x a : ℝ) => ∫ w : ℝ, (soft (x + w) a - x) ^ 2 ∂normal
    let selection := fun (a t : ℝ) =>
      joint.real {bw : ℝ × ℝ | a * t < |bw.1 + t * bw.2|}
    let calibrated := fun (s : ℝ≥0) (lam : ℝ) (z : ℝ × ℝ) =>
      let a := z.1
      let t := z.2
      0 < a ∧ 0 < t ∧
      t ^ 2 = (s : ℝ) ^ 2 +
        (∫ bw : ℝ × ℝ, (soft (bw.1 + t * bw.2) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
      lam = a * t * (1 - selection a t / delta)
    (∀ (s : ℝ≥0) (lam : ℝ), 0 < s → 0 < lam →
      calibrated s lam (state (s, lam)) ∧
      ∀ z : ℝ × ℝ, calibrated s lam z → z = state (s, lam)) →
    (∀ (sMax : ℝ≥0) (lamMin lamMax : ℝ),
      0 < sMax → 0 < lamMin → lamMin ≤ lamMax →
      let window := (Set.Ioc 0 sMax) ×ˢ (Set.Icc lamMin lamMax)
      (∃ aMin aMax tMin tMax kappa : ℝ,
        0 < aMin ∧ aMin ≤ aMax ∧ 0 < tMin ∧ tMin ≤ tMax ∧ 0 < kappa ∧
        ∀ q : ℝ≥0 × ℝ, q ∈ window →
          state q ∈ (Set.Icc aMin aMax) ×ˢ (Set.Icc tMin tMax) ∧
          selection (state q).1 (state q).2 ≤ delta - kappa) ∧
      (∀ (q : ℝ≥0 × ℝ) (z : ℝ × ℝ),
        (q, z) ∈ closure {w : (ℝ≥0 × ℝ) × (ℝ × ℝ) |
          w.1 ∈ window ∧ w.2 = state w.1} →
        calibrated q.1 q.2 z ∧ risk 0 z.1 < delta)) ∧
    ContinuousOn state {q : ℝ≥0 × ℝ | 0 < q.1 ∧ 0 < q.2} ∧
    (∀ (s : ℝ≥0) (lam : ℝ), 0 < s → 0 < lam →
      let z := state (s, lam)
      let vInit : ℝ := (s : ℝ) ^ 2 + (∫ b : ℝ, b ^ 2 ∂prior) / delta
      let step := fun v : ℝ => (s : ℝ) ^ 2 +
        (∫ b : ℝ, v * risk (b / Real.sqrt v) z.1 ∂prior) / delta
      let v : ℕ → ℝ := Nat.rec vInit (fun _ prev => step prev)
      Tendsto v atTop (𝓝 (z.2 ^ 2))) := by
  /- @proof-region region.target-node.session.6ded2d3bb7c9e3f7 begin -/
  intro delta eps hDelta hEpsPos hEpsLt prior hPrior state
  dsimp only
  intro hState
  letI : IsProbabilityMeasure prior := hPrior.1
  have hAT : ∀ (s : ℝ≥0) (lam : ℝ), 0 < s → 0 < lam → lam ≤ (state (s, lam)).1 * (state (s, lam)).2 := by
    intro s lam hs hl
    obtain ⟨ha, ht, _, he⟩ := (hState s lam hs hl).1
    conv_lhs => rw [he]
    apply mul_le_of_le_one_right (mul_nonneg ha.le ht.le)
    exact sub_le_self _ (div_nonneg ENNReal.toReal_nonneg hDelta.le)
  have hNonzero : 0 < prior {b : ℝ | b ≠ 0} := by
    rw [hPrior.2.2]
    positivity
  have hRect (S : ℝ≥0) (L U : ℝ) (hS : 0 < S) (hL : 0 < L) (hLU : L ≤ U) :
      ∃ A B T V : ℝ, 0 < A ∧ A ≤ B ∧ 0 < T ∧ T ≤ V ∧
        ∀ q ∈ (Set.Ioc 0 S) ×ˢ (Set.Icc L U),
          state q ∈ (Set.Icc A B) ×ˢ (Set.Icc T V) := by
    obtain ⟨A, B, T, V, hA, hAB, hT, hTV, hb⟩ :=
      calibrated_rectangle_bounds_821f706c delta hDelta prior hPrior.1 hPrior.2.1
        hNonzero (S : ℝ) L U (by exact_mod_cast hS) hL hLU
    refine ⟨A, B, T, V, hA, hAB, hT, hTV, ?_⟩
    rintro ⟨s, lam⟩ ⟨hs, hl⟩
    obtain ⟨ha, ht, hv, hc⟩ := (hState s lam hs.1 (hL.trans_le hl.1)).1
    apply hb (s : ℝ) lam (state (s, lam)).1 (state (s, lam)).2
      ⟨by positivity, by exact_mod_cast hs.2⟩ hl ha ht _ hc
    simpa only [HighDim.MatrixAnalysis.soft, div_eq_mul_inv, mul_comm] using hv
  have hWindow : ∀ (S : ℝ≥0) (L U : ℝ), 0 < S → 0 < L → L ≤ U →
      (∃ A B T V k : ℝ, 0 < A ∧ A ≤ B ∧ 0 < T ∧ T ≤ V ∧ 0 < k ∧
        ∀ q ∈ (Set.Ioc 0 S) ×ˢ (Set.Icc L U),
          state q ∈ (Set.Icc A B) ×ˢ (Set.Icc T V) ∧
          (prior.prod (gaussianReal 0 1)).real
            {bw | (state q).1 * (state q).2 < |bw.1 + (state q).2 * bw.2|} ≤ delta - k) := by
    intro S L U hS hL hLU
    obtain ⟨A, B, T, V, hA, hAB, hT, hTV, hb⟩ := hRect S L U hS hL hLU
    have hB := hA.trans_le hAB
    have hV := hT.trans_le hTV
    let k := delta * L / (B * V)
    refine ⟨A, B, T, V, k, hA, hAB, hT, hTV, by dsimp [k]; positivity, ?_⟩
    rintro ⟨s, lam⟩ hq
    have hh := hb (s, lam) hq
    refine ⟨hh, ?_⟩
    obtain ⟨ha, ht, _, he⟩ := (hState s lam hq.1.1 (hL.trans_le hq.2.1)).1
    let a := (state (s, lam)).1
    let t := (state (s, lam)).2
    let H := (prior.prod (gaussianReal 0 1)).real {bw | a * t < |bw.1 + t * bw.2|}
    change H ≤ delta - k
    change lam = a * t * (1 - H / delta) at he
    have hat : 0 < a * t := mul_pos ha ht
    have hp : a * t ≤ B * V := mul_le_mul hh.1.2 hh.2.2 ht.le hB.le
    have hEq : delta - H = delta * lam / (a * t) := by
      rw [eq_div_iff hat.ne']
      rw [he]
      field_simp
      <;> ring
    have hGap : k ≤ delta - H := by
      rw [hEq]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2.1 hDelta.le)
        (mul_nonneg hB.le hV.le)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hDelta.le (hL.trans_le hq.2.1).le) hat hp)
    linarith
  let G := gaussianReal 0 1
  let M := prior.prod G
  let J := fun z : ℝ × ℝ => ∫ bw : ℝ × ℝ,
    (HighDim.MatrixAnalysis.soft (bw.1 + z.2 * bw.2) (z.1 * z.2) - bw.1) ^ 2 ∂M
  let H := fun z : ℝ × ℝ => M.real {bw | z.1 * z.2 < |bw.1 + z.2 * bw.2|}
  let R := fun x a : ℝ => ∫ w : ℝ, (HighDim.MatrixAnalysis.soft (x + w) a - x) ^ 2 ∂G
  let η := fun y a : ℝ => max (y - a) 0 - max (-y - a) 0
  have hη (y a : ℝ) (ha : 0 ≤ a) : HighDim.MatrixAnalysis.soft y a = η y a := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp [HighDim.MatrixAnalysis.soft, η, Real.sign_of_neg hy, abs_of_neg hy,
        max_eq_right (show y - a ≤ 0 by linarith)]
    · simp [HighDim.MatrixAnalysis.soft, η]
    · simp [HighDim.MatrixAnalysis.soft, η, Real.sign_of_pos hy, abs_of_pos hy,
        max_eq_right (show -y - a ≤ 0 by linarith)]
  have hηerr (y a : ℝ) (ha : 0 ≤ a) : |η y a - y| ≤ a := by
    dsimp [η]
    apply abs_le.mpr
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right (show y - a ≤ 0 by linarith)]
      rcases le_total (-y - a) 0 with h | h
      · rw [max_eq_right h]
        constructor <;> linarith
      · rw [max_eq_left h]
        constructor <;> linarith
    · rw [max_eq_right (show -y - a ≤ 0 by linarith)]
      rcases le_total (y - a) 0 with h | h
      · rw [max_eq_right h]
        constructor <;> linarith
      · rw [max_eq_left h]
        constructor <;> linarith
  have hG2 : Integrable (fun w : ℝ => w ^ 2) G := by
    exact (show MemLp id 2 G from memLp_id_gaussianReal 2).integrable_sq
  let F := fun (z bw : ℝ × ℝ) =>
    (η (bw.1 + z.2 * bw.2) (max (z.1 * z.2) 0) - bw.1) ^ 2
  have hFcont (bw : ℝ × ℝ) : Continuous (fun z => F z bw) := by
    dsimp [F, η]; fun_prop
  have hFcont' (z : ℝ × ℝ) : Continuous (F z) := by
    dsimp [F, η]; fun_prop
  have hFbound (z bw : ℝ × ℝ) (C D : ℝ) (hC : |z.2| ≤ C) (hD : max (z.1 * z.2) 0 ≤ D) :
      ‖F z bw‖ ≤ 2 * C ^ 2 * bw.2 ^ 2 + 2 * D ^ 2 := by
    let y := bw.1 + z.2 * bw.2
    let a := max (z.1 * z.2) 0
    have hsum : |η y a - bw.1| ≤ C * |bw.2| + D := by
      calc
        |η y a - bw.1| = |(η y a - y) + z.2 * bw.2| := by congr 1; dsimp [y]; ring
        _ ≤ |η y a - y| + |z.2 * bw.2| := abs_add_le _ _
        _ ≤ D + C * |bw.2| := by
          rw [abs_mul]
          exact add_le_add ((hηerr _ _ (le_max_right _ _)).trans hD)
            (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
        _ = _ := add_comm _ _
    have hsq := sq_le_sq₀ (abs_nonneg (η y a - bw.1)) ((abs_nonneg _).trans hsum) |>.mpr hsum
    rw [sq_abs] at hsq
    change ‖(η y a - bw.1) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : (C * |bw.2| + D) ^ 2 ≤ 2 * C ^ 2 * bw.2 ^ 2 + 2 * D ^ 2 := by
      calc
        (C * |bw.2| + D) ^ 2 ≤ 2 * (C * |bw.2|) ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (C * |bw.2| - D)]
        _ = _ := by rw [mul_pow, sq_abs]; ring
    exact hsq.trans hb
  have hFint (C D : ℝ) : Integrable (fun bw : ℝ × ℝ => 2 * C ^ 2 * bw.2 ^ 2 + 2 * D ^ 2) M :=
    ((hG2.comp_snd prior).const_mul (2 * C ^ 2)).add (integrable_const _)
  have hJrepr (z : ℝ × ℝ) (ha : 0 ≤ z.1) (ht : 0 ≤ z.2) : J z = ∫ bw, F z bw ∂M := by
    simp only [J, F, max_eq_left (mul_nonneg ha ht), hη _ _ (mul_nonneg ha ht)]
  have hJlim {A B T V : ℝ} {u : ℕ → ℝ × ℝ} {z : ℝ × ℝ} (hA : 0 < A) (hT : 0 < T)
      (hu : ∀ n, u n ∈ (Set.Icc A B) ×ˢ (Set.Icc T V))
      (hz : Tendsto u atTop (𝓝 z)) : Tendsto (J ∘ u) atTop (𝓝 (J z)) := by
    have hzmem := (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto hz (Eventually.of_forall hu)
    have hconv := tendsto_integral_of_dominated_convergence (μ := M)
      (F := fun n => F (u n)) (f := F z) (fun bw => 2 * V ^ 2 * bw.2 ^ 2 + 2 * (B * V) ^ 2)
      (fun n => (hFcont' (u n)).aestronglyMeasurable) (hFint V (B * V)) (fun n => ?_) (by
        exact Eventually.of_forall fun bw => (hFcont bw).continuousAt.tendsto.comp hz)
    · rw [hJrepr z (hA.le.trans hzmem.1.1) (hT.le.trans hzmem.2.1)]
      exact hconv.congr fun n => (hJrepr (u n) (hA.le.trans (hu n).1.1) (hT.le.trans (hu n).2.1)).symm
    · refine Eventually.of_forall fun bw => hFbound (u n) bw V (B * V) ?_ ?_
      · rw [abs_of_nonneg (hT.le.trans (hu n).2.1)]
        exact (hu n).2.2
      · have h₁ := hA.le.trans (hu n).1.1
        have h₂ := hT.le.trans (hu n).2.1
        rw [max_eq_left (mul_nonneg h₁ h₂)]
        exact mul_le_mul (hu n).1.2 (hu n).2.2 h₂ (h₁.trans (hu n).1.2)
  have hHlim {u : ℕ → ℝ × ℝ} {z : ℝ × ℝ} (ht : 0 < z.2)
      (hz : Tendsto u atTop (𝓝 z)) : Tendsto (H ∘ u) atTop (𝓝 (H z)) := by
    classical
    let D := fun (q bw : ℝ × ℝ) => |bw.1 + q.2 * bw.2| - q.1 * q.2
    have hDcont (bw : ℝ × ℝ) : Continuous (fun q => D q bw) := by dsimp [D]; fun_prop
    have hDcont' (q : ℝ × ℝ) : Continuous (D q) := by dsimp [D]; fun_prop
    let S := fun q => {bw | 0 < D q bw}
    have hS (q : ℝ × ℝ) : MeasurableSet (S q) := measurableSet_lt measurable_const (hDcont' q).measurable
    let I := fun q : ℝ × ℝ => (S q).indicator (fun _ => (1 : ℝ))
    have hI (q : ℝ × ℝ) : ∫ bw, I q bw ∂M = H q := by
      dsimp only [I]
      rw [integral_indicator (hS q), setIntegral_one_eq_measureReal]
      change M.real (S q) = M.real {bw | q.1 * q.2 < |bw.1 + q.2 * bw.2|}
      congr 1
      ext bw
      change 0 < |bw.1 + q.2 * bw.2| - q.1 * q.2 ↔ q.1 * q.2 < |bw.1 + q.2 * bw.2|
      exact sub_pos
    have hNull : ∀ᵐ bw ∂M, D z bw ≠ 0 := by
      rw [ae_iff]
      have hm : MeasurableSet {bw | D z bw = 0} := measurableSet_eq_fun (hDcont' z).measurable measurable_const
      have he : {bw | ¬ D z bw ≠ 0} = {bw | D z bw = 0} := by ext; simp
      rw [he]
      apply (Measure.measure_prod_null hm).mpr
      refine Eventually.of_forall fun b => ?_
      letI : NoAtoms G := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
      have hs (c : ℝ) : ∀ᵐ w ∂G, w ≠ c := by
        rw [ae_iff]
        simpa only [not_not] using (NoAtoms.measure_singleton (μ := G) c)
      have hAvoid : ∀ᵐ w ∂G, w ∉ Prod.mk b ⁻¹' {bw | D z bw = 0} := by
        filter_upwards [hs ((z.1 * z.2 - b) / z.2), hs ((-(z.1 * z.2) - b) / z.2)] with w h₁ h₂
        intro hw
        change |b + z.2 * w| - z.1 * z.2 = 0 at hw
        have heq := sub_eq_zero.mp hw
        have hab : |b + z.2 * w| = |z.1 * z.2| := heq.trans (abs_of_nonneg (heq ▸ abs_nonneg _)).symm
        rcases abs_eq_abs.mp hab with h | h
        · exact h₁ ((eq_div_iff ht.ne').mpr (by linarith))
        · exact h₂ ((eq_div_iff ht.ne').mpr (by linarith))
      simpa only [not_not] using ae_iff.mp hAvoid
    have hconv := tendsto_integral_of_dominated_convergence (μ := M)
      (F := fun n => I (u n)) (f := I z) (fun _ => 1)
      (fun n => (measurable_const.indicator (hS (u n))).aestronglyMeasurable) (integrable_const 1) (fun n => ?_) (by
        filter_upwards [hNull] with bw hb
        have hlim := (hDcont bw).continuousAt.tendsto.comp hz
        rcases lt_or_gt_of_ne hb with hn | hp
        · have hn' : ∀ᶠ n in atTop, D (u n) bw < 0 := hlim.eventually (Iio_mem_nhds hn)
          have hc : ∀ᶠ n in atTop, (0 : ℝ) = I (u n) bw := hn'.mono fun n hn₁ => by
            simp [I, S, Set.indicator, not_lt_of_ge hn₁.le]
          have hv : I z bw = 0 := by simp [I, S, Set.indicator, not_lt_of_ge hn.le]
          rw [hv]
          exact tendsto_const_nhds.congr' hc
        · have hp' : ∀ᶠ n in atTop, 0 < D (u n) bw := hlim.eventually (Ioi_mem_nhds hp)
          have hc : ∀ᶠ n in atTop, (1 : ℝ) = I (u n) bw := hp'.mono fun n hp₁ => by
            simp [I, S, Set.indicator, hp₁]
          have hv : I z bw = 1 := by simp [I, S, Set.indicator, hp]
          rw [hv]
          exact tendsto_const_nhds.congr' hc)
    · rw [← hI z]
      exact hconv.congr fun n => hI (u n)
    · refine Eventually.of_forall fun bw => ?_
      by_cases hb : 0 < D (u n) bw <;> simp [I, S, Set.indicator, hb]
  have hηscale (y a t : ℝ) (ht : 0 ≤ t) : η (t * y) (t * a) = t * η y a := by
    dsimp [η]
    rw [show t * y - t * a = t * (y - a) by ring,
      show -(t * y) - t * a = t * (-y - a) by ring]
    by_cases hy : 0 ≤ y - a
    · rw [max_eq_left hy, max_eq_left (mul_nonneg ht hy)]
      by_cases hy' : 0 ≤ -y - a
      · rw [max_eq_left hy', max_eq_left (mul_nonneg ht hy')]; ring
      · rw [max_eq_right (le_of_not_ge hy'), max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hy'))]; ring
    · rw [max_eq_right (le_of_not_ge hy), max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hy))]
      by_cases hy' : 0 ≤ -y - a
      · rw [max_eq_left hy', max_eq_left (mul_nonneg ht hy')]; ring
      · rw [max_eq_right (le_of_not_ge hy'), max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hy'))]; ring
  have hAbsErr (b w a t : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (ht : 0 ≤ t) :
      |η (b + t * w) (a * t) - b| =
        max (t * max (|w| - a) 0) (min b (t * max (a - w) 0)) := by
    have hw₁ : b + t * w - a * t = b - t * (a - w) := by ring
    have hw₂ : -(b + t * w) - a * t = t * (-w - a) - b := by ring
    dsimp only [η]
    rw [hw₁, hw₂]
    rcases le_total a w with hwa | hwa
    · have hw := ha.trans hwa
      have h₁ := mul_nonpos_of_nonneg_of_nonpos ht (show a - w ≤ 0 by linarith)
      have h₂ := mul_nonpos_of_nonneg_of_nonpos ht (show -w - a ≤ 0 by linarith)
      rw [max_eq_left (by linarith : 0 ≤ b - t * (a - w)), max_eq_right (by linarith : t * (-w - a) - b ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ b - t * (a - w) - 0 - b), abs_of_nonneg hw,
        max_eq_left (sub_nonneg.mpr hwa), max_eq_right (sub_nonpos.mpr hwa), mul_zero,
        min_eq_right hb, max_eq_left (mul_nonneg ht (sub_nonneg.mpr hwa))]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hwa)]
      have h₁ : t * (-w - a) ≤ t * (a - w) := mul_le_mul_of_nonneg_left (by linarith) ht
      rcases le_total (t * (a - w)) b with hbig | hsmall
      · have h₃ : t * max (|w| - a) 0 ≤ t * (a - w) := by
          apply mul_le_mul_of_nonneg_left _ ht
          have hw : |w| ≤ 2 * a - w := abs_le.mpr ⟨by linarith, by linarith⟩
          exact max_le (by linarith) (by linarith)
        rw [max_eq_left (sub_nonneg.mpr hbig), max_eq_right (by linarith : t * (-w - a) - b ≤ 0),
          abs_of_nonpos (by linarith [mul_nonneg ht (sub_nonneg.mpr hwa)] : b - t * (a - w) - 0 - b ≤ 0), min_eq_right hbig,
          max_eq_right h₃]
        ring
      · rw [max_eq_right (sub_nonpos.mpr hsmall), min_eq_left hsmall]
        rcases le_total (-a) w with hwa' | hwa'
        · have h₃ : |w| ≤ a := abs_le.mpr ⟨hwa', hwa⟩
          have h₂ := mul_nonpos_of_nonneg_of_nonpos ht (show -w - a ≤ 0 by linarith)
          rw [max_eq_right (sub_nonpos.mpr h₃), mul_zero, max_eq_right hb,
            max_eq_right (by linarith : t * (-w - a) - b ≤ 0)]
          simp [abs_of_nonneg hb]
        · rw [abs_of_nonpos (by linarith : w ≤ 0), max_eq_left (by linarith : 0 ≤ -w - a)]
          rcases le_total (t * (-w - a)) b with hmid | hmid
          · rw [max_eq_right (sub_nonpos.mpr hmid), max_eq_right hmid]
            simp [abs_of_nonneg hb]
          · rw [max_eq_left (sub_nonneg.mpr hmid), max_eq_left hmid]
            rw [show 0 - (t * (-w - a) - b) - b = -(t * (-w - a)) by ring, abs_neg,
              abs_of_nonneg (mul_nonneg ht (by linarith))]
  have hηneg (y a : ℝ) : η (-y) a = -(η y a) := by dsimp [η]; rw [neg_neg]; ring
  have hRint (x a : ℝ) (ha : 0 ≤ a) :
      Integrable (fun w => (η (x + w) a - x) ^ 2) G := by
    have hc : Continuous (fun w => (η (x + w) a - x) ^ 2) := by dsimp [η]; fun_prop
    refine ((hG2.const_mul 2).add (integrable_const (2 * a ^ 2))).mono' hc.aestronglyMeasurable ?_
    refine Eventually.of_forall fun w => ?_
    simpa [F, max_eq_left ha] using hFbound (a, 1) (x, w) 1 a (by norm_num) (by simpa [max_eq_left ha])
  have hRrepr (x a : ℝ) (ha : 0 ≤ a) : R x a = ∫ w, (η (x + w) a - x) ^ 2 ∂G := by
    simp only [R, hη _ _ ha]
  have hRneg (x a : ℝ) (ha : 0 ≤ a) : R (-x) a = R x a := by
    rw [hRrepr _ _ ha, hRrepr _ _ ha]
    let f := fun w => (η (-x + w) a - -x) ^ 2
    have hm : Measure.map (fun w : ℝ => -w) G = G := by simpa [G] using (gaussianReal_map_neg (μ := 0) (v := 1))
    have hf : Continuous f := by dsimp [f, η]; fun_prop
    have hMap := integral_map (μ := G) (show Measurable (fun w : ℝ => -w) by fun_prop).aemeasurable
      (f := f) hf.aestronglyMeasurable
    rw [hm] at hMap
    change (∫ w, f w ∂G) = _
    rw [hMap]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    dsimp [f]
    rw [show -x + -w = -(x + w) by ring, hηneg]
    ring
  have hFsection (a t b : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
      (∫ w, F (a, t) (b, w) ∂G) = t ^ 2 * R (b / t) a := by
    rw [hRrepr _ _ ha, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    change (η (b + t * w) (max (a * t) 0) - b) ^ 2 = t ^ 2 * (η (b / t + w) a - b / t) ^ 2
    rw [max_eq_left (mul_nonneg ha ht.le), mul_comm a t,
      show b + t * w = t * (b / t + w) by field_simp, hηscale _ _ _ ht.le]
    have hb : t * (b / t) = b := by field_simp
    rw [← mul_pow, mul_sub t (η (b / t + w) a) (b / t), hb]
  have hFintegrable (a t : ℝ) : Integrable (F (a, t)) M :=
    (hFint |t| (max (a * t) 0)).mono' (hFcont' (a, t)).aestronglyMeasurable
      (Eventually.of_forall fun bw => hFbound (a, t) bw _ _ le_rfl le_rfl)
  have hJsplit (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
      J (a, t) = ∫ b, t ^ 2 * R (b / t) a ∂prior := by
    rw [hJrepr (a, t) ha ht.le, integral_prod _ (hFintegrable a t)]
    exact integral_congr_ae (Eventually.of_forall fun b => hFsection a t b ha ht)
  have hJsplit_int (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
      Integrable (fun b => t ^ 2 * R (b / t) a) prior :=
    (hFintegrable a t).integral_prod_left.congr (Eventually.of_forall fun b => hFsection a t b ha ht)
  have hIntStrict {μ : Measure ℝ} {f g : ℝ → ℝ}
      (hf : Integrable f μ) (hg : Integrable g μ) (hle : ∀ x, f x ≤ g x)
      (S : Set ℝ) (hS : 0 < μ S) (hlt : ∀ x ∈ S, f x < g x) :
      (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
    apply sub_pos.mp
    rw [← integral_sub hg hf]
    apply (integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (hle x)) (hg.sub hf)).mpr
    exact hS.trans_le (measure_mono fun x hx => (sub_pos.mpr (hlt x hx)).ne')
  have hGpos (a : ℝ) (ha : 0 < a) : 0 < G (Set.Ioo (-a) a) := by
    have hOne : (1 : ℝ≥0) ≠ 0 := by norm_num
    dsimp [G]
    rw [gaussianReal_apply 0 hOne]
    apply pos_of_ne_zero
    intro hZero
    have he := (setLIntegral_eq_zero_iff measurableSet_Ioo (measurable_gaussianPDF 0 1)).mp hZero
    have hc : ∀ᵐ w ∂(volume : Measure ℝ), w ∉ Set.Ioo (-a) a :=
      he.mono fun w hw hwa => (gaussianPDF_pos 0 hOne w).ne' (hw hwa)
    have hn := ae_iff.mp hc
    have hm : volume (Set.Ioo (-a) a) = 0 := by simpa only [not_not] using hn
    rw [Real.volume_Ioo] at hm
    have hpos : 0 < a - -a := by linarith
    exact (show 0 < ENNReal.ofReal (a - -a) by positivity).ne' hm
  have hXabs (x w a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
      |η (x + w) a - x| = max (max (|w| - a) 0) (min x (max (a - w) 0)) := by
    simpa using hAbsErr x w a 1 hx ha (by norm_num)
  have hRmono (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y) : R x a ≤ R y a := by
    rw [hRrepr _ _ ha, hRrepr _ _ ha]
    apply integral_mono (hRint x a ha) (hRint y a ha)
    intro w
    have hh : |η (x + w) a - x| ≤ |η (y + w) a - y| := by
      rw [hXabs x w a hx ha, hXabs y w a (hx.trans hxy) ha]
      exact max_le_max le_rfl (min_le_min hxy le_rfl)
    have hc := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hh
    simpa only [sq_abs] using hc
  have hRabs (a x : ℝ) (ha : 0 ≤ a) : R |x| a = R x a := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, hRneg _ _ ha]
  have hRstrict (a x : ℝ) (ha : 0 < a) (hx : x ≠ 0) : R 0 a < R x a := by
    have hpos : 0 < |x| := abs_pos.mpr hx
    rw [← hRabs a x ha.le, hRrepr _ _ ha.le, hRrepr _ _ ha.le]
    refine hIntStrict (hRint 0 a ha.le) (hRint |x| a ha.le) ?_ (Set.Ioo (-a) a) (hGpos a ha) ?_
    · intro w
      have hh : |η (0 + w) a - 0| ≤ |η (|x| + w) a - (|x|)| := by
        rw [hXabs 0 w a le_rfl ha.le, hXabs |x| w a hpos.le ha.le]
        exact max_le_max le_rfl (min_le_min hpos.le le_rfl)
      have hc := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hh
      simpa only [sq_abs] using hc
    · intro w hw
      have hwa : |w| ≤ a := abs_le.mpr ⟨hw.1.le, hw.2.le⟩
      have hwt : 0 < a - w := sub_pos.mpr hw.2
      have hh : |η (0 + w) a - 0| < |η (|x| + w) a - (|x|)| := by
        rw [hXabs 0 w a le_rfl ha.le, hXabs |x| w a hpos.le ha.le, max_eq_right (sub_nonpos.mpr hwa),
          max_eq_left hwt.le, min_eq_left hwt.le, max_self]
        exact (lt_min hpos hwt).trans_le (le_max_right _ _)
      have hc := (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hh
      simpa only [sq_abs] using hc
  have hStrict {z : ℝ × ℝ} (ha : 0 < z.1) (ht : 0 < z.2) : z.2 ^ 2 * R 0 z.1 < J z := by
    rcases z with ⟨a, t⟩
    change t ^ 2 * R 0 a < J (a, t)
    rw [hJsplit a t ha.le ht]
    have hh := hIntStrict (integrable_const (t ^ 2 * R 0 a)) (hJsplit_int a t ha.le ht)
      (fun b => mul_le_mul_of_nonneg_left (by
        rw [← hRabs a (b / t) ha.le]
        exact hRmono a 0 |b / t| ha.le le_rfl (abs_nonneg _)) (sq_nonneg _))
      {b | b ≠ 0} hNonzero (fun b hb => mul_lt_mul_of_pos_left (hRstrict a (b / t) ha
        (div_ne_zero hb ht.ne')) (sq_pos_of_pos ht))
    simpa only [integral_const, probReal_univ, one_smul] using hh
  have hGraph (S : ℝ≥0) (L U : ℝ) (hS : 0 < S) (hL : 0 < L) (hLU : L ≤ U)
      (q : ℝ≥0 × ℝ) (z : ℝ × ℝ)
      (hcl : (q, z) ∈ closure {p : (ℝ≥0 × ℝ) × (ℝ × ℝ) |
        p.1 ∈ (Set.Ioc 0 S) ×ˢ (Set.Icc L U) ∧ p.2 = state p.1}) :
      (0 < z.1 ∧ 0 < z.2 ∧ z.2 ^ 2 = (q.1 : ℝ) ^ 2 + J z / delta ∧
        q.2 = z.1 * z.2 * (1 - H z / delta)) ∧ R 0 z.1 < delta := by
    obtain ⟨A, B, T, V, hA, hAB, hT, hTV, hb⟩ := hRect S L U hS hL hLU
    obtain ⟨p, hp, hpz⟩ := mem_closure_iff_seq_limit.mp hcl
    have hq := continuous_fst.continuousAt.tendsto.comp hpz
    have hz := continuous_snd.continuousAt.tendsto.comp hpz
    change Tendsto (fun n => (p n).1) atTop (𝓝 q) at hq
    change Tendsto (fun n => (p n).2) atTop (𝓝 z) at hz
    have hmem (n : ℕ) : (p n).2 ∈ (Set.Icc A B) ×ˢ (Set.Icc T V) := by
      have hh : (p n).1 ∈ (Set.Ioc 0 S) ×ˢ (Set.Icc L U) ∧ (p n).2 = state (p n).1 := hp n
      rw [hh.2]
      exact hb _ hh.1
    have hzmem := (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto hz (Eventually.of_forall hmem)
    have ha : 0 < z.1 := hA.trans_le hzmem.1.1
    have ht : 0 < z.2 := hT.trans_le hzmem.2.1
    have he (n : ℕ) : (p n).2.2 ^ 2 = ((p n).1.1 : ℝ) ^ 2 + J (p n).2 / delta ∧
        (p n).1.2 = (p n).2.1 * (p n).2.2 * (1 - H (p n).2 / delta) := by
      have hh : (p n).1 ∈ (Set.Ioc 0 S) ×ˢ (Set.Icc L U) ∧ (p n).2 = state (p n).1 := hp n
      rw [hh.2]
      exact (hState (p n).1.1 (p n).1.2 hh.1.1.1 (hL.trans_le hh.1.2.1)).1.2.2
    have hscont : Continuous (fun q : ℝ≥0 × ℝ => (q.1 : ℝ)) := by fun_prop
    have hss : Tendsto (fun n => ((p n).1.1 : ℝ)) atTop (𝓝 (q.1 : ℝ)) :=
      hscont.continuousAt.tendsto.comp hq
    have hza : Tendsto (fun n => (p n).2.1) atTop (𝓝 z.1) :=
      continuous_fst.continuousAt.tendsto.comp hz
    have hzt : Tendsto (fun n => (p n).2.2) atTop (𝓝 z.2) :=
      continuous_snd.continuousAt.tendsto.comp hz
    have hql : Tendsto (fun n => (p n).1.2) atTop (𝓝 q.2) :=
      continuous_snd.continuousAt.tendsto.comp hq
    have hj := hJlim hA hT hmem hz
    have hh := hHlim ht hz
    change Tendsto (fun n => J (p n).2) atTop (𝓝 (J z)) at hj
    change Tendsto (fun n => H (p n).2) atTop (𝓝 (H z)) at hh
    have heq1 := tendsto_nhds_unique (hzt.pow 2)
      ((hss.pow 2).add (hj.div_const delta) |>.congr fun n => (he n).1.symm)
    have heq2 := tendsto_nhds_unique hql
      ((hza.mul hzt |>.mul (tendsto_const_nhds.sub (hh.div_const delta))) |>.congr
        fun n => (he n).2.symm)
    refine ⟨⟨ha, ht, heq1, heq2⟩, ?_⟩
    have hjle : J z ≤ z.2 ^ 2 * delta := by
      have heq1' := (eq_div_iff hDelta.ne').mp (show z.2 ^ 2 - (q.1 : ℝ) ^ 2 = J z / delta by linarith)
      nlinarith [mul_nonneg (sq_nonneg (q.1 : ℝ)) hDelta.le]
    exact (lt_of_mul_lt_mul_left ((hStrict ha ht).trans_le hjle) (sq_nonneg z.2))
  refine ⟨?_, ?_, ?_⟩
  · intro S L U hS hL hLU
    exact ⟨hWindow S L U hS hL hLU, hGraph S L U hS hL hLU⟩
  · intro q hq
    obtain ⟨s, lam⟩ := q
    change 0 < s ∧ 0 < lam at hq
    let S := s + 1
    let L := lam / 2
    let U := lam + 1
    have hS' : s < S := by dsimp [S]; exact lt_add_of_pos_right _ (by positivity)
    have hL' : L < lam := by dsimp [L]; linarith [hq.2]
    have hU' : lam < U := by dsimp [U]; linarith
    have hS := hq.1.trans hS'
    have hL : 0 < L := div_pos hq.2 (by norm_num)
    have hLU := (hL'.trans hU').le
    let D := (Set.Ioc 0 S) ×ˢ (Set.Icc L U)
    have hD : D ∈ 𝓝 (s, lam) := prod_mem_nhds (Ioc_mem_nhds hq.1 hS') (Icc_mem_nhds hL' hU')
    obtain ⟨A, B, T, V, hA, hAB, hT, hTV, hb⟩ := hRect S L U hS hL hLU
    have hK : IsCompact ((Set.Icc A B) ×ˢ (Set.Icc T V)) :=
      CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc
    apply Filter.tendsto_of_subseq_tendsto
    intro u hu
    have hu' := (tendsto_nhdsWithin_iff.mp hu).1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu'.eventually hD)
    let w := fun n : ℕ => state (u (n + N))
    have hw (n : ℕ) : w n ∈ (Set.Icc A B) ×ˢ (Set.Icc T V) := hb _ (hN _ (by omega))
    obtain ⟨z, hz, φ, hφ, hlim⟩ := hK.isSeqCompact hw
    let ψ := fun n => φ n + N
    have hψ : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
    have hlim' : Tendsto (fun n => state (u (ψ n))) atTop (𝓝 z) := hlim
    have hcl : ((s, lam), z) ∈ closure {p : (ℝ≥0 × ℝ) × (ℝ × ℝ) |
        p.1 ∈ D ∧ p.2 = state p.1} := by
      apply mem_closure_iff_seq_limit.mpr
      exact ⟨fun n => (u (ψ n), state (u (ψ n))), fun n => ⟨hN _ (by dsimp [ψ]; omega), rfl⟩,
        (hu'.comp hψ).prodMk_nhds hlim'⟩
    have heq := (hState s lam hq.1 hq.2).2 z (hGraph S L U hS hL hLU (s, lam) z hcl).1
    exact ⟨ψ, heq ▸ hlim'⟩
  · intro s lam hs hl
    let z := state (s, lam)
    let σ := (s : ℝ) ^ 2
    let p := z.2 ^ 2
    let init := σ + (∫ b : ℝ, b ^ 2 ∂prior) / delta
    let step := fun v : ℝ => σ + (∫ b, v * R (b / Real.sqrt v) z.1 ∂prior) / delta
    let v : ℕ → ℝ := Nat.rec init (fun _ prev => step prev)
    change Tendsto v atTop (𝓝 p)
    obtain ⟨ha, ht, he, _⟩ := (hState s lam hs hl).1
    change 0 < z.1 at ha
    change 0 < z.2 at ht
    change p = σ + J z / delta at he
    have hp : 0 < p := sq_pos_of_pos ht
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    have hσ : 0 < σ := sq_pos_of_pos hs'
    have hStepJ (x : ℝ) (hx : 0 < x) : step x = σ + J (z.1, Real.sqrt x) / delta := by
      dsimp only [step]
      rw [hJsplit _ _ ha.le (Real.sqrt_pos.mpr hx), Real.sq_sqrt hx.le]
    have hpfix : step p = p := by
      rw [hStepJ p hp, show Real.sqrt p = z.2 from Real.sqrt_sq ht.le]
      exact he.symm
    have hScaleMono (b w t u : ℝ) (ht' : 0 ≤ t) (htu : t ≤ u) :
        |η (b + t * w) (z.1 * t) - b| ≤ |η (b + u * w) (z.1 * u) - b| := by
      have hNonneg (b w : ℝ) (hb : 0 ≤ b) :
          |η (b + t * w) (z.1 * t) - b| ≤ |η (b + u * w) (z.1 * u) - b| := by
        rw [hAbsErr _ _ _ _ hb ha.le ht', hAbsErr _ _ _ _ hb ha.le (ht'.trans htu)]
        exact max_le_max (mul_le_mul_of_nonneg_right htu (le_max_right _ _))
          (min_le_min le_rfl (mul_le_mul_of_nonneg_right htu (le_max_right _ _)))
      rcases le_total 0 b with hb | hb
      · exact hNonneg b w hb
      · have hflip (r : ℝ) : |η (-b + r * -w) (z.1 * r) - -b| = |η (b + r * w) (z.1 * r) - b| := by
          rw [show -b + r * -w = -(b + r * w) by ring, hηneg,
            show -(η (b + r * w) (z.1 * r)) - -b = -(η (b + r * w) (z.1 * r) - b) by ring, abs_neg]
        simpa only [hflip] using hNonneg (-b) (-w) (neg_nonneg.mpr hb)
    have hStepMono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : step x ≤ step y := by
      have hy := hx.trans_le hxy
      rw [hStepJ x hx, hStepJ y hy,
        hJrepr (z.1, Real.sqrt x) ha.le (Real.sqrt_nonneg x),
        hJrepr (z.1, Real.sqrt y) ha.le (Real.sqrt_nonneg y)]
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ hDelta.le
      apply integral_mono (hFintegrable _ _) (hFintegrable _ _)
      rintro ⟨b, w⟩
      dsimp only [F]
      rw [max_eq_left (mul_nonneg ha.le (Real.sqrt_nonneg x)), max_eq_left (mul_nonneg ha.le (Real.sqrt_nonneg y))]
      have hsc := hScaleMono b w _ _ (Real.sqrt_nonneg x) (Real.sqrt_le_sqrt hxy)
      have hsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hsc
      simpa only [sq_abs] using hsq
    let N := fun x : ℝ => (∫ b, R (b / Real.sqrt x) z.1 ∂prior) / delta
    have hNint (x : ℝ) (hx : 0 < x) : Integrable (fun b => R (b / Real.sqrt x) z.1) prior := by
      have hi := (hJsplit_int z.1 (Real.sqrt x) ha.le (Real.sqrt_pos.mpr hx)).div_const x
      simpa only [Real.sq_sqrt hx.le, mul_comm x, mul_div_cancel_right₀ _ hx.ne'] using hi
    have hNanti (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : N y ≤ N x := by
      have hy := hx.trans_le hxy
      dsimp only [N]
      apply div_le_div_of_nonneg_right _ hDelta.le
      apply integral_mono (hNint y hy) (hNint x hx)
      intro b
      change R (b / Real.sqrt y) z.1 ≤ R (b / Real.sqrt x) z.1
      rw [← hRabs z.1 (b / Real.sqrt y) ha.le, ← hRabs z.1 (b / Real.sqrt x) ha.le]
      apply hRmono _ _ _ ha.le (abs_nonneg _)
      simpa only [abs_div, abs_of_nonneg (Real.sqrt_nonneg y), abs_of_nonneg (Real.sqrt_nonneg x)] using
        div_le_div_of_nonneg_left (abs_nonneg b) (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt hxy)
    have hStepN (x : ℝ) : step x = σ + x * N x := by
      dsimp only [step, N]
      rw [integral_const_mul]
      ring
    have hRn (x a : ℝ) : 0 ≤ R x a := integral_nonneg fun _ => sq_nonneg _
    have hNn (x : ℝ) : 0 ≤ N x := div_nonneg (integral_nonneg fun b => hRn (b / Real.sqrt x) z.1) hDelta.le
    have hStepPos (x : ℝ) (hx : 0 < x) : 0 < step x := by
      rw [hStepN]
      exact add_pos_of_pos_of_nonneg hσ (mul_nonneg hx.le (hNn x))
    let c := N p
    have hc : 0 ≤ c := hNn p
    have hp' : p = σ + p * c := hpfix.symm.trans (hStepN p)
    have hc' : c < 1 := by
      by_contra! h
      have hpc : p ≤ p * c := by simpa using mul_le_mul_of_nonneg_left h hp.le
      linarith
    have hContract (x : ℝ) (hx : 0 < x) : |step x - p| ≤ c * |x - p| := by
      rw [hStepN x]
      rcases le_total x p with hxp | hpx
      · have hside : σ + x * N x ≤ p := by rw [← hStepN, ← hpfix]; exact hStepMono x p hx hxp
        have hprod := mul_le_mul_of_nonneg_left (hNanti x p hx hxp) hx.le
        change x * c ≤ x * N x at hprod
        rw [abs_of_nonpos (sub_nonpos.mpr hside), abs_of_nonpos (sub_nonpos.mpr hxp)]
        nlinarith only [hp', hprod]
      · have hside : p ≤ σ + x * N x := by rw [← hStepN, ← hpfix]; exact hStepMono p x hp hpx
        have hprod := mul_le_mul_of_nonneg_left (hNanti p x hp hpx) hx.le
        change x * N x ≤ x * c at hprod
        rw [abs_of_nonneg (sub_nonneg.mpr hside), abs_of_nonneg (sub_nonneg.mpr hpx)]
        nlinarith only [hp', hprod]
    have hvpos (n : ℕ) : 0 < v n := by
      induction n with
      | zero =>
        exact add_pos_of_pos_of_nonneg hσ (div_nonneg (integral_nonneg fun b : ℝ => sq_nonneg b) hDelta.le)
      | succ n ih => exact hStepPos (v n) ih
    have hb (n : ℕ) : |v n - p| ≤ c ^ n * |init - p| := by
      induction n with
      | zero => simp [v]
      | succ n ih =>
        calc
          |v (n + 1) - p| ≤ c * |v n - p| := hContract (v n) (hvpos n)
          _ ≤ c * (c ^ n * |init - p|) := mul_le_mul_of_nonneg_left ih hc
          _ = c ^ (n + 1) * |init - p| := by rw [pow_succ]; ring
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun n => abs_nonneg _) hb (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const |init - p|)
  /- @proof-region region.target-node.session.6ded2d3bb7c9e3f7 end -/

end

end Statlib.Imported

