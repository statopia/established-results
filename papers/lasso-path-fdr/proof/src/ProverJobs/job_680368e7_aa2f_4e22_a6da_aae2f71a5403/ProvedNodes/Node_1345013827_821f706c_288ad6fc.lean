import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3257582648_3d9d7b3a_3711f777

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
theorem calibrated_rectangle_bounds_821f706c : ∀ (delta : ℝ) (hDelta : 0 < delta)
    (μ : Measure ℝ) (hProb : IsProbabilityMeasure μ)
    (hMoment : Integrable (fun b : ℝ => b ^ 2) μ)
    (hNonzero : 0 < μ {b : ℝ | b ≠ 0})
    (S L U : ℝ) (hS : 0 < S) (hL : 0 < L) (hLU : L ≤ U),
    let joint : Measure (ℝ × ℝ) := μ.prod (gaussianReal 0 1)
    let eta : ℝ → ℝ → ℝ := fun r x => Real.sign x * max (|x| - r) 0
    let H : ℝ → ℝ → ℝ := fun a t =>
      joint.real {z : ℝ × ℝ | a * t < |z.1 + t * z.2|}
    ∃ aMin aMax tMin tMax : ℝ,
      0 < aMin ∧ aMin ≤ aMax ∧ 0 < tMin ∧ tMin ≤ tMax ∧
        ∀ (s lam a t : ℝ),
          s ∈ Set.Icc 0 S → lam ∈ Set.Icc L U → 0 < a → 0 < t →
          t ^ 2 = s ^ 2 + delta⁻¹ *
            (∫ z : ℝ × ℝ, (eta (a * t) (z.1 + t * z.2) - z.1) ^ 2 ∂joint) →
          lam = a * t * (1 - H a t / delta) →
          (a, t) ∈ (Set.Icc aMin aMax).prod (Set.Icc tMin tMax) := by
  /- @proof-region region.target-node.session.74fc2ca366e6bf61 begin -/
  intro delta hDelta μ hProb hMoment hNonzero S L U hS hL hLU
  intro joint eta H
  let Cal : ℝ → ℝ → ℝ → ℝ → Prop := fun s lam a t =>
    s ∈ Set.Icc 0 S ∧ lam ∈ Set.Icc L U ∧ 0 < a ∧ 0 < t ∧
    t ^ 2 = s ^ 2 + delta⁻¹ *
      (∫ z : ℝ × ℝ, (eta (a * t) (z.1 + t * z.2) - z.1) ^ 2 ∂joint) ∧
    lam = a * t * (1 - H a t / delta)
  have hprod : ∀ s lam a t, Cal s lam a t → L ≤ a * t := by
    intro s lam a t hc
    have hH : 0 ≤ H a t := by
      change 0 ≤ (joint _).toReal
      positivity
    have hp : 0 ≤ a * t := mul_nonneg hc.2.2.1.le hc.2.2.2.1.le
    have hq : 0 ≤ H a t / delta := div_nonneg hH hDelta.le
    have hl := hc.2.1.1
    rw [hc.2.2.2.2.2] at hl
    nlinarith [mul_nonneg hp hq]
  have hlo : ∃ tMin : ℝ, 0 < tMin ∧ ∀ s lam a t, Cal s lam a t → tMin ≤ t := by
    let q : ℝ × ℝ → ℝ := fun z => min (|z.1|) L ^ 2
    have hb : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) joint := by
      apply Integrable.comp_measurable (f := Prod.fst) (g := fun b : ℝ => b ^ 2) _ measurable_fst
      simpa [joint, Measure.map_fst_prod] using hMoment
    have hw : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) joint := by
      apply Integrable.comp_measurable (f := Prod.snd) (g := fun w : ℝ => w ^ 2) _ measurable_snd
      have h := memLp_one_iff_integrable.mp
        (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
          (μ₀ := 0) (v := 1) 2 1 (by simp))
      simpa [joint, Measure.map_snd_prod] using h
    have hq : Integrable q joint := by
      apply hb.mono' (by dsimp [q]; fun_prop)
      filter_upwards with z
      have hm : 0 ≤ min (|z.1|) L := le_min (abs_nonneg _) hL.le
      change ‖min (|z.1|) L ^ 2‖ ≤ z.1 ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (min (|z.1|) L)), ← sq_abs z.1]
      exact (sq_le_sq₀ hm (abs_nonneg z.1)).2 (min_le_left (|z.1|) L)
    have hqs : Function.support q = Prod.fst ⁻¹' {b : ℝ | b ≠ 0} := by
      ext z
      change (min (|z.1|) L ^ 2 ≠ 0) ↔ z.1 ≠ 0
      constructor
      · intro hn hz
        simp [hz, min_eq_left hL.le] at hn
      · intro hn
        have hh : 0 < min (|z.1|) L := lt_min (abs_pos.mpr hn) hL
        positivity
    have hqm : 0 < joint (Function.support q) := by
      have hm : MeasurableSet {b : ℝ | b ≠ 0} := by
        exact (measurableSet_singleton (0 : ℝ)).compl
      rw [hqs, ← Measure.map_apply measurable_fst hm]
      simpa [joint, Measure.map_fst_prod] using hNonzero
    have hcq : 0 < ∫ z, q z ∂joint :=
      (integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) hq).2 hqm
    have heta (r x : ℝ) (hr : 0 ≤ r) : eta r x = max (x - r) 0 + min (x + r) 0 := by
      change Real.sign x * max (|x| - r) 0 = max (x - r) 0 + min (x + r) 0
      rcases lt_trichotomy x 0 with hx | hx | hx
      · rw [Real.sign_of_neg hx, abs_of_neg hx, max_eq_right (by linarith : x - r ≤ 0)]
        by_cases h : x + r ≤ 0
        · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ -x - r)]
          ring
        · rw [min_eq_right (by linarith : 0 ≤ x + r), max_eq_right (by linarith : -x - r ≤ 0)]
          ring
      · subst x
        simp [max_eq_right (neg_nonpos.mpr hr), min_eq_right hr]
      · rw [Real.sign_of_pos hx, abs_of_pos hx, min_eq_right (by linarith : 0 ≤ x + r)]
        ring
    have hbias (r x : ℝ) (hr : 0 ≤ r) : |eta r x - x| = min (|x|) r := by
      rw [heta r x hr]
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx, min_eq_right (by linarith : 0 ≤ x + r), add_zero]
        by_cases h : x ≤ r
        · rw [max_eq_right (by linarith : x - r ≤ 0), min_eq_left h,
            abs_of_nonpos (by linarith : 0 - x ≤ 0)]
          ring
        · rw [max_eq_left (by linarith : 0 ≤ x - r), min_eq_right (by linarith : r ≤ x),
            abs_of_nonpos (by linarith : x - r - x ≤ 0)]
          ring
      · have hx' : x < 0 := lt_of_not_ge hx
        rw [abs_of_neg hx', max_eq_right (by linarith : x - r ≤ 0), zero_add]
        by_cases h : -x ≤ r
        · rw [min_eq_right (by linarith : 0 ≤ x + r), min_eq_left h,
            abs_of_nonneg (by linarith : 0 ≤ 0 - x)]
          ring
        · rw [min_eq_left (by linarith : x + r ≤ 0), min_eq_right (by linarith : r ≤ -x),
            abs_of_nonneg (by linarith : 0 ≤ x + r - x)]
          ring
    have hlip (r x y : ℝ) (hr : 0 ≤ r) : |eta r x - eta r y| ≤ 2 * |x - y| := by
      rw [heta r x hr, heta r y hr]
      have hm : |max (x - r) 0 - max (y - r) 0| ≤ |x - y| := by
        simp only [max_def, abs_le]
        split <;> split <;> constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
      have hn : |min (x + r) 0 - min (y + r) 0| ≤ |x - y| := by
        simp only [min_def, abs_le]
        split <;> split <;> constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
      have he : max (x - r) 0 + min (x + r) 0 - (max (y - r) 0 + min (y + r) 0) =
          (max (x - r) 0 - max (y - r) 0) + (min (x + r) 0 - min (y + r) 0) := by ring
      rw [he]
      linarith [abs_add_le (max (x - r) 0 - max (y - r) 0) (min (x + r) 0 - min (y + r) 0)]
    let W2 := ∫ z : ℝ × ℝ, z.2 ^ 2 ∂joint
    have hW2 : 0 ≤ W2 := integral_nonneg (fun z => sq_nonneg z.2)
    let D := 2 * delta + 8 * W2
    have hD : 0 < D := by dsimp [D]; linarith
    let Q := ∫ z, q z ∂joint
    have hQD : 0 < Q / D := div_pos hcq hD
    refine ⟨Real.sqrt (Q / D), by positivity, ?_⟩
    intro s lam a t hc
    have hLrt := hprod s lam a t hc
    rcases hc with ⟨hs, hlam, ha, ht, hv, hp⟩
    have hr : 0 ≤ a * t := mul_nonneg ha.le ht.le
    let err : ℝ × ℝ → ℝ := fun z => eta (a * t) (z.1 + t * z.2) - z.1
    have hdif (z : ℝ × ℝ) : |eta (a * t) (z.1 + t * z.2) - eta (a * t) z.1| ≤
        2 * (t * |z.2|) := by
      have hh := hlip (a * t) (z.1 + t * z.2) z.1 hr
      have he : z.1 + t * z.2 - z.1 = t * z.2 := by ring
      simpa only [he, abs_mul, abs_of_pos ht] using hh
    have hsq (u v : ℝ) : (u + 2 * (t * |v|)) ^ 2 ≤ 2 * u ^ 2 + 8 * t ^ 2 * v ^ 2 := by
      have hh := sq_nonneg (u - 2 * (t * |v|))
      nlinarith only [hh, congrArg (fun x : ℝ => 8 * t ^ 2 * x) (sq_abs v)]
    have herr (z : ℝ × ℝ) : |err z| ≤ |z.1| + 2 * (t * |z.2|) := by
      have hh := abs_sub_le (eta (a * t) (z.1 + t * z.2)) (eta (a * t) z.1) z.1
      rw [hbias _ _ hr] at hh
      exact hh.trans (by linarith only [hdif z, min_le_left (|z.1|) (a * t)])
    have hierr : Integrable (fun z => err z ^ 2) joint := by
      apply ((hb.const_mul 2).add (hw.const_mul (8 * t ^ 2))).mono'
      · dsimp [err]
        simp_rw [heta _ _ hr]
        fun_prop
      · filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (err z)), ← sq_abs (err z)]
        exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (herr z)).trans
          (by simpa only [sq_abs] using hsq (|z.1|) z.2)
    have hpoint (z : ℝ × ℝ) : q z ≤ 2 * err z ^ 2 + 8 * t ^ 2 * z.2 ^ 2 := by
      have hh := abs_sub_le (eta (a * t) z.1) (eta (a * t) (z.1 + t * z.2)) z.1
      rw [hbias _ _ hr, abs_sub_comm (eta (a * t) z.1) (eta (a * t) (z.1 + t * z.2))] at hh
      have hmin : min (|z.1|) L ≤ |err z| + 2 * (t * |z.2|) :=
        (min_le_min le_rfl hLrt).trans (hh.trans (by change _ ≤ _; linarith only [hdif z]))
      exact ((sq_le_sq₀ (le_min (abs_nonneg _) hL.le) (by positivity)).2 hmin).trans
        (by simpa only [sq_abs] using hsq (|err z|) z.2)
    have hI : Q ≤ 2 * (∫ z, err z ^ 2 ∂joint) + 8 * t ^ 2 * W2 := by
      have hh : Q ≤ ∫ z, 2 * err z ^ 2 + 8 * t ^ 2 * z.2 ^ 2 ∂joint :=
        integral_mono hq ((hierr.const_mul 2).add (hw.const_mul (8 * t ^ 2))) hpoint
      rw [integral_add (hierr.const_mul 2) (hw.const_mul (8 * t ^ 2)),
        integral_const_mul, integral_const_mul] at hh
      exact hh
    have hv' : t ^ 2 = s ^ 2 + (∫ z, err z ^ 2 ∂joint) / delta := by
      simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hv
    have heq : (∫ z, err z ^ 2 ∂joint) = (t ^ 2 - s ^ 2) * delta :=
      (div_eq_iff hDelta.ne').1 (by linarith only [hv'])
    have hrisk : (∫ z, err z ^ 2 ∂joint) ≤ delta * t ^ 2 := by
      rw [heq]
      nlinarith only [mul_nonneg (sq_nonneg s) hDelta.le]
    have hbound : Q ≤ t ^ 2 * D := by
      dsimp [D]
      linarith only [hI, hrisk, show t ^ 2 * (2 * delta + 8 * W2) =
        2 * (delta * t ^ 2) + 8 * t ^ 2 * W2 by ring]
    apply (sq_le_sq₀ (by positivity) ht.le).mp
    rw [Real.sq_sqrt hQD.le]
    exact (div_le_iff₀ hD).2 hbound
  obtain ⟨tMin, htMin, htlo⟩ := hlo
  have hhi : ∃ T : ℝ, ∀ s lam a t, Cal s lam a t → t ≤ T := by
    obtain ⟨T, hT⟩ := calibrated_scale_upper_bound_3d9d7b3a
      delta hDelta μ hProb hMoment S L U hS hL hLU
    refine ⟨T, ?_⟩
    intro s lam a t hc
    rcases hc with ⟨hs, hlam, ha, ht, hv, hp⟩
    exact hT s lam a t hs hlam ha ht hv hp
  obtain ⟨T, hT⟩ := hhi
  let tMax := max tMin T
  have htorder : tMin ≤ tMax := le_max_left _ _
  have htMax : 0 < tMax := lt_of_lt_of_le htMin htorder
  have hthi (s lam a t : ℝ) (hc : Cal s lam a t) : t ≤ tMax :=
    (hT s lam a t hc).trans (le_max_right _ _)
  have hahi : ∃ A : ℝ, ∀ s lam a t, Cal s lam a t → a ≤ A := by
    let K : ℕ → Set (ℝ × ℝ) := fun n => {z | (n : ℝ) < |z.1| / tMin + |z.2|}
    have hKm (n : ℕ) : MeasurableSet (K n) := by
      exact measurableSet_lt measurable_const (by fun_prop)
    have hKa : Antitone K := by
      intro m n hmn z hz
      change (m : ℝ) < |z.1| / tMin + |z.2|
      exact lt_of_le_of_lt (by exact_mod_cast hmn) hz
    have hKe : (⋂ n, K n) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨n, hn⟩ := exists_nat_gt (|z.1| / tMin + |z.2|)
      have hc := Set.mem_iInter.mp hz n
      exact (not_lt_of_ge hn.le) hc
    have hlim : Tendsto (fun n => joint.real (K n)) atTop (𝓝 0) := by
      have he := tendsto_measure_iInter_atTop (μ := joint) (s := K)
        (fun n => (hKm n).nullMeasurableSet) hKa ⟨0, (measure_lt_top joint _).ne⟩
      rw [hKe, measure_empty] at he
      simpa using (ENNReal.tendsto_toReal (a := 0) (by simp)).comp he
    have hev := hlim.eventually_lt_const (show 0 < delta / 2 by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have hNsmall : joint.real (K N) < delta / 2 := hN N le_rfl
    refine ⟨max (N : ℝ) (2 * U / tMin), ?_⟩
    intro s lam a t hc
    by_contra! hn
    have haN : (N : ℝ) ≤ a := (le_max_left _ _).trans hn.le
    have htl := htlo s lam a t hc
    rcases hc with ⟨hs, hlam, ha, ht, hv, hp⟩
    have hsub : {z : ℝ × ℝ | a * t < |z.1 + t * z.2|} ⊆ K N := by
      intro z hz
      have hz' : a * t < |z.1 + t * z.2| := hz
      have htri : |z.1 + t * z.2| ≤ |z.1| + t * |z.2| := by
        simpa only [abs_mul, abs_of_pos ht] using abs_add_le z.1 (t * z.2)
      have hdiv : |z.1| / t ≤ |z.1| / tMin := by
        exact div_le_div_of_nonneg_left (abs_nonneg _) htMin htl
      have hau : a < |z.1| / t + |z.2| := by
        have haux : (|z.1| / t + |z.2|) * t = |z.1| + t * |z.2| := by
          field_simp [ht.ne']
          <;> ring
        apply (lt_of_mul_lt_mul_right ?_ ht.le)
        rw [haux]
        exact hz'.trans_le htri
      exact lt_of_le_of_lt haN (hau.trans_le (by linarith only [hdiv]))
    have hh : H a t < delta / 2 := (measureReal_mono hsub).trans_lt hNsmall
    have hcoef : 1 / 2 ≤ 1 - H a t / delta := by
      have hh' : H a t / delta < 1 / 2 := (div_lt_iff₀ hDelta).2 (by linarith)
      linarith
    have hu : a * t / 2 ≤ U := calc
      a * t / 2 = a * t * (1 / 2) := by ring
      _ ≤ a * t * (1 - H a t / delta) :=
        mul_le_mul_of_nonneg_left hcoef (mul_nonneg ha.le ht.le)
      _ = lam := hp.symm
      _ ≤ U := hlam.2
    have hbad : 2 * U < a * tMin :=
      (div_lt_iff₀ htMin).1 ((le_max_right _ _).trans_lt hn)
    have hm : a * tMin ≤ a * t := mul_le_mul_of_nonneg_left htl ha.le
    linarith
  obtain ⟨A, hA⟩ := hahi
  let aMin := L / tMax
  let aMax := max aMin A
  refine ⟨aMin, aMax, tMin, tMax, div_pos hL htMax, le_max_left _ _, htMin, htorder, ?_⟩
  intro s lam a t hs hlam ha ht hv hp
  have hc : Cal s lam a t := ⟨hs, hlam, ha, ht, hv, hp⟩
  have hal : aMin ≤ a := by
    apply (div_le_iff₀ htMax).2
    exact (hprod s lam a t hc).trans (mul_le_mul_of_nonneg_left (hthi s lam a t hc) ha.le)
  exact ⟨⟨hal, (hA s lam a t hc).trans (le_max_right _ _)⟩, htlo s lam a t hc,
    hthi s lam a t hc⟩
  /- @proof-region region.target-node.session.74fc2ca366e6bf61 end -/

end

end Statlib.Imported

