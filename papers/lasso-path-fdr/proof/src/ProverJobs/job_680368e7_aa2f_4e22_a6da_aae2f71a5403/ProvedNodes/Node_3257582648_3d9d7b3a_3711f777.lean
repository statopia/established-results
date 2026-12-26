import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3398338391_f49b8ece_cb67d542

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
theorem calibrated_scale_upper_bound_3d9d7b3a : ∀ (delta : ℝ) (hDelta : 0 < delta) (mu : Measure ℝ)
    (hProb : IsProbabilityMeasure mu) (hSq : Integrable (fun b : ℝ => b ^ 2) mu)
    (S L U : ℝ) (hS : 0 < S) (hL : 0 < L) (hLU : L ≤ U),
    let J : Measure (ℝ × ℝ) := mu.prod (gaussianReal 0 1)
    let eta (r x : ℝ) : ℝ := Real.sign x * max (|x| - r) 0
    let H (a t : ℝ) : ℝ := J.real {bw : ℝ × ℝ | a * t < |bw.1 + t * bw.2|}
    ∃ T : ℝ, ∀ s lam a t : ℝ,
      s ∈ Set.Icc 0 S → lam ∈ Set.Icc L U → 0 < a → 0 < t →
      (t ^ 2 = s ^ 2 + delta⁻¹ *
        (∫ bw : ℝ × ℝ, (eta (a * t) (bw.1 + t * bw.2) - bw.1) ^ 2 ∂J)) →
      (lam = a * t * (1 - H a t / delta)) →
      t ≤ T := by
  /- @proof-region region.target-node.session.a4118e13a1e698ce begin -/
  classical
  intro delta hDelta mu hProb hSq S L U hS hL hLU J eta H
  let Cal (s lam a t : ℝ) : Prop :=
    s ∈ Set.Icc 0 S ∧ lam ∈ Set.Icc L U ∧ 0 < a ∧ 0 < t ∧
    t ^ 2 = s ^ 2 + delta⁻¹ *
      (∫ bw : ℝ × ℝ, (eta (a * t) (bw.1 + t * bw.2) - bw.1) ^ 2 ∂J) ∧
    lam = a * t * (1 - H a t / delta)
  suffices ∃ T : ℝ, ∀ s lam a t : ℝ, Cal s lam a t → t ≤ T by
    obtain ⟨T, hT⟩ := this
    exact ⟨T, fun s lam a t hs hl ha ht hv hp => hT s lam a t ⟨hs, hl, ha, ht, hv, hp⟩⟩
  have hthreshold (s lam a t : ℝ) (hc : Cal s lam a t) : L ≤ a * t := by
    obtain ⟨hs, hl, ha, ht, hv, hp⟩ := hc
    have hn : 0 ≤ H a t := by dsimp [H]; positivity
    have hm : 1 - H a t / delta ≤ 1 := by linarith [div_nonneg hn hDelta.le]
    calc
      L ≤ lam := hl.1
      _ = a * t * (1 - H a t / delta) := hp
      _ ≤ a * t * 1 := mul_le_mul_of_nonneg_left hm (mul_nonneg ha.le ht.le)
      _ = a * t := mul_one _
  by_contra hu
  push_neg at hu
  have hex (n : ℕ) : ∃ s lam a t : ℝ, Cal s lam a t ∧ (n : ℝ) + 1 < t := by
    obtain ⟨s, lam, a, t, hc, ht⟩ := hu ((n : ℝ) + 1)
    exact ⟨s, lam, a, t, hc, ht⟩
  choose s lam a t hc ht using hex
  have ht1 (n : ℕ) : 1 ≤ t n := by linarith [ht n, Nat.cast_nonneg (α := ℝ) n]
  have htpos (n : ℕ) : 0 < t n := by linarith [ht1 n]
  have hat (n : ℕ) : 0 < a n := (hc n).2.2.1
  have hT : Tendsto t atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro c
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop c] with n hn
    exact hn.trans (by linarith [ht n])
  have hInv : Tendsto (fun n => (t n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hT
  have hst : Tendsto (fun n => s n / t n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => S / t n) atTop (𝓝 0) by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hInv (f := fun _ : ℕ => S))
    · intro n
      exact div_nonneg (hc n).1.1 (htpos n).le
    · intro n
      exact div_le_div_of_nonneg_right (hc n).1.2 (htpos n).le
  have heta (r x : ℝ) (hr : 0 ≤ r) : eta r x = max (x - r) 0 - max (-x - r) 0 := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [show eta r x = Real.sign x * max (|x| - r) 0 from rfl, Real.sign_of_neg hx,
        abs_of_neg hx, max_eq_right (show x - r ≤ 0 by linarith)]
      ring
    · subst x
      simp [eta, max_eq_right (show -r ≤ 0 by linarith)]
    · rw [show eta r x = Real.sign x * max (|x| - r) 0 from rfl, Real.sign_of_pos hx,
        abs_of_pos hx, max_eq_right (show -x - r ≤ 0 by linarith)]
      ring
  have heabs (r x : ℝ) (hr : 0 ≤ r) : |eta r x| = max (|x| - r) 0 := by
    rcases lt_trichotomy x 0 with hx | hx | hx
    · simp [eta, Real.sign_of_neg hx, abs_of_nonneg (le_max_right (|x| - r) 0)]
    · subst x
      simp [eta, max_eq_right (show -r ≤ 0 by linarith)]
    · simp [eta, Real.sign_of_pos hx, abs_of_nonneg (le_max_right (|x| - r) 0)]
  have hhom (r x u : ℝ) (hr : 0 ≤ r) (hu : 0 < u) : eta (r * u) (u * x) = u * eta r x := by
    rw [heta _ _ (mul_nonneg hr hu.le), heta _ _ hr]
    have hm (z : ℝ) : max (u * z) 0 = u * max z 0 := by
      by_cases hz : 0 ≤ z
      · rw [max_eq_left (mul_nonneg hu.le hz), max_eq_left hz]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_ge hz)),
          max_eq_right (le_of_not_ge hz), mul_zero]
    rw [show u * x - r * u = u * (x - r) by ring,
        show -(u * x) - r * u = u * (-x - r) by ring, hm, hm]
    ring
  let e (n : ℕ) (bw : ℝ × ℝ) := eta (a n) (bw.1 / t n + bw.2) - bw.1 / t n
  let R (n : ℕ) := ∫ bw, (e n bw) ^ 2 ∂J
  have hR (n : ℕ) : R n = delta * (1 - (s n / t n) ^ 2) := by
    have hv := (hc n).2.2.2.2.1
    have hpoint (bw : ℝ × ℝ) :
        (eta (a n * t n) (bw.1 + t n * bw.2) - bw.1) ^ 2 = (t n) ^ 2 * (e n bw) ^ 2 := by
      have heq : bw.1 + t n * bw.2 = t n * (bw.1 / t n + bw.2) := by
        field_simp [(htpos n).ne']
      rw [heq, hhom _ _ _ (hat n).le (htpos n)]
      dsimp [e]
      field_simp [(htpos n).ne']
      <;> ring
    simp_rw [hpoint, integral_const_mul] at hv
    change (t n) ^ 2 = (s n) ^ 2 + delta⁻¹ * ((t n) ^ 2 * R n) at hv
    have heq : (t n) ^ 2 * delta = (s n) ^ 2 * delta + (t n) ^ 2 * R n := by
      calc
        _ = ((s n) ^ 2 + delta⁻¹ * ((t n) ^ 2 * R n)) * delta := by rw [← hv]
        _ = _ := by field_simp [hDelta.ne']
    apply (mul_left_cancel₀ (pow_ne_zero 2 (htpos n).ne') : (t n)^2 * R n = _ → _)
    calc
      _ = (t n) ^ 2 * delta - (s n) ^ 2 * delta := by linarith
      _ = _ := by field_simp [(htpos n).ne']
  have hRlim : Tendsto R atTop (𝓝 delta) := by
    have hh : Tendsto (fun n => delta * (1 - (s n / t n) ^ 2)) atTop
        (𝓝 (delta * (1 - (0:ℝ) ^ 2))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub (hst.pow 2))
    simpa using hh.congr (fun n => (hR n).symm)
  let G : Measure ℝ := gaussianReal 0 1
  have hfst : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) J mu := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) J G := measurePreserving_snd
  have hB : Integrable (fun bw : ℝ × ℝ => bw.1 ^ 2) J :=
    (hfst.integrable_comp hSq.aestronglyMeasurable).2 hSq
  have hG : Integrable (fun w : ℝ => w ^ 2) G := (memLp_id_gaussianReal 2).integrable_sq
  have hW : Integrable (fun bw : ℝ × ℝ => bw.2 ^ 2) J :=
    (hsnd.integrable_comp hG.aestronglyMeasurable).2 hG
  have hG2 : (∫ w : ℝ, w ^ 2 ∂G) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at hv
    simpa [G, integral_id_gaussianReal] using hv
  have hecont (n : ℕ) : Continuous (e n) := by
    have hh : e n = fun bw => max (bw.1 / t n + bw.2 - a n) 0 -
        max (-(bw.1 / t n + bw.2) - a n) 0 - bw.1 / t n := by
      funext bw
      dsimp [e]
      rw [heta _ _ (hat n).le]
    rw [hh]
    fun_prop
  have hxlim (bw : ℝ × ℝ) : Tendsto (fun n => bw.1 / t n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hInv (f := fun _ : ℕ => bw.1)
  have hyl (bw : ℝ × ℝ) : Tendsto (fun n => bw.1 / t n + bw.2) atTop (𝓝 bw.2) := by
    simpa using (hxlim bw).add (tendsto_const_nhds (x := bw.2))
  let D (bw : ℝ × ℝ) := 8 * bw.1 ^ 2 + 2 * bw.2 ^ 2
  have hD : Integrable D J := (hB.const_mul 8).add (hW.const_mul 2)
  have hbound (n : ℕ) (bw : ℝ × ℝ) : ‖(e n bw) ^ 2‖ ≤ D bw := by
    have hx : |bw.1 / t n| ≤ |bw.1| := by
      rw [abs_div, abs_of_pos (htpos n)]
      apply (div_le_iff₀ (htpos n)).2
      nlinarith [mul_nonneg (abs_nonneg bw.1) (sub_nonneg.mpr (ht1 n))]
    have hy : |eta (a n) (bw.1 / t n + bw.2)| ≤ |bw.1 / t n + bw.2| := by
      rw [heabs _ _ (hat n).le]
      exact max_le (by linarith [hat n]) (abs_nonneg _)
    have he : |e n bw| ≤ 2 * |bw.1| + |bw.2| := by
      dsimp [e]
      calc
        _ ≤ |eta (a n) (bw.1 / t n + bw.2)| + |bw.1 / t n| := abs_sub _ _
        _ ≤ (|bw.1 / t n| + |bw.2|) + |bw.1 / t n| := by linarith [abs_add_le (bw.1 / t n) bw.2]
        _ ≤ _ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : (e n bw) ^ 2 ≤ (2 * |bw.1| + |bw.2|) ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2 * |bw.1| + |bw.2| + |e n bw| by positivity)
      nlinarith [abs_mul_abs_self (e n bw)]
    dsimp [D]
    nlinarith [sq_nonneg (2 * |bw.1| - |bw.2|), abs_mul_abs_self bw.1, abs_mul_abs_self bw.2]
  have hEi (n : ℕ) : Integrable (fun bw => (e n bw) ^ 2) J :=
    hD.mono' ((hecont n).pow 2).aestronglyMeasurable (.of_forall (hbound n))
  have hIntSnd (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ bw : ℝ × ℝ, f bw.2 ∂J) = ∫ w, f w ∂G := by
    have hm := hsnd.map_eq
    have hi : AEStronglyMeasurable f (Measure.map Prod.snd J) := hf.aestronglyMeasurable
    rw [← integral_map measurable_snd.aemeasurable hi, hm]
  have hW2 : (∫ bw : ℝ × ℝ, bw.2 ^ 2 ∂J) = 1 := (hIntSnd _ (by fun_prop)).trans hG2
  have hlimRisk (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (A : ℝ) (hA : 0 ≤ A)
      (ha : Tendsto (a ∘ k) atTop (𝓝 A)) :
      (∫ w : ℝ, (max (|w| - A) 0) ^ 2 ∂G) = delta := by
    have hcvg (bw : ℝ × ℝ) : Tendsto (fun n => e (k n) bw) atTop (𝓝 (eta A bw.2)) := by
      have hy := (hyl bw).comp hk
      have hx := (hxlim bw).comp hk
      have hp := ((hy.sub ha).max (tendsto_const_nhds (x := (0 : ℝ))))
      have hm := ((hy.neg.sub ha).max (tendsto_const_nhds (x := (0 : ℝ))))
      have he := (hp.sub hm).sub hx
      rw [heta _ _ hA]
      simpa only [sub_zero] using he.congr (fun n => by dsimp [e, Function.comp_def]; rw [heta _ _ (hat (k n)).le])
    have hpw (bw : ℝ × ℝ) : Tendsto (fun n => (e (k n) bw) ^ 2) atTop
        (𝓝 ((max (|bw.2| - A) 0) ^ 2)) := by
      have hh : (eta A bw.2)^2 = (max (|bw.2| - A) 0)^2 := by
        rw [← heabs _ _ hA]
        simpa only [pow_two] using (abs_mul_abs_self (eta A bw.2)).symm
      simpa only [hh] using (hcvg bw).pow 2
    have hd := tendsto_integral_of_dominated_convergence (μ := J) D
      (fun n => ((hecont (k n)).pow 2).aestronglyMeasurable) hD
      (fun n => Filter.Eventually.of_forall (hbound (k n))) (Filter.Eventually.of_forall hpw)
    rw [hIntSnd (fun w => (max (|w| - A) 0) ^ 2) (by fun_prop)] at hd
    exact tendsto_nhds_unique hd (hRlim.comp hk)
  have hNoEscape (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) : ¬ Tendsto (a ∘ k) atTop atTop := by
    intro ha
    have hpw (bw : ℝ × ℝ) : Tendsto (fun n => (e (k n) bw) ^ 2) atTop (𝓝 0) := by
      have hy := ((hyl bw).comp hk).abs
      have hz := (((hxlim bw).comp hk).neg).pow 2
      have heq : (fun n => (-(bw.1 / t (k n))) ^ 2) =ᶠ[atTop] (fun n => (e (k n) bw) ^ 2) := by
        filter_upwards [hy.eventually_lt_const (show |bw.2| < |bw.2| + 1 by linarith),
          ha.eventually_ge_atTop (|bw.2| + 1)] with n hn hm
        have hh : |bw.1 / t (k n) + bw.2| - a (k n) ≤ 0 := by
          change |bw.1 / t (k n) + bw.2| < |bw.2| + 1 at hn
          change |bw.2| + 1 ≤ a (k n) at hm
          linarith
        simp only [e, eta, max_eq_right hh, mul_zero, zero_sub]
      simpa only [neg_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hz.congr' heq
    have hd := tendsto_integral_of_dominated_convergence (μ := J) D
      (fun n => ((hecont (k n)).pow 2).aestronglyMeasurable) hD
      (fun n => Filter.Eventually.of_forall (hbound (k n))) (Filter.Eventually.of_forall hpw)
    have hz : Tendsto (R ∘ k) atTop (𝓝 0) := by simpa using hd
    exact hDelta.ne' (tendsto_nhds_unique (hRlim.comp hk) hz)
  have hBounded : ∃ M : ℝ, ∃ᶠ n in atTop, a n ∈ Set.Icc 0 M := by
    by_contra h
    push_neg at h
    apply hNoEscape id tendsto_id
    apply Filter.tendsto_atTop.2
    intro M
    filter_upwards [h M] with n hn
    exact le_of_lt (lt_of_not_ge (fun hh => hn ⟨(hat n).le, hh⟩))
  obtain ⟨M, hM⟩ := hBounded
  obtain ⟨A, hAm, k, hkm, hak⟩ := tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc 0 M) hM
  have hk : Tendsto k atTop atTop := hkm.tendsto_atTop
  have hA : 0 ≤ A := (show A ∈ Set.Icc (0:ℝ) M by simpa only [isClosed_Icc.closure_eq] using hAm).1
  have hrisk := hlimRisk k hk A hA hak
  haveI hnoatom : NoAtoms G := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hnull (c : ℝ) : ∀ᵐ bw : ℝ × ℝ ∂J, bw.2 ≠ c := by
    rw [ae_iff]
    have hh := Measure.map_apply (μ := J) measurable_snd (measurableSet_singleton c)
    rw [hsnd.map_eq, measure_singleton] at hh
    simpa only [not_not, Set.preimage, Set.mem_singleton_iff] using hh.symm
  by_cases hAp : 0 < A
  · let E (n : ℕ) : Set (ℝ × ℝ) := {bw | a (k n) < |bw.1 / t (k n) + bw.2|}
    let F : Set ℝ := {w | A < |w|}
    have hEm (n : ℕ) : MeasurableSet (E n) := by
      apply measurableSet_lt <;> fun_prop
    have hFm : MeasurableSet F := by
      apply measurableSet_lt <;> fun_prop
    have hEn (n : ℕ) : H (a (k n)) (t (k n)) = J.real (E n) := by
      change J.real {bw | a (k n) * t (k n) < |bw.1 + t (k n) * bw.2|} = J.real (E n)
      apply congrArg J.real
      ext bw
      change a (k n) * t (k n) < |bw.1 + t (k n) * bw.2| ↔ a (k n) < |bw.1 / t (k n) + bw.2|
      have hh : bw.1 + t (k n) * bw.2 = (bw.1 / t (k n) + bw.2) * t (k n) := by
        field_simp [(htpos (k n)).ne'] <;> ring
      rw [hh, abs_mul, abs_of_pos (htpos (k n))]
      constructor
      · intro hc'
        by_contra! h'
        exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h' (htpos (k n)).le)) hc'
      · intro hc'
        exact mul_lt_mul_of_pos_right hc' (htpos (k n))
    have hpoint : ∀ᵐ bw : ℝ × ℝ ∂J, Tendsto
        (fun n => (E n).indicator (1 : ℝ × ℝ → ℝ) bw) atTop (𝓝 (F.indicator (1 : ℝ → ℝ) bw.2)) := by
      filter_upwards [hnull A, hnull (-A)] with bw hp hm
      have hne : |bw.2| ≠ A := by
        by_cases hw : 0 ≤ bw.2
        · simpa only [abs_of_nonneg hw] using hp
        · rw [abs_of_neg (lt_of_not_ge hw)]
          intro hh
          apply hm
          linarith
      have hy := ((hyl bw).comp hk).abs
      rcases lt_or_gt_of_ne hne with hh | hh
      · have hv := hy.eventually_lt hak hh
        have heq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun n => (E n).indicator (1 : ℝ × ℝ → ℝ) bw) := by
          filter_upwards [hv] with n hn
          exact (Set.indicator_of_notMem (show bw ∉ E n from not_lt_of_ge hn.le) _).symm
        rw [Set.indicator_of_notMem (show bw.2 ∉ F from not_lt_of_ge hh.le)]
        exact tendsto_const_nhds.congr' heq
      · have hv := hak.eventually_lt hy hh
        have heq : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] (fun n => (E n).indicator (1 : ℝ × ℝ → ℝ) bw) := by
          filter_upwards [hv] with n hn
          rw [Set.indicator_of_mem (show bw ∈ E n from hn)]
          rfl
        rw [Set.indicator_of_mem (show bw.2 ∈ F from hh)]
        exact tendsto_const_nhds.congr' heq
    haveI : IsProbabilityMeasure J := by dsimp [J]; infer_instance
    have hd := tendsto_integral_of_dominated_convergence (μ := J) (fun _ => 1)
      (fun n => (measurable_const.indicator (hEm n)).aestronglyMeasurable)
      (integrable_const 1) (fun n => .of_forall (fun bw => by
        by_cases hb : bw ∈ E n
        · rw [Set.indicator_of_mem hb]
          change ‖(1 : ℝ)‖ ≤ 1
          simp
        · rw [Set.indicator_of_notMem hb]
          simp)) hpoint
    have hi (n : ℕ) : (∫ bw, (E n).indicator (1 : ℝ × ℝ → ℝ) bw ∂J) = J.real (E n) :=
      integral_indicator_one (hEm n)
    have hHlim : Tendsto (fun n => H (a (k n)) (t (k n))) atTop (𝓝 (G.real F)) := by
      have hh := hd.congr (fun n => (hi n).trans (hEn n).symm)
      rw [hIntSnd (F.indicator (1 : ℝ → ℝ)) (measurable_const.indicator hFm), integral_indicator_one hFm] at hh
      exact hh
    have hprod : Tendsto (fun n => a (k n) * t (k n)) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro c
      have ha' := (tendsto_const_nhds (x := A/2)).eventually_lt hak (by linarith : A/2 < A)
      filter_upwards [ha', (hT.comp hk).eventually_ge_atTop (c / (A/2))] with n hn hm
      have hlin : c ≤ (A/2) * t (k n) := by
        have hq := (div_le_iff₀ (show 0 < A/2 by linarith)).1 hm
        simpa only [Function.comp_apply, mul_comm (t (k n))] using hq
      exact hlin.trans (mul_le_mul_of_nonneg_right hn.le (htpos (k n)).le)
    have hlq : Tendsto (fun n => lam (k n) / (a (k n) * t (k n))) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun n => U / (a (k n) * t (k n))) atTop (𝓝 0) by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := U)).mul (tendsto_inv_atTop_zero.comp hprod))
      · intro n
        exact div_nonneg (hL.le.trans (hc (k n)).2.1.1) (mul_nonneg (hat (k n)).le (htpos (k n)).le)
      · intro n
        exact div_le_div_of_nonneg_right (hc (k n)).2.1.2 (mul_nonneg (hat (k n)).le (htpos (k n)).le)
    have hh (n : ℕ) : H (a (k n)) (t (k n)) = delta * (1 - lam (k n) / (a (k n) * t (k n))) := by
      rw [(hc (k n)).2.2.2.2.2]
      field_simp [hDelta.ne', (hat (k n)).ne', (htpos (k n)).ne']
      <;> ring
    have hhlim := (tendsto_const_nhds (x := delta)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hlq)
    have hHd : Tendsto (fun n => H (a (k n)) (t (k n))) atTop (𝓝 delta) := by
      simpa using hhlim.congr (fun n => (hh n).symm)
    have htale := tendsto_nhds_unique hHlim hHd
    have hstrict := gaussian_soft_threshold_risk_lt_tail_f49b8ece A hAp
    change (∫ w : ℝ, (max (|w| - A) 0) ^ 2 ∂G) < G.real F at hstrict
    rw [hrisk, htale] at hstrict
    exact (lt_irrefl delta) hstrict
  · have hAz : A = 0 := le_antisymm (le_of_not_gt hAp) hA
    subst A
    have hdelta : delta = 1 := by
      have hh (w : ℝ) : (max (|w| - 0) 0) ^ 2 = w ^ 2 := by
        rw [sub_zero, max_eq_left (abs_nonneg w), pow_two, abs_mul_abs_self, ← pow_two]
      simp_rw [hh, hG2] at hrisk
      exact hrisk.symm
    let d (n : ℕ) (bw : ℝ × ℝ) := bw.2 - e (k n) bw
    let Q (n : ℕ) (bw : ℝ × ℝ) := (bw.2 ^ 2 - (e (k n) bw) ^ 2) / a (k n)
    have hddef (n : ℕ) (bw : ℝ × ℝ) :
        d n bw = bw.1 / t (k n) + bw.2 - eta (a (k n)) (bw.1 / t (k n) + bw.2) := by
      dsimp [d, e]
      ring
    have hdhi (r y : ℝ) (hr : 0 ≤ r) (hy : r ≤ y) : y - eta r y = r := by
      rw [heta _ _ hr, max_eq_left (sub_nonneg.mpr hy), max_eq_right (show -y - r ≤ 0 by linarith)]
      ring
    have hdlo (r y : ℝ) (hr : 0 ≤ r) (hy : y ≤ -r) : y - eta r y = -r := by
      rw [heta _ _ hr, max_eq_right (show y - r ≤ 0 by linarith), max_eq_left (show 0 ≤ -y - r by linarith)]
      ring
    have hdabs (n : ℕ) (bw : ℝ × ℝ) : |d n bw| ≤ a (k n) := by
      rw [hddef]
      generalize hy : bw.1 / t (k n) + bw.2 = y
      have hr := (hat (k n)).le
      by_cases hp : a (k n) ≤ y
      · rw [hdhi _ _ hr hp, abs_of_nonneg hr]
      by_cases hm : y ≤ -a (k n)
      · rw [hdlo _ _ hr hm, abs_neg, abs_of_nonneg hr]
      rw [heta _ _ hr, max_eq_right (show y - a (k n) ≤ 0 by linarith),
        max_eq_right (show -y - a (k n) ≤ 0 by linarith), sub_zero, sub_zero]
      exact abs_le.mpr ⟨le_of_lt (lt_of_not_ge hm), le_of_lt (lt_of_not_ge hp)⟩
    have hQform (n : ℕ) (bw : ℝ × ℝ) : Q n bw = (d n bw / a (k n)) * (2 * bw.2 - d n bw) := by
      dsimp [Q, d]
      ring
    have hQmeas (n : ℕ) : AEStronglyMeasurable (Q n) J := by
      have hqc : Continuous (Q n) := by
        change Continuous (fun bw : ℝ × ℝ => (bw.2 ^ 2 - (e (k n) bw) ^ 2) / a (k n))
        have hh := hecont (k n)
        fun_prop
      exact hqc.aestronglyMeasurable
    have hpoint : ∀ᵐ bw : ℝ × ℝ ∂J, Tendsto (fun n => Q n bw) atTop (𝓝 (2 * |bw.2|)) := by
      filter_upwards [hnull 0] with bw hbw
      have hy := (hyl bw).comp hk
      have hq : (fun n => 2 * |bw.2| - a (k n)) =ᶠ[atTop] (fun n => Q n bw) := by
        rcases lt_or_gt_of_ne hbw with hw | hw
        · filter_upwards [hy.eventually_lt hak.neg (by simpa using hw)] with n hn
          have hh := hdlo (a (k n)) (bw.1 / t (k n) + bw.2) (hat (k n)).le hn.le
          rw [hQform, hddef, hh, abs_of_neg hw]
          field_simp [(hat (k n)).ne'] <;> ring
        · filter_upwards [hak.eventually_lt hy hw] with n hn
          have hh := hdhi (a (k n)) (bw.1 / t (k n) + bw.2) (hat (k n)).le hn.le
          rw [hQform, hddef, hh, abs_of_pos hw]
          field_simp [(hat (k n)).ne']
      have hh := (tendsto_const_nhds (x := 2 * |bw.2|)).sub hak
      simpa only [sub_zero] using hh.congr' hq
    haveI : IsProbabilityMeasure J := by dsimp [J]; infer_instance
    have habsint : Integrable (fun bw : ℝ × ℝ => |bw.2|) J := by
      apply ((integrable_const (1 : ℝ)).add hW).mono' (by fun_prop)
      exact .of_forall fun bw => by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg bw.2)]
        change |bw.2| ≤ 1 + bw.2 ^ 2
        nlinarith [sq_nonneg (|bw.2| - 1), abs_mul_abs_self bw.2]
    have hlim := tendsto_integral_filter_of_dominated_convergence (μ := J)
      (fun bw : ℝ × ℝ => 2 * |bw.2| + 1) (.of_forall hQmeas)
      (show ∀ᶠ n in atTop, ∀ᵐ bw ∂J, ‖Q n bw‖ ≤ 2 * |bw.2| + 1 from by
        filter_upwards [hak.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn
        apply Filter.Eventually.of_forall
        intro bw
        have hb := hdabs n bw
        have hr := hat (k n)
        have hf : |d n bw / a (k n)| ≤ 1 := by
          rw [abs_div, abs_of_pos hr]
          exact (div_le_iff₀ hr).2 (by simpa using hb)
        rw [Real.norm_eq_abs, hQform, abs_mul]
        calc
          _ ≤ 1 * |2 * bw.2 - d n bw| := mul_le_mul_of_nonneg_right hf (abs_nonneg _)
          _ ≤ |2 * bw.2| + |d n bw| := by simpa only [one_mul] using abs_sub (2 * bw.2) (d n bw)
          _ ≤ _ := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            change a (k n) < 1 at hn
            linarith)
      ((habsint.const_mul 2).add (integrable_const 1)) hpoint
    let C : ℝ := (∫ bw : ℝ × ℝ, 2 * |bw.2| ∂J) / 2
    have hC : 0 < C := by
      have hpositive : 0 < ∫ bw : ℝ × ℝ, 2 * |bw.2| ∂J := by
        apply (integral_pos_iff_support_of_nonneg_ae (.of_forall (fun bw => by positivity)) (habsint.const_mul 2)).2
        have heq : Function.support (fun bw : ℝ × ℝ => 2 * |bw.2|) =ᶠ[ae J] Set.univ := by
          filter_upwards [hnull 0] with bw hb
          apply propext
          change ((2 : ℝ) * |bw.2| ≠ 0) ↔ True
          simp [hb]
        rw [measure_congr heq]
        simp
      exact div_pos hpositive (by norm_num)
    have hlarge : ∀ᶠ n in atTop, C < ∫ bw, Q n bw ∂J := by
      apply (tendsto_const_nhds (x := C)).eventually_lt hlim
      change C < ∫ bw : ℝ × ℝ, 2 * |bw.2| ∂J
      dsimp [C] at hC ⊢
      linarith
    have hQint (n : ℕ) : (∫ bw, Q n bw ∂J) = (s (k n) / t (k n)) ^ 2 / a (k n) := by
      have hq : Q n = fun bw => (a (k n))⁻¹ * (bw.2 ^ 2 - (e (k n) bw) ^ 2) := by
        funext bw
        dsimp [Q]
        rw [div_eq_mul_inv, mul_comm]
      rw [hq, integral_const_mul, integral_sub hW (hEi (k n)), hW2]
      change (a (k n))⁻¹ * (1 - R (k n)) = _
      rw [hR, hdelta, one_mul, div_eq_mul_inv]
      ring
    obtain ⟨n, hn, ht'⟩ := (hlarge.and ((hT.comp hk).eventually_ge_atTop (S ^ 2 / (C * L) + 1))).exists
    rw [hQint] at hn
    have hca := (lt_div_iff₀ (hat (k n))).1 hn
    have hcaa := mul_lt_mul_of_pos_right hca (sq_pos_of_pos (htpos (k n)))
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (htpos (k n)).ne')] at hcaa
    have hcl := mul_le_mul_of_nonneg_left (hthreshold _ _ _ _ (hc (k n))) hC.le
    have hclt := mul_le_mul_of_nonneg_right hcl (htpos (k n)).le
    have hss : (s (k n)) ^ 2 ≤ S ^ 2 := by
      have hs := (hc (k n)).1
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (add_nonneg hs.1 hS.le)]
    have hp : 0 < C * L := mul_pos hC hL
    have hlt : S ^ 2 < (C * L) * t (k n) := by
      have hlt' : S^2 / (C * L) < t (k n) := by
        change S ^ 2 / (C * L) + 1 ≤ t (k n) at ht'
        linarith
      simpa only [mul_comm] using (div_lt_iff₀ hp).1 hlt'
    nlinarith
  /- @proof-region region.target-node.session.a4118e13a1e698ce end -/

end

end Statlib.Imported

