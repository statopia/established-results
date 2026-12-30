import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2579951691_e7c5201e_02205319
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_4032188728_9b7db30d_9101b63f

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288
open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem brownian_scan_representation_f2b47043 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega) (B : ℝ≥0 → Omega → ℝ)
    (hB : T21StandardBrownian (Q : Measure Omega) B)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
    let p : ℝ → ℝ := fun r => Real.sqrt (2 * Real.log (Real.exp 1 / r))
    let S : ℝ → ℝ → Omega → EReal := fun lo hi w =>
      sSup {z : EReal | ∃ s t : ℝ, lo ≤ s ∧ s < t ∧ t ≤ hi ∧
        z = ((|B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) - p (t - s) : ℝ) : EReal)}
    let F : (ℚ → ℝ) → ℝ := fun x =>
      (sSup {z : EReal | ∃ s t : ℚ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
        z = ((|x t - x s| / Real.sqrt ((t : ℝ) - (s : ℝ)) -
          p ((t : ℝ) - (s : ℝ)) : ℝ) : EReal)}).toReal
    let scanProperties : ℝ → ℝ → Prop := fun lo hi =>
      (∀ᵐ w ∂(Q : Measure Omega), ⊥ < S lo hi w ∧ S lo hi w < ⊤) ∧
      AEMeasurable (t21BrownianScan B lo hi) (Q : Measure Omega) ∧
      (∀ᵐ w ∂(Q : Measure Omega), 0 ≤ t21BrownianScan B lo hi w)
    Measurable F ∧ scanProperties a b ∧ scanProperties 0 1 ∧
      (∀ᵐ w ∂(Q : Measure Omega),
        t21BrownianScan B 0 1 w = F (fun q : ℚ => B (q : ℝ).toNNReal w)) := by
  /- @proof-region region.target-node.session.49fa766f0fb36845 begin -/
  classical
  intro Omega _ Q B hB a b ha hab hb p S F scanProperties
  let I (lo hi : ℝ) := {u : ℚ × ℚ // lo ≤ (u.1 : ℝ) ∧ u.1 < u.2 ∧ (u.2 : ℝ) ≤ hi}
  let score (x : ℚ → ℝ) (u : ℚ × ℚ) : EReal :=
    (|x u.2 - x u.1| / Real.sqrt ((u.2 : ℝ) - (u.1 : ℝ)) -
      p ((u.2 : ℝ) - (u.1 : ℝ)) : ℝ)
  let R (lo hi : ℝ) (x : ℚ → ℝ) : EReal := ⨆ u : I lo hi, score x u.val
  have hR (lo hi : ℝ) : Measurable (R lo hi) := by
    apply Measurable.iSup
    intro u
    exact measurable_coe_real_ereal.comp
      (((measurable_pi_apply u.val.2).sub (measurable_pi_apply u.val.1)).abs.div
        measurable_const |>.sub measurable_const)
  have hF (x : ℚ → ℝ) : F x = (R 0 1 x).toReal := by
    change EReal.toReal (sSup _) = (R 0 1 x).toReal
    congr 1
    apply le_antisymm
    · apply sSup_le
      rintro z ⟨s, t, hs, hst, ht, rfl⟩
      have hq : ((s, t) : ℚ × ℚ) ∈ {u : ℚ × ℚ | 0 ≤ (u.1 : ℝ) ∧ u.1 < u.2 ∧ (u.2 : ℝ) ≤ 1} := by
        exact ⟨by exact_mod_cast hs, hst, by exact_mod_cast ht⟩
      exact le_iSup (fun u : I 0 1 => score x u.val) ⟨(s, t), hq⟩
    · apply iSup_le
      intro u
      exact le_sSup ⟨u.val.1, u.val.2, by exact_mod_cast u.property.1,
        u.property.2.1, by exact_mod_cast u.property.2.2, rfl⟩
  have hFm : Measurable F := by
    have heq : F = fun x => (R 0 1 x).toReal := funext hF
    rw [heq]
    exact measurable_ereal_toReal.comp (hR 0 1)
  have hUpper : ∀ᵐ w ∂(Q : Measure Omega), S 0 1 w < ⊤ :=
    brownian_scan_unit_upper_finite_9b7db30d Q B hB
  have hFinite (lo hi : ℝ) (hlo : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ 1) :
      ∀ᵐ w ∂(Q : Measure Omega), ⊥ < S lo hi w ∧ S lo hi w < ⊤ := by
    filter_upwards [hUpper] with w hw
    constructor
    · have hs : ((|B hi.toNNReal w - B lo.toNNReal w| / Real.sqrt (hi - lo) -
          p (hi - lo) : ℝ) : EReal) ≤ S lo hi w :=
        le_sSup ⟨lo, hi, le_rfl, hlt, le_rfl, rfl⟩
      exact lt_of_lt_of_le (EReal.bot_lt_coe _) hs
    · refine lt_of_le_of_lt ?_ hw
      apply sSup_le
      rintro z ⟨s, t, hs, hst, ht, hz⟩
      exact le_sSup ⟨s, t, hlo.trans hs, hst, ht.trans hhi, hz⟩
  let X (w : Omega) (q : ℚ) : ℝ := B (q : ℝ).toNNReal w
  have hX : Measurable X := measurable_pi_lambda X (fun q => hB.measurable_eval _)
  have hRep (lo hi : ℝ) : ∀ᵐ w ∂(Q : Measure Omega), S lo hi w = R lo hi (X w) := by
    filter_upwards [hB.continuous_ae] with w hw
    apply le_antisymm
    · apply sSup_le
      rintro z ⟨s, t, hs, hst, ht, rfl⟩
      let f (u : ℝ × ℝ) : ℝ := u.2 - u.1
      let g (u : ℝ × ℝ) : ℝ := B u.2.toNNReal w - B u.1.toNNReal w
      let J (u : ℝ × ℝ) : EReal := (|g u| / Real.sqrt (f u) - p (f u) : ℝ)
      have hf : ContinuousAt f (s, t) := (continuous_snd.sub continuous_fst).continuousAt
      have hpath : Continuous (fun r : ℝ => B r.toNNReal w) := hw.comp continuous_real_toNNReal
      have hg : ContinuousAt g (s, t) :=
        ((hpath.comp continuous_snd).sub (hpath.comp continuous_fst)).continuousAt
      have hpos : 0 < f (s, t) := sub_pos.mpr hst
      have hquot : ContinuousAt (fun u => Real.exp 1 / f u) (s, t) :=
        continuousAt_const.div hf hpos.ne'
      have hp : ContinuousAt (fun u => p (f u)) (s, t) := by
        change ContinuousAt (fun u => Real.sqrt (2 * Real.log (Real.exp 1 / f u))) (s, t)
        exact (continuousAt_const.mul
          (hquot.log (div_ne_zero (by positivity) hpos.ne'))).sqrt
      have hJ : ContinuousAt J (s, t) := continuous_coe_real_ereal.continuousAt.comp
        ((hg.abs.div hf.sqrt (Real.sqrt_ne_zero'.mpr hpos)).sub hp)
      let D : Set (ℝ × ℝ) := Set.range (fun u : I lo hi => ((u.val.1 : ℝ), (u.val.2 : ℝ)))
      have hd : (s, t) ∈ closure D := by
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        let δ : ℝ := min ε ((t - s) / 3)
        have hδ : 0 < δ := lt_min hε (by linarith)
        have hδε : δ ≤ ε := min_le_left _ _
        have hδst : δ ≤ (t - s) / 3 := min_le_right _ _
        obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show s < s + δ by linarith)
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show t - δ < t by linarith)
        have hrq : (r : ℝ) < (q : ℝ) := by linarith
        let u : I lo hi := ⟨(r, q), hs.trans hr₁.le, Rat.cast_lt.mp hrq, hq₂.le.trans ht⟩
        refine ⟨((r : ℝ), (q : ℝ)), ⟨u, rfl⟩, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        change dist s (r : ℝ) < ε ∧ dist t (q : ℝ) < ε
        rw [Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      change J (s, t) ≤ R lo hi (X w)
      by_contra! hbad
      have hn : J ⁻¹' Set.Ioi (R lo hi (X w)) ∈ 𝓝 (s, t) :=
        hJ.preimage_mem_nhds (isOpen_Ioi.mem_nhds hbad)
      obtain ⟨v, hv, u, rfl⟩ := mem_closure_iff_nhds.mp hd _ hn
      exact (not_lt_of_ge (le_iSup (fun u : I lo hi => score (X w) u.val) u)) hv
    · apply iSup_le
      intro u
      exact le_sSup ⟨(u.val.1 : ℝ), (u.val.2 : ℝ), u.property.1,
        Rat.cast_lt.mpr u.property.2.1, u.property.2.2, rfl⟩
  have hMeas (lo hi : ℝ) : AEMeasurable (t21BrownianScan B lo hi) (Q : Measure Omega) := by
    have hm : Measurable (fun w => (R lo hi (X w)).toReal) :=
      measurable_ereal_toReal.comp ((hR lo hi).comp hX)
    apply hm.aemeasurable.congr
    filter_upwards [hRep lo hi] with w hw
    change (R lo hi (X w)).toReal = (S lo hi w).toReal
    rw [hw]
  have hUnit : ∀ᵐ w ∂(Q : Measure Omega), t21BrownianScan B 0 1 w = F (X w) := by
    filter_upwards [hRep 0 1] with w hw
    change (S 0 1 w).toReal = F (X w)
    rw [hw, hF]
  have hNonneg (lo hi : ℝ) (hlo : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ 1) :
      ∀ᵐ w ∂(Q : Measure Omega), 0 ≤ t21BrownianScan B lo hi w := by
    have he : ∀ᵐ w ∂(Q : Measure Omega), 0 ≤ S lo hi w :=
      brownian_scan_ereal_nonneg_e7c5201e Q B hB lo hi hlo hlt hhi
    filter_upwards [he] with w hw
    exact EReal.toReal_nonneg hw
  have hProps (lo hi : ℝ) (hlo : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ 1) :
      scanProperties lo hi := ⟨hFinite lo hi hlo hlt hhi, hMeas lo hi, hNonneg lo hi hlo hlt hhi⟩
  exact ⟨hFm, hProps a b ha hab hb, hProps 0 1 le_rfl zero_lt_one le_rfl, hUnit⟩
  /- @proof-region region.target-node.session.49fa766f0fb36845 end -/

end Statlib.Imported

