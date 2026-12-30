import Lean
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Vocabulary
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Base

namespace PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem increasing_calibration_62706ae4 : ∀ (g : unitInterval → EReal) (hg_cont : Continuous g) (hg_mono : StrictMono g)
    (hg_int : IntegrableOn (averagingGeneratorReal g) unitInterval volume),
    StrictMonoOn (averagingCriticalValue g) (Set.Ioo (0 : ℝ) 1) ∧
    ∀ a : ℝ, 0 < a → a < 1 →
      let A : EReal := (((∫ u in (0 : ℝ)..a, averagingGeneratorReal g u) / a : ℝ) : EReal)
      0 < (averagingCriticalValue g a : ℝ) ∧
      (averagingCriticalValue g a : ℝ) < a ∧
      g (averagingCriticalValue g a) = A ∧
      (∀ x : unitInterval, 0 < (x : ℝ) → (x : ℝ) < a → g x = A →
        x = averagingCriticalValue g a) := by
  /- @proof-region region.target-node.session.3b07f6c22a0b4366 begin -/
  intro g hg_cont hg_mono hg_int
  let f := averagingGeneratorReal g
  let avg (a : ℝ) := (∫ u in (0 : ℝ)..a, f u) / a
  let pt (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : unitInterval := ⟨a, ha, ha'⟩
  let z := pt 0 (by norm_num) (by norm_num)
  let o := pt 1 (by norm_num) (by norm_num)
  have hrepr (x : unitInterval) (ht : g x ≠ ⊤) (hb : g x ≠ ⊥) :
      ((f x : ℝ) : EReal) = g x := by
    simp only [f, averagingGeneratorReal, dif_pos x.property]
    exact EReal.coe_toReal ht hb
  have hfin (x : unitInterval) (hx : 0 < (x : ℝ)) (hx' : (x : ℝ) < 1) :
      ((f x : ℝ) : EReal) = g x := by
    apply hrepr
    · exact lt_top_iff_ne_top.mp ((hg_mono (show x < o from hx')).trans_le le_top)
    · exact ne_of_gt (bot_le.trans_lt (hg_mono (show z < x from hx)))
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    apply MeasureTheory.IntegrableOn.mono hg_int
    · intro x hx
      exact ⟨ha.trans hx.1.le, hx.2.trans hb⟩
    · exact le_rfl
  have hstrict (p q : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
      (hp : IntervalIntegrable p volume 0 a) (hq : IntervalIntegrable q volume 0 a)
      (hle : ∀ u ∈ Set.Ioc (0 : ℝ) a, p u ≤ q u)
      (hlt : ∀ u ∈ Set.Ioo (0 : ℝ) a, p u < q u) :
      (∫ u in (0 : ℝ)..a, p u) < ∫ u in (0 : ℝ)..a, q u := by
    apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero ha.le hp hq
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc :
        MeasurableSet (Set.Ioc (0 : ℝ) a))] with u hu
      exact hle u hu
    · rw [Measure.restrict_apply' measurableSet_Ioc]
      have hm : volume (Set.Ioc (a / 3) (2 * a / 3)) ≤
          volume ({u | p u < q u} ∩ Set.Ioc (0 : ℝ) a) := by
        apply measure_mono
        intro u hu
        have hu1 : a / 3 < u := hu.1
        have hu2 : u ≤ 2 * a / 3 := hu.2
        have h0u : 0 < u := by linarith
        have hua : u < a := by linarith
        exact ⟨hlt u ⟨h0u, hua⟩, h0u, hua.le⟩
      have hpos : 0 < volume (Set.Ioc (a / 3) (2 * a / 3)) := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact ne_of_gt (hpos.trans_le hm)
  have hupper (a : ℝ) (ha : 0 < a) (ha' : a < 1) : avg a < f a := by
    have hpoint (u : ℝ) (hu : 0 < u) (hua : u ≤ a) : f u ≤ f a := by
      let x := pt u hu.le ((hua.trans_lt ha').le)
      let y := pt a ha.le ha'.le
      have hh : g x ≤ g y := hg_mono.monotone (show x ≤ y from hua)
      rw [← hfin x hu (hua.trans_lt ha'), ← hfin y ha ha'] at hh
      exact_mod_cast hh
    have hi := hstrict f (fun _ => f a) a ha (hint 0 a le_rfl ha.le ha'.le)
      intervalIntegrable_const (fun u hu => hpoint u hu.1 hu.2) (by
        intro u hu
        let x := pt u hu.1.le ((hu.2.trans ha').le)
        let y := pt a ha.le ha'.le
        have hh : g x < g y := hg_mono (show x < y from hu.2)
        rw [← hfin x hu.1 (hu.2.trans ha'), ← hfin y ha ha'] at hh
        exact EReal.coe_lt_coe_iff.mp hh)
    rw [intervalIntegral.integral_const] at hi
    change _ < (a - 0) * f a at hi
    exact (div_lt_iff₀ ha).2 (by nlinarith)
  have hlower (a : ℝ) (ha : 0 < a) (ha' : a < 1) : g z < (avg a : EReal) := by
    by_cases hz : g z = ⊥
    · simp [hz]
    have hzt : g z ≠ ⊤ := lt_top_iff_ne_top.mp
      ((hg_mono (show z < o from (by norm_num : (0 : ℝ) < 1))).trans_le le_top)
    have hpoint (u : ℝ) (hu : 0 < u) (hua : u ≤ a) : f 0 < f u := by
      let x := pt u hu.le (hua.trans_lt ha').le
      have hh : g z < g x := hg_mono (show z < x from hu)
      rw [← hrepr z hzt hz, ← hfin x hu (hua.trans_lt ha')] at hh
      exact EReal.coe_lt_coe_iff.mp hh
    have hi := hstrict (fun _ => f 0) f a ha intervalIntegrable_const
      (hint 0 a le_rfl ha.le ha'.le) (fun u hu => (hpoint u hu.1 hu.2).le)
      (fun u hu => hpoint u hu.1 hu.2.le)
    rw [intervalIntegral.integral_const] at hi
    change (a - 0) * f 0 < _ at hi
    rw [← hrepr z hzt hz]
    exact EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ ha).2 (by nlinarith))
  have hcal (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      0 < (averagingCriticalValue g a : ℝ) ∧ (averagingCriticalValue g a : ℝ) < a ∧
        g (averagingCriticalValue g a) = (avg a : EReal) := by
    let y := pt a ha.le ha'.le
    have hlo := hlower a ha ha'
    have hhi : (avg a : EReal) < g y := by
      rw [← hfin y ha ha']
      exact EReal.coe_lt_coe_iff.mpr (hupper a ha ha')
    have him := intermediate_value_Icc (show z ≤ y from ha.le) hg_cont.continuousOn
      (show (avg a : EReal) ∈ Set.Icc (g z) (g y) from ⟨hlo.le, hhi.le⟩)
    obtain ⟨x, -, hx⟩ := him
    have heq : g (averagingCriticalValue g a) = (avg a : EReal) :=
      Function.invFun_eq ⟨x, hx⟩
    exact ⟨hg_mono.lt_iff_lt.mp (heq ▸ hlo), hg_mono.lt_iff_lt.mp (heq ▸ hhi), heq⟩
  constructor
  · intro a ha b hb hab
    have hai := hcal a ha.1 ha.2
    have hbi := hcal b hb.1 hb.2
    apply hg_mono.lt_iff_lt.mp
    rw [hai.2.2, hbi.2.2]
    apply EReal.coe_lt_coe_iff.mpr
    have hseg := hint a b ha.1.le hab.le hb.2.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 a le_rfl ha.1.le ha.2.le) hseg
    have hcmp : (b - a) * f a ≤ ∫ u in a..b, f u := by
      have hh := intervalIntegral.integral_mono_on hab.le
        (f := fun _ => f a) intervalIntegrable_const hseg (by
          intro u hu
          have h0u := ha.1.trans_le hu.1
          have hu1 := hu.2.trans_lt hb.2
          let x := pt a ha.1.le ha.2.le
          let y := pt u h0u.le hu1.le
          have hxy : g x ≤ g y := hg_mono.monotone (show x ≤ y from hu.1)
          rw [← hfin x ha.1 ha.2, ← hfin y h0u hu1] at hxy
          exact_mod_cast hxy)
      rwa [intervalIntegral.integral_const] at hh
    have hmul := mul_lt_mul_of_pos_left (hupper a ha.1 ha.2) (sub_pos.mpr hab)
    have haeq : avg a * a = ∫ u in (0 : ℝ)..a, f u :=
      div_mul_cancel₀ _ (ne_of_gt ha.1)
    change avg a < (∫ u in (0 : ℝ)..b, f u) / b
    apply (lt_div_iff₀ hb.1).2
    nlinarith only [hsplit, hcmp, hmul, haeq]
  · intro a ha ha'
    obtain ⟨h0, hlt, heq⟩ := hcal a ha ha'
    refine ⟨h0, hlt, heq, ?_⟩
    intro x _ _ hx
    exact hg_mono.injective (hx.trans heq.symm)
  /- @proof-region region.target-node.session.3b07f6c22a0b4366 end -/

end Statlib.Imported

