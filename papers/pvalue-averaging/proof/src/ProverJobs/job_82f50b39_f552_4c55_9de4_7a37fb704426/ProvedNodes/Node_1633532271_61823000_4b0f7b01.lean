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
theorem averaging_cutoff_calibration_61823000 : ∀ (g : unitInterval → EReal) (hg_cont : Continuous g)
    (hg_mono : StrictMono g ∨ StrictAnti g)
    (hg_int : IntegrableOn (averagingGeneratorReal g) unitInterval volume),
    (∀ a : ℝ, 0 < a → a < 1 →
      let avg : EReal := (((∫ u in (0 : ℝ)..a, averagingGeneratorReal g u) / a : ℝ) : EReal)
      g (averagingCriticalValue g a) = avg ∧
        ∀ x : unitInterval, g x = avg → x = averagingCriticalValue g a) ∧
    (StrictMono g → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      averagingCriticalValue g a < averagingCriticalValue g b) := by
  /- @proof-region region.target-node.session.da8a9afef7afc64d begin -/
  classical
  intro g hg_cont hg_mono hg_int
  let f := averagingGeneratorReal g
  let I : ℝ → ℝ → ℝ := fun a b => ∫ u in a..b, f u
  let A : ℝ → ℝ := fun a => I 0 a / a
  let point (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : unitInterval := ⟨a, ⟨h0, h1⟩⟩
  let z := point 0 le_rfl (by norm_num)
  let o := point 1 (by norm_num) le_rfl
  have hf_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable f volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    exact hg_int.mono_set (fun u hu => ⟨ha.trans hu.1.le, hu.2.trans hb⟩)
  have hfinite (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
      (f u : EReal) = g (point u hu0.le hu1.le) := by
    let x := point u hu0.le hu1.le
    have hzx : z < x := hu0
    have hxo : x < o := hu1
    have hfin : g x ≠ ⊤ ∧ g x ≠ ⊥ := by
      rcases hg_mono with hm | hm
      · exact ⟨ne_of_lt (lt_of_lt_of_le (hm hxo) le_top),
          ne_of_gt (lt_of_le_of_lt bot_le (hm hzx))⟩
      · exact ⟨ne_of_lt (lt_of_lt_of_le (hm hzx) le_top),
          ne_of_gt (lt_of_le_of_lt bot_le (hm hxo))⟩
    have hu : u ∈ unitInterval := ⟨hu0.le, hu1.le⟩
    change (averagingGeneratorReal g u : EReal) = g x
    rw [averagingGeneratorReal, dif_pos hu]
    exact EReal.coe_toReal hfin.1 hfin.2
  have hstrict (p q : ℝ → ℝ) (a b : ℝ) (hab : a < b)
      (hp : IntervalIntegrable p volume a b) (hq : IntervalIntegrable q volume a b)
      (hlt : ∀ u ∈ Set.Ioo a b, p u < q u) :
      (∫ u in a..b, p u) < ∫ u in a..b, q u := by
    apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero hab.le hp hq
    · rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      exact (hlt u hu).le
    · rw [← restrict_Ioo_eq_restrict_Ioc]
      have hvol : (volume.restrict (Set.Ioo a b)) (Set.Ioo a b) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
        exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
      exact ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero hvol) (measure_mono hlt))
  have hbelow (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (c : EReal)
      (hc : ∀ u (hu : u ∈ Set.Ioo 0 a), g (point u hu.1.le (hu.2.trans ha1).le) < c) :
      (A a : EReal) < c := by
    by_cases ht : c = ⊤
    · rw [ht]
      exact EReal.coe_lt_top _
    have hm : a / 2 ∈ Set.Ioo 0 a := ⟨by linarith, by linarith⟩
    have hb : c ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le (hc _ hm))
    have he : (c.toReal : EReal) = c := EReal.coe_toReal ht hb
    have hi := hstrict f (fun _ => c.toReal) 0 a ha (hf_int 0 a le_rfl ha.le ha1.le)
      intervalIntegrable_const (fun u hu => EReal.coe_lt_coe_iff.mp (by
        rw [hfinite u hu.1 (hu.2.trans ha1), he]
        exact hc u hu))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm a] at hi
    rw [← he]
    exact EReal.coe_lt_coe_iff.mpr ((div_lt_iff₀ ha).mpr hi)
  have habove (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (c : EReal)
      (hc : ∀ u (hu : u ∈ Set.Ioo 0 a), c < g (point u hu.1.le (hu.2.trans ha1).le)) :
      c < (A a : EReal) := by
    by_cases hb : c = ⊥
    · rw [hb]
      exact EReal.bot_lt_coe _
    have hm : a / 2 ∈ Set.Ioo 0 a := ⟨by linarith, by linarith⟩
    have ht : c ≠ ⊤ := ne_of_lt (lt_of_lt_of_le (hc _ hm) le_top)
    have he : (c.toReal : EReal) = c := EReal.coe_toReal ht hb
    have hi := hstrict (fun _ => c.toReal) f 0 a ha intervalIntegrable_const
      (hf_int 0 a le_rfl ha.le ha1.le) (fun u hu => EReal.coe_lt_coe_iff.mp (by
        rw [hfinite u hu.1 (hu.2.trans ha1), he]
        exact hc u hu))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm a] at hi
    rw [← he]
    exact EReal.coe_lt_coe_iff.mpr ((lt_div_iff₀ ha).mpr hi)
  have hcal (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      g (averagingCriticalValue g a) = (A a : EReal) := by
    have hex : (A a : EReal) ∈ Set.range g := by
      rcases hg_mono with hm | hm
      · apply intermediate_value_univ z o hg_cont
        exact ⟨(habove a ha ha1 (g z) (fun u hu => hm (show z < point u hu.1.le (hu.2.trans ha1).le from hu.1))).le,
          (hbelow a ha ha1 (g o) (fun u hu => hm (show point u hu.1.le (hu.2.trans ha1).le < o from hu.2.trans ha1))).le⟩
      · apply intermediate_value_univ o z hg_cont
        exact ⟨(habove a ha ha1 (g o) (fun u hu => hm (show point u hu.1.le (hu.2.trans ha1).le < o from hu.2.trans ha1))).le,
          (hbelow a ha ha1 (g z) (fun u hu => hm (show z < point u hu.1.le (hu.2.trans ha1).le from hu.1))).le⟩
    exact Function.invFun_eq hex
  constructor
  · intro a ha ha1
    have hinj : Function.Injective g := hg_mono.elim StrictMono.injective StrictAnti.injective
    exact ⟨hcal a ha ha1, fun x hx => hinj (hx.trans (hcal a ha ha1).symm)⟩
  · intro hm a b ha hab hb
    have ha1 := hab.trans hb
    let x := point a ha.le ha1.le
    have hax : (A a : EReal) < g x :=
      hbelow a ha ha1 (g x) (fun u hu => hm (show point u hu.1.le (hu.2.trans ha1).le < x from hu.2))
    have hi := hstrict (fun _ => A a) f a b hab intervalIntegrable_const
      (hf_int a b ha.le hab.le hb.le) (fun u hu => by
        have hu0 := ha.trans hu.1
        have hu1 := hu.2.trans hb
        apply EReal.coe_lt_coe_iff.mp
        rw [hfinite u hu0 hu1]
        exact hax.trans (hm (show x < point u hu0.le hu1.le from hu.1)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    change (b - a) * A a < I a b at hi
    have hadd : I 0 a + I a b = I 0 b := intervalIntegral.integral_add_adjacent_intervals
      (hf_int 0 a le_rfl ha.le ha1.le) (hf_int a b ha.le hab.le hb.le)
    have hcancel : A a * a = I 0 a := div_mul_cancel₀ _ ha.ne'
    have hAB : A a < A b := (lt_div_iff₀ (ha.trans hab)).mpr (by nlinarith)
    apply hm.lt_iff_lt.mp
    rw [hcal a ha ha1, hcal b (ha.trans hab) hb]
    exact EReal.coe_lt_coe_iff.mpr hAB
  /- @proof-region region.target-node.session.da8a9afef7afc64d end -/

end Statlib.Imported

