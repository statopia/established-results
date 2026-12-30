import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem statopia_math_node_2437159701_20c025c2 : ∀ {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (muSeq : ℕ → ProbabilityMeasure S) (mu : ProbabilityMeasure S)
    (hweak : ∀ g : BoundedContinuousFunction S ℝ,
      Tendsto (fun n : ℕ => ∫ x, g x ∂(muSeq n : Measure S)) atTop
        (𝓝 (∫ x, g x ∂(mu : Measure S))))
    (f : S → EReal) (hf : LowerSemicontinuous f)
    (hlower : ∃ c : ℝ, ∀ x : S, (c : EReal) ≤ f x),
    let integral := fun nu : ProbabilityMeasure S =>
      ((∫⁻ x, (f x).toENNReal ∂(nu : Measure S)) : EReal) -
        ((∫⁻ x, (-f x).toENNReal ∂(nu : Measure S)) : EReal)
    integral mu ≤ Filter.liminf (fun n : ℕ => integral (muSeq n)) atTop := by
  /- @proof-region region.external.164a1384cadd7158c01af74846ed4e2c begin -/
  intro S _ _ _ muSeq mu hweak f hf hlower
  dsimp only
  have hconv : Tendsto muSeq atTop (𝓝 mu) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak
  have hopen (G : Set S) (hG : IsOpen G) :
      (mu : Measure S) G ≤ liminf (fun n => (muSeq n : Measure S) G) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG
  have hreal (g : S → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
      (hopen_g : ∀ t : ℝ, IsOpen {x | t < g x}) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂(mu : Measure S)) ≤
        liminf (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂(muSeq n : Measure S)) atTop := by
    let M (nu : ProbabilityMeasure S) (t : ℝ) := (nu : Measure S) {x | t < g x}
    have hM (nu : ProbabilityMeasure S) : Measurable (M nu) := by
      apply Antitone.measurable
      intro s t hst
      apply measure_mono
      intro x hx
      exact lt_of_le_of_lt hst hx
    have hrepr (nu : ProbabilityMeasure S) :
        (∫⁻ x, ENNReal.ofReal (g x) ∂(nu : Measure S)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), M nu t :=
      lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall hg0) hg.aemeasurable
    simp only [hrepr]
    exact (lintegral_mono fun t => hopen _ (hopen_g t)).trans
      (lintegral_liminf_le (fun n => hM (muSeq n)))
  have henn (g : S → ℝ≥0∞) (hg : Measurable g)
      (hopen_g : ∀ t : ℝ≥0∞, IsOpen {x | t < g x}) :
      (∫⁻ x, g x ∂(mu : Measure S)) ≤
        liminf (fun n => ∫⁻ x, g x ∂(muSeq n : Measure S)) atTop := by
    let b (k : ℕ) (x : S) := min (g x) (k : ℝ≥0∞)
    have hb (k : ℕ) : Measurable (b k) := hg.min measurable_const
    have hbfin (k : ℕ) (x : S) : b k x ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
    have hmon : Monotone b := by
      intro i j hij x
      exact min_le_min_left _ (by exact_mod_cast hij)
    have hsup (x : S) : (⨆ k, b k x) = g x := by
      apply le_antisymm (iSup_le fun k => min_le_left _ _)
      by_contra! h
      have hn (k : ℕ) : (k : ℝ≥0∞) ≤ ⨆ j, b j x := by
        by_contra! hk
        exact (not_lt_of_ge (le_iSup (fun j => b j x) k)) (lt_min h hk)
      have htop : ⊤ ≤ ⨆ j, b j x := by
        rw [← ENNReal.iSup_natCast]
        exact iSup_le hn
      exact (not_lt_of_ge (le_top.trans htop)) h
    rw [show g = fun x => ⨆ k, b k x from funext fun x => (hsup x).symm,
      lintegral_iSup hb hmon]
    apply iSup_le
    intro k
    have hbc (x : S) : ENNReal.ofReal (b k x).toReal = b k x :=
      ENNReal.ofReal_toReal (hbfin k x)
    have hbopen (t : ℝ) : IsOpen {x | t < (b k x).toReal} := by
      by_cases ht : t < 0
      · convert isOpen_univ (X := S) using 1
        ext x
        simp [lt_of_lt_of_le ht ENNReal.toReal_nonneg]
      · have ht' : 0 ≤ t := le_of_not_gt ht
        have heq : {x | t < (b k x).toReal} = {x | ENNReal.ofReal t < b k x} := by
          ext x
          change (t < (b k x).toReal) ↔ ENNReal.ofReal t < b k x
          simpa only [ENNReal.toReal_ofReal ht'] using
            (ENNReal.toReal_lt_toReal (a := ENNReal.ofReal t) (by simp) (hbfin k x))
        rw [heq]
        by_cases hk : ENNReal.ofReal t < (k : ℝ≥0∞)
        · convert hopen_g (ENNReal.ofReal t) using 1
          ext x
          simp [b, hk]
        · convert isOpen_empty (X := S) using 1
          ext x
          simp [b, hk]
    have H := hreal (fun x => (b k x).toReal) (hb k).ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg) hbopen
    simp only [hbc] at H
    exact H.trans (liminf_le_liminf (Eventually.of_forall fun n =>
      lintegral_mono fun x => le_iSup (fun j => b j x) k))
  obtain ⟨d, hd⟩ := hlower
  let c : ℝ := min d 0
  have hc0 : c ≤ 0 := min_le_right _ _
  have hc (x : S) : (c : EReal) ≤ f x :=
    (show (c : EReal) ≤ (d : EReal) by exact_mod_cast min_le_left d 0).trans (hd x)
  let shift : EReal ≃o EReal :=
    { toFun := fun a => a - (c : EReal)
      invFun := fun a => a + (c : EReal)
      left_inv := fun _ => EReal.sub_add_cancel
      right_inv := fun _ => EReal.add_sub_cancel_right
      map_rel_iff' := by
        intro a b
        change a + -(c : EReal) ≤ b + -(c : EReal) ↔ a ≤ b
        rw [← EReal.coe_neg]
        exact (EReal.addLECancellable_coe (-c)).add_le_add_iff_right }
  let g (x : S) := (f x - (c : EReal)).toENNReal
  have hg0 (x : S) : 0 ≤ f x - (c : EReal) :=
    (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top c)) (Or.inr (EReal.coe_ne_bot c))).2 (hc x)
  have hgcoe (x : S) : (g x : EReal) = f x - (c : EReal) := by
    exact EReal.coe_toENNReal_eq_max.trans (max_eq_right (hg0 x))
  have hgopen (t : ℝ≥0∞) : IsOpen {x | t < g x} := by
    convert hf.isOpen_preimage (shift.symm (t : EReal)) using 1
    ext x
    change (t < g x) ↔ shift.symm (t : EReal) < f x
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, hgcoe]
    change ((t : EReal) < shift (f x)) ↔ _
    constructor
    · intro h
      simpa only [shift.symm_apply_apply] using shift.symm.strictMono h
    · intro h
      simpa only [shift.apply_symm_apply] using shift.strictMono h
  have hgmeas : Measurable g := (lowerSemicontinuous_iff_isOpen_preimage.mpr hgopen).measurable
  have H := henn g hgmeas hgopen
  let p (x : S) := (f x).toENNReal
  let q (x : S) := (-f x).toENNReal
  let K : ℝ≥0∞ := ENNReal.ofReal (-c)
  have hq (x : S) : q x ≤ K := by
    change (-f x).toENNReal ≤ ENNReal.ofReal (-c)
    rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hc x))
  have hpoint (x : S) : g x + q x = p x + K := by
    have hx := hc x
    change (f x - (c : EReal)).toENNReal + (-f x).toENNReal = (f x).toENNReal + K
    generalize f x = y at hx ⊢
    induction y using EReal.rec
    · exact ((EReal.coe_ne_bot c) (le_antisymm hx bot_le)).elim
    · rename_i r
      have hcr : c ≤ r := by exact_mod_cast hx
      rw [← EReal.coe_sub, ← EReal.coe_neg]
      simp only [EReal.real_coe_toENNReal, K]
      by_cases hr : 0 ≤ r
      · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hr), add_zero,
          ← ENNReal.ofReal_add hr (neg_nonneg.mpr hc0), sub_eq_add_neg]
      · have hr' : r ≤ 0 := le_of_not_ge hr
        rw [ENNReal.ofReal_eq_zero.mpr hr', zero_add,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hcr) (neg_nonneg.mpr hr')]
        congr 1
        ring
    · simp [K]
  have hintadd (nu : ProbabilityMeasure S) :
      (∫⁻ x, g x ∂(nu : Measure S)) + (∫⁻ x, q x ∂(nu : Measure S)) =
        (∫⁻ x, p x ∂(nu : Measure S)) + K := by
    rw [← lintegral_add_left hgmeas q]
    simp_rw [hpoint]
    rw [lintegral_add_right p (measurable_const (a := K)), lintegral_const]
    simp
  have hqfin (nu : ProbabilityMeasure S) : (∫⁻ x, q x ∂(nu : Measure S)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (show K ≠ ⊤ from ENNReal.ofReal_ne_top)
    calc
      (∫⁻ x, q x ∂(nu : Measure S)) ≤ ∫⁻ _ : S, K ∂(nu : Measure S) := lintegral_mono hq
      _ = K := by simp [lintegral_const]
  let I (nu : ProbabilityMeasure S) : EReal :=
    ((∫⁻ x, p x ∂(nu : Measure S)) : EReal) - ((∫⁻ x, q x ∂(nu : Measure S)) : EReal)
  let J (nu : ProbabilityMeasure S) : ℝ≥0∞ := ∫⁻ x, g x ∂(nu : Measure S)
  have hK : (K : EReal) = ((-c : ℝ) : EReal) := by
    change (ENNReal.ofReal (-c) : EReal) = _
    rw [EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr hc0)]
  have hshift (nu : ProbabilityMeasure S) : shift (I nu) = (J nu : EReal) := by
    let a : ℝ≥0∞ := ∫⁻ x, p x ∂(nu : Measure S)
    let b : ℝ≥0∞ := ∫⁻ x, q x ∂(nu : Measure S)
    have hb : (b : EReal) = (b.toReal : EReal) := by
      calc
        (b : EReal) = (ENNReal.ofReal b.toReal : EReal) :=
          congrArg ENNReal.toEReal (ENNReal.ofReal_toReal (hqfin nu)).symm
        _ = (b.toReal : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
    have hadd : (J nu : EReal) + (b : EReal) = (a : EReal) + (K : EReal) := by
      simpa only [EReal.coe_ennreal_add] using congrArg ENNReal.toEReal (hintadd nu)
    have ha : (J nu : EReal) + (c : EReal) + (b.toReal : EReal) = (a : EReal) := by
      rw [← hb, add_right_comm, hadd, add_assoc, hK, ← EReal.coe_add]
      simp
    change (a : EReal) - (b : EReal) - (c : EReal) = _
    rw [hb, ← ha, EReal.add_sub_cancel_right, EReal.add_sub_cancel_right]
  have hmoncoe : Monotone ENNReal.toEReal := fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  have hlimcoe : ((liminf (fun n => J (muSeq n)) atTop : ℝ≥0∞) : EReal) =
      liminf (fun n => (J (muSeq n) : EReal)) atTop := by
    exact hmoncoe.map_liminf_of_continuousAt (F := atTop) (fun n => J (muSeq n))
      continuous_coe_ennreal_ereal.continuousAt
  have hlimshift : shift (liminf (fun n => I (muSeq n)) atTop) =
      liminf (fun n => (J (muSeq n) : EReal)) atTop := by
    simpa only [hshift] using (shift.liminf_apply (f := atTop) (u := fun n => I (muSeq n)))
  change I mu ≤ liminf (fun n => I (muSeq n)) atTop
  have hfinal : shift (I mu) ≤ shift (liminf (fun n => I (muSeq n)) atTop) := by
    rw [hshift, hlimshift, ← hlimcoe]
    exact hmoncoe H
  simpa only [shift.symm_apply_apply] using shift.symm.monotone hfinal
  /- @proof-region region.external.164a1384cadd7158c01af74846ed4e2c end -/

end Statlib.Imported

