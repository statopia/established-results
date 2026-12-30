import Lean
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Vocabulary
import ProverJobs.job_paper_6e478283300c415086ecbcc48828fabe.Base

import Mathlib.MeasureTheory.Measure.Portmanteau

namespace PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LimitingOutputRisk then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LimitingOutputRisk))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk
open LimitingOutputRisk

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LimitingOutputRisk then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LimitingOutputRisk))
open _root_.PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk

set_option autoImplicit false in
theorem statopia_math_node_2934606964_721de76e : ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (nuSeq : ℕ → ProbabilityMeasure X) (nu : ProbabilityMeasure X)
    (hweak : Tendsto nuSeq atTop (𝓝 nu))
    (f : X → EReal) (hlsc : LowerSemicontinuous f)
    (b : ℝ) (hbound : ∀ x : X, (b : EReal) ≤ f x),
    let extendedIntegral : ProbabilityMeasure X → EReal := fun mu =>
      (b : EReal) +
        ((∫⁻ x : X, (f x - (b : EReal)).toENNReal ∂(mu : Measure X)) : EReal)
    extendedIntegral nu ≤ liminf (fun n : ℕ => extendedIntegral (nuSeq n)) atTop := by
  /- @proof-region region.external.3c06a9051dbdd2515638daf1eb517b0d begin -/
  intro X _ _ _ nuSeq nu hweak f hlsc b hbound
  let u : X → ℝ≥0∞ := fun x => (f x - (b : EReal)).toENNReal
  have hopen (G : Set X) (hG : IsOpen G) :
      (nu : Measure X) G ≤ liminf (fun n => (nuSeq n : Measure X) G) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG
  have hucoe (x : X) : (u x : EReal) = f x - (b : EReal) := by
    apply EReal.coe_toENNReal
    exact (EReal.sub_nonneg (Or.inr (by simp)) (Or.inr (by simp))).2 (hbound x)
  have huadd (x : X) : (u x : EReal) + (b : EReal) = f x := by
    rw [hucoe, EReal.sub_add_cancel]
  have htranslate (c : ℝ) : Monotone (fun x : EReal => x + (c : EReal)) := by
    intro a d had
    exact add_le_add_left had _
  have hstrict : StrictMono (fun x : EReal => x + (b : EReal)) := by
    apply (htranslate b).strictMono_of_injective
    intro a d e
    change a + (b : EReal) = d + (b : EReal) at e
    simpa only [EReal.add_sub_cancel_right] using congrArg (fun x : EReal => x - (b : EReal)) e
  have hu : LowerSemicontinuous u := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro t
    have heq : u ⁻¹' Set.Ioi t = f ⁻¹' Set.Ioi ((t : EReal) + (b : EReal)) := by
      ext x
      change t < u x ↔ _ < f x
      rw [← huadd x]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.symm.trans hstrict.lt_iff_lt.symm
    rw [heq]
    exact hlsc.isOpen_preimage _
  have hum : Measurable u := hu.measurable
  have hint : ∫⁻ x, u x ∂(nu : Measure X) ≤
      liminf (fun n => ∫⁻ x, u x ∂(nuSeq n : Measure X)) atTop := by
    let v (k : ℕ) (x : X) : ℝ≥0∞ := min (u x) (k : ℝ≥0∞)
    have hv (k : ℕ) : Measurable (v k) := hum.min measurable_const
    have hvtop (k : ℕ) (x : X) : v k x ≠ ⊤ :=
      ne_of_lt ((min_le_right (u x) (k : ℝ≥0∞)).trans_lt (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top k)))
    have hsup (x : X) : u x = ⨆ k, v k x := by
      change u x = ⨆ k : ℕ, u x ⊓ (k : ℝ≥0∞)
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    have hmono : Monotone v := by
      intro j k hjk x
      change min (u x) (j : ℝ≥0∞) ≤ min (u x) (k : ℝ≥0∞)
      exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by exact_mod_cast hjk))
    have hcut (k : ℕ) : ∫⁻ x, v k x ∂(nu : Measure X) ≤
        liminf (fun n => ∫⁻ x, v k x ∂(nuSeq n : Measure X)) atTop := by
      let g (x : X) : ℝ := (v k x).toReal
      have hg : Measurable g := (hv k).ennreal_toReal
      have hgn (x : X) : 0 ≤ g x := ENNReal.toReal_nonneg
      have hgv (x : X) : ENNReal.ofReal (g x) = v k x := ENNReal.ofReal_toReal (hvtop k x)
      have htail (mu : Measure X) : ∫⁻ x, v k x ∂mu =
          ∫⁻ t in Set.Ioi (0 : ℝ), mu {x | t < g x} := by
        rw [← lintegral_eq_lintegral_meas_lt mu (Eventually.of_forall hgn) hg.aemeasurable]
        exact lintegral_congr (fun x => (hgv x).symm)
      have hG (t : ℝ) : IsOpen {x | t < g x} := by
        by_cases ht : 0 ≤ t
        · have heq : {x | t < g x} = (u ⁻¹' Set.Ioi (ENNReal.ofReal t)) ∩
              {x : X | ENNReal.ofReal t < (k : ℝ≥0∞)} := by
            ext x
            change t < g x ↔ ENNReal.ofReal t < u x ∧ ENNReal.ofReal t < (k : ℝ≥0∞)
            rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, hgv, lt_min_iff]
          rw [heq]
          refine (hu.isOpen_preimage _).inter ?_
          by_cases h : ENNReal.ofReal t < (k : ℝ≥0∞) <;> simp [h]
        · have heq : {x | t < g x} = Set.univ := by
            ext x
            simp [(lt_of_not_ge ht).trans_le (hgn x)]
          rw [heq]
          exact isOpen_univ
      have hmeas (mu : Measure X) : Measurable (fun t : ℝ => mu {x | t < g x}) := by
        apply Antitone.measurable
        intro s t hst
        exact measure_mono (fun x hx => hst.trans_lt hx)
      simp only [htail]
      calc
        _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), liminf (fun n => (nuSeq n : Measure X) {x | t < g x}) atTop :=
          lintegral_mono (fun t => hopen _ (hG t))
        _ ≤ _ := lintegral_liminf_le (fun n => hmeas (nuSeq n : Measure X))
    calc
      ∫⁻ x, u x ∂(nu : Measure X) = ⨆ k, ∫⁻ x, v k x ∂(nu : Measure X) :=
        (lintegral_congr hsup).trans (lintegral_iSup hv hmono)
      _ ≤ _ := by
        apply iSup_le
        intro k
        exact (hcut k).trans (liminf_le_liminf (Eventually.of_forall (fun n =>
          lintegral_mono (fun x => min_le_left (u x) (k : ℝ≥0∞)))))
  let e : EReal ≃o EReal := hstrict.orderIsoOfSurjective _ (fun x =>
    ⟨x - (b : EReal), EReal.sub_add_cancel⟩)
  have he (x : EReal) : e x = x + (b : EReal) := rfl
  let a : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, u x ∂(nuSeq n : Measure X)
  have hcoe : Monotone ENNReal.toEReal := fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  have hlim : ((liminf a atTop : ℝ≥0∞) : EReal) = liminf (fun n => (a n : EReal)) atTop :=
    hcoe.map_liminf_of_continuousAt a continuous_coe_ennreal_ereal.continuousAt
  change (b : EReal) + ((∫⁻ x, u x ∂(nu : Measure X)) : EReal) ≤
    liminf (fun n => (b : EReal) + (a n : EReal)) atTop
  simp only [add_comm (b : EReal), ← he]
  rw [← e.liminf_apply, ← hlim]
  exact e.monotone (hcoe hint)
  /- @proof-region region.external.3c06a9051dbdd2515638daf1eb517b0d end -/

end Statlib.Imported

