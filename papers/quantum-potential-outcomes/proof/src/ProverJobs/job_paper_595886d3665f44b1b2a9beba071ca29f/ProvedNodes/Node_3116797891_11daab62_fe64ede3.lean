import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.Algebra.Monoid.Defs

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3116797891_11daab62 : ∀ {Omega : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (Omega n)]
    {OmegaLim : Type*} [MeasurableSpace OmegaLim]
    (P : (n : ℕ) → ProbabilityMeasure (Omega n))
    (PLim : ProbabilityMeasure OmegaLim)
    (Xn Yn : (n : ℕ) → Omega n → ℝ) (X : OmegaLim → ℝ) (a : ℝ)
    (hXn : ∀ n : ℕ, AEMeasurable (Xn n) (P n).toMeasure)
    (hYn : ∀ n : ℕ, AEMeasurable (Yn n) (P n).toMeasure)
    (hX : AEMeasurable X PLim.toMeasure)
    (hXlim : Tendsto (fun n : ℕ => (P n).map (hXn n)) atTop (𝓝 (PLim.map hX)))
    (hYlim : Tendsto (fun n : ℕ => (P n).map (hYn n)) atTop
      (𝓝 (⟨Measure.dirac a, inferInstance⟩ : ProbabilityMeasure ℝ))),
    Tendsto (fun n : ℕ => (P n).map ((hXn n).mul (hYn n))) atTop
      (𝓝 (PLim.map ((measurable_const (a := a)).aemeasurable.mul hX))) := by
  /- @proof-region region.external.588ada01195df1e5b579004d210ac271 begin -/
  intro Omega m OmegaLim mLim P PLim Xn Yn X a hXn hYn hX hXlim hYlim
  let J (n : ℕ) (ω : Omega n) := (Xn n ω, Yn n ω)
  let JL (ω : OmegaLim) := (X ω, a)
  have hJ (n : ℕ) : AEMeasurable (J n) (P n).toMeasure := by fun_prop
  have hJL : AEMeasurable JL PLim.toMeasure := by fun_prop
  let R : Option ℕ → ProbabilityMeasure (ℝ × ℝ) :=
    fun i => i.elim (PLim.map hJL) (fun n => (P n).map (hJ n))
  let Q : Option ℕ → Measure (ℝ × ℝ) := fun i => (R i).toMeasure
  letI hQ : ∀ i, IsProbabilityMeasure (Q i) := fun i => by
    change IsProbabilityMeasure (R i).toMeasure
    infer_instance
  let μ : Measure (Option ℕ → ℝ × ℝ) := Measure.infinitePi Q
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hp (i : Option ℕ) : MeasurePreserving (Function.eval i) μ (Q i) :=
    measurePreserving_eval_infinitePi Q i
  have hCoord (i : Option ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
      Measure.map (fun ω => f (ω i)) μ = Measure.map f (Q i) := by
    obtain ⟨he, hm⟩ := hp i
    rw [← hm, Measure.map_map hf he]
    rfl
  have hN (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
      Measure.map (fun ω => f (ω (some n))) μ = Measure.map (f ∘ J n) (P n).toMeasure := by
    rw [hCoord (some n) hf]
    change Measure.map f ((P n).map (hJ n)).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_map]
    exact hf.aemeasurable.map_map_of_aemeasurable (hJ n)
  have hL {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
      Measure.map (fun ω => f (ω none)) μ = Measure.map (f ∘ JL) PLim.toMeasure := by
    rw [hCoord none hf]
    change Measure.map f (PLim.map hJL).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_map]
    exact hf.aemeasurable.map_map_of_aemeasurable hJL
  let U (n : ℕ) (ω : Option ℕ → ℝ × ℝ) := (ω (some n)).1
  let V (n : ℕ) (ω : Option ℕ → ℝ × ℝ) := (ω (some n)).2
  let Z (ω : Option ℕ → ℝ × ℝ) := (ω none).1
  have hU (n : ℕ) : AEMeasurable (U n) μ := (hp (some n)).1.fst.aemeasurable
  have hV (n : ℕ) : AEMeasurable (V n) μ := (hp (some n)).1.snd.aemeasurable
  have hZ : AEMeasurable Z μ := (hp none).1.fst.aemeasurable
  have hUd : TendstoInDistribution U atTop Z μ := by
    refine ⟨hU, hZ, ?_⟩
    convert hXlim using 1
    · funext n
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact hN n measurable_fst
    · congr 1
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact hL measurable_fst
  have hVm : TendstoInMeasure μ V atTop (fun _ => a) := by
    intro ε hε
    let S : Set ℝ := {x | ε ≤ edist x a}
    have hS : IsClosed S := isClosed_le continuous_const (by fun_prop)
    have ha : a ∉ S := by simpa [S] using (ne_of_gt hε)
    have ht : Tendsto (fun n => ((P n).map (hYn n)).toMeasure S) atTop (𝓝 0) := by
      apply tendsto_of_le_liminf_of_limsup_le bot_le
      have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hYlim hS
      simpa [Measure.dirac_apply, ha] using hl
    convert ht using 1
    funext n
    rw [ProbabilityMeasure.toMeasure_map]
    have hm : Measure.map (V n) μ = Measure.map (Yn n) (P n).toMeasure := hN n measurable_snd
    rw [← hm, Measure.map_apply_of_aemeasurable (hV n) hS.measurableSet]
    rfl
  let g (p : ℝ × ℝ) := p.1 * p.2
  have hg : Continuous g := continuous_fst.mul continuous_snd
  have hd := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := g) hg hUd hVm hV
  convert hd.tendsto using 1
  · funext n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact (hN n hg.measurable).symm
  · congr 1
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    let k (p : ℝ × ℝ) := p.1 * a
    have hk : Continuous k := continuous_fst.mul continuous_const
    rw [show (fun ω => a * X ω) = k ∘ JL by funext ω; exact mul_comm _ _]
    exact (hL hk.measurable).symm
  /- @proof-region region.external.588ada01195df1e5b579004d210ac271 end -/

end

end Statlib.Imported

