import Lean
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Vocabulary
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Base

namespace PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison
open FrozenComparison

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison

set_option autoImplicit false in
theorem frozen_law_representation_48b6de38 : ∀ {X : Type*} [MeasurableSpace X]
    (P0 Q : ProbabilityMeasure X) (part : PositivePartition (P0 : Measure X)),
    IsProbabilityMeasure (frozenLaw part (Q : Measure X)) ∧
      (∀ j : Fin part.size,
        frozenLaw part (Q : Measure X) (cell part j) = (Q : Measure X) (cell part j)) ∧
      (∀ (mu : Measure X) (p0 : X → ℝ),
        FrozenComparison.HasDensity (P0 : Measure X) mu p0 →
          FrozenComparison.HasDensity (frozenLaw part (Q : Measure X)) mu
            (frozenDensity part (Q : Measure X) p0)) := by
  /- @proof-region region.target-node.session.a764cf273bf15c93 begin -/
  intro X _ P0 Q part
  have hm (j : Fin part.size) : MeasurableSet (cell part j) :=
    (MeasurableSet.singleton j).preimage part.measurable_label
  have hzero (j : Fin part.size) : (P0 : Measure X) (cell part j) ≠ 0 :=
    (ENNReal.toReal_pos_iff.mp (part.positive j)).1.ne'
  have htop (j : Fin part.size) : (P0 : Measure X) (cell part j) ≠ ⊤ :=
    measure_ne_top _ _
  have hd : Pairwise (fun i j : Fin part.size => Disjoint (cell part i) (cell part j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((show part.label x = i from hi).symm.trans (show part.label x = j from hj))
  have hcover : (⋃ j, cell part j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨part.label x, rfl⟩
  have happly (s : Set X) : frozenLaw part (Q : Measure X) s =
      ∑ j : Fin part.size, (Q : Measure X) (cell part j) *
        (((P0 : Measure X) (cell part j))⁻¹ * (P0 : Measure X) (cell part j ∩ s)) := by
    unfold frozenLaw
    rw [Measure.finset_sum_apply]
    congr 1
    funext j
    rw [Measure.smul_apply, ProbabilityTheory.cond_apply (hm j)]
    rfl
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · calc
      frozenLaw part (Q : Measure X) Set.univ = ∑ j, (Q : Measure X) (cell part j) := by
        simp only [happly, Set.inter_univ, ENNReal.inv_mul_cancel (hzero _) (htop _), mul_one]
      _ = (Q : Measure X) Set.univ := by
        have h := measure_iUnion (μ := (Q : Measure X)) hd hm
        rw [hcover, tsum_fintype] at h
        exact h.symm
      _ = 1 := by simp
  · intro k
    rw [happly, Finset.sum_eq_single k]
    · simp only [Set.inter_self, ENNReal.inv_mul_cancel (hzero k) (htop k), mul_one]
    · intro j _ hjk
      simp only [Set.disjoint_iff_inter_eq_empty.mp (hd hjk), measure_empty, mul_zero]
    · simp
  · intro mu p0 hp
    rcases hp with ⟨hpmeas, hpnonneg, hP⟩
    let c (j : Fin part.size) : ℝ := (Q : Measure X).real (cell part j) / cellProb part j
    have hc (j : Fin part.size) : 0 ≤ c j :=
      div_nonneg measureReal_nonneg (part.positive j).le
    have hcoeff : Measurable (fun x => c (part.label x)) :=
      (Measurable.of_discrete (f := c)).comp part.measurable_label
    have hcast (j : Fin part.size) : ENNReal.ofReal (c j) =
        (Q : Measure X) (cell part j) * (((P0 : Measure X) (cell part j))⁻¹) := by
      have hpos : 0 < cellProb part j := part.positive j
      dsimp only [c]
      rw [ENNReal.ofReal_div_of_pos hpos, cellProb, measureReal_def, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top (Q : Measure X) (cell part j)),
        ENNReal.ofReal_toReal (htop j), div_eq_mul_inv]
    refine ⟨hcoeff.mul hpmeas, hpnonneg.mono (fun x hx => mul_nonneg (hc (part.label x)) hx), ?_⟩
    apply Measure.ext
    intro s hs
    rw [happly, withDensity_apply _ hs]
    have hscover : (⋃ j, cell part j ∩ s) = s := by
      rw [← Set.iUnion_inter, hcover]
      simp
    have hsdisj : Pairwise (fun i j : Fin part.size =>
        Disjoint (cell part i ∩ s) (cell part j ∩ s)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (hd hij) hx.1 hy.1
    have hsplit := lintegral_iUnion (μ := mu) (fun j => (hm j).inter hs) hsdisj
      (fun x => ENNReal.ofReal (frozenDensity part (Q : Measure X) p0 x))
    rw [hscover, tsum_fintype] at hsplit
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro j _
    have hcell : (P0 : Measure X) (cell part j ∩ s) =
        ∫⁻ x in cell part j ∩ s, ENNReal.ofReal (p0 x) ∂mu := by
      exact (congrArg (fun ν : Measure X => ν (cell part j ∩ s)) hP).trans
        (withDensity_apply _ ((hm j).inter hs))
    calc
      _ = ENNReal.ofReal (c j) * ∫⁻ x in cell part j ∩ s, ENNReal.ofReal (p0 x) ∂mu := by
        rw [hcast j, ← hcell, mul_assoc]
      _ = ∫⁻ x in cell part j ∩ s, ENNReal.ofReal (c j) * ENNReal.ofReal (p0 x) ∂mu :=
        (lintegral_const_mul _ hpmeas.ennreal_ofReal).symm
      _ = _ := by
        apply setLIntegral_congr_fun ((hm j).inter hs)
        intro x hx
        have hlabel : part.label x = j := hx.1
        change ENNReal.ofReal (c j) * ENNReal.ofReal (p0 x) =
          ENNReal.ofReal (c (part.label x) * p0 x)
        rw [hlabel, ENNReal.ofReal_mul (hc j)]
  /- @proof-region region.target-node.session.a764cf273bf15c93 end -/

end
end Statlib.Imported

