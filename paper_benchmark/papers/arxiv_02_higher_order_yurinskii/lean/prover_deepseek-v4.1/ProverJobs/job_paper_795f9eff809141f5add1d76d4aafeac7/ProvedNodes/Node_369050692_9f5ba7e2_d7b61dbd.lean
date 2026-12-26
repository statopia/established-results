import Lean
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Vocabulary
import ProverJobs.job_paper_795f9eff809141f5add1d76d4aafeac7.Base

namespace PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib

set_option autoImplicit false in
theorem product_hermite_square_moment_9f5ba7e2 : ∀ (d : ℕ) (hd : 1 ≤ d) (α : Fin d → ℕ),
    MemLp (multiHermite α) (2 : ℝ≥0∞)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
      ∫ z : Fin d → ℝ, (multiHermite α z) ^ 2
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) = multiFact α := by
  /- @proof-region region.target-node.session.6e28a829fa61d9dd begin -/
  intro d hd α
  have hmain : ∀ n (β : Fin n → ℕ),
      MemLp (multiHermite β) (2 : ℝ≥0∞)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n) ∧
        ∫ z : Fin n → ℝ, (multiHermite β z) ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n) = multiFact β := by
    intro n
    induction n with
    | zero =>
        intro β
        haveI : IsProbabilityMeasure
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi 0) :=
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability_productIntegrationByParts 0
        haveI : IsFiniteMeasure
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi 0) := inferInstance
        have hmem : MemLp (multiHermite β) (2 : ℝ≥0∞)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi 0) := by
          simpa [multiHermite] using
            (MeasureTheory.memLp_const
              (μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi 0)
              (1 : ℝ))
        constructor
        · exact hmem
        · simp [multiHermite, multiFact, Measure.real, measure_univ]
    | succ n ih =>
        intro β
        let r : ℕ := β 0
        let γ : Fin n → ℕ := fun j => β (Fin.succ j)
        haveI : IsProbabilityMeasure
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n) :=
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability_productIntegrationByParts n
        haveI : IsProbabilityMeasure
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi (n + 1)) :=
          Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability_productIntegrationByParts (n + 1)
        have hγ := ih γ
        have hfac : ∀ (a : ℝ) (y : Fin n → ℝ),
            multiHermite β (Fin.cons a y) =
              Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a *
                multiHermite γ y := by
          intro a y
          simp [multiHermite, r, γ, Fin.prod_univ_succ]
        have hHr_mem : MemLp
            (fun x : ℝ => Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x)
            (2 : ℝ≥0∞)
            Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
          simpa [Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval] using
            Statlib.StatFoundation.RandomVariable.Gaussian.memLp_hermite_eval_mul r 0
        have hHr_sq_int : Integrable
            (fun x : ℝ => (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r x) ^ 2)
            Statlib.StatFoundation.RandomVariable.Gaussian.standardReal :=
          (MeasureTheory.memLp_two_iff_integrable_sq hHr_mem.aestronglyMeasurable).mp hHr_mem
        have hG_sq_int : Integrable
            (fun y : Fin n → ℝ => (multiHermite γ y) ^ 2)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n) :=
          (MeasureTheory.memLp_two_iff_integrable_sq hγ.1.aestronglyMeasurable).mp hγ.1
        have hprod_sq_int : Integrable
            (fun z : ℝ × (Fin n → ℝ) =>
              (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r z.1) ^ 2 *
                (multiHermite γ z.2) ^ 2)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) :=
          Integrable.mul_prod hHr_sq_int hG_sq_int
        have hpair_sq_int : Integrable
            (fun z : ℝ × (Fin n → ℝ) =>
              (multiHermite β (Fin.cons z.1 z.2)) ^ 2)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) := by
          convert hprod_sq_int using 1
          ext z
          rw [hfac]
          ring
        constructor
        · have hHr_fst : MemLp
              (fun z : ℝ × (Fin n → ℝ) =>
                Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r z.1)
              (2 : ℝ≥0∞)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) := by
            simpa using hHr_mem.comp_measurePreserving
              (MeasureTheory.measurePreserving_fst
                (μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardReal)
                (ν := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n))
          have hG_snd : MemLp
              (fun z : ℝ × (Fin n → ℝ) => multiHermite γ z.2)
              (2 : ℝ≥0∞)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) := by
            simpa using hγ.1.comp_measurePreserving
              (MeasureTheory.measurePreserving_snd
                (μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardReal)
                (ν := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n))
          have hprod_aesm : AEStronglyMeasurable
              (fun z : ℝ × (Fin n → ℝ) =>
                Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r z.1 *
                  multiHermite γ z.2)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) :=
            hHr_fst.aestronglyMeasurable.mul hG_snd.aestronglyMeasurable
          have hprod_fun_sq_int : Integrable
              (fun z : ℝ × (Fin n → ℝ) =>
                (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r z.1 *
                  multiHermite γ z.2) ^ 2)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) := by
            convert hprod_sq_int using 1
            ext z
            ring
          have hprod_mem : MemLp
              (fun z : ℝ × (Fin n → ℝ) =>
                Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r z.1 *
                  multiHermite γ z.2)
              (2 : ℝ≥0∞)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) :=
            (MeasureTheory.memLp_two_iff_integrable_sq hprod_aesm).mpr hprod_fun_sq_int
          have hcons_mem : MemLp
              (fun z : ℝ × (Fin n → ℝ) => multiHermite β (Fin.cons z.1 z.2))
              (2 : ℝ≥0∞)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) := by
            convert hprod_mem using 1
            ext z
            exact hfac z.1 z.2
          let e := MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (n + 1) => ℝ) 0
          have hmap_symm : Measure.map (⇑e.symm)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardReal.prod
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n)) =
              Statlib.StatFoundation.RandomVariable.Gaussian.standardPi (n + 1) := by
            rw [← Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_piFinSuccAbove n]
            change Measure.map (⇑e.symm) (Measure.map (⇑e)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi (n + 1))) = _
            rw [Measure.map_map e.symm.measurable e.measurable]
            simp
          rw [← hmap_symm]
          refine (MeasurableEquiv.memLp_map_measure_iff e.symm).mpr ?_
          simpa [Function.comp, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv] using hcons_mem
        · have hint_eq :=
            Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_integral_finCons
              (n := n)
              (F := fun z : Fin (n + 1) → ℝ => (multiHermite β z) ^ 2)
              hpair_sq_int
          rw [hint_eq]
          have hinner : ∀ a : ℝ,
              ∫ y : Fin n → ℝ, (multiHermite β (Fin.cons a y)) ^ 2
                  ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi n) =
                multiFact γ *
                  (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a) ^ 2 := by
            intro a
            rw [show (fun y : Fin n → ℝ => (multiHermite β (Fin.cons a y)) ^ 2) =
                (fun y : Fin n → ℝ =>
                  (multiHermite γ y) ^ 2 *
                    (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a) ^ 2) by
              ext y
              rw [hfac]
              ring]
            rw [MeasureTheory.integral_mul_const
              (r := (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a) ^ 2)
              (f := fun y : Fin n → ℝ => (multiHermite γ y) ^ 2)]
            rw [hγ.2]
          simp_rw [hinner]
          rw [show (fun a : ℝ =>
                multiFact γ *
                  (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a) ^ 2) =
              (fun a : ℝ =>
                (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a) ^ 2 *
                  multiFact γ) by
            ext a
            ring]
          rw [MeasureTheory.integral_mul_const (r := multiFact γ)
            (f := fun a : ℝ =>
              (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a) ^ 2)]
          have hint_Hr : ∫ a : ℝ,
              (Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval r a) ^ 2
                ∂Statlib.StatFoundation.RandomVariable.Gaussian.standardReal =
              (Nat.factorial r : ℝ) := by
            simpa [pow_two] using
              Statlib.StatFoundation.RandomVariable.Gaussian.integral_hermite_eval_mul_eq r r
          rw [hint_Hr]
          simp [multiFact, r, γ, Fin.prod_univ_succ]
  exact hmain d α
  /- @proof-region region.target-node.session.6e28a829fa61d9dd end -/

end Statlib.Imported

