import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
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
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3009055916_2b9d53bd : ∀ {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → X) (B : Ω → Y)
    (hA : Measurable A) (hB : Measurable B)
    (hind : IndepFun A B P)
    (H : X → Y → ℝ) (hH : Measurable (fun p : X × Y => H p.1 p.2))
    (hb : ∃ C : ℝ, ∀ ω ω' : Ω, |H (A ω) (B ω')| ≤ C),
    ∫ ω, H (A ω) (B ω) ∂P = ∫ ω, (∫ ω', H (A ω) (B ω') ∂P) ∂P := by
  /- @proof-region region.target-node.session.f61024f09629c3e7 begin -/
  intro Ω X Y _ _ _ P _ A B hA hB hind H hH hb
  obtain ⟨C, hC⟩ := hb
  have hpair : Measurable fun ω => (A ω, B ω) := hA.prodMk hB
  have hAB : Measurable fun p : Ω × Ω => (A p.1, B p.2) :=
    (hA.comp measurable_fst).prodMk (hB.comp measurable_snd)
  have hprod : Measure.map (fun ω => (A ω, B ω)) P
      = (Measure.map A P).prod (Measure.map B P) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).mp hind
  have hmap : (Measure.map A P).prod (Measure.map B P)
      = Measure.map (fun p : Ω × Ω => (A p.1, B p.2)) (P.prod P) := by
    simpa using Measure.map_prod_map P P hA hB
  have hfm : AEStronglyMeasurable (fun p : Ω × Ω => H (A p.1) (B p.2)) (P.prod P) :=
    (hH.comp hAB).aestronglyMeasurable
  have hint : Integrable (fun p : Ω × Ω => H (A p.1) (B p.2)) (P.prod P) :=
    Integrable.of_bound hfm C (Filter.Eventually.of_forall fun p => by
      simpa using hC p.1 p.2)
  have key1 : ∫ ω, H (A ω) (B ω) ∂P
      = ∫ z : X × Y, H z.1 z.2 ∂((Measure.map A P).prod (Measure.map B P)) := by
    rw [← hprod]
    exact (integral_map (μ := P) (φ := fun ω => (A ω, B ω))
      (f := fun z : X × Y => H z.1 z.2) hpair.aemeasurable
      hH.stronglyMeasurable.aestronglyMeasurable).symm
  have key2 : ∫ z : X × Y, H z.1 z.2 ∂((Measure.map A P).prod (Measure.map B P))
      = ∫ p : Ω × Ω, H (A p.1) (B p.2) ∂(P.prod P) := by
    rw [hmap]
    exact integral_map (μ := P.prod P) (φ := fun p : Ω × Ω => (A p.1, B p.2))
      (f := fun z : X × Y => H z.1 z.2) hAB.aemeasurable
      hH.stronglyMeasurable.aestronglyMeasurable
  have key3 : ∫ p : Ω × Ω, H (A p.1) (B p.2) ∂(P.prod P)
      = ∫ ω, (∫ ω', H (A ω) (B ω') ∂P) ∂P :=
    integral_prod (fun p : Ω × Ω => H (A p.1) (B p.2)) hint
  exact key1.trans (key2.trans key3)
  /- @proof-region region.target-node.session.f61024f09629c3e7 end -/

end
end Statlib.Imported

