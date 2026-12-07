import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_201262148_99113c52_a0e5f92f
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3609712553_7674ebda_522f3ccb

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
theorem statopia_math_node_1418987098_4c6d064c : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Type*} [Fintype J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (a : Ω → ι → ℝ) (c : Ω → ι → J → ℝ)
    (ha0 : ∀ p : ι, Measurable (fun ω => a ω p))
    (ha1 : iIndepFun (fun p : ι => fun ω => a ω p) P)
    (ha2 : IndepFun (fun ω => fun p : ι => a ω p)
      (fun ω => fun p : ι => fun j : J => c ω p j) P)
    (ha3 : ∀ p : ι, ∫ ω, a ω p ∂P = 0)
    (ha4 : ∀ p : ι, ∀ ω, |a ω p| ≤ M)
    (ha5 : ∀ p : ι, ∀ j : J, Measurable (fun ω => c ω p j))
    (ha6 : ∀ p : ι, ∀ j : J, ∀ ω, |c ω p j| ≤ K),
    ∫ ω, (Finset.univ.sup' (Finset.univ_nonempty (α := J))
        (fun j : J => |∑ p : ι, a ω p * c ω p j|)) ∂P
      ≤ 4 * M * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|)) ∂P := by
  /- @proof-region region.target-node.session.530bc00b97cb183d begin -/
  intro ι _ _ J _ _ Ω _ P _ M K hM hK a c ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hsup : ∀ g : J → ℝ,
      Finset.univ.sup' (Finset.univ_nonempty (α := J)) g = ⨆ j : J, g j := by
    intro g
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j _
      exact le_ciSup (Set.finite_range g).bddAbove j
    · exact ciSup_le (fun j => Finset.le_sup' (f := g) (Finset.mem_univ j))
  have hA_ci : ∫ ω, (⨆ j : J, |∑ p : ι, a ω p * c ω p j|) ∂P
      ≤ 2 * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, ⨆ j : J,
            |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|) ∂P :=
    statopia_math_node_201262148_99113c52 P M K hM hK a c ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hL : (∫ ω, (Finset.univ.sup' (Finset.univ_nonempty (α := J))
          (fun j : J => |∑ p : ι, a ω p * c ω p j|)) ∂P)
      = ∫ ω, (⨆ j : J, |∑ p : ι, a ω p * c ω p j|) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall (fun ω => hsup _))
  have hR : (∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|)) ∂P)
      = ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, ⨆ j : J,
            |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall (fun ω =>
      congrArg (fun t => (Fintype.card (ι → Bool) : ℝ)⁻¹ * t)
        (Finset.sum_congr rfl (fun σ _ => hsup _))))
  have hA :
      ∫ ω, (Finset.univ.sup' (Finset.univ_nonempty (α := J))
          (fun j : J => |∑ p : ι, a ω p * c ω p j|)) ∂P
        ≤ 2 * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
              (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|)) ∂P := by
    rw [hL, hR]
    exact hA_ci
  have hB :
      ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|)) ∂P
        ≤ M * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
              (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|)) ∂P :=
    statopia_math_node_3609712553_7674ebda P M K hM hK a c ha0 ha4 ha5 ha6
  have hHnn : (0 : ℝ) ≤ ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
      ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
        (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|)) ∂P := by
    refine integral_nonneg ?_
    intro ω
    refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg ?_)
    intro σ _
    have hle : |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p (Classical.arbitrary J)|
        ≤ Finset.univ.sup' (Finset.univ_nonempty (α := J))
          (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|) :=
      Finset.le_sup' (f := fun j : J =>
        |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|) (Finset.mem_univ (Classical.arbitrary J))
    exact le_trans (abs_nonneg _) hle
  calc (∫ ω, (Finset.univ.sup' (Finset.univ_nonempty (α := J))
        (fun j : J => |∑ p : ι, a ω p * c ω p j|)) ∂P)
      ≤ (2 * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|)) ∂P) := hA
    _ ≤ (2 * (M * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|)) ∂P)) := by
        exact mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = (2 * M * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|)) ∂P) := by
        ring
    _ ≤ (4 * M * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * c ω p j|)) ∂P) := by
        refine mul_le_mul_of_nonneg_right ?_ hHnn
        linarith
  /- @proof-region region.target-node.session.530bc00b97cb183d end -/

end
end Statlib.Imported

