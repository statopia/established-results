import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_201262148_99113c52_a0e5f92f
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_555403360_8ea85f86_61722d98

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
theorem statopia_math_node_3609712553_7674ebda : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Type*} [Fintype J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (a : Ω → ι → ℝ) (c : Ω → ι → J → ℝ)
    (ha0 : ∀ p : ι, Measurable (fun ω => a ω p))
    (ha4 : ∀ p : ι, ∀ ω, |a ω p| ≤ M)
    (ha5 : ∀ p : ι, ∀ j : J, Measurable (fun ω => c ω p j))
    (ha6 : ∀ p : ι, ∀ j : J, ∀ ω, |c ω p j| ≤ K),
    ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool,
          Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι,
              repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|)) ∂P
      ≤ M * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool,
          Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι,
              repeatedMeasuresRademacherSign (σ p) * c ω p j|)) ∂P := by
  /- @proof-region region.target-node.session.62613cb35bc349ae begin -/
  intro ι _ _ J _ _ Ω _ P _ M K hM hK a c ha0 ha4 ha5 ha6
  set G : Ω → ℝ := fun ω => (Fintype.card (ι → Bool) : ℝ)⁻¹ *
    ∑ σ : ι → Bool, Finset.univ.sup' Finset.univ_nonempty
      (fun j : J => |∑ p : ι,
        repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|) with hG
  set H : Ω → ℝ := fun ω => (Fintype.card (ι → Bool) : ℝ)⁻¹ *
    ∑ σ : ι → Bool, Finset.univ.sup' Finset.univ_nonempty
      (fun j : J => |∑ p : ι,
        repeatedMeasuresRademacherSign (σ p) * c ω p j|) with hH
  have hpt : ∀ ω, G ω ≤ M * H ω := by
    intro ω
    have hle := statopia_math_node_555403360_8ea85f86 M hM (fun p : ι => a ω p)
      (fun p : ι => ha4 p ω) (fun p : ι => fun j : J => c ω p j)
    have hinv : (0 : ℝ) ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    simp only [hG, hH]
    refine le_trans (mul_le_mul_of_nonneg_left hle hinv) (le_of_eq ?_)
    ring
  have hGmeas : Measurable G := by
    rw [hG]
    measurability
  have hHmeas : Measurable H := by
    rw [hH]
    measurability
  have hsign : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = 1 := by
    intro b
    cases b <;> simp [repeatedMeasuresRademacherSign]
  have key : ∀ (B : ℝ), 0 ≤ B → ∀ (f : Ω → ι → J → ℝ),
      (∀ (p : ι) (j : J) (ω : Ω), |f ω p j| ≤ B) →
      ∀ ω : Ω, ‖(Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool, Finset.univ.sup' Finset.univ_nonempty
          (fun j : J => |∑ p : ι,
            repeatedMeasuresRademacherSign (σ p) * f ω p j|)‖
        ≤ (Fintype.card ι : ℝ) * B := by
    intro B hB f hf ω
    set S : ℝ := ∑ σ : ι → Bool, Finset.univ.sup' Finset.univ_nonempty
          (fun j : J => |∑ p : ι,
            repeatedMeasuresRademacherSign (σ p) * f ω p j|) with hS
    have hinner : ∀ (σ : ι → Bool) (j : J),
        |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * f ω p j|
          ≤ (Fintype.card ι : ℝ) * B := by
      intro σ j
      calc |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * f ω p j|
          ≤ ∑ p : ι, |repeatedMeasuresRademacherSign (σ p) * f ω p j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p : ι, |f ω p j| := by
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [abs_mul, hsign (σ p), one_mul]
        _ ≤ ∑ p : ι, B := Finset.sum_le_sum (fun p _ => hf p j ω)
        _ = (Fintype.card ι : ℝ) * B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsup : ∀ σ : ι → Bool,
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * f ω p j|)
          ≤ (Fintype.card ι : ℝ) * B := by
      intro σ
      rw [Finset.sup'_le_iff]
      intro j _
      exact hinner σ j
    have hsupnn : ∀ σ : ι → Bool,
        (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * f ω p j|) := by
      intro σ
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * f ω p j|)
          (Finset.mem_univ (Classical.arbitrary J)))
    have hSnn : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg (fun σ _ => hsupnn σ)
    have hSle : S ≤ (Fintype.card (ι → Bool) : ℝ) * ((Fintype.card ι : ℝ) * B) := by
      rw [hS]
      calc (∑ σ : ι → Bool, Finset.univ.sup' Finset.univ_nonempty
              (fun j : J => |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * f ω p j|))
          ≤ ∑ σ : ι → Bool, ((Fintype.card ι : ℝ) * B) :=
            Finset.sum_le_sum (fun σ _ => hsup σ)
        _ = (Fintype.card (ι → Bool) : ℝ) * ((Fintype.card ι : ℝ) * B) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hinvnn : (0 : ℝ) ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hcard : ((Fintype.card (ι → Bool) : ℝ)) ≠ 0 := by
      have hpos : (0 : ℕ) < Fintype.card (ι → Bool) :=
        Fintype.card_pos_iff.mpr ⟨fun _ => true⟩
      have hpos' : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by exact_mod_cast hpos
      exact ne_of_gt hpos'
    have h1 : ‖(Fintype.card (ι → Bool) : ℝ)⁻¹ * S‖
        = (Fintype.card (ι → Bool) : ℝ)⁻¹ * S := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hinvnn hSnn)]
    rw [h1]
    calc (Fintype.card (ι → Bool) : ℝ)⁻¹ * S
        ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ((Fintype.card (ι → Bool) : ℝ) * ((Fintype.card ι : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left hSle hinvnn
      _ = (Fintype.card ι : ℝ) * B := by
          rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  have hGint : Integrable G P := by
    refine Integrable.of_bound hGmeas.aestronglyMeasurable ((Fintype.card ι : ℝ) * (M * K)) ?_
    exact Filter.Eventually.of_forall (fun ω => by
      simp only [hG, mul_assoc]
      exact key (M * K) (mul_nonneg hM hK) (fun (ω : Ω) (p : ι) (j : J) => a ω p * c ω p j)
        (fun p j ω => by
          rw [abs_mul]
          exact mul_le_mul (ha4 p ω) (ha6 p j ω) (abs_nonneg _) hM) ω)
  have hHint : Integrable (fun ω => M * H ω) P := by
    have hH2 : Integrable H P := by
      refine Integrable.of_bound hHmeas.aestronglyMeasurable ((Fintype.card ι : ℝ) * K) ?_
      exact Filter.Eventually.of_forall (fun ω => by
        simp only [hH]
        exact key K hK (fun (ω : Ω) (p : ι) (j : J) => c ω p j) (fun p j ω => ha6 p j ω) ω)
    exact hH2.const_mul M
  calc ∫ ω, G ω ∂P
      ≤ ∫ ω, M * H ω ∂P := integral_mono hGint hHint hpt
    _ = M * ∫ ω, H ω ∂P := integral_const_mul M H
  /- @proof-region region.target-node.session.62613cb35bc349ae end -/

end
end Statlib.Imported

