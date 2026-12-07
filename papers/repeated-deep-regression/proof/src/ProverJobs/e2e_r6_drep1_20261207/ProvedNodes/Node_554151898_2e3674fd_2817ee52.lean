import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1028807887_e9c1174b_63be8a85
import ProverJobs.e2e_r6_drep1_20261207.ExternalNodes.Node_6969372125f7458d8aaa

namespace PaperProofTasks.e2e_r6_drep1_20261207


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_554151898_2e3674fd : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    [TopologicalSpace 𝒳] {Ωp : Type*} [MeasurableSpace Ωp] {n m : ℕ}
    (μ : Measure Ωp) (Px : Measure 𝒳) (b2 b3 : ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε : Ωp → Fin n → Fin m → ℝ) (Y : Ωp → Fin n → Fin m → ℝ) (f0 : 𝒳 → ℝ)
    (hmodel : Statlib.Imported.RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0),
    PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.RepeatedMeasurementsModel
      μ Px b2 b3 X U ε Y f0 := by
  /- @proof-region region.target-node.session.e08f48543ad9d41e begin -/
  intro 𝒳 _ _ Ωp _ n m μ Px b2 b3 X U ε Y f0 hmodel
  obtain ⟨hYeq, hYmeas, hXmeas, hUint, hUzero, hUiIndep, hUlaw, hUcont, hUjoint,
    hUslice, hUprodInt, hUcross, hXIndep, hXlaw, hb2, hUXmeas, hUXint, hUXle, hUXzero,
    hepsIndep, hepsMeas, hepsInt, hepsZero, hb3, hepsExpInt, hepsExpLe, hepsZero',
    hblocks⟩ := hmodel
  have hIndepNoise :
      Indep
        (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.designBlock X)
        (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseBlock ε) μ :=
    iIndep.indep hblocks (show (0 : Fin 3) ≠ 1 by decide)
  have hIndepProcess :
      Indep
        (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.designBlock X)
        (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.processBlock U) μ :=
    iIndep.indep hblocks (show (0 : Fin 3) ≠ 2 by decide)
  have hIndepNoiseProcess :
      Indep
        (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseBlock ε)
        (PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.processBlock U) μ :=
    iIndep.indep hblocks (show (1 : Fin 3) ≠ 2 by decide)
  have hN : ∀ i : Fin n,
      MeasurableSpace.comap (fun ω => fun j : Fin m => ε ω i j)
          (inferInstance : MeasurableSpace (Fin m → ℝ)) ≤
        PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseBlock ε := by
    intro i
    have harr : Measurable[
        PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseBlock ε]
        (fun ω => fun p : Fin n × Fin m => ε ω p.1 p.2) :=
      measurable_iff_comap_le.mpr le_rfl
    have hproj : Measurable (fun a : Fin n × Fin m → ℝ => fun j : Fin m => a (i, j)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (i, j)
    exact measurable_iff_comap_le.mp (hproj.comp harr)
  have hP : ∀ i : Fin n,
      MeasurableSpace.comap (fun ω => fun x : 𝒳 => U ω i x)
          (inferInstance : MeasurableSpace (𝒳 → ℝ)) ≤
        PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.processBlock U := by
    intro i
    have harr : Measurable[
        PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.processBlock U]
        (fun ω => fun i : Fin n => fun x : 𝒳 => U ω i x) :=
      measurable_iff_comap_le.mpr le_rfl
    have hproj : Measurable (fun a : Fin n → 𝒳 → ℝ => a i) := measurable_pi_apply i
    exact measurable_iff_comap_le.mp (hproj.comp harr)
  have hD : ∀ i : Fin n,
      Measurable (fun ω => ((fun j : Fin m => ε ω i j), (fun x : 𝒳 => U ω i x))) := by
    intro i
    have hεrow : Measurable (fun ω => fun j : Fin m => ε ω i j) :=
      measurable_pi_lambda _ fun j => hepsMeas i j
    have hUrow : Measurable (fun ω => fun x : 𝒳 => U ω i x) :=
      measurable_pi_lambda _ fun x =>
        (hUjoint i).comp (show Measurable (fun ω : Ωp => (ω, x)) from measurable_prodMk_right)
    exact Measurable.prodMk hεrow hUrow
  have hCoupled :
      iIndepFun (fun i ω => ((fun j => ε ω i j), (fun x => U ω i x))) μ :=
    statopia_math_node_1028807887_e9c1174b μ ε U hepsIndep hUiIndep
      ⟨PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.noiseBlock ε,
       PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.processBlock U,
       hN, hP, hIndepNoiseProcess⟩ hD
  unfold PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.RepeatedMeasurementsModel
  exact ⟨hYeq, hYmeas, hXmeas, hepsMeas, hUcont, hUint, hUzero, hUiIndep, hUlaw,
    hXIndep, hXlaw, hIndepProcess, hIndepNoise, hCoupled, hepsIndep, hepsInt, hepsZero,
    hb3, hepsExpInt, hepsExpLe, hepsZero', hb2, hUXmeas, hUXint, hUXle, hUXzero⟩
  /- @proof-region region.target-node.session.e08f48543ad9d41e end -/

end

end Statlib.Imported

