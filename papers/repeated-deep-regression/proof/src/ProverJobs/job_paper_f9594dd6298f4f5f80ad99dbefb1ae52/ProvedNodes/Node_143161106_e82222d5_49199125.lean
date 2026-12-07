import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1418987098_4c6d064c_cf533aad
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1617437353_ae1b4218_d3ee69ab
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_2332931932_aacd5f8b_53264da9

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
theorem statopia_math_node_143161106_e82222d5 : ∀ {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α]
    {β : Type*} [MeasurableSpace β]
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ι → Ω → α) (Z : ι → Ω → β)
    (h0 : ∀ p : ι, AEMeasurable (fun ω => (Y p ω, Z p ω)) μ)
    (h1 : iIndepFun (fun p : ι => fun ω => (Y p ω, Z p ω)) μ)
    (h2 : ∀ p : ι, IndepFun (Y p) (Z p) μ),
    IndepFun (fun ω => fun p : ι => Y p ω) (fun ω => fun p : ι => Z p ω) μ := by
  /- @proof-region region.target-node.session.54ecd1944d47c115 begin -/
  intro ι _ α _ β _ Ω _ μ _ Y Z h0 h1 h2
  classical
  have hrep : ∀ p : ι, ∃ g : Ω → α × β, Measurable g ∧ (fun ω => (Y p ω, Z p ω)) =ᵐ[μ] g := h0
  choose g hgmeas hgeq using hrep
  set Y' : ι → Ω → α := fun p ω => (g p ω).1 with hY'def
  set Z' : ι → Ω → β := fun p ω => (g p ω).2 with hZ'def
  have hY'meas : ∀ p : ι, Measurable (Y' p) := fun p => by
    simpa only [hY'def] using (hgmeas p).fst
  have hZ'meas : ∀ p : ι, Measurable (Z' p) := fun p => by
    simpa only [hZ'def] using (hgmeas p).snd
  have hpair1 : ∀ p : ι, (fun ω => (Y' p ω, Z' p ω)) = g p := fun p => by
    funext ω
    simp only [hY'def, hZ'def]
  have hpairEq : ∀ p : ι, (fun ω => (Y p ω, Z p ω)) =ᵐ[μ] (fun ω => (Y' p ω, Z' p ω)) :=
    fun p => by
    rw [hpair1 p]
    exact hgeq p
  have hYae : ∀ p : ι, Y p =ᵐ[μ] Y' p := fun p => by
    filter_upwards [hpairEq p] with ω hω
    exact congrArg Prod.fst hω
  have hZae : ∀ p : ι, Z p =ᵐ[μ] Z' p := fun p => by
    filter_upwards [hpairEq p] with ω hω
    exact congrArg Prod.snd hω
  have h1' : iIndepFun (fun p : ι => fun ω => (Y' p ω, Z' p ω)) μ :=
    (iIndepFun_congr (β := fun _ : ι => α × β) (mβ := fun _ => inferInstance)
      (f := fun p : ι => fun ω => (Y p ω, Z p ω))
      (g := fun p : ι => fun ω => (Y' p ω, Z' p ω)) hpairEq).mp h1
  have h2' : ∀ p : ι, IndepFun (Y' p) (Z' p) μ := fun p =>
    (h2 p).congr (hYae p) (hZae p)
  have hpair2 : ∀ p : ι,
      MeasurableSpace.comap (fun ω => (Y' p ω, Z' p ω)) (inferInstance : MeasurableSpace (α × β))
        = MeasurableSpace.comap (Y' p) (inferInstance : MeasurableSpace α)
          ⊔ MeasurableSpace.comap (Z' p) (inferInstance : MeasurableSpace β) :=
    fun p => MeasurableSpace.comap_prodMk (fun ω => Y' p ω) (fun ω => Z' p ω)
  have hiJoin' : iIndep (fun p : ι =>
      MeasurableSpace.comap (Y' p) (inferInstance : MeasurableSpace α)
        ⊔ MeasurableSpace.comap (Z' p) (inferInstance : MeasurableSpace β)) μ := by
    have hp : iIndep (fun p : ι => MeasurableSpace.comap (fun ω => (Y' p ω, Z' p ω))
        (inferInstance : MeasurableSpace (α × β))) μ := h1'.iIndep
    simpa only [hpair2] using hp
  have hsub' : ∀ p : ι,
      MeasurableSpace.comap (Y' p) (inferInstance : MeasurableSpace α)
        ⊔ MeasurableSpace.comap (Z' p) (inferInstance : MeasurableSpace β)
        ≤ (inferInstance : MeasurableSpace Ω) := fun p =>
    sup_le (measurable_iff_comap_le.mp (hY'meas p)) (measurable_iff_comap_le.mp (hZ'meas p))
  have hind : Indep (⨆ p : ι, MeasurableSpace.comap (Y' p) (inferInstance : MeasurableSpace α))
      (⨆ p : ι, MeasurableSpace.comap (Z' p) (inferInstance : MeasurableSpace β)) μ :=
    statopia_math_node_1617437353_ae1b4218 μ
      (fun p => MeasurableSpace.comap (Y' p) (inferInstance : MeasurableSpace α))
      (fun p => MeasurableSpace.comap (Z' p) (inferInstance : MeasurableSpace β))
      hsub' hiJoin' h2'
  have keyY : MeasurableSpace.comap (fun ω => fun p : ι => Y' p ω)
        (inferInstance : MeasurableSpace (ι → α))
      = ⨆ p : ι, MeasurableSpace.comap (Y' p) (inferInstance : MeasurableSpace α) := by
    change MeasurableSpace.comap (fun ω => fun p : ι => Y' p ω)
        (⨆ p : ι, MeasurableSpace.comap (Function.eval p) (inferInstance : MeasurableSpace α))
      = ⨆ p : ι, MeasurableSpace.comap (Y' p) (inferInstance : MeasurableSpace α)
    rw [MeasurableSpace.comap_iSup]
    exact iSup_congr fun i => MeasurableSpace.comap_comp
  have keyZ : MeasurableSpace.comap (fun ω => fun p : ι => Z' p ω)
        (inferInstance : MeasurableSpace (ι → β))
      = ⨆ p : ι, MeasurableSpace.comap (Z' p) (inferInstance : MeasurableSpace β) := by
    change MeasurableSpace.comap (fun ω => fun p : ι => Z' p ω)
        (⨆ p : ι, MeasurableSpace.comap (Function.eval p) (inferInstance : MeasurableSpace β))
      = ⨆ p : ι, MeasurableSpace.comap (Z' p) (inferInstance : MeasurableSpace β)
    rw [MeasurableSpace.comap_iSup]
    exact iSup_congr fun i => MeasurableSpace.comap_comp
  have hind' : IndepFun (fun ω => fun p : ι => Y' p ω) (fun ω => fun p : ι => Z' p ω) μ := by
    rw [ProbabilityTheory.IndepFun_iff]
    intro t1 t2 ht1 ht2
    rw [keyY] at ht1
    rw [keyZ] at ht2
    simpa using hind t1 t2 ht1 ht2
  exact hind'.congr
    (by
      filter_upwards [Filter.eventually_all.mpr hYae] with ω hω
      exact funext fun p => by rw [hω p])
    (by
      filter_upwards [Filter.eventually_all.mpr hZae] with ω hω
      exact funext fun p => by rw [hω p])




  /- @proof-region region.target-node.session.54ecd1944d47c115 end -/

end
end Statlib.Imported

