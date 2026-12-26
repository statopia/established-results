import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem deleted_path_copy_law_0e2d1985 : ∀ {Ω ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n r : ℕ) (Z : Fin n → Ω → Support r) (G : ΩG → Support r)
    (hZMeas : ∀ j : Fin n, Measurable (Z j)) (hZIndep : iIndepFun Z P)
    (hGMeas : Measurable G) (b : Finset (Fin n)) (i : Fin n) (g sigma : ℝ),
    let mu := Measure.map (Z i) P
    let H : Ω × ΩG → Support r := fun x =>
      g • (∑ j ∈ b.erase i, Z j x.1) + sigma • G x.2
    Measure.map (fun x : Ω × ΩG => (H x, Z i x.1)) (P.prod Q) =
      Measure.map (fun y : (Ω × ΩG) × Support r => (H y.1, y.2)) ((P.prod Q).prod mu) := by
  /- @proof-region region.target-node.session.c33dd897a0d0fd0a begin -/
  intro Ω ΩG _ _ P Q _ _ n r Z G hZMeas hZIndep hGMeas b i g sigma mu H
  let S : Ω → Support r := fun w => ∑ j ∈ b.erase i, Z j w
  let U : Ω → Support r × Support r := fun w => (S w, Z i w)
  let ν := Measure.map S P
  have hS : Measurable S := (b.erase i).measurable_sum (fun j _ => hZMeas j)
  have hU : Measurable U := hS.prodMk (hZMeas i)
  have hI : IndepFun S (Z i) P := by
    have hSum : (∑ j ∈ b.erase i, Z j) = S := by
      funext w
      exact Finset.sum_apply w (b.erase i) Z
    rw [← hSum]
    exact hZIndep.indepFun_finset_sum_of_notMem hZMeas (by simp)
  have hLaw : Measure.map U P = ν.prod mu :=
    (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable (hZMeas i).aemeasurable).mp hI
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hS.aemeasurable
  letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hZMeas i).aemeasurable
  let F : (Support r × ΩG) × Support r → Support r × Support r :=
    fun x => (g • x.1.1 + sigma • G x.1.2, x.2)
  have hF : Measurable F :=
    ((measurable_fst.comp measurable_fst).const_smul g |>.add
      ((hGMeas.comp (measurable_snd.comp measurable_fst)).const_smul sigma)).prodMk measurable_snd
  let D : ((Support r × Support r) × ΩG) → (Support r × ΩG) × Support r :=
    fun x => ((x.1.1, x.2), x.1.2)
  have hD : Measurable D :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hShuffle : Measure.map D ((ν.prod mu).prod Q) = (ν.prod Q).prod mu := by
    let A : (Support r × Support r) × ΩG ≃ᵐ Support r × (Support r × ΩG) :=
      MeasurableEquiv.prodAssoc
    let B : (Support r × ΩG) × Support r ≃ᵐ Support r × (ΩG × Support r) :=
      MeasurableEquiv.prodAssoc
    let C : Support r × (Support r × ΩG) → Support r × (ΩG × Support r) :=
      Prod.map id Prod.swap
    have hSwap : Measurable (Prod.swap : Support r × ΩG → ΩG × Support r) :=
      measurable_snd.prodMk measurable_fst
    have hC : Measurable C := measurable_id.prodMap hSwap
    have hA : MeasurePreserving A ((ν.prod mu).prod Q) (ν.prod (mu.prod Q)) :=
      measurePreserving_prodAssoc ν mu Q
    have hB : MeasurePreserving B ((ν.prod Q).prod mu) (ν.prod (Q.prod mu)) :=
      measurePreserving_prodAssoc ν Q mu
    have hCmap : Measure.map C (ν.prod (mu.prod Q)) = ν.prod (Q.prod mu) := by
      change Measure.map (Prod.map id Prod.swap) (ν.prod (mu.prod Q)) = _
      rw [← Measure.map_prod_map ν (mu.prod Q) measurable_id hSwap,
        Measure.map_id, Measure.prod_swap]
    change Measure.map (B.symm ∘ (C ∘ A)) ((ν.prod mu).prod Q) = _
    rw [← Measure.map_map B.symm.measurable (hC.comp A.measurable),
      ← Measure.map_map hC A.measurable, hA.2, hCmap]
    exact (MeasurePreserving.symm B hB).2
  calc
    _ = Measure.map (F ∘ D) (Measure.map (Prod.map U id) (P.prod Q)) := by
      rw [Measure.map_map (hF.comp hD) (hU.prodMap measurable_id)]
      rfl
    _ = Measure.map (F ∘ D) ((ν.prod mu).prod Q) := by
      rw [← Measure.map_prod_map P Q hU measurable_id, Measure.map_id, hLaw]
    _ = Measure.map F ((ν.prod Q).prod mu) := by
      rw [← Measure.map_map hF hD, hShuffle]
    _ = Measure.map F (Measure.map (Prod.map (Prod.map S id) id) ((P.prod Q).prod mu)) := by
      rw [← Measure.map_prod_map (P.prod Q) mu (hS.prodMap measurable_id) measurable_id,
        ← Measure.map_prod_map P Q hS measurable_id, Measure.map_id, Measure.map_id]
    _ = _ := by
      rw [Measure.map_map hF ((hS.prodMap measurable_id).prodMap measurable_id)]
      rfl
  /- @proof-region region.target-node.session.c33dd897a0d0fd0a end -/

end

end Statlib.Imported

