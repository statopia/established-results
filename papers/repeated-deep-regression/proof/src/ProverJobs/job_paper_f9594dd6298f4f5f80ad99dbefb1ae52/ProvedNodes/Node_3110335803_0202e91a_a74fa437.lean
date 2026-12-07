import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_1956770211_9175275d_2cc4624f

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
theorem statopia_math_node_3110335803_0202e91a : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ)
    (hf : ∀ p : ι, Measurable (fun ω => f p ω))
    (hindep : iIndepFun (fun p : ι => fun ω => f p ω) P),
    iIndepFun (fun p : ι => fun z : Ω × Ω => (f p z.1, f p z.2)) (P.prod P) ∧
      (P.prod P).map (fun z : Ω × Ω => fun p : ι => (f p z.1, f p z.2))
        = Measure.pi (fun p : ι => (P.map (f p)).prod (P.map (f p))) := by
  /- @proof-region region.target-node.session.c68bee4673d07776 begin -/
  intro ι _ Ω _ P _ f hf hindep
  have hpair_meas : ∀ p : ι, Measurable (fun z : Ω × Ω => (f p z.1, f p z.2)) := by
    intro p
    fun_prop
  have hcoord : ∀ p : ι, Measure.map (fun z : Ω × Ω => (f p z.1, f p z.2)) (P.prod P)
      = (Measure.map (f p) P).prod (Measure.map (f p) P) := by
    intro p
    simpa only [Prod.map] using (Measure.map_prod_map P P (hf p) (hf p)).symm
  have hν : ∀ p : ι, IsProbabilityMeasure (Measure.map (f p) P) :=
    fun p => ⟨by rw [Measure.map_apply (hf p) MeasurableSet.univ]; simp⟩
  have hmapB : Measure.map (fun z : Ω × Ω => fun p => (f p z.1, f p z.2)) (P.prod P)
      = Measure.pi (fun p => (Measure.map (f p) P).prod (Measure.map (f p) P)) := by
    have hc : Measurable (fun u : ι ⊕ ι → ℝ => fun p : ι => (u (Sum.inl p), u (Sum.inr p))) :=
      measurable_pi_iff.mpr (fun p => by fun_prop)
    have hG : Measurable
        (fun z : Ω × Ω => (fun i : ι ⊕ ι => Sum.elim (fun p => f p z.1) (fun p => f p z.2) i)) :=
      measurable_pi_iff.mpr (fun i => by
        cases i with
        | inl p => simpa only [Sum.elim_inl] using (hf p).comp measurable_fst
        | inr p => simpa only [Sum.elim_inr] using (hf p).comp measurable_snd)
    have hGmap : Measure.map
          (fun z : Ω × Ω => (fun i : ι ⊕ ι => Sum.elim (fun p => f p z.1) (fun p => f p z.2) i)) (P.prod P)
        = Measure.pi (Sum.elim (fun p => Measure.map (f p) P) (fun p => Measure.map (f p) P)) := by
      have hHmeas : Measurable (fun ω : Ω => fun p : ι => f p ω) := measurable_pi_iff.mpr hf
      have hHlaw : Measure.map (fun ω : Ω => fun p : ι => f p ω) P
          = Measure.pi (fun p => Measure.map (f p) P) :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun p => (hf p).aemeasurable)).mp hindep
      have hKmeas : Measurable (fun z : Ω × Ω => ((fun p => f p z.1), (fun p => f p z.2))) :=
        Measurable.prodMap hHmeas hHmeas
      have hKlaw : Measure.map (fun z : Ω × Ω => ((fun p => f p z.1), (fun p => f p z.2))) (P.prod P)
          = (Measure.pi (fun p => Measure.map (f p) P)).prod (Measure.pi (fun p => Measure.map (f p) P)) := by
        have h := Measure.map_prod_map P P hHmeas hHmeas
        rw [hHlaw] at h
        simpa only [Prod.map] using h.symm
      have hspmeas : Measurable (fun u : (ι → ℝ) × (ι → ℝ) => (fun i : ι ⊕ ι => Sum.elim u.1 u.2 i)) :=
        measurable_pi_iff.mpr (fun i => by
          cases i with
          | inl p => simp only [Sum.elim_inl]; fun_prop
          | inr p => simp only [Sum.elim_inr]; fun_prop)
      have hsp : Measure.map (fun u : (ι → ℝ) × (ι → ℝ) => (fun i : ι ⊕ ι => Sum.elim u.1 u.2 i))
          ((Measure.pi (fun p => Measure.map (f p) P)).prod (Measure.pi (fun p => Measure.map (f p) P)))
          = Measure.pi (Sum.elim (fun p => Measure.map (f p) P) (fun p => Measure.map (f p) P)) := by
        haveI : ∀ i : ι ⊕ ι, SigmaFinite (Sum.elim (fun p => Measure.map (f p) P) (fun p => Measure.map (f p) P) i) := by
          intro i
          cases i with
          | inl p =>
            haveI : IsProbabilityMeasure (Measure.map (f p) P) := hν p
            show SigmaFinite (Measure.map (f p) P)
            infer_instance
          | inr p =>
            haveI : IsProbabilityMeasure (Measure.map (f p) P) := hν p
            show SigmaFinite (Measure.map (f p) P)
            infer_instance
        have h := (measurePreserving_sumPiEquivProdPi_symm
          (X := fun _ : ι ⊕ ι => ℝ)
          (Sum.elim (fun p => Measure.map (f p) P) (fun p => Measure.map (f p) P))).map_eq
        simpa only [Sum.elim_inl, Sum.elim_inr] using h
      rw [show (fun z : Ω × Ω => (fun i : ι ⊕ ι => Sum.elim (fun p => f p z.1) (fun p => f p z.2) i))
            = (fun u : (ι → ℝ) × (ι → ℝ) => (fun i : ι ⊕ ι => Sum.elim u.1 u.2 i))
              ∘ (fun z : Ω × Ω => ((fun p => f p z.1), (fun p => f p z.2))) from rfl]
      rw [← Measure.map_map hspmeas hKmeas, hKlaw, hsp]
    have hcomp : (fun z : Ω × Ω => fun p => (f p z.1, f p z.2)) =
        (fun u : ι ⊕ ι → ℝ => fun p : ι => (u (Sum.inl p), u (Sum.inr p))) ∘
          (fun z : Ω × Ω => (fun i : ι ⊕ ι => Sum.elim (fun p => f p z.1) (fun p => f p z.2) i)) := by
      funext z p
      simp
    rw [hcomp, ← Measure.map_map hc hG, hGmap]
    exact statopia_math_node_1956770211_9175275d ι (fun p => Measure.map (f p) P) hν
  refine ⟨?_, hmapB⟩
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun p => (hpair_meas p).aemeasurable)).mpr ?_
  rw [hmapB]
  simp only [hcoord]
  /- @proof-region region.target-node.session.c68bee4673d07776 end -/

end
end Statlib.Imported

