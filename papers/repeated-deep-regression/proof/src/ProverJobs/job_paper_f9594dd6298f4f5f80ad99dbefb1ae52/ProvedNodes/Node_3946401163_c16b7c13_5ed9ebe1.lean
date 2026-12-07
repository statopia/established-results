import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3110335803_0202e91a_a74fa437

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
theorem statopia_math_node_3946401163_c16b7c13 : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : ι → Ω → ℝ)
    (hf : ∀ p : ι, Measurable (fun ω => f p ω))
    (hindep : iIndepFun (fun p : ι => fun ω => f p ω) P)
    (G : (ι → ℝ) → ℝ) (hG : Measurable G)
    (hb : ∃ C : ℝ, ∀ (σ : ι → Bool) (z : Ω × Ω),
      |G (fun p => repeatedMeasuresRademacherSign (σ p) * (f p z.1 - f p z.2))| ≤ C),
    ∀ σ : ι → Bool,
      ∫ ω, ∫ ω', G (fun p => f p ω - f p ω') ∂P ∂P
        = ∫ ω, ∫ ω',
            G (fun p => repeatedMeasuresRademacherSign (σ p) * (f p ω - f p ω')) ∂P ∂P := by
  /- @proof-region region.target-node.session.4a4522551a7390ed begin -/
  intro ι _ _ Ω _ P _ f hf hindep G hG hb σ
  obtain ⟨C, hC⟩ := hb
  have hchild := statopia_math_node_3110335803_0202e91a P f hf hindep
  let Pair : Ω × Ω → (ι → ℝ × ℝ) := fun z => fun p => (f p z.1, f p z.2)
  let sub : (ι → ℝ × ℝ) → (ι → ℝ) := fun w p => (w p).1 - (w p).2
  let subR : (ι → ℝ × ℝ) → (ι → ℝ) := fun w p => repeatedMeasuresRademacherSign (σ p) * ((w p).1 - (w p).2)
  let θ : (ι → ℝ × ℝ) → (ι → ℝ × ℝ) := fun w p => if σ p then w p else Prod.swap (w p)
  let Λ : Measure (ι → ℝ × ℝ) := Measure.pi (fun p => (P.map (f p)).prod (P.map (f p)))
  have hLaw : (P.prod P).map Pair = Λ := hchild.2
  have hPair_meas : Measurable Pair := by
    apply measurable_pi_iff.mpr
    intro p
    have hfp : Measurable (f p) := hf p
    measurability
  have hsub_meas : Measurable sub := by
    apply measurable_pi_iff.mpr
    intro p
    exact (measurable_fst.comp (measurable_pi_apply p)).sub (measurable_snd.comp (measurable_pi_apply p))
  have hsubR_meas : Measurable subR := by
    apply measurable_pi_iff.mpr
    intro p
    exact measurable_const.mul ((measurable_fst.comp (measurable_pi_apply p)).sub (measurable_snd.comp (measurable_pi_apply p)))
  have hθ_meas : Measurable θ := by
    apply measurable_pi_iff.mpr
    intro p
    show Measurable (fun w : ι → ℝ × ℝ => if σ p then w p else Prod.swap (w p))
    split_ifs <;> measurability
  have hA : ∫ z, G (fun p => f p z.1 - f p z.2) ∂(P.prod P) = ∫ w, G (sub w) ∂Λ := by
    have e : ∫ w, G (sub w) ∂((P.prod P).map Pair) = ∫ z, G (sub (Pair z)) ∂(P.prod P) :=
      MeasureTheory.integral_map (φ := Pair) (f := fun w => G (sub w)) hPair_meas.aemeasurable ((hG.comp hsub_meas).aestronglyMeasurable)
    rw [← hLaw, e]
  have hsubθ : ∀ w, sub (θ w) = subR w := by
    intro w; funext p
    simp only [sub, subR, θ]
    cases σ p <;> simp [repeatedMeasuresRademacherSign, Prod.swap] <;> ring
  have hθpres : Measure.map θ Λ = Λ := by
    have hg : ∀ i, Measurable (fun x : ℝ × ℝ => if σ i then x else Prod.swap x) := by
      intro i
      by_cases h : σ i = true
      · have hthis : (fun x : ℝ × ℝ => if σ i then x else Prod.swap x) = id := by
          funext x; simp [if_pos h]
        rw [hthis]; exact measurable_id
      · have hthis : (fun x : ℝ × ℝ => if σ i then x else Prod.swap x) = Prod.swap := by
          funext x; simp only [if_neg h]
        rw [hthis]; exact measurable_swap
    have hfactor : ∀ i, Measure.map (fun x : ℝ × ℝ => if σ i then x else Prod.swap x) ((P.map (f i)).prod (P.map (f i))) = (P.map (f i)).prod (P.map (f i)) := by
      intro i
      by_cases h : σ i = true
      · have hthis : (fun x : ℝ × ℝ => if σ i then x else Prod.swap x) = id := by
          funext x; simp [if_pos h]
        rw [hthis, Measure.map_id]
      · have hthis : (fun x : ℝ × ℝ => if σ i then x else Prod.swap x) = Prod.swap := by
          funext x; simp only [if_neg h]
        rw [hthis, Measure.prod_swap]
    have hmap := Measure.pi_map_pi (μ := fun p => (P.map (f p)).prod (P.map (f p))) (f := fun i x => if σ i then x else Prod.swap x) (fun i => (hg i).aemeasurable)
    rw [show (fun x i => (fun y : ℝ × ℝ => if σ i then y else Prod.swap y) (x i)) = θ from by funext x i; rfl] at hmap
    rw [hmap]
    exact congrArg Measure.pi (funext hfactor)
  have hB : ∫ w, G (sub w) ∂Λ = ∫ w, G (subR w) ∂Λ := by
    have e : ∫ w, G (sub w) ∂(Measure.map θ Λ) = ∫ w, G (sub (θ w)) ∂Λ :=
      MeasureTheory.integral_map (φ := θ) (f := fun w => G (sub w)) hθ_meas.aemeasurable ((hG.comp hsub_meas).aestronglyMeasurable)
    rw [hθpres] at e
    rw [e]
    apply integral_congr_ae
    filter_upwards with w
    rw [hsubθ w]
  have hC' : ∫ w, G (subR w) ∂Λ = ∫ z, G (fun p => repeatedMeasuresRademacherSign (σ p) * (f p z.1 - f p z.2)) ∂(P.prod P) := by
    have e : ∫ w, G (subR w) ∂((P.prod P).map Pair) = ∫ z, G (subR (Pair z)) ∂(P.prod P) :=
      MeasureTheory.integral_map (φ := Pair) (f := fun w => G (subR w)) hPair_meas.aemeasurable ((hG.comp hsubR_meas).aestronglyMeasurable)
    rw [← hLaw, e]
  have hcentral : ∫ z, G (fun p => f p z.1 - f p z.2) ∂(P.prod P) = ∫ z, G (fun p => repeatedMeasuresRademacherSign (σ p) * (f p z.1 - f p z.2)) ∂(P.prod P) :=
    hA.trans (hB.trans hC')
  have hDfun_meas : Measurable (fun z : Ω × Ω => fun p : ι => f p z.1 - f p z.2) := by
    apply measurable_pi_iff.mpr
    intro p
    have hfp : Measurable (f p) := hf p
    measurability
  have hboundD : ∀ z : Ω × Ω, |G (fun p => f p z.1 - f p z.2)| ≤ C := by
    intro z
    have h := hC (fun _ => true) z
    simpa [repeatedMeasuresRademacherSign] using h
  have hD_int : Integrable (fun z => G (fun p => f p z.1 - f p z.2)) (P.prod P) := by
    refine Integrable.of_bound (C := C) ?_ ?_
    · exact (hG.comp hDfun_meas).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs]
      exact hboundD z
  have hSfun_meas : Measurable (fun z : Ω × Ω => fun p : ι => repeatedMeasuresRademacherSign (σ p) * (f p z.1 - f p z.2)) := by
    apply measurable_pi_iff.mpr
    intro p
    have hfp : Measurable (f p) := hf p
    measurability
  have hS_int : Integrable (fun z => G (fun p => repeatedMeasuresRademacherSign (σ p) * (f p z.1 - f p z.2))) (P.prod P) := by
    refine Integrable.of_bound (C := C) ?_ ?_
    · exact (hG.comp hSfun_meas).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_eq_abs]
      exact hC σ z
  have eD := MeasureTheory.integral_prod (μ := P) (ν := P) (fun z => G (fun p => f p z.1 - f p z.2)) hD_int
  have eS := MeasureTheory.integral_prod (μ := P) (ν := P) (fun z => G (fun p => repeatedMeasuresRademacherSign (σ p) * (f p z.1 - f p z.2))) hS_int
  exact eD.symm.trans (hcentral.trans eS)
  /- @proof-region region.target-node.session.4a4522551a7390ed end -/

end
end Statlib.Imported

