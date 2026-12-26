import ProverJobs.job_paper_da08869728d544f2bae0f7bc264e1711.Base

-- External DAG node: ext_model_4 (AXIOM)

namespace PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711

example : Prop := (open MeasureTheory in (open scoped ENNReal Classical in (∀ {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    let logDensity : α → ℝ := fun x : α => Real.log ((P.rnDeriv Q x).toReal)
    let divergence : ℝ≥0∞ :=
      if P.AbsolutelyContinuous Q ∧ Integrable logDensity P then
        ENNReal.ofReal (∫ x : α, logDensity x ∂P)
      else ⊤
    (⨆ B : {s : Set α // MeasurableSet s},
      ENNReal.ofReal |P.real B.val - Q.real B.val|) ≤
      (divergence / (2 : ℝ≥0∞)) ^ ((1 : ℝ) / 2))))
axiom ext_pinsker_s_inequality_103826e3 : (open MeasureTheory in (open scoped ENNReal Classical in (∀ {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    let logDensity : α → ℝ := fun x : α => Real.log ((P.rnDeriv Q x).toReal)
    let divergence : ℝ≥0∞ :=
      if P.AbsolutelyContinuous Q ∧ Integrable logDensity P then
        ENNReal.ofReal (∫ x : α, logDensity x ∂P)
      else ⊤
    (⨆ B : {s : Set α // MeasurableSet s},
      ENNReal.ofReal |P.real B.val - Q.real B.val|) ≤
      (divergence / (2 : ℝ≥0∞)) ^ ((1 : ℝ) / 2))))

end PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711
