import Lean
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Base

namespace PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (h_atomless : ∀ s : Set Ω, MeasurableSet s → 0 < μ s →
      ∃ t : Set Ω, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s)
    (K : ℕ) (hK : 2 ≤ K) (w : Fin K → ℝ)
    (hw : ∀ i : Fin K, w i ∈ Set.Icc (0 : ℝ) 1)
    (hw_sum : ∑ i : Fin K, w i = 1)
    (φ : unitInterval → EReal) (hφ_cont : Continuous φ) (hφ_mono : StrictMono φ)
    (hφ_int : IntegrableOn (Statlib.Imported.averagingGeneratorReal φ) unitInterval volume)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1),
    let couplings := fun b : ℝ => {U : Fin K → Ω → unitInterval |
      ∀ i : Fin K, Measurable (U i) ∧
        Measure.map (fun ω : Ω => (U i ω : ℝ)) μ =
          (ENNReal.ofReal b)⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) b))}
    let stat := fun (U : Fin K → Ω → unitInterval) (ω : Ω) =>
      (Function.invFun φ
        ((∑ i : Fin K, w i * (φ (U i ω)).toReal : ℝ) : EReal) : unitInterval).val
    let q := fun (α : ℝ) (U : Fin K → Ω → unitInterval) =>
      sSup {x : ℝ | μ.real {ω : Ω | stat U ω ≤ x} < α}
    sInf (q ε '' couplings 1) = sInf (q 1 '' couplings ε))))
axiom ExternalRevision_127e04825133495da6295b0634f09e428fa3bf07e31062902147f5869c941875.citation : (open MeasureTheory in (open scoped BigOperators in (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (h_atomless : ∀ s : Set Ω, MeasurableSet s → 0 < μ s →
      ∃ t : Set Ω, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s)
    (K : ℕ) (hK : 2 ≤ K) (w : Fin K → ℝ)
    (hw : ∀ i : Fin K, w i ∈ Set.Icc (0 : ℝ) 1)
    (hw_sum : ∑ i : Fin K, w i = 1)
    (φ : unitInterval → EReal) (hφ_cont : Continuous φ) (hφ_mono : StrictMono φ)
    (hφ_int : IntegrableOn (Statlib.Imported.averagingGeneratorReal φ) unitInterval volume)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < 1),
    let couplings := fun b : ℝ => {U : Fin K → Ω → unitInterval |
      ∀ i : Fin K, Measurable (U i) ∧
        Measure.map (fun ω : Ω => (U i ω : ℝ)) μ =
          (ENNReal.ofReal b)⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) b))}
    let stat := fun (U : Fin K → Ω → unitInterval) (ω : Ω) =>
      (Function.invFun φ
        ((∑ i : Fin K, w i * (φ (U i ω)).toReal : ℝ) : EReal) : unitInterval).val
    let q := fun (α : ℝ) (U : Fin K → Ω → unitInterval) =>
      sSup {x : ℝ | μ.real {ω : Ω | stat U ω ≤ x} < α}
    sInf (q ε '' couplings 1) = sInf (q 1 '' couplings ε))))

