import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped NNReal in (∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Omega → ℝ) (hB : T21StandardBrownian P B)
    (a h : ℝ≥0) (hh : 0 < h),
    let W : ℝ≥0 → Omega → ℝ :=
      fun u w => (B (a + h * u) w - B a w) / Real.sqrt (h : ℝ)
    T21StandardBrownian P W ∧
      IdentDistrib
        (fun (w : Omega) (u : Set.Icc (0 : ℝ≥0) 1) => W u.val w)
        (fun (w : Omega) (u : Set.Icc (0 : ℝ≥0) 1) => B u.val w)
        P P)))
axiom ext_brownian_scaling_4e38c0b2 : (open MeasureTheory ProbabilityTheory Statlib.Imported in (open scoped NNReal in (∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Omega → ℝ) (hB : T21StandardBrownian P B)
    (a h : ℝ≥0) (hh : 0 < h),
    let W : ℝ≥0 → Omega → ℝ :=
      fun u w => (B (a + h * u) w - B a w) / Real.sqrt (h : ℝ)
    T21StandardBrownian P W ∧
      IdentDistrib
        (fun (w : Omega) (u : Set.Icc (0 : ℝ≥0) 1) => W u.val w)
        (fun (w : Omega) (u : Set.Icc (0 : ℝ≥0) 1) => B u.val w)
        P P)))

