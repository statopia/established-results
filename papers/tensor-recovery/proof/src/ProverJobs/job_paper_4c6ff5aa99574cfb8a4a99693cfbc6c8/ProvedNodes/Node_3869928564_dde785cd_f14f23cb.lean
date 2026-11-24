import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3312495973_f48562ff_2e933b3c
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3873261158_4a0788e5_d4dac24c

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_3869928564_dde785cd : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X Y : Ω → H)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hXint : Integrable X mu) (hYint : Integrable Y mu)
    (hXbdd : ∃ C : ℝ, ∀ ω : Ω, ‖X ω‖ ≤ C)
    (hYbdd : ∃ C : ℝ, ∀ ω : Ω, ‖Y ω‖ ≤ C)
    (hXcenter : ∫ ω, X ω ∂mu = 0) (hYcenter : ∫ ω, Y ω ∂mu = 0)
    (hindep : X ⟂ᵢ[mu] Y),
    ∫ ω, inner ℝ (X ω) (Y ω) ∂mu = 0 := by
  /- @proof-region region.target-node.session.0569c04d9403e71c begin -/
  intro H _ _ _ _ _ Ω _ mu _ X Y hXmeas hYmeas hXint hYint hXbdd hYbdd hXcenter hYcenter hindep
  classical
  obtain ⟨CX, hCX⟩ := hXbdd
  obtain ⟨CY, hCY⟩ := hYbdd
  obtain ⟨c, D, hDmeas, hDbd, hDconv⟩ :=
    statopia_math_node_3873261158_4a0788e5 mu X hXmeas hXint.aestronglyMeasurable CX hCX
  obtain ⟨d, E, hEmeas, hEbd, hEconv⟩ :=
    statopia_math_node_3873261158_4a0788e5 mu Y hYmeas hYint.aestronglyMeasurable CY hCY
  have hind : ∀ (s : Set Ω), MeasurableSet s → ∀ z : H,
      ∫ ω, s.indicator (fun _ => z) ω ∂mu = mu.real s • z := by
    intro s hs z
    exact MeasureTheory.integral_indicator_const (s := s) z hs
  have hintX : ∀ (n i : ℕ), Integrable (fun ω : Ω => if X ω ∈ D n i then c i else 0) mu := by
    intro n i
    have hae : AEStronglyMeasurable (fun ω : Ω => if X ω ∈ D n i then c i else 0) mu :=
      MeasureTheory.aestronglyMeasurable_const.indicator (hXmeas (hDmeas n i))
    refine MeasureTheory.Integrable.of_bound hae ‖c i‖ ?_
    filter_upwards with ω
    by_cases h : X ω ∈ D n i
    · simp [h]
    · simp [h]
  have hFint : ∀ n : ℕ,
      ∫ ω, (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) ∂mu
        = ∑ i ∈ Finset.range (n + 1), mu.real (X ⁻¹' D n i) • c i := by
    intro n
    have hterm : ∀ i : ℕ, ∫ ω, (if X ω ∈ D n i then c i else 0) ∂mu
        = mu.real (X ⁻¹' D n i) • c i := by
      intro i
      have h1 : ∫ ω, (if X ω ∈ D n i then c i else 0) ∂mu
          = ∫ ω, (X ⁻¹' D n i).indicator (fun _ => c i) ω ∂mu := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        rfl
      rw [h1]
      exact hind (X ⁻¹' D n i) (hXmeas (hDmeas n i)) (c i)
    rw [MeasureTheory.integral_finset_sum (s := Finset.range (n + 1))
      (f := fun i (ω : Ω) => if X ω ∈ D n i then c i else 0) (fun i _ => hintX n i)]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hGint : ∀ n : ℕ,
      ∫ ω, (∑ i ∈ Finset.range (n + 1), (if Y ω ∈ E n i then d i else 0)) ∂mu
        = ∑ i ∈ Finset.range (n + 1), mu.real (Y ⁻¹' E n i) • d i := by
    intro n
    have hintY : ∀ i : ℕ, Integrable (fun ω : Ω => if Y ω ∈ E n i then d i else 0) mu := by
      intro i
      have hae : AEStronglyMeasurable (fun ω : Ω => if Y ω ∈ E n i then d i else 0) mu :=
        MeasureTheory.aestronglyMeasurable_const.indicator (hYmeas (hEmeas n i))
      refine MeasureTheory.Integrable.of_bound hae ‖d i‖ ?_
      filter_upwards with ω
      by_cases h : Y ω ∈ E n i
      · simp [h]
      · simp [h]
    have hterm : ∀ i : ℕ, ∫ ω, (if Y ω ∈ E n i then d i else 0) ∂mu
        = mu.real (Y ⁻¹' E n i) • d i := by
      intro i
      have h1 : ∫ ω, (if Y ω ∈ E n i then d i else 0) ∂mu
          = ∫ ω, (Y ⁻¹' E n i).indicator (fun _ => d i) ω ∂mu := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        rfl
      rw [h1]
      exact hind (Y ⁻¹' E n i) (hYmeas (hEmeas n i)) (d i)
    rw [MeasureTheory.integral_finset_sum (s := Finset.range (n + 1))
      (f := fun i (ω : Ω) => if Y ω ∈ E n i then d i else 0) (fun i _ => hintY i)]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hpair : ∀ n : ℕ,
      ∫ ω, inner ℝ (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
          (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu
        = inner ℝ (∑ i ∈ Finset.range (n + 1), mu.real (X ⁻¹' D n i) • c i)
            (∑ j ∈ Finset.range (n + 1), mu.real (Y ⁻¹' E n j) • d j) := by
    intro n
    have hαint : ∀ i : ℕ, Integrable (fun ω : Ω => if X ω ∈ D n i then (1:ℝ) else 0) mu := by
      intro i
      have hm : Measurable (fun ω : Ω => if X ω ∈ D n i then (1:ℝ) else 0) :=
        Measurable.ite (hXmeas (hDmeas n i)) measurable_const measurable_const
      refine MeasureTheory.Integrable.of_bound hm.aemeasurable.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases h : X ω ∈ D n i
      · simp [h]
      · simp [h]
    have hβint : ∀ j : ℕ, Integrable (fun ω : Ω => if Y ω ∈ E n j then (1:ℝ) else 0) mu := by
      intro j
      have hm : Measurable (fun ω : Ω => if Y ω ∈ E n j then (1:ℝ) else 0) :=
        Measurable.ite (hYmeas (hEmeas n j)) measurable_const measurable_const
      refine MeasureTheory.Integrable.of_bound hm.aemeasurable.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases h : Y ω ∈ E n j
      · simp [h]
      · simp [h]
    have hφm : ∀ i : ℕ, Measurable (fun y : H => if y ∈ D n i then (1:ℝ) else 0) := by
      intro i
      exact Measurable.ite (hDmeas n i) measurable_const measurable_const
    have hψm : ∀ j : ℕ, Measurable (fun y : H => if y ∈ E n j then (1:ℝ) else 0) := by
      intro j
      exact Measurable.ite (hEmeas n j) measurable_const measurable_const
    have hfac : ∀ i j : ℕ,
        ∫ ω, (if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0) ∂mu
          = mu.real (X ⁻¹' D n i) * mu.real (Y ⁻¹' E n j) := by
      intro i j
      have hA : ∫ ω, (if X ω ∈ D n i then (1:ℝ) else 0) ∂mu = mu.real (X ⁻¹' D n i) := by
        have h1 : ∫ ω, (if X ω ∈ D n i then (1:ℝ) else 0) ∂mu
            = ∫ ω, (X ⁻¹' D n i).indicator (fun _ => (1:ℝ)) ω ∂mu := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with ω
          rfl
        rw [h1]
        exact MeasureTheory.integral_indicator_one (s := X ⁻¹' D n i) (hXmeas (hDmeas n i))
      have hB : ∫ ω, (if Y ω ∈ E n j then (1:ℝ) else 0) ∂mu = mu.real (Y ⁻¹' E n j) := by
        have h1 : ∫ ω, (if Y ω ∈ E n j then (1:ℝ) else 0) ∂mu
            = ∫ ω, (Y ⁻¹' E n j).indicator (fun _ => (1:ℝ)) ω ∂mu := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with ω
          rfl
        rw [h1]
        exact MeasureTheory.integral_indicator_one (s := Y ⁻¹' E n j) (hYmeas (hEmeas n j))
      have hmain : ∫ ω, (if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0) ∂mu
          = (∫ ω, (if X ω ∈ D n i then (1:ℝ) else 0) ∂mu) *
            (∫ ω, (if Y ω ∈ E n j then (1:ℝ) else 0) ∂mu) := by
        have h0 := (ProbabilityTheory.indepFun_iff_integral_comp_mul (f := X) (g := Y)
          (hfm := hXmeas) (hgm := hYmeas)).mp hindep
          (φ := fun y : H => if y ∈ D n i then (1:ℝ) else 0)
          (ψ := fun y : H => if y ∈ E n j then (1:ℝ) else 0)
          (hφm i) (hψm j) (hαint i) (hβint j)
        simpa only using h0
      rw [hmain, hA, hB]
    have hpt : ∀ ω : Ω,
        inner ℝ (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
          (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0))
        = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            inner ℝ (c i) (d j) *
              ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)) := by
      intro ω
      rw [sum_inner]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [inner_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases hx : X ω ∈ D n i
      · by_cases hy : Y ω ∈ E n j
        · simp [hx, hy]
        · simp [hx, hy]
      · simp [hx]
    have hIJae : ∀ i j : ℕ, AEStronglyMeasurable (fun ω : Ω =>
        inner ℝ (c i) (d j) *
          ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0))) mu := by
      intro i j
      have hx : Measurable (fun ω : Ω => if X ω ∈ D n i then (1:ℝ) else 0) :=
        Measurable.ite (hXmeas (hDmeas n i)) measurable_const measurable_const
      have hy : Measurable (fun ω : Ω => if Y ω ∈ E n j then (1:ℝ) else 0) :=
        Measurable.ite (hYmeas (hEmeas n j)) measurable_const measurable_const
      exact ((measurable_const : Measurable fun _ : Ω => inner ℝ (c i) (d j)).mul
        (hx.mul hy)).aemeasurable.aestronglyMeasurable
    have hIJint : ∀ i j : ℕ, Integrable (fun ω : Ω =>
        inner ℝ (c i) (d j) *
          ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0))) mu := by
      intro i j
      refine MeasureTheory.Integrable.of_bound (hIJae i j) |inner ℝ (c i) (d j)| ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |(if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)| ≤ 1 := by
        by_cases hx : X ω ∈ D n i <;> by_cases hy : Y ω ∈ E n j <;> simp [hx, hy]
      calc |inner ℝ (c i) (d j)| *
            |(if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)|
          ≤ |inner ℝ (c i) (d j)| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = |inner ℝ (c i) (d j)| := mul_one _
    have hOuter : ∀ i ∈ Finset.range (n + 1), Integrable (fun ω : Ω =>
        ∑ j ∈ Finset.range (n + 1), inner ℝ (c i) (d j) *
          ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0))) mu := by
      intro i hi
      have hae : AEStronglyMeasurable (fun ω : Ω =>
          ∑ j ∈ Finset.range (n + 1), inner ℝ (c i) (d j) *
            ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0))) mu := by
        have hsum := Finset.aestronglyMeasurable_sum (Finset.range (n + 1))
          (fun j _ => hIJae i j)
        refine hsum.congr ?_
        filter_upwards with ω
        simp
      refine MeasureTheory.Integrable.of_bound hae
        (∑ j ∈ Finset.range (n + 1), |inner ℝ (c i) (d j)|) ?_
      filter_upwards with ω
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum ?_
      intro j hj
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |(if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)| ≤ 1 := by
        by_cases hx : X ω ∈ D n i <;> by_cases hy : Y ω ∈ E n j <;> simp [hx, hy]
      calc |inner ℝ (c i) (d j)| *
            |(if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)|
          ≤ |inner ℝ (c i) (d j)| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = |inner ℝ (c i) (d j)| := mul_one _
    have hterm : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        ∫ ω, inner ℝ (c i) (d j) *
            ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)) ∂mu
          = inner ℝ (c i) (d j) * (mu.real (X ⁻¹' D n i) * mu.real (Y ⁻¹' E n j)) := by
      intro i hi j hj
      rw [MeasureTheory.integral_const_mul, hfac i j]
    have hInt : ∫ ω, inner ℝ (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
          (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu
        = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            inner ℝ (c i) (d j) * (mu.real (X ⁻¹' D n i) * mu.real (Y ⁻¹' E n j)) := by
      have h1 : ∫ ω, inner ℝ (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
            (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu
          = ∫ ω, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              inner ℝ (c i) (d j) *
                ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)) ∂mu := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        exact hpt ω
      rw [h1]
      rw [MeasureTheory.integral_finset_sum (s := Finset.range (n + 1))
        (f := fun i (ω : Ω) => ∑ j ∈ Finset.range (n + 1), inner ℝ (c i) (d j) *
          ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)))
        (fun i hi => hOuter i hi)]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [MeasureTheory.integral_finset_sum (s := Finset.range (n + 1))
        (f := fun j (ω : Ω) => inner ℝ (c i) (d j) *
          ((if X ω ∈ D n i then (1:ℝ) else 0) * (if Y ω ∈ E n j then (1:ℝ) else 0)))
        (fun j _ => hIJint i j)]
      exact Finset.sum_congr rfl (fun j hj => hterm i hi j hj)
    have hRHS : inner ℝ (∑ i ∈ Finset.range (n + 1), mu.real (X ⁻¹' D n i) • c i)
        (∑ j ∈ Finset.range (n + 1), mu.real (Y ⁻¹' E n j) • d j)
        = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            inner ℝ (c i) (d j) * (mu.real (X ⁻¹' D n i) * mu.real (Y ⁻¹' E n j)) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [inner_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hInt, hRHS]
  have hlimF : Tendsto (fun n : ℕ =>
      ∫ ω, (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) ∂mu) atTop (nhds 0) := by
    have hFae : ∀ n : ℕ, AEStronglyMeasurable
        (fun ω : Ω => ∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) mu := by
      intro n
      have hsum := Finset.aestronglyMeasurable_sum (Finset.range (n + 1))
        (fun i _ => (hintX n i).aestronglyMeasurable)
      refine hsum.congr ?_
      filter_upwards with ω
      simp
    have h : Tendsto (fun n : ℕ =>
        ∫ ω, (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) ∂mu)
        atTop (nhds (∫ ω, X ω ∂mu)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := fun _ => |CX| + 1)
        hFae ?_ ?_ hDconv
      · exact MeasureTheory.integrable_const (|CX| + 1)
      · intro n
        exact Filter.Eventually.of_forall (hDbd n)
    simpa only [hXcenter] using h
  have hlimG : Tendsto (fun n : ℕ =>
      ∫ ω, (∑ i ∈ Finset.range (n + 1), (if Y ω ∈ E n i then d i else 0)) ∂mu) atTop (nhds 0) := by
    have hGae : ∀ n : ℕ, AEStronglyMeasurable
        (fun ω : Ω => ∑ i ∈ Finset.range (n + 1), (if Y ω ∈ E n i then d i else 0)) mu := by
      intro n
      have hsum := Finset.aestronglyMeasurable_sum (Finset.range (n + 1))
        (fun i _ => (show AEStronglyMeasurable (fun ω : Ω => if Y ω ∈ E n i then d i else 0) mu from
          MeasureTheory.aestronglyMeasurable_const.indicator (hYmeas (hEmeas n i))))
      refine hsum.congr ?_
      filter_upwards with ω
      simp
    have h : Tendsto (fun n : ℕ =>
        ∫ ω, (∑ i ∈ Finset.range (n + 1), (if Y ω ∈ E n i then d i else 0)) ∂mu)
        atTop (nhds (∫ ω, Y ω ∂mu)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := fun _ => |CY| + 1)
        hGae ?_ ?_ hEconv
      · exact MeasureTheory.integrable_const (|CY| + 1)
      · intro n
        exact Filter.Eventually.of_forall (hEbd n)
    simpa only [hYcenter] using h
  have hlimP : Tendsto (fun n : ℕ =>
      ∫ ω, inner ℝ (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
        (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu)
      atTop (nhds (∫ ω, inner ℝ (X ω) (Y ω) ∂mu)) := by
    have hFae : ∀ n : ℕ, AEStronglyMeasurable
        (fun ω : Ω => ∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) mu := by
      intro n
      have hsum := Finset.aestronglyMeasurable_sum (Finset.range (n + 1))
        (fun i _ => (hintX n i).aestronglyMeasurable)
      refine hsum.congr ?_
      filter_upwards with ω
      simp
    have hGae : ∀ n : ℕ, AEStronglyMeasurable
        (fun ω : Ω => ∑ i ∈ Finset.range (n + 1), (if Y ω ∈ E n i then d i else 0)) mu := by
      intro n
      have hsum := Finset.aestronglyMeasurable_sum (Finset.range (n + 1))
        (fun i _ => (show AEStronglyMeasurable (fun ω : Ω => if Y ω ∈ E n i then d i else 0) mu from
          MeasureTheory.aestronglyMeasurable_const.indicator (hYmeas (hEmeas n i))))
      refine hsum.congr ?_
      filter_upwards with ω
      simp
    have hPae : ∀ n : ℕ, AEStronglyMeasurable
        (fun ω : Ω => inner ℝ (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
          (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0))) mu := by
      intro n
      exact MeasureTheory.AEStronglyMeasurable.inner (hFae n) (hGae n)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun _ => (|CX| + 1) * (|CY| + 1)) hPae ?_ ?_ ?_
    · exact MeasureTheory.integrable_const _
    · intro n
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      refine le_trans (abs_real_inner_le_norm _ _) ?_
      exact mul_le_mul (hDbd n ω) (hEbd n ω) (norm_nonneg _) (by positivity)
    · filter_upwards [hDconv, hEconv] with ω hXlim hYlim
      exact hXlim.inner hYlim
  have hinner0 : Tendsto (fun n : ℕ =>
      inner ℝ (∫ ω, (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) ∂mu)
        (∫ ω, (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu))
      atTop (nhds 0) := by
    have hh : Tendsto (fun n : ℕ =>
        inner ℝ (∫ ω, (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) ∂mu)
          (∫ ω, (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu))
        atTop (nhds (inner ℝ (0 : H) 0)) := hlimF.inner hlimG
    simpa using hh
  have hlim0 : Tendsto (fun n : ℕ =>
      ∫ ω, inner ℝ (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0))
        (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu) atTop (nhds 0) := by
    have h2 : Tendsto (fun n : ℕ =>
        inner ℝ (∑ i ∈ Finset.range (n + 1), mu.real (X ⁻¹' D n i) • c i)
          (∑ j ∈ Finset.range (n + 1), mu.real (Y ⁻¹' E n j) • d j)) atTop (nhds 0) := by
      have heq : (fun n : ℕ =>
            inner ℝ (∑ i ∈ Finset.range (n + 1), mu.real (X ⁻¹' D n i) • c i)
              (∑ j ∈ Finset.range (n + 1), mu.real (Y ⁻¹' E n j) • d j))
          = (fun n : ℕ =>
            inner ℝ (∫ ω, (∑ i ∈ Finset.range (n + 1), (if X ω ∈ D n i then c i else 0)) ∂mu)
              (∫ ω, (∑ j ∈ Finset.range (n + 1), (if Y ω ∈ E n j then d j else 0)) ∂mu)) := by
        funext n
        rw [hFint n, hGint n]
      rw [heq]
      exact hinner0
    refine Tendsto.congr' ?_ h2
    filter_upwards with n
    exact (hpair n).symm
  exact tendsto_nhds_unique hlimP hlim0
  /- @proof-region region.target-node.session.0569c04d9403e71c end -/

end Statlib.Imported
end

