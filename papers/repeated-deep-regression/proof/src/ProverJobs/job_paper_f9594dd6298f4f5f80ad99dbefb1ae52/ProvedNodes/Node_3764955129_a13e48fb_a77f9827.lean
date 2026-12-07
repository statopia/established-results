import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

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
theorem statopia_math_node_3764955129_a13e48fb : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Type*} [Fintype J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (a : Ω → ι → ℝ) (c : Ω → ι → J → ℝ)
    (ha0 : ∀ p : ι, Measurable (fun ω => a ω p))
    (ha4 : ∀ p : ι, ∀ ω, |a ω p| ≤ M)
    (ha5 : ∀ p : ι, ∀ j : J, Measurable (fun ω => c ω p j))
    (ha6 : ∀ p : ι, ∀ j : J, ∀ ω, |c ω p j| ≤ K),
    ∀ σ : ι → Bool,
      ∫ ω'', (∫ ω, (∫ ω', (⨆ j : J,
          |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a ω p - a ω' p) * c ω'' p j|)
          ∂P) ∂P) ∂P
        ≤ 2 * ∫ ω, (∫ ω'', (⨆ j : J,
          |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω'' p j|)
          ∂P) ∂P := by
  /- @proof-region region.target-node.session.0860c08e5106c42c begin -/
  intro ι _ _ J _ _ Ω _ P _ M K hM hK a c ha0 ha4 ha5 ha6 σ
  classical
  let E : Ω → Ω → ℝ := fun ω ω'' => ⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω'' p j|
  let D : Ω → Ω → Ω → ℝ := fun ω ω' ω'' => ⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a ω p - a ω' p) * c ω'' p j|
  change ∫ (ω'' : Ω), ∫ (ω : Ω), ∫ (ω' : Ω), D ω ω' ω'' ∂P ∂P ∂P
      ≤ 2 * ∫ (ω : Ω), ∫ (ω'' : Ω), E ω ω'' ∂P ∂P
  have hsign : ∀ b : Bool, |repeatedMeasuresRademacherSign b| = 1 := by
    intro b
    cases b <;> simp [repeatedMeasuresRademacherSign]
  have hterm : ∀ (x y : Ω) (j : J),
      |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c y p j| ≤ (Fintype.card ι : ℝ) * (M * K) := by
    intro x y j
    refine le_trans (Finset.abs_sum_le_sum_abs (fun p : ι => repeatedMeasuresRademacherSign (σ p) * a x p * c y p j) Finset.univ) ?_
    have hstep : ∀ p : ι, |repeatedMeasuresRademacherSign (σ p) * a x p * c y p j| ≤ M * K := by
      intro p
      rw [abs_mul, abs_mul, hsign (σ p), one_mul]
      exact mul_le_mul (ha4 p x) (ha6 p j y) (abs_nonneg _) hM
    calc ∑ p : ι, |repeatedMeasuresRademacherSign (σ p) * a x p * c y p j|
        ≤ ∑ _p : ι, M * K := Finset.sum_le_sum (fun p _ => hstep p)
      _ = (Fintype.card ι : ℝ) * (M * K) := by simp
  have hbddE : ∀ x y : Ω, BddAbove (Set.range (fun j : J =>
      |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c y p j|)) :=
    fun x y => (Set.finite_range _).bddAbove
  have hE_bound : ∀ x y : Ω, |E x y| ≤ (Fintype.card ι : ℝ) * (M * K) := by
    intro x y
    have hsup_le : (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c y p j|)
        ≤ (Fintype.card ι : ℝ) * (M * K) := ciSup_le (fun j => hterm x y j)
    have hsup_nn : 0 ≤ (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c y p j|) := by
      have h1 := le_ciSup (hbddE x y) (Classical.arbitrary J)
      exact le_trans (abs_nonneg _) h1
    change |(⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c y p j|)|
        ≤ (Fintype.card ι : ℝ) * (M * K)
    rw [abs_of_nonneg hsup_nn]
    exact hsup_le
  have hE_meas : ∀ y : Ω, Measurable (fun x : Ω => E x y) := by
    intro y
    change Measurable (fun x : Ω => ⨆ j : J,
      |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c y p j|)
    apply Measurable.iSup
    intro j
    measurability
  have hE_prod_meas : Measurable (fun q : Ω × Ω => E q.1 q.2) := by
    change Measurable (fun q : Ω × Ω => ⨆ j : J,
      |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a q.1 p * c q.2 p j|)
    apply Measurable.iSup
    intro j
    measurability
  have hEint : ∀ y : Ω, Integrable (fun x : Ω => E x y) P := by
    intro y
    apply Integrable.of_bound ((hE_meas y).aestronglyMeasurable) ((Fintype.card ι : ℝ) * (M * K))
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hE_bound x y
  have hE_prod_int : Integrable (Function.uncurry E) (P.prod P) := by
    have hmeas' : Measurable (Function.uncurry E) := by
      simpa [Function.uncurry] using hE_prod_meas
    apply Integrable.of_bound hmeas'.aestronglyMeasurable ((Fintype.card ι : ℝ) * (M * K))
    filter_upwards with q
    rw [Real.norm_eq_abs]
    exact hE_bound q.1 q.2
  have hEpar_int : Integrable (fun y : Ω => ∫ x : Ω, E x y ∂P) P := by
    simpa [Function.uncurry] using hE_prod_int.integral_prod_right (ν := P) (μ := P)
  have hD_nonneg : ∀ x y z : Ω, 0 ≤ D x y z := by
    intro x y z
    have hbdd : BddAbove (Set.range (fun j : J =>
        |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a x p - a y p) * c z p j|)) :=
      (Set.finite_range _).bddAbove
    exact le_trans (abs_nonneg _) (le_ciSup hbdd (Classical.arbitrary J))
  have hDpt : ∀ x y z : Ω, D x y z ≤ E x z + E y z := by
    intro x y z
    have hbdd1 : BddAbove (Set.range (fun j : J =>
        |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j|)) :=
      (Set.finite_range _).bddAbove
    have hbdd2 : BddAbove (Set.range (fun j : J =>
        |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j|)) :=
      (Set.finite_range _).bddAbove
    change (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a x p - a y p) * c z p j|)
      ≤ (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j|)
        + (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j|)
    apply ciSup_le
    intro j
    have hsplit : ∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a x p - a y p) * c z p j
        = (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j)
          - (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    have hA : |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j|
        ≤ (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j|) :=
      le_ciSup hbdd1 j
    have hB : |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j|
        ≤ (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j|) :=
      le_ciSup hbdd2 j
    calc |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a x p - a y p) * c z p j|
        = |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j)
            - (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j)| := by rw [hsplit]
      _ ≤ |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j|
            + |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j| := by
          have hab := abs_add_le (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j)
            (-(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j))
          simpa [sub_eq_add_neg, abs_neg] using hab
      _ ≤ (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a x p * c z p j|)
            + (⨆ j : J, |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a y p * c z p j|) :=
          add_le_add hA hB
  have hconst : ∀ c0 : ℝ, (∫ (_ : Ω), c0 ∂P) = c0 := by
    intro c0
    rw [integral_const]
    simp
  have hinner : ∀ x z : Ω, (∫ y : Ω, D x y z ∂P) ≤ E x z + ∫ y : Ω, E y z ∂P := by
    intro x z
    have hg : Integrable (fun y : Ω => E x z + E y z) P := by
      have h2 : Integrable (fun _ : Ω => E x z) P := integrable_const (E x z)
      simpa using h2.add (hEint z)
    calc (∫ y : Ω, D x y z ∂P)
        ≤ ∫ y : Ω, (E x z + E y z) ∂P := by
          apply integral_mono_of_nonneg
          · filter_upwards with y
            simpa using hD_nonneg x y z
          · exact hg
          · filter_upwards with y using hDpt x y z
      _ = E x z + ∫ y : Ω, E y z ∂P := by
          rw [integral_add (integrable_const (E x z)) (hEint z)]
          simp [hconst]
  have hmid : ∀ z : Ω, (∫ x : Ω, (∫ y : Ω, D x y z ∂P) ∂P) ≤ 2 * (∫ x : Ω, E x z ∂P) := by
    intro z
    have hg : Integrable (fun x : Ω => E x z + ∫ y : Ω, E y z ∂P) P := by
      have h2 : Integrable (fun _ : Ω => ∫ y : Ω, E y z ∂P) P := integrable_const _
      simpa using (hEint z).add h2
    calc (∫ x : Ω, (∫ y : Ω, D x y z ∂P) ∂P)
        ≤ ∫ x : Ω, (E x z + ∫ y : Ω, E y z ∂P) ∂P := by
          apply integral_mono_of_nonneg
          · filter_upwards with x
            exact integral_nonneg (f := fun y : Ω => D x y z) (fun y => hD_nonneg x y z)
          · exact hg
          · filter_upwards with x using hinner x z
      _ = (∫ x : Ω, E x z ∂P) + ∫ y : Ω, E y z ∂P := by
          rw [integral_add (hEint z) (integrable_const _)]
          simp [hconst]
      _ = 2 * (∫ x : Ω, E x z ∂P) := by
          have hα : (∫ y : Ω, E y z ∂P) = ∫ x : Ω, E x z ∂P := rfl
          rw [hα]; ring
  have hfinal : (∫ z : Ω, (∫ x : Ω, (∫ y : Ω, D x y z ∂P) ∂P) ∂P)
      ≤ ∫ z : Ω, (2 * (∫ x : Ω, E x z ∂P)) ∂P := by
    apply integral_mono_of_nonneg
    · filter_upwards with z
      exact integral_nonneg (f := fun x : Ω => ∫ y : Ω, D x y z ∂P)
        (fun x => integral_nonneg (f := fun y : Ω => D x y z) (fun y => hD_nonneg x y z))
    · exact hEpar_int.const_mul 2
    · filter_upwards with z using hmid z
  have hstep2 : (∫ z : Ω, (2 * (∫ x : Ω, E x z ∂P)) ∂P)
      = 2 * (∫ z : Ω, (∫ x : Ω, E x z ∂P) ∂P) := by
    rw [integral_const_mul]
  have hswap : (∫ x : Ω, (∫ z : Ω, E x z ∂P) ∂P)
      = (∫ z : Ω, (∫ x : Ω, E x z ∂P) ∂P) :=
    integral_integral_swap (μ := P) (ν := P) (f := E) hE_prod_int
  calc (∫ z : Ω, (∫ x : Ω, (∫ y : Ω, D x y z ∂P) ∂P) ∂P)
      ≤ ∫ z : Ω, (2 * (∫ x : Ω, E x z ∂P)) ∂P := hfinal
    _ = 2 * (∫ z : Ω, (∫ x : Ω, E x z ∂P) ∂P) := hstep2
    _ = 2 * (∫ x : Ω, (∫ z : Ω, E x z ∂P) ∂P) := by rw [hswap]
  /- @proof-region region.target-node.session.0860c08e5106c42c end -/

end
end Statlib.Imported

