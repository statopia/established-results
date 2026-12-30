import Lean
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Vocabulary
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Base
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.ProvedNodes.Node_31482633_8c38b8f1_7b4d58a2

namespace PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem measurable_least_grid_level_457f3812 : ∀ {T : Type*} [MeasurableSpace T] {n : ℕ}
    (scores : T → Fin (n + 1) → ℝ)
    (weights : T → Fin (n + 1) → Fin (n + 1) → ℝ)
    (hScores : ∀ j : Fin (n + 1), Measurable (fun x : T => scores x j))
    (hWeights : ∀ i j : Fin (n + 1), Measurable (fun x : T => weights x i j))
    (hNonneg : ∀ (x : T) (i j : Fin (n + 1)), 0 ≤ weights x i j)
    (hRowSum : ∀ (x : T) (i : Fin (n + 1)),
      (∑ j : Fin (n + 1), weights x i j) = 1)
    (hDiag : ∀ (x : T) (i : Fin (n + 1)), 0 < weights x i i)
    (alpha : ℝ) (hAlpha : alpha ∈ Set.Ioo (0 : ℝ) 1),
    let FhatRow : T → Fin (n + 1) → Measure EReal := fun x i =>
      lcpEmpiricalLaw (weights x i) (fun j => (scores x j : EReal))
    let admissible : T → Set ℝ := fun x =>
      {level : ℝ | level ∈ lcpGamma (weights x) ∧
        alpha ≤ lcpEmpiricalCoverage (scores x) (FhatRow x) level}
    let alphaTilde : T → ℝ := fun x => sInf (admissible x)
    Measurable alphaTilde ∧ (∀ x : T, IsLeast (admissible x) (alphaTilde x)) := by
  /- @proof-region region.target-node.session.6abeabf55ece71b1 begin -/
  classical
  intro T _ n scores weights hScores hWeights hNonneg hRowSum hDiag alpha hAlpha
  intro FhatRow admissible alphaTilde
  let I := Fin (n + 1)
  let D (i : I) (x : T) : ℝ := ∑ j : I, if scores x j < scores x i then weights x i j else 0
  have hD (i : I) : Measurable (D i) := by
    unfold D
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_lt (hScores j) (hScores i)) (hWeights i j) measurable_const
  have hpass (x : T) (i : I) (a : ℝ) :
      (scores x i : EReal) ≤ lcpQuantile a (FhatRow x i) ↔ D i x < a :=
    empirical_strict_mass_8c38b8f1 (weights x i) (scores x) (hNonneg x i) a (scores x i)
  have hcov (x : T) (a : ℝ) : lcpEmpiricalCoverage (scores x) (FhatRow x) a =
      ∑ i : I, if D i x < a then 1 / ((n : ℝ) + 1) else 0 := by
    unfold lcpEmpiricalCoverage
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : D i x < a
    · rw [if_pos ((hpass x i a).2 hi), if_pos hi]
    · rw [if_neg (fun h => hi ((hpass x i a).1 h)), if_neg hi]
  have hcovMeas (b : T → ℝ) (hb : Measurable b) :
      Measurable (fun x => lcpEmpiricalCoverage (scores x) (FhatRow x) (b x)) := by
    simp_rw [hcov]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt (hD i) hb) measurable_const measurable_const
  have hDlt (x : T) (i : I) : D i x < 1 := by
    rw [← hRowSum x i]
    unfold D
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : scores x j < scores x i
      · rw [if_pos hj]
      · simpa only [if_neg hj] using hNonneg x i j
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      simpa using hDiag x i
  have hOne (x : T) : (1 : ℝ) ∈ admissible x := by
    change (1 : ℝ) ∈ lcpGamma (weights x) ∧
      alpha ≤ lcpEmpiricalCoverage (scores x) (FhatRow x) 1
    constructor
    · exact ⟨0, Finset.univ, (hRowSum x 0).symm⟩
    · have hcovOne : lcpEmpiricalCoverage (scores x) (FhatRow x) 1 = 1 := by
        rw [hcov]
        simp only [if_pos (hDlt x _), Finset.sum_const, nsmul_eq_mul]
        change (↑(Finset.univ : Finset (Fin (n + 1))).card : ℝ) *
          (1 / ((n : ℝ) + 1)) = 1
        rw [Finset.card_fin]
        push_cast
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [hcovOne]
      exact hAlpha.2.le
  let P := I × Finset I
  let g (p : P) (x : T) : ℝ := ∑ j ∈ p.2, weights x p.1 j
  let f (p : P) (x : T) : ℝ :=
    if alpha ≤ lcpEmpiricalCoverage (scores x) (FhatRow x) (g p x) then g p x else 1
  have hfMeas (p : P) : Measurable (f p) := by
    have hg : Measurable (g p) := Finset.measurable_sum _ fun j _ => hWeights p.1 j
    exact Measurable.ite (measurableSet_le measurable_const (hcovMeas (g p) hg)) hg
      measurable_const
  have hfMem (x : T) (p : P) : f p x ∈ admissible x := by
    unfold f
    split_ifs with hp
    · exact ⟨⟨p.1, p.2, rfl⟩, hp⟩
    · exact hOne x
  have hfSurj (x : T) (a : ℝ) (ha : a ∈ admissible x) : ∃ p : P, f p x = a := by
    obtain ⟨⟨i, J, rfl⟩, ha⟩ := ha
    exact ⟨(i, J), if_pos ha⟩
  have hRange (x : T) : Set.range (fun p : P => f p x) = admissible x := by
    ext a
    constructor
    · rintro ⟨p, rfl⟩
      exact hfMem x p
    · exact hfSurj x a
  have hEq : alphaTilde = fun x => ⨅ p : P, f p x := by
    funext x
    change sInf (admissible x) = sInf (Set.range (fun p : P => f p x))
    rw [hRange x]
  refine ⟨hEq ▸ Measurable.iInf hfMeas, ?_⟩
  intro x
  let S : Finset ℝ := Finset.univ.image (fun p : P => f p x)
  have hS : ∀ a : ℝ, a ∈ S ↔ a ∈ admissible x := by
    intro a
    change a ∈ Finset.univ.image (fun p : P => f p x) ↔ a ∈ admissible x
    rw [Finset.mem_image, ← hRange x]
    simp
  have hSne : S.Nonempty := ⟨1, (hS 1).2 (hOne x)⟩
  have hLeast : IsLeast (admissible x) (S.min' hSne) := by
    refine ⟨(hS _).1 (Finset.min'_mem S hSne), ?_⟩
    intro a ha
    exact Finset.min'_le S a ((hS a).2 ha)
  change IsLeast (admissible x) (sInf (admissible x))
  rwa [hLeast.csInf_eq]
  /- @proof-region region.target-node.session.6abeabf55ece71b1 end -/

end

end Statlib.Imported

