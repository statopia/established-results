import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

import Mathlib.Probability.Moments.SubGaussian

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1613511500_c46a9a03 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (sigma : Fin n → Ω → ℝ) (a : Fin n → ℝ)
    (hsigma : ∀ i : Fin n, Measurable (sigma i))
    (hindep : iIndepFun sigma P)
    (hfair : ∀ i : Fin n,
      P.real {ω : Ω | sigma i ω = -1} = (1 : ℝ) / 2 ∧
      P.real {ω : Ω | sigma i ω = 1} = (1 : ℝ) / 2)
    (x : ℝ) (hx : 0 < x),
    let v : ℝ := ∑ i : Fin n, a i ^ (2 : ℕ)
    let tail : ℝ := P.real {ω : Ω | x < |∑ i : Fin n, sigma i ω * a i|}
    (0 < v → tail ≤ 2 * Real.exp (-(x ^ (2 : ℕ)) / (2 * v))) ∧
      ((∀ i : Fin n, a i = 0) → tail = 0) := by
  /- @proof-region region.external.564a3c3ef49117aa5c5431dab5ceecb6 begin -/
  intro Ω _ P _ n sigma a hsigma hindep hfair x hx
  dsimp only
  have hfacts (i : Fin n) : (∀ᵐ ω ∂P, sigma i ω = -1 ∨ sigma i ω = 1) ∧
      ∀ b : ℝ, (∫ ω, sigma i ω * b ∂P) = 0 := by
    let A : Set Ω := {ω | sigma i ω = -1}
    let B : Set Ω := {ω | sigma i ω = 1}
    have hA : MeasurableSet A := by
      exact (hsigma i) (measurableSet_singleton (-1 : ℝ))
    have hB : MeasurableSet B := by
      exact (hsigma i) (measurableSet_singleton (1 : ℝ))
    have hAB : Disjoint A B := by
      refine Set.disjoint_left.mpr ?_
      intro ω hm hp
      change sigma i ω = -1 at hm
      change sigma i ω = 1 at hp
      linarith
    have hmass : P.real (A ∪ B) = P.real Set.univ := by
      rw [measureReal_union hAB hB, (hfair i).1, (hfair i).2, probReal_univ]
      norm_num
    have hae : ∀ᵐ ω ∂P, sigma i ω = -1 ∨ sigma i ω = 1 := by
      change ∀ᵐ ω ∂P, ω ∈ A ∪ B
      exact (ae_iff_measure_eq (hA.union hB).nullMeasurableSet).mpr
        ((measureReal_eq_measureReal_iff (μ := P) (ν := P)).mp hmass)
    refine ⟨hae, ?_⟩
    intro b
    have hrep : (fun ω => sigma i ω * b) =ᶠ[ae P]
        (fun ω => A.indicator (fun _ => -b) ω + B.indicator (fun _ => b) ω) := by
      filter_upwards [hae] with ω hω
      rcases hω with hm | hp
      · have hmem : ω ∈ A := hm
        have hnmem : ω ∉ B := by
          intro hb
          exact (Set.disjoint_left.mp hAB hmem hb)
        simp [hm, hmem, hnmem]
      · have hmem : ω ∈ B := hp
        have hnmem : ω ∉ A := by
          intro ha
          exact (Set.disjoint_left.mp hAB ha hmem)
        simp [hp, hmem, hnmem]
    rw [integral_congr_ae hrep,
      integral_add ((integrable_const (-b)).indicator hA) ((integrable_const b).indicator hB),
      integral_indicator hA, integral_indicator hB, setIntegral_const, setIntegral_const]
    change P.real A * (-b) + P.real B * b = 0
    rw [(hfair i).1, (hfair i).2]
    ring
  have hone (b : Fin n → ℝ) :
      P.real {ω | x ≤ ∑ i : Fin n, sigma i ω * b i} ≤
        Real.exp (-(x ^ 2) / (2 * ∑ i : Fin n, b i ^ 2)) := by
    let c (i : Fin n) : NNReal := (‖|b i| - -|b i|‖₊ / 2) ^ 2
    have hc (i : Fin n) : (c i : ℝ) = b i ^ 2 := by
      dsimp only [c]
      push_cast
      have he : |b i| - -|b i| = 2 * |b i| := by ring
      rw [he]
      simp
    have hmeas (i : Fin n) : Measurable (fun ω => sigma i ω * b i) :=
      (hsigma i).mul_const _
    have hmgf (i : Fin n) : HasSubgaussianMGF (fun ω => sigma i ω * b i) (c i) P := by
      apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas i).aemeasurable
      · filter_upwards [(hfacts i).1] with ω hω
        change sigma i ω * b i ∈ Set.Icc (-|b i|) |b i|
        rcases hω with hm | hp
        · rw [hm]
          simp only [neg_mul, one_mul, Set.mem_Icc]
          constructor <;> linarith [le_abs_self (b i), neg_le_abs (b i)]
        · rw [hp]
          simp only [one_mul, Set.mem_Icc]
          constructor <;> linarith [le_abs_self (b i), neg_le_abs (b i)]
      · exact (hfacts i).2 _
    have hi : iIndepFun (fun i ω => sigma i ω * b i) P :=
      hindep.comp (fun i (y : ℝ) => y * b i) (fun _ => measurable_id.mul_const _)
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
      (c := c) (s := Finset.univ) (fun i _ => hmgf i) hx.le
    simpa only [NNReal.coe_sum, hc] using h
  constructor
  · intro _
    have hpos := hone a
    have hneg := hone (fun i => -a i)
    simp only [mul_neg, Finset.sum_neg_distrib, neg_sq] at hneg
    let A : Set Ω := {ω | x ≤ ∑ i : Fin n, sigma i ω * a i}
    let B : Set Ω := {ω | x ≤ -(∑ i : Fin n, sigma i ω * a i)}
    have hsub : {ω | x < |∑ i : Fin n, sigma i ω * a i|} ⊆ A ∪ B := by
      intro ω hω
      change x < |∑ i : Fin n, sigma i ω * a i| at hω
      change ω ∈ A ∨ ω ∈ B
      by_cases hs : 0 ≤ ∑ i : Fin n, sigma i ω * a i
      · exact Or.inl (le_of_lt (by simpa only [abs_of_nonneg hs] using hω))
      · exact Or.inr (le_of_lt (by simpa only [abs_of_neg (lt_of_not_ge hs)] using hω))
    calc
      _ ≤ P.real (A ∪ B) := measureReal_mono hsub
      _ ≤ P.real A + P.real B := measureReal_union_le A B
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add hpos hneg
  · intro ha
    have he : {ω : Ω | x < |∑ i : Fin n, sigma i ω * a i|} = ∅ := by
      ext ω
      simp [ha, not_lt_of_ge hx.le]
    rw [he]
    simp
  /- @proof-region region.external.564a3c3ef49117aa5c5431dab5ceecb6 end -/

end Statlib.Imported

