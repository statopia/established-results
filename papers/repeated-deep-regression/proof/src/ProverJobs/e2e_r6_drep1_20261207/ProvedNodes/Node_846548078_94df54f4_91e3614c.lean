import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_1488104644_9e55f2d9_640856f7
import ProverJobs.e2e_r6_drep1_20261207.ProvedNodes.Node_3049548689_1856158b_b4fb4c1f

namespace PaperProofTasks.e2e_r6_drep1_20261207


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_846548078_94df54f4 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳]
    (Px : Measure 𝒳) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (b2 b3 : ℝ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (ε Y : Ωp → Fin n → Fin m → ℝ) (f0 : 𝒳 → ℝ)
    (hmodel : RepeatedMeasurementsModel μ Px b2 b3 X U ε Y f0),
    Integrable (fun p : Ωp × 𝒳 => ((n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2) ^ 2) (μ.prod Px) ∧
    ∫ p : Ωp × 𝒳, ((n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2) ^ 2 ∂(μ.prod Px)
      ≤ b2 ^ 2 / (n : ℝ) := by
  /- @proof-region region.target-node.session.80bc79b40458de9d begin -/
  intro 𝒳 _ _ Px _ n m hn hm Ωp _ μ _ b2 b3 X U ε Y f0 hmodel
  obtain ⟨hdiag, hoff⟩ :=
    statopia_math_node_1488104644_9e55f2d9 Px n m hn hm μ b2 b3 X U ε Y f0 hmodel
  have hprod_int : ∀ i i' : Fin n,
      Integrable (fun p : Ωp × 𝒳 => U p.1 i p.2 * U p.1 i' p.2) (μ.prod Px) := by
    intro i i'
    by_cases h : i = i'
    · subst h
      simpa [pow_two] using (hdiag i).1
    · exact (hoff i i' h).1
  have hSsq_eq : (fun p : Ωp × 𝒳 => (∑ i : Fin n, U p.1 i p.2) ^ 2)
      = fun p : Ωp × 𝒳 => ∑ i : Fin n, ∑ i' : Fin n, U p.1 i p.2 * U p.1 i' p.2 := by
    funext p
    rw [pow_two, Finset.sum_mul_sum]
  have hSsq_int : Integrable (fun p : Ωp × 𝒳 => (∑ i : Fin n, U p.1 i p.2) ^ 2) (μ.prod Px) := by
    rw [hSsq_eq]
    exact integrable_finset_sum Finset.univ
      (fun i _ => integrable_finset_sum Finset.univ (fun i' _ => hprod_int i i'))
  have hSsq_val :
      ∫ p : Ωp × 𝒳, (∑ i : Fin n, U p.1 i p.2) ^ 2 ∂(μ.prod Px) ≤ (n : ℝ) * b2 ^ 2 := by
    rw [hSsq_eq]
    rw [integral_finset_sum Finset.univ
      (fun i _ => integrable_finset_sum Finset.univ (fun i' _ => hprod_int i i'))]
    have hinner : ∀ i : Fin n,
        (∑ i' : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px))
          = ∫ p : Ωp × 𝒳, (U p.1 i p.2) ^ 2 ∂(μ.prod Px) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp only [pow_two]
      · intro i' _ hne
        exact (hoff i i' (Ne.symm hne)).2
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    calc ∑ i : Fin n, ∫ a : Ωp × 𝒳, (∑ i' : Fin n, U a.1 i a.2 * U a.1 i' a.2) ∂(μ.prod Px)
        = ∑ i : Fin n, ∑ i' : Fin n, ∫ p : Ωp × 𝒳, U p.1 i p.2 * U p.1 i' p.2 ∂(μ.prod Px) :=
          Finset.sum_congr rfl
            (fun i _ => integral_finset_sum Finset.univ (fun i' _ => hprod_int i i'))
      _ = ∑ i : Fin n, ∫ p : Ωp × 𝒳, (U p.1 i p.2) ^ 2 ∂(μ.prod Px) :=
          Finset.sum_congr rfl (fun i _ => hinner i)
      _ ≤ ∑ i : Fin n, b2 ^ 2 := Finset.sum_le_sum (fun i _ => (hdiag i).2)
      _ = (n : ℝ) * b2 ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · have h := hSsq_int.const_mul (((n : ℝ)⁻¹) ^ 2)
    refine h.congr ?_
    filter_upwards with p
    ring
  · have hpt : ∀ p : Ωp × 𝒳, ((n : ℝ)⁻¹ * ∑ i : Fin n, U p.1 i p.2) ^ 2
        = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, U p.1 i p.2) ^ 2 := fun p => by ring
    simp only [hpt]
    rw [integral_const_mul]
    have hnne : (n : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact hpos.ne'
    calc ((n : ℝ)⁻¹) ^ 2 * ∫ p : Ωp × 𝒳, (∑ i : Fin n, U p.1 i p.2) ^ 2 ∂(μ.prod Px)
        ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * b2 ^ 2) :=
          mul_le_mul_of_nonneg_left hSsq_val (by positivity)
      _ = b2 ^ 2 / (n : ℝ) := by
          field_simp
  /- @proof-region region.target-node.session.80bc79b40458de9d end -/

end

end Statlib.Imported

