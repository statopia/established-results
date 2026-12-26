import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem independent_linear_contrast_moments_7a6abac5 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
    (W : Ω → Fin p → ℝ) (ell : (Fin p → ℝ) →L[ℝ] ℝ)
    (hd : 0 ≤ delta)
    (hxi : ∀ i : Fin n, Measurable (xi i))
    (hind : iIndepFun xi P)
    (hxi0 : ∀ i : Fin n, (∫ ω, xi i ω ∂P) = 0)
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖xi i ω‖ ≤ delta)
    (hW : Measurable W)
    (hsum : W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω)),
    let B : Fin n → Ω → ℝ := fun i ω => ell (xi i ω)
    let X : Ω → ℝ := fun ω => ell (W ω)
    (∀ i : Fin n, Measurable (B i)) ∧ Measurable X ∧
    (∀ i : Fin n, MemLp (B i) 2 P) ∧ MemLp X 2 P ∧
    iIndepFun B P ∧
    (∀ i : Fin n, (∫ ω, B i ω ∂P) = 0) ∧ (∫ ω, X ω ∂P) = 0 ∧
    (X =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, B i ω)) ∧
    (∑ i : Fin n, (∫ ω, (B i ω) ^ (2 : ℕ) ∂P)) = (∫ ω, (X ω) ^ (2 : ℕ) ∂P) := by
  /- @proof-region region.target-node.session.534d2c2b8a58303a begin -/
  intro Ω mΩ P hP n p delta xi W ell hd hxi hind hxi0 hbound hW hsum
  let B : Fin n → Ω → ℝ := fun i ω => ell (xi i ω)
  let X : Ω → ℝ := fun ω => ell (W ω)
  change (∀ i, Measurable (B i)) ∧ Measurable X ∧
    (∀ i, MemLp (B i) 2 P) ∧ MemLp X 2 P ∧ iIndepFun B P ∧
    (∀ i, (∫ ω, B i ω ∂P) = 0) ∧ (∫ ω, X ω ∂P) = 0 ∧
    (X =ᵐ[P] fun ω => ∑ i, B i ω) ∧
    (∑ i, ∫ ω, (B i ω) ^ (2 : ℕ) ∂P) = ∫ ω, (X ω) ^ (2 : ℕ) ∂P
  have hmB (i : Fin n) : Measurable (B i) := ell.continuous.measurable.comp (hxi i)
  have hmX : Measurable X := ell.continuous.measurable.comp hW
  have hLp (i : Fin n) : MemLp (B i) 2 P := by
    apply MemLp.of_bound (hmB i).aestronglyMeasurable (‖ell‖ * delta)
    filter_upwards [hbound i] with ω hω
    exact (ell.le_opNorm (xi i ω)).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hXS : X =ᵐ[P] (fun ω => ∑ i, B i ω) := by
    filter_upwards [hsum] with ω hω
    change ell (W ω) = ∑ i, ell (xi i ω)
    rw [hω, map_sum]
  have hLpX : MemLp X 2 P :=
    (memLp_congr_ae hXS).2 (memLp_finset_sum Finset.univ fun i _ => hLp i)
  have hiB : iIndepFun B P := hind.comp (fun _ => ell) (fun _ => ell.continuous.measurable)
  have hB0 (i : Fin n) : (∫ ω, B i ω ∂P) = 0 := by
    have hI : Integrable (xi i) P :=
      Integrable.of_bound (hxi i).aestronglyMeasurable delta (hbound i)
    change (∫ ω, ell (xi i ω) ∂P) = 0
    rw [ell.integral_comp_comm hI, hxi0 i, map_zero]
  have hX0 : (∫ ω, X ω ∂P) = 0 := by
    rw [integral_congr_ae hXS, integral_finset_sum Finset.univ]
    · simp only [hB0, Finset.sum_const_zero]
    · exact fun i _ => (hLp i).integrable (by norm_num)
  refine ⟨hmB, hmX, hLp, hLpX, hiB, hB0, hX0, hXS, ?_⟩
  have hprod (i j : Fin n) : Integrable (fun ω => B i ω * B j ω) P :=
    (hLp i).integrable_mul (hLp j)
  have hoff (i j : Fin n) (hij : i ≠ j) : (∫ ω, B i ω * B j ω ∂P) = 0 := by
    calc
      _ = (∫ ω, B i ω ∂P) * (∫ ω, B j ω ∂P) :=
        (hiB.indepFun hij).integral_mul_eq_mul_integral
          (hmB i).aestronglyMeasurable (hmB j).aestronglyMeasurable
      _ = 0 := by rw [hB0 i, zero_mul]
  symm
  calc
    (∫ ω, (X ω) ^ (2 : ℕ) ∂P) = ∫ ω, ∑ i, ∑ j, B i ω * B j ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hXS] with ω hω
      change (X ω) ^ (2 : ℕ) = ∑ i, ∑ j, B i ω * B j ω
      rw [hω, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∫ ω, ∑ j, B i ω * B j ω ∂P :=
      integral_finset_sum Finset.univ (fun i _ =>
        integrable_finset_sum Finset.univ (fun j _ => hprod i j))
    _ = ∑ i, ∑ j, ∫ ω, B i ω * B j ω ∂P := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finset_sum Finset.univ (fun j _ => hprod i j)
    _ = ∑ i, ∫ ω, (B i ω) ^ (2 : ℕ) ∂P := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp only [pow_two]
      · exact fun j _ hji => hoff i j hji.symm
      · simp
  /- @proof-region region.target-node.session.534d2c2b8a58303a end -/

end Statlib.Imported

