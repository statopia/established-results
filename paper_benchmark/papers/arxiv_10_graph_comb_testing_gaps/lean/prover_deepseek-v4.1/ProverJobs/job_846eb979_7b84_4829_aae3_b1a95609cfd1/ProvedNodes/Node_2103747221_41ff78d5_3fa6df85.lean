import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_3305535903_4c48f2f9_ad6f6779

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem mixture_clique_density_rn_deriv_41ff78d5 : ∀ (m k : ℕ) (μ : ℝ),
    ∀ᵐ y ∂(nullMeasure m),
      likelihoodRatio m k μ y =
        (1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin m),
            Real.exp (μ * (∑ e : Edge m, (cliqueEdges m k π).indicator y e) -
              (μ ^ 2 / 2) * ((cliqueEdges m k π).ncard : ℝ)) := by
  /- @proof-region region.target-node.session.0cbbb7ff91ac7226 begin -/
  intro m k μ
  let Q : Measure (Edge m → ℝ) := nullMeasure m
  let P : Equiv.Perm (Fin m) → Measure (Edge m → ℝ) :=
    fun π => conditionalMeasure m k μ π
  let L : Equiv.Perm (Fin m) → (Edge m → ℝ) → ℝ :=
    fun π y => Real.exp (μ * (∑ e : Edge m, (cliqueEdges m k π).indicator y e) -
      (μ ^ 2 / 2) * ((cliqueEdges m k π).ncard : ℝ))
  haveI : SigmaFinite Q := by
    dsimp [Q, nullMeasure]
    infer_instance
  haveI : ∀ π : Equiv.Perm (Fin m), IsFiniteMeasure (P π) := by
    intro π
    dsimp [P, conditionalMeasure]
    infer_instance
  have h_eval : ∀ᵐ y ∂Q,
      ∀ π : Equiv.Perm (Fin m),
        (Measure.rnDeriv (P π) Q y).toReal = L π y := by
    rw [MeasureTheory.ae_all_iff]
    intro π
    simpa [Q, P, L] using
      (conditional_clique_density_rn_deriv_4c48f2f9 m k μ π).2
  have h_sum : ∀ s : Finset (Equiv.Perm (Fin m)),
      Measure.rnDeriv (∑ π ∈ s, P π) Q =ᵐ[Q]
        fun y => ∑ π ∈ s, Measure.rnDeriv (P π) Q y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (Measure.rnDeriv_zero Q : Measure.rnDeriv (0 : Measure (Edge m → ℝ)) Q =ᵐ[Q]
            (0 : (Edge m → ℝ) → ENNReal))
    | insert a s ha ih =>
        have h_add := Measure.rnDeriv_add (P a) (∑ π ∈ s, P π) Q
        filter_upwards [h_add, ih] with y hy hih
        simp only [Finset.sum_insert ha, Pi.add_apply] at hy ⊢
        rw [hy, hih]
  have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin m)) := by
    haveI : Nonempty (Equiv.Perm (Fin m)) := ⟨Equiv.refl (Fin m)⟩
    exact Fintype.card_pos
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin m)) : NNReal) ≠ 0 := by
    have hpos : (0 : NNReal) < (Fintype.card (Equiv.Perm (Fin m)) : NNReal) := by
      exact_mod_cast hcard_pos
    exact ne_of_gt hpos
  have hscalar_eq :
      (Fintype.card (Equiv.Perm (Fin m)) : ENNReal)⁻¹ =
        (((Fintype.card (Equiv.Perm (Fin m)) : NNReal)⁻¹ : NNReal) : ENNReal) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_inv hcard_ne]
  have h_mix : mixtureMeasure m k μ =
      ((Fintype.card (Equiv.Perm (Fin m)) : NNReal)⁻¹) •
        (∑ π : Equiv.Perm (Fin m), P π) := by
    dsimp [mixtureMeasure, P]
    rw [hscalar_eq]
    exact (ENNReal.smul_def ((Fintype.card (Equiv.Perm (Fin m)) : NNReal)⁻¹)
      (∑ π : Equiv.Perm (Fin m), conditionalMeasure m k μ π)).symm
  have h_scalar : Measure.rnDeriv (mixtureMeasure m k μ) Q =ᵐ[Q]
      fun y => ((Fintype.card (Equiv.Perm (Fin m)) : NNReal)⁻¹) •
        Measure.rnDeriv (∑ π : Equiv.Perm (Fin m), P π) Q y := by
    rw [h_mix]
    exact Measure.rnDeriv_smul_left
      (ν := (∑ π : Equiv.Perm (Fin m), P π)) (μ := Q)
      (r := (Fintype.card (Equiv.Perm (Fin m)) : NNReal)⁻¹)
  filter_upwards [h_scalar, h_sum Finset.univ, h_eval] with y hy_scalar hy_sum hy_eval
  have htop : ∀ π : Equiv.Perm (Fin m), Measure.rnDeriv (P π) Q y ≠ ⊤ := by
    intro π hπtop
    have hzero : (Measure.rnDeriv (P π) Q y).toReal = 0 := by simp [hπtop]
    have hpos : 0 < L π y := Real.exp_pos _
    rw [hy_eval π] at hzero
    linarith
  have hsum_toReal :
      (Measure.rnDeriv (∑ π : Equiv.Perm (Fin m), P π) Q y).toReal =
        ∑ π : Equiv.Perm (Fin m), L π y := by
    rw [hy_sum]
    rw [ENNReal.toReal_sum (fun π _ => htop π)]
    exact Finset.sum_congr rfl (fun π _ => hy_eval π)
  change (Measure.rnDeriv (mixtureMeasure m k μ) Q y).toReal =
    (1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) *
      ∑ π : Equiv.Perm (Fin m), L π y
  rw [hy_scalar, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, hsum_toReal]
  have hcoef :
      ((((Fintype.card (Equiv.Perm (Fin m)) : NNReal)⁻¹ : NNReal) : ENNReal).toReal) =
        (1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) := by
    rw [ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, one_div]
  rw [hcoef]
  /- @proof-region region.target-node.session.0cbbb7ff91ac7226 end -/

end Statlib.Imported

