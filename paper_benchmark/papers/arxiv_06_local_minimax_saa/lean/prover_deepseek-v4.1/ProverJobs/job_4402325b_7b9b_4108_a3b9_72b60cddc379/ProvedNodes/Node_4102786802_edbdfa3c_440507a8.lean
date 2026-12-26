import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1048291072_da609a20_be03f014

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem singular_gaussian_kernel_fiber_measurability_edbdfa3c : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (theta : Vec d),
    (∀ w : Vec d, Sigma.mulVec w = 0 → ∀ i : Fin n,
      ∀ᵐ x ∂(sampleMeasure n theta Sigma), eucDot w (x i) = eucDot w theta) ∧
    (∀ v : Vec d,
      (∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0) →
      Tendsto
        (fun s : ℝ =>
          sSup { r : ℝ |
            ∃ A : Set (Fin n → Vec d),
              MeasurableSet A ∧
              r = |((sampleMeasure n (theta + s • v) Sigma) A).toReal -
                    ((sampleMeasure n theta Sigma) A).toReal| })
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))) := by
  /- @proof-region region.target-node.session.46b723b19b788f43 begin -/
  intro d n hn Sigma hSigma_symm hSigma_psd theta
  refine ⟨?_, ?_⟩
  · intro w hw i
    have hnpos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    let A : Matrix (Fin d) (Fin d) ℝ := hSigma_psd.sqrt
    have hmat : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
      rw [hSigma_symm]
      ext j k
      simp
      ring
    have hgauss_def :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma =
          Measure.map
            (fun y : Vec d => theta + A.mulVec y)
            (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal)) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [hmat]
      exact dif_pos hSigma_psd
    have hHerm : Sigma.IsHermitian := hSigma_psd.isHermitian
    let U : Matrix (Fin d) (Fin d) ℝ := hHerm.eigenvectorUnitary
    let D : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal (fun j => Real.sqrt (hHerm.eigenvalues j))
    have hUU : star U * U = 1 := by
      simpa [U] using Matrix.UnitaryGroup.star_mul_self hHerm.eigenvectorUnitary
    have hAeq : A = U * D * star U := by
      unfold A Matrix.PosSemidef.sqrt
      rfl
    have hsq : A * A = Sigma := by
      have hSigeq : Sigma = U * Matrix.diagonal (fun j => hHerm.eigenvalues j) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id]
          using hHerm.spectral_theorem
      rw [hAeq, hSigeq]
      calc
        (U * D * star U) * (U * D * star U)
            = U * D * (star U * U) * D * star U := by noncomm_ring
        _ = U * D * (1 : Matrix (Fin d) (Fin d) ℝ) * D * star U := by rw [hUU]
        _ = U * (D * D) * star U := by noncomm_ring
        _ = U * Matrix.diagonal (fun j => hHerm.eigenvalues j) * star U := by
          congr 2
          dsimp [D]
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext j
          exact Real.mul_self_sqrt (hSigma_psd.eigenvalues_nonneg j)
    have hDstar : star D = D := by
      change D.conjTranspose = D
      dsimp [D]
      rw [Matrix.diagonal_conjTranspose]
      congr 1
    have hAstar : star A = A := by
      rw [hAeq]
      simp only [star_mul, star_star, hDstar, Matrix.mul_assoc]
    have hAherm : A.IsHermitian := by
      change star A = A
      exact hAstar
    have hAw : A.mulVec w = 0 := by
      have hconjA : A.conjTranspose = A := hAherm.eq
      apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero A w).mp
      rw [hconjA, hsq]
      exact hw
    have hAtrans : A.transpose = A := by
      have hconjA : A.conjTranspose = A := hAherm.eq
      ext j k
      rw [Matrix.transpose_apply]
      have hjk := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j k) hconjA
      change A.conjTranspose j k = A j k at hjk
      rw [Matrix.conjTranspose_apply] at hjk
      simpa using hjk
    have hvec : Matrix.vecMul w A = A.transpose.mulVec w := by
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, Matrix.transpose_apply]
      rw [dotProduct_comm]
    have hdot_swap : ∀ z : Vec d,
        eucDot w (A.mulVec z) = eucDot (A.transpose.mulVec w) z := by
      intro z
      change w ⬝ᵥ (A.mulVec z) = (A.transpose.mulVec w) ⬝ᵥ z
      rw [Matrix.dotProduct_mulVec, hvec]
    have hdot_zero : ∀ z : Vec d, eucDot w (A.mulVec z) = 0 := by
      intro z
      rw [hdot_swap z, hAtrans, hAw]
      simp [eucDot]
    have hF_eval : ∀ y : Vec d,
        eucDot w (theta + A.mulVec y) = eucDot w theta := by
      intro y
      calc
        eucDot w (theta + A.mulVec y)
            = eucDot w theta + eucDot w (A.mulVec y) := by
              simp [eucDot, mul_add, Finset.sum_add_distrib]
        _ = eucDot w theta := by rw [hdot_zero y, add_zero]
    have hA_meas : Measurable (fun y : Vec d => A.mulVec y) := by
      apply measurable_pi_iff.mpr
      intro r
      simp only [Matrix.mulVec]
      measurability
    have hF_meas : Measurable (fun y : Vec d => theta + A.mulVec y) := by
      exact measurable_const.add hA_meas
    have hcont_eval : Continuous (fun z : Vec d => eucDot w z) := by
      unfold eucDot
      continuity
    have hset_meas : MeasurableSet {z : Vec d | eucDot w z = eucDot w theta} := by
      exact (isClosed_eq hcont_eval continuous_const).measurableSet
    let F : Vec d → Vec d := fun y => theta + A.mulVec y
    let gamma : Measure (Vec d) :=
      Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal)
    have hF_ae :
        ∀ᵐ z ∂(Measure.map F gamma), eucDot w z = eucDot w theta := by
      rw [ae_map_iff hF_meas.aemeasurable hset_meas]
      exact Filter.Eventually.of_forall hF_eval
    have hpi_ae :
        ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.map F gamma),
          eucDot w (x i) = eucDot w theta := by
      have hpiall :
          ∀ᶠ x in Filter.pi (fun _ : Fin n => ae (Measure.map F gamma)),
            ∀ j : Fin n, (j = i → eucDot w (x j) = eucDot w theta) := by
        refine Filter.eventually_pi (ι := Fin n) (α := fun _ : Fin n => Vec d)
          (f := fun _ : Fin n => ae (Measure.map F gamma))
          (p := fun (j : Fin n) (z : Vec d) => j = i → eucDot w z = eucDot w theta) ?_
        intro j
        by_cases hji : j = i
        · subst j
          filter_upwards [hF_ae] with z hz _
          exact hz
        · exact Filter.Eventually.of_forall (fun z h => (hji h).elim)
      have hprod :
          ∀ᵐ x ∂(Measure.pi fun _ : Fin n => Measure.map F gamma),
            ∀ j : Fin n, (j = i → eucDot w (x j) = eucDot w theta) :=
        Measure.ae_pi_le_pi hpiall
      filter_upwards [hprod] with x hx
      exact hx i rfl
    simpa [sampleMeasure, hgauss_def, F, gamma] using hpi_ae
  · intro v hv
    exact sample_measure_tv_tendsto_of_kernel_orthogonal_da609a20
      d n hn Sigma hSigma_symm hSigma_psd theta v hv
  /- @proof-region region.target-node.session.46b723b19b788f43 end -/

end Statlib.Imported

