import Lean
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Vocabulary
import ProverJobs.job_paper_1f269690e11e4a14bac65dd77123e07b.Base

namespace PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b

open scoped BigOperators
open Classical Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b.Statlib.Imported

open scoped BigOperators
open Classical Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3521513866_8f122286 : ∀ (p q : ℕ)
    (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
    (hunit : ∀ i ∈ I, ∑ k : Fin q, (W i k) ^ 2 = 1)
    (horth : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∑ k : Fin q, W i k * W j k = 0),
    subOpNorm W I Finset.univ ≤ 1 := by
  /- @proof-region region.target-node.session.31cc6d63611e6d4f begin -/
  intro p q W I hunit horth
  classical
  set v : {i : Fin p // i ∈ I} → EuclideanSpace ℝ {k : Fin q // k ∈ Finset.univ} :=
    fun i => WithLp.toLp 2 (fun k => W i.1 k.1) with hv
  have hv_ofLp : ∀ (i : {i : Fin p // i ∈ I}) (k : {k : Fin q // k ∈ Finset.univ}),
      (v i).ofLp k = W i.1 k.1 := by
    intro i k
    simp only [hv, WithLp.ofLp_toLp]
  have hcoe : ∀ g : Fin q → ℝ,
      (∑ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))}, g k.1) = ∑ k : Fin q, g k := by
    intro g
    simp
  have horthon : Orthonormal ℝ v := by
    constructor
    · intro i
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))},
          ‖(v i).ofLp k‖ ^ 2 = 1 := by
        have h2 : ∀ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))},
            ‖(v i).ofLp k‖ ^ 2 = (W i.1 k.1) ^ 2 := by
          intro k
          rw [hv_ofLp]
          simp
        calc ∑ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))}, ‖(v i).ofLp k‖ ^ 2
            = ∑ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))}, (W i.1 k.1) ^ 2 :=
              Finset.sum_congr rfl (fun k _ => h2 k)
          _ = ∑ k : Fin q, (W i.1 k) ^ 2 := by
              simpa using hcoe (fun k => (W i.1 k) ^ 2)
          _ = 1 := hunit i.1 i.2
      rw [hsum, Real.sqrt_one]
    · intro i j hij
      rw [PiLp.inner_apply]
      have h2 : ∀ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))},
          inner ℝ ((v i).ofLp k) ((v j).ofLp k) = W j.1 k.1 * W i.1 k.1 := by
        intro k
        rw [hv_ofLp, hv_ofLp]
        simp [mul_comm]
      calc ∑ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))},
              inner ℝ ((v i).ofLp k) ((v j).ofLp k)
          = ∑ k : {k : Fin q // k ∈ (Finset.univ : Finset (Fin q))}, W j.1 k.1 * W i.1 k.1 :=
            Finset.sum_congr rfl (fun k _ => h2 k)
        _ = ∑ k : Fin q, W j.1 k * W i.1 k := by
            simpa using hcoe (fun k => W j.1 k * W i.1 k)
        _ = 0 := horth j.1 j.2 i.1 i.2 (fun h => hij (Subtype.ext h).symm)
  have hcoord : ∀ (x : EuclideanSpace ℝ {k : Fin q // k ∈ Finset.univ})
      (i : {i : Fin p // i ∈ I}),
      ((subMat W I Finset.univ).toEuclideanLin x).ofLp i
        = ∑ k : {k : Fin q // k ∈ Finset.univ}, x.ofLp k * W i.1 k.1 := by
    intro x i
    rw [Matrix.ofLp_toEuclideanLin_apply]
    simp [subMat, Matrix.mulVec, dotProduct, mul_comm]
  have hinner : ∀ (x : EuclideanSpace ℝ {k : Fin q // k ∈ Finset.univ})
      (i : {i : Fin p // i ∈ I}),
      inner ℝ (v i) x = ∑ k : {k : Fin q // k ∈ Finset.univ}, x.ofLp k * W i.1 k.1 := by
    intro x i
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hv_ofLp]
    simp [mul_comm]
  have hbound :
      ‖LinearMap.toContinuousLinearMap (subMat W I Finset.univ).toEuclideanLin‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul]
    have happ : (LinearMap.toContinuousLinearMap (subMat W I Finset.univ).toEuclideanLin) x
        = (subMat W I Finset.univ).toEuclideanLin x := rfl
    rw [happ]
    have hsq : ‖(subMat W I Finset.univ).toEuclideanLin x‖ ^ 2
        = ∑ i : {i : Fin p // i ∈ I}, ‖inner ℝ (v i) x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hcoord x i, hinner x i]
    have hbessel : ∑ i : {i : Fin p // i ∈ I}, ‖inner ℝ (v i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa using Orthonormal.sum_inner_products_le (𝕜 := ℝ) x horthon (s := Finset.univ)
    have hmain : ‖(subMat W I Finset.univ).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hsq]
      exact hbessel
    have hle : ‖(subMat W I Finset.univ).toEuclideanLin x‖ ≤ ‖x‖ := by
      have h := Real.sqrt_le_sqrt hmain
      simpa using h
    exact hle
  simp only [subOpNorm]
  rw [← NNReal.coe_le_coe]
  simpa using hbound
  /- @proof-region region.target-node.session.31cc6d63611e6d4f end -/

end Statlib.Imported

