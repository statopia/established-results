import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Vocabulary
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem orthogonal_reference_inverse_bound_d2a364b3 : ∀ (r : ℕ) (hr : 1 ≤ r)
    (H S : Matrix (Fin r) (Fin r) ℝ)
    (hOrth : S.transpose * S = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      S * S.transpose = (1 : Matrix (Fin r) (Fin r) ℝ))
    (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hclose :
      Statlib.HighDim.MatrixAnalysis.opNorm (H - S) ≤ d),
    IsUnit H ∧
      Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ ≤ (1 : ℝ) / (1 - d) := by
  /- @proof-region region.target-node.session.0a7058a65794a98a begin -/
  intro r hr H S hOrth d hd0 hd1 hclose
  classical
  haveI : Nonempty (Fin r) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hr⟩⟩
  have hSunit : IsUnit S :=
    ⟨⟨S, S.transpose, hOrth.2, hOrth.1⟩, rfl⟩
  have hS_norm_eq :
      Statlib.HighDim.MatrixAnalysis.opNorm S = ‖S‖ :=
    Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 S
  have hStarS : (star S : Matrix (Fin r) (Fin r) ℝ) = S.transpose := by
    ext i j
    simp
  let E : Matrix (Fin r) (Fin r) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    Matrix.toEuclideanCLM
  let T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) := E.toFun S
  have hT_star : star T = E.toFun S.transpose := by
    dsimp [T]
    rw [← hStarS]
    exact (map_star E S).symm
  have hT_star_mul : star T * T = 1 := by
    rw [hT_star]
    calc
      E.toFun S.transpose * E.toFun S = E.toFun (S.transpose * S) :=
        (map_mul E S.transpose S).symm
      _ = E.toFun (1 : Matrix (Fin r) (Fin r) ℝ) := by rw [hOrth.1]
      _ = 1 := map_one E
  have hT_norm_sq : ‖T‖ * ‖T‖ = 1 := by
    calc
      ‖T‖ * ‖T‖ = ‖star T * T‖ :=
        (CStarRing.norm_star_mul_self (x := T)).symm
      _ = ‖(1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))‖ := by
        rw [hT_star_mul]
      _ = 1 := CStarRing.norm_one
  have hT_norm : ‖T‖ = 1 := by
    have hnonneg : 0 ≤ ‖T‖ := norm_nonneg T
    nlinarith
  have hS_opNorm : Statlib.HighDim.MatrixAnalysis.opNorm S = 1 := by
    rw [hS_norm_eq]
    calc
      ‖S‖ = ‖T‖ :=
        (Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real S).symm
      _ = 1 := hT_norm
  let K : Matrix (Fin r) (Fin r) ℝ := S.transpose * (H - S)
  have hS_T_opNorm : Statlib.HighDim.MatrixAnalysis.opNorm S.transpose = 1 := by
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_transpose, hS_opNorm]
  have hK_opNorm : Statlib.HighDim.MatrixAnalysis.opNorm K ≤ d := by
    calc
      Statlib.HighDim.MatrixAnalysis.opNorm K
          = ‖K‖ := Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 K
      _ ≤ ‖S.transpose‖ * ‖H - S‖ := norm_mul_le _ _
      _ = Statlib.HighDim.MatrixAnalysis.opNorm S.transpose *
            Statlib.HighDim.MatrixAnalysis.opNorm (H - S) := by
          rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
            Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      _ = Statlib.HighDim.MatrixAnalysis.opNorm (H - S) := by
          rw [hS_T_opNorm, one_mul]
      _ ≤ d := hclose
  have hK_norm_lt : ‖K‖ < 1 := by
    rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact lt_of_le_of_lt hK_opNorm hd1
  have hunitK : IsUnit (1 + K) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -K)
      (by simpa using hK_norm_lt)
    simpa using h
  have hH_eq : H = S * (1 + K) := by
    dsimp [K]
    rw [mul_add, mul_one, ← mul_assoc, hOrth.2, one_mul]
    abel
  have hHunit : IsUnit H := by
    rw [hH_eq]
    exact hSunit.mul hunitK
  let x : Matrix (Fin r) (Fin r) ℝ := -K
  have hx_norm : ‖x‖ < 1 := by
    simpa [x] using hK_norm_lt
  have hx_summable :
      Summable (fun n : ℕ => x ^ n) :=
    HasSummableGeomSeries.summable_geometric_of_norm_lt_one x hx_norm
  have hsum : HasSum (fun n : ℕ => x ^ n) (∑' n : ℕ, x ^ n) :=
    hx_summable.hasSum
  have hOne_matrix_norm : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1 := by
    rw [← Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real
      (1 : Matrix (Fin r) (Fin r) ℝ)]
    change ‖E.toFun (1 : Matrix (Fin r) (Fin r) ℝ)‖ = 1
    have hEone : E.toFun (1 : Matrix (Fin r) (Fin r) ℝ) =
        (1 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
      map_one E
    rw [hEone]
    exact CStarRing.norm_one
  have hsum_mul_left :
      HasSum (fun n : ℕ => (1 - x) * x ^ n)
        ((1 - x) * (∑' n : ℕ, x ^ n)) :=
    hsum.mul_left (1 - x)
  have hshift :
      HasSum (fun n : ℕ => x ^ (n + 1))
        ((∑' n : ℕ, x ^ n) - 1) := by
    have h := (hasSum_nat_add_iff'
      (f := fun n : ℕ => x ^ n)
      (g := ∑' n : ℕ, x ^ n) 1).mpr hsum
    simpa using h
  have hdiff_sum :
      HasSum (fun n : ℕ => x ^ n - x ^ (n + 1)) 1 := by
    have h := hsum.sub hshift
    simpa using h
  have hseq_eq :
      (fun n : ℕ => (1 - x) * x ^ n) =
        (fun n : ℕ => x ^ n - x ^ (n + 1)) := by
    funext n
    rw [sub_mul, one_mul, pow_succ']
  have hleft_sum :
      HasSum (fun n : ℕ => (1 - x) * x ^ n) 1 := by
    rw [hseq_eq]
    exact hdiff_sum
  have hprod_x : (1 - x) * (∑' n : ℕ, x ^ n) = 1 :=
    hsum_mul_left.unique hleft_sum
  have hprod_K : (1 + K) * (∑' n : ℕ, x ^ n) = 1 := by
    simpa [x] using hprod_x
  have hInvK_eq : (1 + K)⁻¹ = ∑' n : ℕ, x ^ n :=
    Matrix.inv_eq_right_inv hprod_K
  have hK_norm_le : ‖K‖ ≤ d := by
    rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact hK_opNorm
  have hx_le_d : ‖x‖ ≤ d := by
    simpa [x] using hK_norm_le
  have hInvK_bound : ‖(1 + K)⁻¹‖ ≤ (1 - d)⁻¹ := by
    rw [hInvK_eq]
    calc
      ‖∑' n : ℕ, x ^ n‖
          ≤ ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ - 1 + (1 - ‖x‖)⁻¹ :=
        tsum_geometric_le_of_norm_lt_one x hx_norm
      _ = (1 - ‖x‖)⁻¹ := by
        rw [hOne_matrix_norm]
        ring
      _ ≤ (1 - d)⁻¹ := by
        have hpos : 0 < 1 - d := by linarith
        have hle : 1 - d ≤ 1 - ‖x‖ := by linarith
        gcongr
  constructor
  · exact hHunit
  · rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    have hKK_inv : (1 + K) * (1 + K)⁻¹ = 1 := by
      rw [hInvK_eq]
      exact hprod_K
    have hH_right_inv : H * ((1 + K)⁻¹ * S.transpose) = 1 := by
      rw [hH_eq]
      calc
        S * (1 + K) * ((1 + K)⁻¹ * S.transpose)
            = S * ((1 + K) * (1 + K)⁻¹) * S.transpose := by
              noncomm_ring
        _ = S * 1 * S.transpose := by rw [hKK_inv]
        _ = 1 := by simpa using hOrth.2
    have hH_inv_eq : H⁻¹ = (1 + K)⁻¹ * S.transpose :=
      Matrix.inv_eq_right_inv hH_right_inv
    have hST_norm : ‖S.transpose‖ = 1 := by
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact hS_T_opNorm
    calc
      ‖H⁻¹‖ = ‖(1 + K)⁻¹ * S.transpose‖ := by rw [hH_inv_eq]
      _ ≤ ‖(1 + K)⁻¹‖ * ‖S.transpose‖ := norm_mul_le _ _
      _ = ‖(1 + K)⁻¹‖ := by rw [hST_norm, mul_one]
      _ ≤ (1 - d)⁻¹ := hInvK_bound
      _ = (1 : ℝ) / (1 - d) := by rw [one_div]
  /- @proof-region region.target-node.session.0a7058a65794a98a end -/

end Statlib.Imported
-- Main formalization revision ab01cd5ff41bbf2b13f00c1a

