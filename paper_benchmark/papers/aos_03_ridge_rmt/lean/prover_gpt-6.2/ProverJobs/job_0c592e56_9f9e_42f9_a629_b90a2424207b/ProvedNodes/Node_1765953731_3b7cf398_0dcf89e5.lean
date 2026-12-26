import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_rank_one_inverse_row_trace_update_3b7cf398 : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (hA : A.PosDef),
    let J : Matrix (Fin d) (Fin d) ℝ := A⁻¹
    let Q : Matrix (Fin d) (Fin d) ℝ := (A + Matrix.vecMulVec x x)⁻¹
    let q : ℝ := dotProduct x (J.mulVec x)
    let opNorm (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) B‖
    0 ≤ q ∧ 0 < 1 + q ∧
      Matrix.vecMul x Q = (1 + q)⁻¹ • Matrix.vecMul x J ∧
      (∀ M : Matrix (Fin d) (Fin d) ℝ,
        |Matrix.trace ((J - Q) * M)| ≤ opNorm J * opNorm M) := by
  /- @proof-region region.target-node.session.102ea45f7e167ae3 begin -/
  intro d A x hA J Q q opNorm
  let H : Matrix (Fin d) (Fin d) ℝ := A + Matrix.vecMulVec x x
  let w := J.mulVec x
  let k : ℝ := (1 + q)⁻¹
  have hJ : J.PosDef := hA.inv
  have hH : H.PosDef := hA.add_posSemidef (by
    simpa using Matrix.posSemidef_vecMulVec_self_star x)
  have hQ : Q.PosDef := hH.inv
  have hJA : J * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hHQ : H * Q = 1 := Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hJn (v : Fin d → ℝ) : 0 ≤ dotProduct v (J.mulVec v) := by
    simpa using hJ.posSemidef.dotProduct_mulVec_nonneg v
  have hQn (v : Fin d → ℝ) : 0 ≤ dotProduct v (Q.mulVec v) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg v
  have hq : 0 ≤ q := hJn x
  have hp : 0 < 1 + q := by linarith
  have hk : 0 ≤ k := inv_nonneg.mpr hp.le
  have hkp : k * (1 + q) = 1 := by
    dsimp [k]
    field_simp [ne_of_gt hp]
  have hsym : J.transpose = J := by
    ext i j
    simpa using congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B i j) hJ.isHermitian.eq
  have hwA : Matrix.vecMul w A = x := by
    dsimp [w]
    rw [Matrix.vecMul_mulVec, hsym, hJA, Matrix.vecMul_one]
  have hwJ : Matrix.vecMul x J = w := by
    funext i
    change (∑ j, x j * J j i) = ∑ j, J i j * x j
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (x j), show J j i = J i j from
      congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B i j) hsym]
  have hxq : dotProduct x w = q := rfl
  have hwq : dotProduct w x = q := by
    change (∑ j, w j * x j) = q
    rw [← hxq]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hrow : Matrix.vecMul x Q = k • w := by
    have he : Matrix.vecMul w H = (1 + q) • x := by
      dsimp only [H]
      rw [Matrix.vecMul_add, hwA, Matrix.vecMul_vecMulVec, hwq, add_smul, one_smul]
    calc
      Matrix.vecMul x Q = Matrix.vecMul (k • Matrix.vecMul w H) Q := by
        rw [he, smul_smul, hkp, one_smul]
      _ = k • Matrix.vecMul (Matrix.vecMul w H) Q := by
        funext i
        change (∑ j, (k * Matrix.vecMul w H j) * Q j i) =
          k * ∑ j, Matrix.vecMul w H j * Q j i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _)
      _ = k • w := by rw [Matrix.vecMul_vecMul, hHQ, Matrix.vecMul_one]
  refine ⟨hq, hp, hwJ ▸ hrow, ?_⟩
  have hJH : J * H = 1 + Matrix.vecMulVec w x := by
    change J * (A + Matrix.vecMulVec x x) = _
    rw [mul_add, hJA, Matrix.mul_vecMulVec]
  have hdiff : J - Q = k • Matrix.vecMulVec w w := by
    calc
      J - Q = (J * H) * Q - Q := by rw [mul_assoc, hHQ, Matrix.mul_one]
      _ = Matrix.vecMulVec w x * Q := by rw [hJH, add_mul, Matrix.one_mul, add_sub_cancel_left]
      _ = k • Matrix.vecMulVec w w := by
        rw [Matrix.vecMulVec_mul, hrow]
        ext i j
        change w i * (k * w j) = k * (w i * w j)
        ring
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  let s : ℝ := ‖u‖ ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  have hww : dotProduct w w = s := by
    change dotProduct w w = ‖u‖ ^ 2
    rw [← real_inner_self_eq_norm_sq u, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u]
  have hbound (B : Matrix (Fin d) (Fin d) ℝ) :
      |dotProduct w (B.mulVec w)| ≤ opNorm B * s := by
    let T := Matrix.toEuclideanCLM (𝕜 := ℝ) B
    have hin : inner ℝ u (T u) = dotProduct w (B.mulVec w) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change dotProduct (((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) B (WithLp.toLp 2 w)).ofLp) (star w) = _
      rw [Matrix.toEuclideanCLM_toLp, dotProduct_comm]
      simp
    rw [← hin]
    calc
      |inner ℝ u (T u)| ≤ ‖u‖ * ‖T u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _)
      _ = opNorm B * s := by change _ = ‖T‖ * ‖u‖ ^ 2; ring
  have hquad : dotProduct w ((J - Q).mulVec w) = (k * s) * s := by
    rw [hdiff]
    have hv : (Matrix.vecMulVec w w).mulVec w = (dotProduct w w) • w := by
      rw [Matrix.vecMulVec_mulVec]
      ext i
      change w i * dotProduct w w = dotProduct w w * w i
      exact mul_comm _ _
    rw [show (k • Matrix.vecMulVec w w).mulVec w = k • (Matrix.vecMulVec w w).mulVec w by
      ext i
      change (∑ j, (k * (w i * w j)) * w j) = k * ∑ j, (w i * w j) * w j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => mul_assoc _ _ _),
      hv, smul_smul, dotProduct_smul, hww]
    rfl
  have hcap : k * s ≤ opNorm J := by
    have hjbound := (le_abs_self _).trans (hbound J)
    rw [Matrix.sub_mulVec, dotProduct_sub] at hquad
    have hle : (k * s) * s ≤ opNorm J * s := by linarith [hQn w]
    rcases hs.eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_right hle hpos
  intro M
  rw [hdiff, Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul,
    Matrix.trace_vecMulVec, dotProduct_comm w (Matrix.vecMul w M), ← Matrix.dotProduct_mulVec]
  change |k * dotProduct w (M.mulVec w)| ≤ _
  rw [abs_mul, abs_of_nonneg hk]
  calc
    k * |dotProduct w (M.mulVec w)| ≤ k * (opNorm M * s) :=
      mul_le_mul_of_nonneg_left (hbound M) hk
    _ = (k * s) * opNorm M := by ring
    _ ≤ opNorm J * opNorm M := mul_le_mul_of_nonneg_right hcap (norm_nonneg _)
  /- @proof-region region.target-node.session.102ea45f7e167ae3 end -/

end Statlib.Imported

