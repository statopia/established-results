import Lean
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Vocabulary
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Base
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.ProvedNodes.Node_2547241371_f777d3a9_c85c06e3

namespace PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab

open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2
open EigenvectorLemma2

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2

set_option autoImplicit false in
theorem projector_distance_03f9bced : ∀ (n r : ℕ) (hr : 0 < r)
    (U V : Matrix (Fin n) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1),
    let H : Matrix (Fin r) (Fin r) ℝ := Uᵀ * V
    let mu : ℝ := 1 - ‖H - matrixSign H‖
    let P : Matrix (Fin n) (Fin n) ℝ := U * Uᵀ
    let Pstar : Matrix (Fin n) (Fin n) ℝ := V * Vᵀ
    let Z : Matrix (Fin n) (Fin n) ℝ := P - Pstar
    let W : Matrix (Fin n) (Fin r) ℝ := (1 - P) * V
    ‖Z‖ ^ 2 = ‖W‖ ^ 2 ∧ ‖W‖ ^ 2 = 1 - mu ^ 2 := by
  /- @proof-region region.target-node.session.48a9e5cd98dc5941 begin -/
  intro n r hr U V hU hV H mu P Pstar Z W
  have hnormT {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose A
  have hnormSq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
      ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self A
  have hI : ‖(1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hUn : ‖U‖ ≤ 1 := by
    have h := hnormSq U
    rw [hU] at h
    nlinarith [norm_nonneg U]
  have hVn : ‖V‖ ≤ 1 := by
    have h := hnormSq V
    rw [hV] at h
    nlinarith [norm_nonneg V]
  have hH : ‖H‖ ≤ 1 := by
    calc
      ‖H‖ ≤ ‖Uᵀ‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (by rwa [hnormT]) hVn (norm_nonneg V) zero_le_one
      _ = 1 := by simp
  obtain ⟨_, _, hHHt, hHtH, _⟩ := sign_singular_profile_f777d3a9 r hr H hH
  change ‖(1 : Matrix (Fin r) (Fin r) ℝ) - H * Hᵀ‖ = 1 - mu ^ 2 at hHHt
  change ‖(1 : Matrix (Fin r) (Fin r) ℝ) - Hᵀ * H‖ = 1 - mu ^ 2 at hHtH
  let Q : Matrix (Fin n) (Fin n) ℝ := 1 - P
  have hPt : Pᵀ = P := by simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPst : Pstarᵀ = Pstar := by
    simp only [Pstar, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPP : P * P = P := by
    change (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]
  have hPstarPstar : Pstar * Pstar = Pstar := by
    change (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV, Matrix.one_mul]
  have hQt : Qᵀ = Q := by simp only [Q, Matrix.transpose_sub, Matrix.transpose_one, hPt]
  have hQQ : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    simp only [mul_sub, sub_mul, one_mul, hPP, sub_self, mul_one, sub_zero]
  have hPQ : P * Q = 0 := by simp only [Q, mul_sub, mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by simp only [Q, sub_mul, one_mul, hPP, sub_self]
  have hHT : Hᵀ = Vᵀ * U := by
    simp only [H, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hWt : Wᵀ = Vᵀ * Q := by
    change (Q * V)ᵀ = _
    rw [Matrix.transpose_mul, hQt]
  have hWGram : Wᵀ * W = 1 - Hᵀ * H := by
    rw [hWt, hHT]
    change (Vᵀ * Q) * (Q * V) = 1 - (Vᵀ * U) * (Uᵀ * V)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q V, hQQ]
    change Vᵀ * ((1 - U * Uᵀ) * V) = _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hV, Matrix.mul_assoc]
  have hW : ‖W‖ ^ 2 = 1 - mu ^ 2 := (hnormSq W).symm.trans (by rwa [hWGram])
  let B := P * (1 - Pstar) * P
  let C := Q * Pstar * Q
  have hB : B = U * (1 - H * Hᵀ) * Uᵀ := by
    have hprod : P * Pstar * P = U * (H * Hᵀ) * Uᵀ := by
      rw [hHT]
      change (U * Uᵀ) * (V * Vᵀ) * (U * Uᵀ) = U * ((Uᵀ * V) * (Vᵀ * U)) * Uᵀ
      simp only [Matrix.mul_assoc]
    simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP, hprod]
    rfl
  have hC : C = W * Wᵀ := by
    rw [hWt]
    change Q * (V * Vᵀ) * Q = (Q * V) * (Vᵀ * Q)
    simp only [Matrix.mul_assoc]
  have hZsq : Z * Z = B + C := by
    change (P - Pstar) * (P - Pstar) = P * (1 - Pstar) * P + (1 - P) * Pstar * (1 - P)
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPP, hPstarPstar]
    abel
  have hZt : Zᵀ = Z := by simp only [Z, Matrix.transpose_sub, hPt, hPst]
  have hZnorm : ‖Z * Z‖ = ‖Z‖ ^ 2 := by simpa only [hZt] using hnormSq Z
  let t : ℝ := 1 - mu ^ 2
  have ht : 0 ≤ t := by
    change 0 ≤ 1 - mu ^ 2
    rw [← hW]
    exact sq_nonneg _
  have hUnt : ‖Uᵀ‖ ≤ 1 := by simpa only [hnormT] using hUn
  have hmul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (D : Matrix (Fin b) (Fin c) ℝ)
      (hA : ‖A‖ ≤ 1) : ‖A * D‖ ≤ ‖D‖ := by
    calc
      ‖A * D‖ ≤ ‖A‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg D)
      _ = ‖D‖ := one_mul _
  have hm r₀ (D : Matrix (Fin r) (Fin r₀) ℝ) : ‖U * D‖ = ‖D‖ := by
    apply le_antisymm (hmul _ _ hUn)
    have h := hmul Uᵀ (U * D) hUnt
    rwa [← Matrix.mul_assoc, hU, Matrix.one_mul] at h
  have hBn : ‖B‖ = t := by
    rw [hB, ← hnormT (U * (1 - H * Hᵀ) * Uᵀ)]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hm, hnormT, hm]
    exact hHHt
  have hCn : ‖C‖ = t := by
    rw [hC]
    simpa only [Matrix.transpose_transpose, hnormT, hW] using hnormSq Wᵀ
  have hPn : ‖P‖ ≤ 1 := (hmul _ _ hUn).trans hUnt
  have hPB : P * B = B := by
    change P * (P * (1 - Pstar) * P) = _
    rw [← mul_assoc, ← mul_assoc, hPP]
  have hBP : B * P = B := by
    change P * (1 - Pstar) * P * P = _
    rw [mul_assoc, hPP]
  have hCQ : C * Q = C := by
    change Q * Pstar * Q * Q = _
    rw [mul_assoc, hQQ]
  have hPC : P * C = 0 := by
    change P * (Q * Pstar * Q) = 0
    rw [← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul]
  have hlo : t ≤ ‖B + C‖ := by
    have h := hmul P (B + C) hPn
    rwa [mul_add, hPB, hPC, add_zero, hBn] at h
  have hup : ‖B + C‖ ≤ t := by
    let E := EuclideanSpace ℝ (Fin n)
    let F : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] (E →L[ℝ] E) := Matrix.toEuclideanCLM
    have horth (x y : E) : inner ℝ (F P x) (F Q y) = 0 := by
      have hpstar : star P = P := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hPt]
      have hpAdj : (F P).adjoint = F P := by
        simpa only [hpstar, ContinuousLinearMap.star_eq_adjoint] using
          (StarRingEquivClass.map_star F P).symm
      have hpq : F P (F Q y) = 0 := by
        rw [← ContinuousLinearMap.mul_apply, ← map_mul, hPQ, map_zero]
        simp
      rw [← ContinuousLinearMap.adjoint_inner_right, hpAdj, hpq]
      simp
    have hsum (x : E) : F P x + F Q x = x := by
      have h : P + Q = 1 := by change P + (1 - P) = 1; abel
      have h' : F (P + Q) x = x := by rw [h, map_one]; rfl
      simpa only [map_add, ContinuousLinearMap.add_apply] using h'
    have ha (x : E) : F B (F P x) = F B x := by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, hBP]
    have hb (x : E) : F C (F Q x) = F C x := by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, hCQ]
    have hQC : Q * C = C := by
      change Q * (Q * Pstar * Q) = _
      rw [← mul_assoc, ← mul_assoc, hQQ]
    have hab (x : E) : inner ℝ (F B x) (F C x) = 0 := by
      have h := horth (F B x) (F C x)
      rwa [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply,
        ← map_mul, ← map_mul, hPB, hQC] at h
    change ‖B + C‖ ≤ t
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    change ‖F (B + C)‖ ≤ t
    apply ContinuousLinearMap.opNorm_le_bound _ ht
    intro x
    have h₁ : ‖F B x‖ ≤ t * ‖F P x‖ := by
      have h := (F B).le_opNorm (F P x)
      have hnorm : ‖F B‖ = t := (Matrix.l2_opNorm_toEuclideanCLM B).trans hBn
      rwa [ha, hnorm] at h
    have h₂ : ‖F C x‖ ≤ t * ‖F Q x‖ := by
      have h := (F C).le_opNorm (F Q x)
      have hnorm : ‖F C‖ = t := (Matrix.l2_opNorm_toEuclideanCLM C).trans hCn
      rwa [hb, hnorm] at h
    have h₃ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth x x)
    rw [hsum] at h₃
    have h₄ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (hab x)
    rw [map_add, ContinuousLinearMap.add_apply]
    have hsq₁ := mul_le_mul h₁ h₁ (norm_nonneg _) (mul_nonneg ht (norm_nonneg (F P x)))
    have hsq₂ := mul_le_mul h₂ h₂ (norm_nonneg _) (mul_nonneg ht (norm_nonneg (F Q x)))
    have hsq : ‖F B x + F C x‖ * ‖F B x + F C x‖ ≤ (t * ‖x‖) * (t * ‖x‖) := by
      rw [h₄]
      calc
        _ ≤ (t * ‖F P x‖) * (t * ‖F P x‖) + (t * ‖F Q x‖) * (t * ‖F Q x‖) :=
          add_le_add hsq₁ hsq₂
        _ = (t * t) * (‖F P x‖ * ‖F P x‖ + ‖F Q x‖ * ‖F Q x‖) := by ring
        _ = (t * ‖x‖) * (t * ‖x‖) := by rw [← h₃]; ring
    nlinarith [norm_nonneg (F B x + F C x), mul_nonneg ht (norm_nonneg x)]
  refine ⟨?_, hW⟩
  rw [← hZnorm, hZsq, hW]
  exact le_antisymm hup hlo
  /- @proof-region region.target-node.session.48a9e5cd98dc5941 end -/

end Statlib.Imported

