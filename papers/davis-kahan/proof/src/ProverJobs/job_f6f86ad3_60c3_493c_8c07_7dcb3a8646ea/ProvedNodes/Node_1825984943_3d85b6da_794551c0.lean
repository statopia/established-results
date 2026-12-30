import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Algebra.Order.Rearrangement

namespace PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.HighDim.MatrixAnalysis (frobeniusNorm singularValues)

set_option autoImplicit false in
theorem statopia_math_node_1825984943_3d85b6da : ∀ {p : ℕ} (hp : 1 ≤ p)
    (A B : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian),
    (Finset.univ.sum fun j : Fin p =>
      (davisKahanEigenvalues hA j - davisKahanEigenvalues hB j) ^ (2 : ℕ)) ≤
      (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (A - B)) ^ (2 : ℕ) := by
  /- @proof-region region.external.95ae086c7cf276b0b6ded0786742054c begin -/
  intro p hp A B hA hB
  let a := davisKahanEigenvalues hA
  let b := davisKahanEigenvalues hB
  have sorted (C : Matrix (Fin p) (Fin p) ℝ) (hC : C.IsHermitian) :
      Antitone (davisKahanEigenvalues hC) := by
    intro i j hij
    exact hC.eigenvalues₀_antitone hij
  have perm_bound (σ : Equiv.Perm (Fin p)) :
      (∑ i, a i * b (σ i)) ≤ ∑ i, a i * b i :=
    (Antitone.monovary (sorted A hA) (sorted B hB)).sum_mul_comp_perm_le_sum_mul
  have diagModel (C : Matrix (Fin p) (Fin p) ℝ) (hC : C.IsHermitian) :
      ∃ U : Matrix (Fin p) (Fin p) ℝ,
        U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
        C = U * Matrix.diagonal (davisKahanEigenvalues hC) * U.transpose := by
    let E : Matrix (Fin p) (Fin p) ℝ := hC.eigenvectorUnitary
    let e₀ : Fin (Fintype.card (Fin p)) ≃ Fin p :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    let e : Fin p ≃ Fin p := (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans e₀
    have hstar : star E = E.transpose :=
      (Matrix.star_eq_conjTranspose E).trans (Matrix.conjTranspose_eq_transpose_of_trivial E)
    have hEEt : E * E.transpose = 1 := by
      rw [← hstar]
      exact Unitary.mul_star_self_of_mem hC.eigenvectorUnitary.property
    have hEtE : E.transpose * E = 1 := by
      rw [← hstar]
      exact Unitary.star_mul_self_of_mem hC.eigenvectorUnitary.property
    have hC' : C = E * Matrix.diagonal hC.eigenvalues * E.transpose := by
      have hs := hC.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hs
      change C = E * Matrix.diagonal hC.eigenvalues * star E at hs
      simpa only [hstar] using hs
    have he : hC.eigenvalues ∘ e = davisKahanEigenvalues hC := by
      funext i
      change hC.eigenvalues₀ (e₀.symm (e₀ (Fin.cast (Fintype.card_fin p).symm i))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    refine ⟨E.submatrix id e, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv E E.transpose id e id, hEEt]
      exact Matrix.submatrix_one_equiv (Equiv.refl (Fin p))
    · rw [Matrix.transpose_submatrix]
      change E.transpose.submatrix e (Equiv.refl (Fin p)) *
        E.submatrix (Equiv.refl (Fin p)) e = 1
      rw [Matrix.submatrix_mul_equiv, hEtE, Matrix.submatrix_one_equiv]
    · rw [Matrix.transpose_submatrix, ← he, ← Matrix.submatrix_diagonal _ _ e.injective,
        Matrix.submatrix_mul_equiv E (Matrix.diagonal hC.eigenvalues) id e e,
        Matrix.submatrix_mul_equiv _ E.transpose id e id, ← hC']
      rfl
  obtain ⟨U, hUU, hUtU, hAd⟩ := diagModel A hA
  obtain ⟨V, hVV, hVtV, hBd⟩ := diagModel B hB
  let Q := U.transpose * V
  have hQt : Q.transpose = V.transpose * U := by
    simp [Q, Matrix.transpose_mul]
  have hQQ : Q * Q.transpose = 1 := by
    rw [hQt]
    change (U.transpose * V) * (V.transpose * U) = 1
    calc
      _ = U.transpose * (V * V.transpose) * U := by simp only [mul_assoc]
      _ = 1 := by rw [hVV, mul_one, hUtU]
  have hQtQ : Q.transpose * Q = 1 := by
    rw [hQt]
    change (V.transpose * U) * (U.transpose * V) = 1
    calc
      _ = V.transpose * (U * U.transpose) * V := by simp only [mul_assoc]
      _ = 1 := by rw [hUU, mul_one, hVtV]
  let W : Matrix (Fin p) (Fin p) ℝ := fun i j => Q i j ^ 2
  have hW : W ∈ doublyStochastic ℝ (Fin p) := by
    rw [mem_doublyStochastic]
    refine ⟨fun i j => sq_nonneg _, ?_, ?_⟩
    · funext i
      have hi := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i i) hQQ
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, W, pow_two] using hi
    · funext i
      have hi := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i i) hQtQ
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, W, pow_two] using hi
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => ∑ i, a i * (M.mulVec b) i
      map_add' := by
        intro M N
        simp [Matrix.mulVec, dotProduct, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c M
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  have hL : L W ≤ ∑ i, a i * b i := by
    have hgen : {M : Matrix (Fin p) (Fin p) ℝ | ∃ σ, Equiv.Perm.permMatrix ℝ σ = M} ⊆
        L ⁻¹' Set.Iic (∑ i, a i * b i) := by
      rintro M ⟨σ, rfl⟩
      change (∑ i, a i * ((Equiv.Perm.permMatrix ℝ σ).mulVec b) i) ≤ _
      rw [Matrix.permMatrix_mulVec]
      exact perm_bound σ
    have hc := convexHull_min hgen ((convex_Iic (𝕜 := ℝ) _).linear_preimage L)
    apply hc
    rw [← doublyStochastic_eq_convexHull_permMatrix]
    exact hW
  let D := Matrix.diagonal a
  let F := Matrix.diagonal b
  have trace_sq (C T : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ)
      (ht : T.transpose * T = 1) (hc : C = T * Matrix.diagonal d * T.transpose) :
      (C * C).trace = ∑ i, d i ^ 2 := by
    let E := Matrix.diagonal d
    calc
      (C * C).trace = (T * E * (T.transpose * T) * E * T.transpose).trace := by
        rw [hc]
        simp only [E, mul_assoc]
      _ = (T * (E * E) * T.transpose).trace := by rw [ht, mul_one, mul_assoc T E E]
      _ = (E * E).trace := by
        rw [Matrix.trace_mul_cycle, ht, one_mul]
      _ = ∑ i, d i ^ 2 := by
        simp only [E, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
  have hcross : (A * B).trace = L W := by
    calc
      (A * B).trace = (U * (D * Q * F * V.transpose)).trace := by
        rw [hAd, hBd]
        simp only [D, F, Q, a, b, mul_assoc]
      _ = (D * Q * F * Q.transpose).trace := by
        rw [Matrix.trace_mul_comm, hQt]
        simp only [mul_assoc]
      _ = L W := by
        change (∑ i, (D * Q * F * Q.transpose) i i) =
          ∑ i, a i * (W.mulVec b) i
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mul_apply (M := D * Q * F) (N := Q.transpose),
          F, Matrix.mul_diagonal, D, Matrix.diagonal_mul, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, W, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  have hsym (C : Matrix (Fin p) (Fin p) ℝ) (hC : C.IsHermitian) (i j : Fin p) :
      C j i = C i j := by
    have ht := (Matrix.conjTranspose_eq_transpose_of_trivial C).symm.trans hC.eq
    exact congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) ht
  have hnorm : frobeniusNorm (A - B) ^ 2 = ((A - B) * (A - B)).trace := by
    unfold frobeniusNorm
    rw [Real.sq_sqrt]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
      congr 1
      funext i
      congr 1
      funext j
      rw [hsym A hA i j, hsym B hB i j]
      ring
    · positivity
  have hrhs : frobeniusNorm (A - B) ^ 2 =
      (∑ i, a i ^ 2) - 2 * L W + ∑ i, b i ^ 2 := by
    rw [hnorm, sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_mul_comm B A, hcross, trace_sq A U a hUtU hAd, trace_sq B V b hVtV hBd]
    ring
  have hlhs : (∑ i, (a i - b i) ^ 2) =
      (∑ i, a i ^ 2) - 2 * (∑ i, a i * b i) + ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  change (∑ i, (a i - b i) ^ 2) ≤ _
  rw [hlhs, hrhs]
  linarith
  /- @proof-region region.external.95ae086c7cf276b0b6ded0786742054c end -/

end Statlib.Imported

