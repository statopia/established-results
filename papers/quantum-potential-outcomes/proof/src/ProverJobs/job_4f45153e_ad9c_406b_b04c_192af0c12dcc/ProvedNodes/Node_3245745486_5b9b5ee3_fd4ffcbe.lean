import Lean
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Vocabulary
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Base

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Statlib.Imported
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem statopia_math_node_3245745486_5b9b5ee3 : ∀ (d : ℕ) (hd : 0 < d),
    let S : Submodule ℝ (WidthMatrix d) := selfAdjoint.submodule ℝ (WidthMatrix d)
    let traceNorm : S → ℝ := fun H =>
      ∑ i : Fin d, |(show (H : WidthMatrix d).IsHermitian from H.property).eigenvalues i|
    (∃ T : S ≃ₗ[ℝ] (S →L[ℝ] ℝ),
      (∀ H A : S, T H A = widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)) ∧
      (∀ H : S, ‖T H‖ = traceNorm H)) ∧
    (∀ phi : S →ₗ[ℝ] ℝ, ∃ H : S,
      (∀ A : S, phi A = widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)) ∧
      ‖phi.toContinuousLinearMap‖ = traceNorm H ∧
      (∀ K : S,
        (∀ A : S, phi A = widthTracePairing (A : WidthMatrix d) (K : WidthMatrix d)) →
        K = H)) ∧
    (∀ A H : S, |widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)| ≤
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (A : WidthMatrix d)‖ * traceNorm H) := by
  /- @proof-region region.external.4244c5e376ab889f02768e177b886d43 begin -/
  intro d hd S traceNorm
  have trace_diag (A : WidthMatrix d) (v : Fin d → ℝ) :
      widthTracePairing A (Matrix.diagonal fun i => (v i : ℂ)) =
        ∑ i, (A i i).re * v i := by
    unfold widthTracePairing Matrix.trace
    push_cast
    simp [Matrix.mul_diagonal]
  have conj_pair (U : ↥(Matrix.unitaryGroup (Fin d) ℂ))
      (A B : WidthMatrix d) :
      widthTracePairing A ((U : WidthMatrix d) * B * star (U : WidthMatrix d)) =
        widthTracePairing (star (U : WidthMatrix d) * A * (U : WidthMatrix d)) B := by
    unfold widthTracePairing
    rw [← mul_assoc, Matrix.trace_mul_comm _ (star (U : WidthMatrix d))]
    simp only [mul_assoc]
  have unit_le (U : ↥(Matrix.unitaryGroup (Fin d) ℂ)) : ‖(U : WidthMatrix d)‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (U : WidthMatrix d)
    change ‖star (U : WidthMatrix d) * (U : WidthMatrix d)‖ = _ at h
    rw [Unitary.coe_star_mul_self] at h
    have hn : ‖(1 : WidthMatrix d)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => norm_one.le)
    nlinarith [norm_nonneg (U : WidthMatrix d)]
  have conj_le (U : ↥(Matrix.unitaryGroup (Fin d) ℂ)) (B : WidthMatrix d) :
      ‖(U : WidthMatrix d) * B * star (U : WidthMatrix d)‖ ≤ ‖B‖ := by
    have hstar : ‖star (U : WidthMatrix d)‖ ≤ 1 := by
      change ‖(U : WidthMatrix d).conjTranspose‖ ≤ 1
      rw [Matrix.l2_opNorm_conjTranspose]
      exact unit_le U
    calc
      _ ≤ ‖(U : WidthMatrix d) * B‖ * ‖star (U : WidthMatrix d)‖ :=
        Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(U : WidthMatrix d) * B‖ * 1 :=
        mul_le_mul_of_nonneg_left hstar (norm_nonneg _)
      _ ≤ ‖B‖ := by
        rw [mul_one]
        exact (Matrix.l2_opNorm_mul _ _).trans (by
          simpa using mul_le_mul_of_nonneg_right (unit_le U) (norm_nonneg B))
  have diag_le (A : WidthMatrix d) (i : Fin d) : |(A i i).re| ≤ ‖A‖ := by
    let x : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single i 1
    let y := (EuclideanSpace.equiv (Fin d) ℂ).symm (A.mulVec x.ofLp)
    have hy : ‖y‖ ≤ ‖A‖ := by
      simpa [y, x, EuclideanSpace.norm_single] using Matrix.l2_opNorm_mulVec A x
    have hyi : y.ofLp i = A i i := by
      change (A.mulVec x.ofLp) i = A i i
      simp [x, EuclideanSpace.ofLp_single, Matrix.mulVec_single, Matrix.col_apply]
    exact (Complex.abs_re_le_norm _).trans (hyi ▸ (PiLp.norm_apply_le y i).trans hy)
  have bound (A H : S) :
      |widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)| ≤ ‖A‖ * traceNorm H := by
    let hH : (H : WidthMatrix d).IsHermitian := H.property
    let U := hH.eigenvectorUnitary
    let B : WidthMatrix d := star (U : WidthMatrix d) * (A : WidthMatrix d) * (U : WidthMatrix d)
    have hspec : (H : WidthMatrix d) = (U : WidthMatrix d) *
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (U : WidthMatrix d) := by
      simpa only [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hB : ‖B‖ ≤ ‖A‖ := by
      simpa only [B, Unitary.coe_star, star_star] using conj_le (star U) (A : WidthMatrix d)
    calc
      _ = |∑ i, (B i i).re * hH.eigenvalues i| := by
        calc
          _ = |widthTracePairing (A : WidthMatrix d) ((U : WidthMatrix d) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (U : WidthMatrix d))| :=
            congrArg (fun M => |widthTracePairing (A : WidthMatrix d) M|) hspec
          _ = _ := by rw [conj_pair, trace_diag]
      _ ≤ ∑ i, |(B i i).re * hH.eigenvalues i| := by
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖A‖ * |hH.eigenvalues i| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((diag_le B i).trans hB) (abs_nonneg _)
      _ = ‖A‖ * traceNorm H := by rw [Finset.mul_sum]
  have attain (H : S) : ∃ A : S, ‖A‖ ≤ 1 ∧
      widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d) = traceNorm H := by
    let hH : (H : WidthMatrix d).IsHermitian := H.property
    let U := hH.eigenvectorUnitary
    let v : Fin d → ℝ := fun i => if 0 ≤ hH.eigenvalues i then 1 else -1
    let D : WidthMatrix d := Matrix.diagonal fun i => (v i : ℂ)
    have hD : D.IsHermitian := by
      apply Matrix.isHermitian_diagonal_iff.mpr
      intro i
      change star ((v i : ℝ) : ℂ) = _
      rw [Complex.star_def, Complex.conj_ofReal]
    let A : S := ⟨(U : WidthMatrix d) * D * star (U : WidthMatrix d), by
      change ((U : WidthMatrix d) * D * star (U : WidthMatrix d)).IsHermitian
      change (star ((U : WidthMatrix d) * D * star (U : WidthMatrix d))) = _
      change ((U : WidthMatrix d) * D * (U : WidthMatrix d).conjTranspose).conjTranspose = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      change star (star (U : WidthMatrix d)) * (star D * star (U : WidthMatrix d)) = _
      rw [star_star, show star D = D from hD, mul_assoc]⟩
    refine ⟨A, ?_, ?_⟩
    · change ‖(U : WidthMatrix d) * D * star (U : WidthMatrix d)‖ ≤ 1
      apply (conj_le U D).trans
      change ‖Matrix.diagonal (fun i => (v i : ℂ))‖ ≤ 1
      rw [Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs]
      dsimp [v]
      split <;> simp
    · have hspec : (H : WidthMatrix d) = (U : WidthMatrix d) *
          Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (U : WidthMatrix d) := by
        simpa only [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
      have hinv : star (U : WidthMatrix d) * (U : WidthMatrix d) = 1 :=
        Unitary.coe_star_mul_self U
      have hun : star (U : WidthMatrix d) * (A : WidthMatrix d) * (U : WidthMatrix d) = D := by
        change star (U : WidthMatrix d) * ((U : WidthMatrix d) * D *
          star (U : WidthMatrix d)) * (U : WidthMatrix d) = D
        simp only [← mul_assoc, hinv, one_mul]
        rw [mul_assoc, hinv, mul_one]
      calc
        _ = widthTracePairing (A : WidthMatrix d) ((U : WidthMatrix d) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (U : WidthMatrix d)) :=
          congrArg (widthTracePairing (A : WidthMatrix d)) hspec
        _ = ∑ i, (D i i).re * hH.eigenvalues i := by rw [conj_pair, hun, trace_diag]
        _ = traceNorm H := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [D, Matrix.diagonal_apply_eq, Complex.ofReal_re]
          dsimp [v]
          split
          · rename_i hi
            rw [one_mul, abs_of_nonneg hi]
          · rename_i hi
            rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
  let L (H : S) : S →ₗ[ℝ] ℝ :=
    { toFun := fun A => widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)
      map_add' := by
        intro A B
        change (Matrix.trace (((A : WidthMatrix d) + (B : WidthMatrix d)) *
          (H : WidthMatrix d))).re = _
        simp [widthTracePairing, Matrix.add_mul, Matrix.trace_add]
      map_smul' := by
        intro c A
        change (Matrix.trace ((c • (A : WidthMatrix d)) * (H : WidthMatrix d))).re = _
        simp [widthTracePairing, Matrix.trace_smul] }
  let F : S →ₗ[ℝ] (S →L[ℝ] ℝ) :=
    { toFun := fun H => (L H).toContinuousLinearMap
      map_add' := by
        intro H K
        ext A
        change (Matrix.trace ((A : WidthMatrix d) *
          ((H : WidthMatrix d) + (K : WidthMatrix d)))).re =
          widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d) +
          widthTracePairing (A : WidthMatrix d) (K : WidthMatrix d)
        simp [widthTracePairing, Matrix.mul_add, Matrix.trace_add]
      map_smul' := by
        intro c H
        ext A
        change (Matrix.trace ((A : WidthMatrix d) * (c • (H : WidthMatrix d)))).re =
          c • widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)
        simp [widthTracePairing, Matrix.trace_smul] }
  have nnonneg (H : S) : 0 ≤ traceNorm H :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have Fnorm (H : S) : ‖F H‖ = traceNorm H := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (nnonneg H)
      intro A
      change ‖widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)‖ ≤ _
      rw [Real.norm_eq_abs, mul_comm]
      exact bound A H
    · obtain ⟨A, hA, heq⟩ := attain H
      have hn := (F H).le_opNorm A
      change ‖widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d)‖ ≤ _ at hn
      rw [heq, Real.norm_eq_abs, abs_of_nonneg (nnonneg H)] at hn
      exact hn.trans (by simpa using mul_le_mul_of_nonneg_left hA (norm_nonneg (F H)))
  have Fzero (H : S) (hH : F H = 0) : H = 0 := by
    have hz : traceNorm H = 0 := by
      rw [← Fnorm, hH]
      exact ContinuousLinearMap.opNorm_zero
    have hE : (show (H : WidthMatrix d).IsHermitian from H.property).eigenvalues = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hz i
        (Finset.mem_univ i)
      exact abs_eq_zero.mp h
    apply Subtype.ext
    exact (show (H : WidthMatrix d).IsHermitian from H.property).eigenvalues_eq_zero_iff.mp hE
  have Finj : Function.Injective F := by
    intro H K h
    apply sub_eq_zero.mp
    apply Fzero
    apply ContinuousLinearMap.ext
    intro A
    have he := congrArg (fun f : S →L[ℝ] ℝ => f A) h
    change widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d) =
      widthTracePairing (A : WidthMatrix d) (K : WidthMatrix d) at he
    change widthTracePairing (A : WidthMatrix d)
      ((H : WidthMatrix d) - (K : WidthMatrix d)) = 0
    unfold widthTracePairing at he ⊢
    rw [mul_sub, Matrix.trace_sub, Complex.sub_re, he, sub_self]
  let C : Module.Dual ℝ S ≃ₗ[ℝ] (S →L[ℝ] ℝ) :=
    { toFun := fun f => f.toContinuousLinearMap
      invFun := fun f => f.toLinearMap
      left_inv := fun f => rfl
      right_inv := fun f => ContinuousLinearMap.ext (fun _ => rfl)
      map_add' := fun f g => ContinuousLinearMap.ext (fun _ => rfl)
      map_smul' := fun c f => ContinuousLinearMap.ext (fun _ => rfl) }
  letI : FiniteDimensional ℝ (S →L[ℝ] ℝ) :=
    Module.Finite.of_surjective C.toLinearMap C.surjective
  have hdim : Module.finrank ℝ S = Module.finrank ℝ (S →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans C.finrank_eq
  have hiff : Function.Injective F ↔ Function.Surjective F :=
    @LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℝ S _ _ _
      (S →L[ℝ] ℝ) _ _ _ _ hdim F
  have Fsurj : Function.Surjective F := hiff.mp Finj
  let T : S ≃ₗ[ℝ] (S →L[ℝ] ℝ) := LinearEquiv.ofBijective F ⟨Finj, Fsurj⟩
  refine ⟨⟨T, fun H A => rfl, Fnorm⟩, ?_, ?_⟩
  · intro phi
    obtain ⟨H, hH⟩ := Fsurj phi.toContinuousLinearMap
    have heval (A : S) : phi A = widthTracePairing (A : WidthMatrix d) (H : WidthMatrix d) :=
      congrArg (fun f : S →L[ℝ] ℝ => f A) hH.symm
    refine ⟨H, heval, ?_, ?_⟩
    · rw [← hH, Fnorm]
    · intro K hK
      apply Finj
      exact ContinuousLinearMap.ext (fun A => (hK A).symm.trans (heval A))
  · intro A H
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact bound A H
  /- @proof-region region.external.4244c5e376ab889f02768e177b886d43 end -/

end Statlib.Imported

