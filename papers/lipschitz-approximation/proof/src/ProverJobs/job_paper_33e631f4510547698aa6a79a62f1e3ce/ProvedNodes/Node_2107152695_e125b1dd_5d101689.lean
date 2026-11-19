import Statlib.HighDim.Concentration.HansonWright
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2107152695_e125b1dd : ∀ (r n : ℕ) (A : Matrix (Fin r) (Fin n) ℝ),
    0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm A ∧
    (∀ c : ℝ,
      Statlib.HighDim.MatrixAnalysis.opNorm (c • A) =
        |c| * Statlib.HighDim.MatrixAnalysis.opNorm A) ∧
    (∀ (r1 q n1 : ℕ) (A1 : Matrix (Fin r1) (Fin q) ℝ) (B : Matrix (Fin q) (Fin n1) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm (A1 * B) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm A1 * Statlib.HighDim.MatrixAnalysis.opNorm B) ∧
    (∀ (r1 n1 r' n' : ℕ) (A1 : Matrix (Fin r1) (Fin n1) ℝ)
        (e : Fin r' → Fin r1) (f : Fin n' → Fin n1),
      Function.Injective e → Function.Injective f →
        Statlib.HighDim.MatrixAnalysis.opNorm (A1.submatrix e f) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm A1) ∧
    (∀ (r1 n1 r' n' : ℕ) (A1 : Matrix (Fin r1) (Fin n1) ℝ)
        (e : Fin r' → Fin r1) (f : Fin n' → Fin n1),
      Function.Bijective e → Function.Bijective f →
        Statlib.HighDim.MatrixAnalysis.opNorm (A1.submatrix e f) =
          Statlib.HighDim.MatrixAnalysis.opNorm A1) ∧
    (∀ (r1 r' n' : ℕ) (e : Fin r' → Fin r1) (f : Fin n' → Fin r1),
        Function.Injective e → Function.Injective f →
          Statlib.HighDim.MatrixAnalysis.opNorm
            ((1 : Matrix (Fin r1) (Fin r1) ℝ).submatrix e f) ≤ 1) ∧
      Statlib.HighDim.MatrixAnalysis.opNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  /- @proof-region region.target-node.session.c3653fb030172c14 begin -/
  intro r n A
  have hbridge : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm A
        = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A‖ := by
    intro m n A
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
  have hmulv : ∀ {r r' : ℕ} (e : Fin r' → Fin r) (v : Fin r → ℝ) (i' : Fin r'),
      (((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e id).mulVec v) i' = v (e i') := by
    intro r r' e v i'
    have h := Matrix.submatrix_mulVec_equiv (1 : Matrix (Fin r) (Fin r) ℝ) v e (Equiv.refl (Fin r))
    simpa using congrFun h i'
  have hsel : ∀ {r r' : ℕ} (e : Fin r' → Fin r), Function.Injective e →
      Statlib.HighDim.MatrixAnalysis.opNorm
        ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e id) ≤ 1 := by
    intro r r' e he
    have hnormsq : ∀ x : EuclideanSpace ℝ (Fin r),
        ‖(Matrix.toEuclideanLin ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e id)) x‖ ^ 2
          ≤ ‖x‖ ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have himg : ∑ m ∈ Finset.univ.image e, ‖x.ofLp m‖ ^ 2
          = ∑ i' : Fin r', ‖x.ofLp (e i')‖ ^ 2 :=
        Finset.sum_image (fun a _ b _ hab => he hab)
      calc ∑ i' : Fin r',
            ‖((Matrix.toEuclideanLin ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e id)) x).ofLp i'‖ ^ 2
          = ∑ i' : Fin r', ‖x.ofLp (e i')‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun i' _ => ?_)
            rw [Matrix.ofLp_toEuclideanLin_apply, hmulv]
        _ = ∑ m ∈ Finset.univ.image e, ‖x.ofLp m‖ ^ 2 := himg.symm
        _ ≤ ∑ m : Fin r, ‖x.ofLp m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun m _ _ => by positivity)


    have hclm : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e id)‖ ≤ 1 := by
      refine (ContinuousLinearMap.opNorm_le_iff (show (0:ℝ) ≤ 1 by norm_num)).mpr (fun x => ?_)
      rw [one_mul]
      have h := hnormsq x
      have happ : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
          ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e id) x
          = (Matrix.toEuclideanLin ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix e id)) x := by
        simp
      rw [happ, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt h
    rw [hbridge]
    exact hclm
  have hident : ∀ {r : ℕ},
      Statlib.HighDim.MatrixAnalysis.opNorm (1 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 := by
    intro r
    have h := hsel (e := (id : Fin r → Fin r)) (fun _ _ hab => hab)
    have hid : (1 : Matrix (Fin r) (Fin r) ℝ).submatrix (id : Fin r → Fin r) (id : Fin r → Fin r)
        = 1 := by
      ext i j
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    rwa [hid] at h
  have hsub : ∀ (r1 n1 r' n' : ℕ) (A1 : Matrix (Fin r1) (Fin n1) ℝ)
      (e : Fin r' → Fin r1) (f : Fin n' → Fin n1),
      Function.Injective e → Function.Injective f →
        Statlib.HighDim.MatrixAnalysis.opNorm (A1.submatrix e f) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm A1 := by
    intro r1 n1 r' n' A1 e f he hf
    set P : Matrix (Fin r') (Fin r1) ℝ := (1 : Matrix (Fin r1) (Fin r1) ℝ).submatrix e id with hP
    set Q : Matrix (Fin n1) (Fin n') ℝ := (1 : Matrix (Fin n1) (Fin n1) ℝ).submatrix id f with hQ
    have hPA : P * A1 = A1.submatrix e id := by
      have h := Matrix.one_submatrix_mul (e₁ := e) (e₂ := Equiv.refl (Fin r1)) (M := A1)
      simpa [P] using h
    have hAQ : (A1.submatrix e id) * Q = A1.submatrix e f := by
      have h := Matrix.submatrix_mul_equiv (M := A1) (N := (1 : Matrix (Fin n1) (Fin n1) ℝ))
        (e₁ := e) (e₂ := Equiv.refl (Fin n1)) (e₃ := f)
      rw [Matrix.mul_one] at h
      simpa [Q] using h
    have hd : A1.submatrix e f = P * A1 * Q := by
      rw [hPA, hAQ]
    have hP1 : Statlib.HighDim.MatrixAnalysis.opNorm P ≤ 1 := by
      have h := hsel (e := e) he
      simpa [P] using h
    have hQ1 : Statlib.HighDim.MatrixAnalysis.opNorm Q ≤ 1 := by
      have htr : Q = ((1 : Matrix (Fin n1) (Fin n1) ℝ).submatrix f id).transpose := by
        ext i j
        simp [Q, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
      rw [htr, Statlib.HighDim.MatrixAnalysis.opNorm_transpose]
      exact hsel (e := f) hf
    have hc1 : Statlib.HighDim.MatrixAnalysis.opNorm (P * A1 * Q) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (P * A1) *
          Statlib.HighDim.MatrixAnalysis.opNorm Q := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
        Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact Matrix.l2_opNorm_mul (P * A1) Q
    have hc2 : Statlib.HighDim.MatrixAnalysis.opNorm (P * A1) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm P *
          Statlib.HighDim.MatrixAnalysis.opNorm A1 := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
        Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact Matrix.l2_opNorm_mul P A1
    rw [hd]
    calc Statlib.HighDim.MatrixAnalysis.opNorm (P * A1 * Q)
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm (P * A1) *
            Statlib.HighDim.MatrixAnalysis.opNorm Q := hc1
      _ ≤ (Statlib.HighDim.MatrixAnalysis.opNorm P *
            Statlib.HighDim.MatrixAnalysis.opNorm A1) *
            Statlib.HighDim.MatrixAnalysis.opNorm Q := by
          exact mul_le_mul_of_nonneg_right hc2
            (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Q)
      _ ≤ (1 * Statlib.HighDim.MatrixAnalysis.opNorm A1) * 1 := by
          refine mul_le_mul ?_ hQ1 (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg Q) ?_
          · exact mul_le_mul_of_nonneg_right hP1
              (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg A1)
          · exact mul_nonneg zero_le_one (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg A1)
      _ = Statlib.HighDim.MatrixAnalysis.opNorm A1 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg A
  · intro c
    have hT : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (c • A)
        = c • ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) := by
      ext x
      simp
    rw [hbridge (c • A), hbridge A, hT, norm_smul]
    simp
  · intro r1 q n1 A1 B
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
      Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact Matrix.l2_opNorm_mul A1 B
  · intro r1 n1 r' n' A1 e f he hf
    exact hsub r1 n1 r' n' A1 e f he hf
  · intro r1 n1 r' n' A1 e f he hf
    have hle : Statlib.HighDim.MatrixAnalysis.opNorm (A1.submatrix e f) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm A1 :=
      hsub r1 n1 r' n' A1 e f he.1 hf.1
    have hind : (A1.submatrix e f).submatrix (⇑(Equiv.ofBijective e he).symm)
        (⇑(Equiv.ofBijective f hf).symm) = A1 := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
      show A1 (⇑(Equiv.ofBijective e he) (⇑(Equiv.ofBijective e he).symm i))
        (⇑(Equiv.ofBijective f hf) (⇑(Equiv.ofBijective f hf).symm j)) = A1 i j
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hge : Statlib.HighDim.MatrixAnalysis.opNorm A1 ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (A1.submatrix e f) := by
      have h := hsub r' n' r1 n1 (A1.submatrix e f) (⇑(Equiv.ofBijective e he).symm)
        (⇑(Equiv.ofBijective f hf).symm) (Equiv.injective _) (Equiv.injective _)
      rwa [hind] at h
    exact le_antisymm hle hge
  · intro r1 r' n' e f he hf
    exact le_trans (hsub r1 r1 r' n' (1 : Matrix (Fin r1) (Fin r1) ℝ) e f he hf)
      (hident (r := r1))
  · have h1 : Statlib.HighDim.MatrixAnalysis.opNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 := hident
    have h2 : (1 : ℝ) ≤ Statlib.HighDim.MatrixAnalysis.opNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      have h := Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      simpa using h
    linarith

  /- @proof-region region.target-node.session.c3653fb030172c14 end -/

end Statlib.Imported

