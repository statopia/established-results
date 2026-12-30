import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem gaussian_vector_dot_exp_6176e38c : ∀ (n : ℕ) (m t : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosSemidef),
    (∫ x : Fin n → ℝ, Complex.exp (Complex.I * Complex.ofReal (dotProduct t x))
      ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m M)) =
    Complex.exp (Complex.I * Complex.ofReal (dotProduct t m) -
      (1 / 2 : ℂ) * Complex.ofReal (dotProduct t (Matrix.mulVec M t))) := by
  /- @proof-region region.target-node.session.fa9556193e392cf4 begin -/
  classical
  intro n m t M hM
  unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
  have hMT : M.transpose = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hM.isHermitian.eq
  have hsym : (1 / 2 : ℝ) • (M + M.transpose) = M := by
    rw [hMT]
    ext i j
    change (1 / 2 : ℝ) * (M i j + M i j) = M i j
    ring
  change (∫ x : Fin n → ℝ, Complex.exp (Complex.I * Complex.ofReal (dotProduct t x))
    ∂(if h : ((1 / 2 : ℝ) • (M + M.transpose)).PosSemidef then
        Measure.map (fun y => m + h.sqrt.mulVec y) (Measure.pi fun _ : Fin n => gaussianReal 0 1)
      else 0)) = _
  have hS : ((1 / 2 : ℝ) • (M + M.transpose)).PosSemidef := hsym.symm ▸ hM
  simp only [dif_pos hS]
  let L := hM.sqrt
  have sqrt_congr (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
      (hB : B.PosSemidef) (hAB : A = B) : hA.sqrt = hB.sqrt := by
    subst B
    rfl
  have hsqrt : hS.sqrt = L := sqrt_congr _ _ hS hM hsym
  rw [hsqrt]
  let u := L.mulVec t
  let U : Matrix (Fin n) (Fin n) ℝ := ↑hM.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := fun i => Real.sqrt (hM.isHermitian.eigenvalues i)
  have hLform : L = U * Matrix.diagonal d * U.conjTranspose := by
    set_option linter.deprecated false in
      unfold L Matrix.PosSemidef.sqrt
    rfl
  have hLT : L.transpose = L := by
    have hD : (Matrix.diagonal d).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => Real.sqrt_nonneg _
    have hL : L.PosSemidef := hLform ▸ hD.mul_mul_conjTranspose_same U
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hL.isHermitian.eq
  have hLL : L * L = M := by
    have hU : U.conjTranspose * U = 1 :=
      Matrix.UnitaryGroup.star_mul_self hM.isHermitian.eigenvectorUnitary
    have hD : Matrix.diagonal d * Matrix.diagonal d =
        Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      change Real.sqrt (hM.isHermitian.eigenvalues i) * Real.sqrt (hM.isHermitian.eigenvalues i) =
        hM.isHermitian.eigenvalues i
      simpa only [pow_two] using Real.sq_sqrt
        ((hM.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hM) i)
    calc
      L * L = U * (Matrix.diagonal d * (U.conjTranspose * U) * Matrix.diagonal d) *
          U.conjTranspose := by rw [hLform]; simp only [mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * U.conjTranspose := by
        rw [hU, mul_one, hD]
      _ = M := by
        simpa only [Unitary.conjStarAlgAut_apply] using hM.isHermitian.spectral_theorem.symm
  have huv : Matrix.vecMul t L = u := by
    calc
      Matrix.vecMul t L = Matrix.vecMul t L.transpose := congrArg (Matrix.vecMul t) hLT.symm
      _ = u := Matrix.vecMul_transpose L t
  have hquad : dotProduct u u = dotProduct t (M.mulVec t) := by
    calc
      dotProduct u u = dotProduct (Matrix.vecMul t L) (L.mulVec t) :=
        congrArg (fun v => dotProduct v u) huv.symm
      _ = dotProduct t (L.mulVec (L.mulVec t)) := (Matrix.dotProduct_mulVec t L _).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, hLL]
  have hmap : Measurable (fun y : Fin n → ℝ => m + L.mulVec y) := by
    apply Continuous.measurable
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hfun : Measurable (fun x : Fin n → ℝ =>
      Complex.exp (Complex.I * Complex.ofReal (dotProduct t x))) := by
    apply Continuous.measurable
    unfold dotProduct
    fun_prop
  change (∫ x : Fin n → ℝ, Complex.exp (Complex.I * Complex.ofReal (dotProduct t x))
    ∂Measure.map (fun y => m + L.mulVec y) (Measure.pi fun _ : Fin n => gaussianReal 0 1)) = _
  rw [integral_map hmap.aemeasurable hfun.aestronglyMeasurable]
  simp only [dotProduct_add, Matrix.dotProduct_mulVec t L, huv, Complex.ofReal_add,
    mul_add, Complex.exp_add]
  rw [integral_const_mul]
  have hprod (z : Fin n → ℝ) : Complex.exp (Complex.I * Complex.ofReal (dotProduct u z)) =
      ∏ i, Complex.exp (Complex.I * Complex.ofReal (u i * z i)) := by
    unfold dotProduct
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simp only [hprod]
  rw [integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n => gaussianReal 0 1)
    (fun (i : Fin n) (z : ℝ) => Complex.exp (Complex.I * Complex.ofReal (u i * z)))]
  have hcoord (i : Fin n) :
      (∫ z : ℝ, Complex.exp (Complex.I * Complex.ofReal (u i * z)) ∂gaussianReal 0 1) =
        Complex.exp (-(1 / 2 : ℂ) * Complex.ofReal (u i * u i)) := by
    calc
      _ = charFun (gaussianReal 0 1) (u i) := by
        rw [charFun_apply_real]
        simp only [Complex.ofReal_mul, mul_comm Complex.I]
      _ = _ := by
        rw [charFun_gaussianReal]
        congr 1
        push_cast
        ring
  simp only [hcoord]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  apply congrArg Complex.exp
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← hquad]
  unfold dotProduct
  ring
  /- @proof-region region.target-node.session.fa9556193e392cf4 end -/

end Statlib.Imported

