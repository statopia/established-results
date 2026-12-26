import Statlib.StatFoundation.Convergence.AnalysisTools.CharacteristicFunction
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base

open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem gaussian_law_char_fun_daa0d4f0 : ∀ (d : ℕ) (m : Vec d) (C : Mat d) (hC : C.PosSemidef) (v : Vec d),
    MeasureTheory.charFun (gaussianLaw m C) v =
      Complex.exp (Complex.I * (inner ℝ v m : ℝ) -
        (1 / 2 : ℂ) * (inner ℝ v (WithLp.toLp 2 (C.mulVec v.ofLp) : Vec d) : ℝ)) := by
  /- @proof-region region.target-node.session.06fce719f1ad8543 begin -/
  intro d m C hC v
  rw [MeasureTheory.charFun_apply]
  unfold gaussianLaw
  unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
  have hsymm : C.transpose = C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hC.isHermitian
  have hsym : (1 / 2 : ℝ) • (C + C.transpose) = C := by
    rw [hsymm]
    ext i j
    change (1 / 2 : ℝ) * (C i j + C i j) = C i j
    ring
  rw [hsym, dif_pos hC]
  let L := hC.sqrt
  change (∫ x : Vec d, Complex.exp (↑(inner ℝ x v) * Complex.I)
    ∂Measure.map (fun u : Fin d → ℝ => (WithLp.toLp 2 u : Vec d))
      (Measure.map (fun y => m.ofLp + L.mulVec y)
        (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1))) = _
  let U : Mat d := ↑hC.isHermitian.eigenvectorUnitary
  let e := hC.isHermitian.eigenvalues
  let D : Mat d := Matrix.diagonal (fun i => Real.sqrt (e i))
  have hLD : L = U * D * star U := by
    unfold L Matrix.PosSemidef.sqrt
    rfl
  have hU : star U * U = 1 :=
    Unitary.star_mul_self_of_mem hC.isHermitian.eigenvectorUnitary.property
  have hD : D * D = Matrix.diagonal e := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    have he : 0 ≤ e i := (hC.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hC) i
    simpa only [pow_two] using Real.sq_sqrt he
  have hC' : C = U * Matrix.diagonal e * star U := by
    have hs := hC.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hL : L * L = C := by
    rw [hLD, hC']
    calc
      (U * D * star U) * (U * D * star U) =
          U * D * (star U * U) * D * star U := by simp only [mul_assoc]
      _ = U * (D * D) * star U := by rw [hU, mul_one, ← mul_assoc U D D]
      _ = _ := by rw [hD]
  have hLt : L.transpose = L := by
    have hDt : D.transpose = D := by
      ext i j
      by_cases hij : i = j
      · subst j
        rfl
      · simp [D, Matrix.transpose_apply, hij, Ne.symm hij]
    rw [hLD, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDt]
    simp only [mul_assoc]
  have hf : Measurable (fun x : Vec d => Complex.exp (↑(inner ℝ x v) * Complex.I)) := by
    fun_prop
  have hg : Measurable (fun y : Fin d → ℝ => m.ofLp + L.mulVec y) := by
    change Measurable (fun y : Fin d → ℝ => fun i => m.ofLp i + ∑ j, L i j * y j)
    fun_prop
  rw [MeasureTheory.integral_map (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
    hf.aestronglyMeasurable]
  have hf' : Measurable (fun x : Fin d → ℝ =>
      Complex.exp (↑(inner ℝ (WithLp.toLp 2 x : Vec d) v) * Complex.I)) :=
    hf.comp (WithLp.measurable_toLp 2 (Fin d → ℝ))
  rw [MeasureTheory.integral_map hg.aemeasurable hf'.aestronglyMeasurable]
  let a := L.mulVec v.ofLp
  have hphase (y : Fin d → ℝ) :
      inner ℝ (WithLp.toLp 2 (m.ofLp + L.mulVec y) : Vec d) v =
        inner ℝ v m + ∑ i, a i * y i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    change v.ofLp ⬝ᵥ (m.ofLp + L.mulVec y) = m.ofLp ⬝ᵥ v.ofLp + a ⬝ᵥ y
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLt,
      dotProduct_comm v.ofLp m.ofLp]
  simp only [hphase]
  have hexp (y : Fin d → ℝ) :
      Complex.exp (↑(inner ℝ v m + ∑ i, a i * y i) * Complex.I) =
        Complex.exp (Complex.I * ↑(inner ℝ v m)) *
          ∏ i, Complex.exp (↑(a i * y i) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm (↑(inner ℝ v m) : ℂ),
      Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp only [hexp]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) =>
      Complex.exp (↑(a i * x) * Complex.I))]
  have hfactor (i : Fin d) :
      (∫ x : ℝ, Complex.exp (↑(a i * x) * Complex.I) ∂ProbabilityTheory.gaussianReal 0 1) =
        Complex.exp (-(↑(a i ^ 2) / 2)) := by
    rw [← Statlib.StatFoundation.Convergence.BerryEsseen.charFun_gaussianReal_standard,
      MeasureTheory.charFun_apply]
    congr 1
  simp only [hfactor]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  have hquad : (∑ i, a i ^ 2) =
      inner ℝ v (WithLp.toLp 2 (C.mulVec v.ofLp) : Vec d) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (∑ i, a i ^ 2) = C.mulVec v.ofLp ⬝ᵥ v.ofLp
    calc
      _ = a ⬝ᵥ a := by simp only [dotProduct, pow_two]
      _ = v.ofLp ⬝ᵥ L.mulVec a := by
        rw [Matrix.dotProduct_mulVec v.ofLp L a, ← Matrix.mulVec_transpose, hLt]
      _ = _ := by
        dsimp [a]
        rw [Matrix.mulVec_mulVec, hL, dotProduct_comm]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Complex.ofReal_sum, hquad]
  ring
  /- @proof-region region.target-node.session.06fce719f1ad8543 end -/

end Statlib.Imported
