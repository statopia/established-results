import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2109366372_22ec9315_53d02482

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
theorem gaussian_vector_measure_shift_integral_uniform_a41f4e19 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Matrix.PosDef Sigma)
    (eps : ℝ) (heps : 0 < eps),
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (u v : Vec d), eucNorm (v - u) < delta →
        ∀ (g : Vec d → ℝ), Measurable g →
          (∀ x : Vec d, |g x| ≤ 1) →
            |(∫ x : Vec d, g x
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure u Sigma)) -
              (∫ x : Vec d, g x
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure v Sigma))| < eps := by
  /- @proof-region region.target-node.session.567587af6673b839 begin -/
  intro d hd Sigma hSigma_symm hSigma_pd eps heps
  have hepsilon : 0 < eps := heps
  have hSigma_psd : Sigma.PosSemidef := hSigma_pd.posSemidef
  let γ : Measure (Vec d) :=
    Measure.pi (fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))
  obtain ⟨r, hrpos, hr⟩ :=
    standard_pi_gaussian_translation_uniform_22ec9315 d hd eps heps
  let A : Matrix (Fin d) (Fin d) ℝ := hSigma_psd.sqrt
  have hhalf : (1 / 2 : ℝ) • (Sigma + Sigma.transpose) = Sigma := by
    rw [hSigma_symm, smul_add, ← add_smul]
    norm_num
  have hgauss (m : Vec d) :
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma =
        Measure.map (fun z : Vec d => m + A *ᵥ z) γ := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [hhalf]
    simp only [dif_pos hSigma_psd]
    dsimp [A, γ]
  have hA_sq : A * A = Sigma := by
    dsimp [A]
    unfold Matrix.PosSemidef.sqrt
    conv_rhs => rw [Matrix.IsHermitian.spectral_theorem hSigma_psd.isHermitian]
    unfold Unitary.conjStarAlgAut
    let U : Matrix (Fin d) (Fin d) ℝ := ↑hSigma_psd.isHermitian.eigenvectorUnitary
    let Ds : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => Real.sqrt x) ∘
        hSigma_psd.isHermitian.eigenvalues)
    let Dl : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal (RCLike.ofReal ∘ hSigma_psd.isHermitian.eigenvalues)
    change U * Ds * star U * (U * Ds * star U) = U * Dl * star U
    have hUright : U * star U = 1 := by
      dsimp [U]
      exact Matrix.mem_unitaryGroup_iff.mp hSigma_psd.isHermitian.eigenvectorUnitary.2
    have hUleft : star U * U = 1 := Matrix.mul_eq_one_comm.mp hUright
    have hDs_sq : Ds * Ds = Dl := by
      dsimp [Ds, Dl]
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply, if_pos]
        rw [← sq]
        exact Real.sq_sqrt (hSigma_psd.eigenvalues_nonneg i)
      · simp [hij]
    rw [Matrix.mul_assoc (U * Ds) (star U) ((U * Ds) * star U)]
    rw [← Matrix.mul_assoc (star U) (U * Ds) (star U)]
    rw [← Matrix.mul_assoc (star U) U Ds, hUleft]
    simp only [Matrix.one_mul]
    rw [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ds Ds (star U), hDs_sq, ← Matrix.mul_assoc U Dl (star U)]
  have hSigma_det_ne : Sigma.det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma_pd.isUnit)
  have hAdet_ne : A.det ≠ 0 := by
    intro hA0
    apply hSigma_det_ne
    rw [← hA_sq, Matrix.det_mul, hA0, zero_mul]
  have hAdet_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet_ne
  let B : Matrix (Fin d) (Fin d) ℝ := A⁻¹
  have hA_mul_B : A * B = 1 := by
    dsimp [B]
    exact Matrix.mul_nonsing_inv A hAdet_unit
  have hAB_mulVec (Δ : Vec d) : A *ᵥ (B *ᵥ Δ) = Δ := by
    rw [Matrix.mulVec_mulVec, hA_mul_B]
    simp
  let D : ℝ := ∑ i : Fin d, (∑ j : Fin d, |B i j|) ^ 2
  let C : ℝ := Real.sqrt D
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (∑ j : Fin d, |B i j|))
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact Real.sqrt_nonneg D
  have hC_sq : C ^ 2 = D := by
    dsimp [C]
    exact Real.sq_sqrt hD_nonneg
  have hcoord (x : Vec d) (j : Fin d) : |x j| ≤ eucNorm x := by
    have hsq : (x j) ^ 2 ≤ eucDot x x := by
      have h := Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
      simpa [eucDot, sq] using h
    rw [eucNorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hBound (Δ : Vec d) : eucNorm (B *ᵥ Δ) ≤ C * eucNorm Δ := by
    have hrow (i : Fin d) :
        |(B *ᵥ Δ) i| ≤ (∑ j : Fin d, |B i j|) * eucNorm Δ := by
      change |∑ j : Fin d, B i j * Δ j| ≤ (∑ j : Fin d, |B i j|) * eucNorm Δ
      calc
        |∑ j : Fin d, B i j * Δ j| ≤ ∑ j : Fin d, |B i j * Δ j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |B i j| * |Δ j| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul]
        _ ≤ ∑ j : Fin d, |B i j| * eucNorm Δ := by
          exact Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hcoord Δ j) (abs_nonneg _))
        _ = (∑ j : Fin d, |B i j|) * eucNorm Δ := by
          rw [Finset.sum_mul]
    have hsum : eucDot (B *ᵥ Δ) (B *ᵥ Δ) ≤ D * (eucNorm Δ) ^ 2 := by
      calc
        eucDot (B *ᵥ Δ) (B *ᵥ Δ) = ∑ i : Fin d, ((B *ᵥ Δ) i) ^ 2 := by
          dsimp [eucDot]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i : Fin d, ((∑ j : Fin d, |B i j|) * eucNorm Δ) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [show ((B *ᵥ Δ) i) ^ 2 = |(B *ᵥ Δ) i| ^ 2 by rw [sq_abs]]
          exact pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
        _ = D * (eucNorm Δ) ^ 2 := by
          dsimp [D]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
    rw [eucNorm]
    calc
      Real.sqrt (eucDot (B *ᵥ Δ) (B *ᵥ Δ)) ≤ Real.sqrt (D * (eucNorm Δ) ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = C * eucNorm Δ := by
        have hprod_nonneg : 0 ≤ C * eucNorm Δ :=
          mul_nonneg hC_nonneg (Real.sqrt_nonneg _)
        calc
          Real.sqrt (D * (eucNorm Δ) ^ 2) = Real.sqrt ((C * eucNorm Δ) ^ 2) := by
            congr 1
            rw [← hC_sq]
            ring
          _ = C * eucNorm Δ := Real.sqrt_sq hprod_nonneg
  let delta : ℝ := r / (C + 1)
  have hC1_pos : 0 < C + 1 := by linarith
  have hdelta_pos : 0 < delta := div_pos hrpos hC1_pos
  refine ⟨delta, hdelta_pos, ?_⟩
  intro u v huv g hg hgbd
  let Δ : Vec d := v - u
  let w : Vec d := B *ᵥ Δ
  have hΔ_nonneg : 0 ≤ eucNorm Δ := Real.sqrt_nonneg _
  have hwC : eucNorm w ≤ C * eucNorm Δ := hBound Δ
  have hw_lt : eucNorm w < r := by
    have hΔlt : eucNorm Δ < delta := huv
    have hm1 : C * eucNorm Δ ≤ (C + 1) * eucNorm Δ := by
      exact mul_le_mul_of_nonneg_right (by linarith) hΔ_nonneg
    have hmul := mul_lt_mul_of_pos_left hΔlt hC1_pos
    have hcancel : (C + 1) * delta = r := by
      dsimp [delta]
      field_simp [ne_of_gt hC1_pos]
    rw [hcancel] at hmul
    exact lt_of_le_of_lt hwC (lt_of_le_of_lt hm1 hmul)
  have hAw : A *ᵥ w = Δ := hAB_mulVec Δ
  have hcont_u : Continuous (fun y : Vec d => u + A *ᵥ y) := by
    exact continuous_const.add (continuous_const.matrix_mulVec continuous_id)
  let hfun : Vec d → ℝ := fun y => g (u + A *ᵥ y)
  have hhmeas : Measurable hfun := hg.comp hcont_u.measurable
  have hhbdd : ∀ y : Vec d, |hfun y| ≤ 1 := fun y => hgbd (u + A *ᵥ y)
  have hchild := hr w hw_lt hfun hhmeas hhbdd
  have hInt_u :
      ∫ x : Vec d, g x ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure u Sigma) =
        ∫ y : Vec d, hfun y ∂γ := by
    rw [hgauss u]
    exact integral_map hcont_u.measurable.aemeasurable hg.aestronglyMeasurable
  have hcont_v : Continuous (fun y : Vec d => v + A *ᵥ y) := by
    exact continuous_const.add (continuous_const.matrix_mulVec continuous_id)
  have hInt_v0 :
      ∫ x : Vec d, g x ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure v Sigma) =
        ∫ y : Vec d, g (v + A *ᵥ y) ∂γ := by
    rw [hgauss v]
    exact integral_map hcont_v.measurable.aemeasurable hg.aestronglyMeasurable
  have hcomp :
      (fun y : Vec d => g (v + A *ᵥ y)) = fun y : Vec d => hfun (y + w) := by
    funext y
    dsimp [hfun]
    congr 1
    rw [Matrix.mulVec_add, hAw]
    dsimp [Δ]
    abel
  have hcont_w : Continuous (fun z : Vec d => z + w) :=
    continuous_id.add continuous_const
  have hInt_shift :
      ∫ x : Vec d, hfun x ∂(Measure.map (fun z : Vec d => z + w) γ) =
        ∫ y : Vec d, hfun (y + w) ∂γ := by
    exact integral_map hcont_w.measurable.aemeasurable hhmeas.aestronglyMeasurable
  have hInt_v :
      ∫ x : Vec d, g x ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure v Sigma) =
        ∫ y : Vec d, hfun y ∂(Measure.map (fun z : Vec d => z + w) γ) := by
    rw [hInt_v0, hcomp]
    exact hInt_shift.symm
  rw [hInt_u, hInt_v]
  simpa [abs_sub_comm] using hchild
  /- @proof-region region.target-node.session.567587af6673b839 end -/

end Statlib.Imported

