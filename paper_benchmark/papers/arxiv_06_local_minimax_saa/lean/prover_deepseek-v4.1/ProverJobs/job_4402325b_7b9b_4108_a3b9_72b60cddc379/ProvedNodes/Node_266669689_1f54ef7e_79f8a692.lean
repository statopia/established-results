import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2199592628_2cf2236f_05748449
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2277642910_4c3d08c1_9f7db6e3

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
theorem gaussian_quadratic_mean_and_truncated_second_1f54ef7e : ∀ (d : ℕ) (lamOver : ℝ) (hlam : 0 < lamOver)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (hSigma_le : (lamOver • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma).PosSemidef),
    IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) ∧
      (∀ H : Matrix (Fin d) (Fin d) ℝ,
        Integrable (fun z : Vec d => eucDot z (H.mulVec z))
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) ∧
          ∫ z : Vec d, eucDot z (H.mulVec z)
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) =
            Matrix.trace (Sigma * H)) ∧
      (∀ L : ℝ, 0 ≤ L →
        ∫ z in {z : Vec d | L < eucNorm z}, eucNorm z ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) ≤
          lamOver *
            ∫ g in {g : Vec d | L / Real.sqrt lamOver < eucNorm g}, eucNorm g ^ 2
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      Tendsto
        (fun a : ℝ =>
          ∫ g in {g : Vec d | a < eucNorm g}, eucNorm g ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)))
        atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.eaf69a5898f40a2f begin -/
  intro d lamOver hlam Sigma hSigma_symm hSigma_psd hSigma_le
  rcases (gaussian_covariance_tail_4c3d08c1 d lamOver hlam Sigma hSigma_symm hSigma_psd hSigma_le).1 with
    ⟨A, hAtr, hAA, hApsd, hmap, hbound⟩
  have hIpsd : (((1 / 2 : ℝ) •
      ((1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin d) (Fin d) ℝ).transpose)).PosSemidef) := by
    have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
    have h := Matrix.PosSemidef.smul (a := (1 / 2 : ℝ))
      (Matrix.PosSemidef.add h1 h1) (by norm_num)
    simpa using h
  have hA1 : ((1 / 2 : ℝ) •
      ((1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin d) (Fin d) ℝ).transpose)) = 1 := by
    simp only [Matrix.transpose_one]
    rw [smul_add, ← add_smul]
    norm_num
  have hsqrtI : hIpsd.sqrt = 1 := by
    let hherm := hIpsd.isHermitian
    let U : Matrix (Fin d) (Fin d) ℝ := hherm.eigenvectorUnitary
    change U * Matrix.diagonal
        ((fun x : ℝ => Real.sqrt x) ∘ hherm.eigenvalues) * star U = 1
    have hUmem : U ∈ Matrix.unitaryGroup (Fin d) ℝ := hherm.eigenvectorUnitary.property
    have hUUstar : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp hUmem)
    have hstarUU : star U * U = 1 := Matrix.mul_eq_one_comm.mp hUUstar
    have hspecU : ((1 / 2 : ℝ) •
        ((1 : Matrix (Fin d) (Fin d) ℝ) +
          (1 : Matrix (Fin d) (Fin d) ℝ).transpose)) =
        U * Matrix.diagonal (RCLike.ofReal ∘ hherm.eigenvalues) * star U := by
      have hspec := Matrix.IsHermitian.spectral_theorem hherm
      simpa [U, Unitary.conjStarAlgAut_apply] using hspec
    have hdiag : Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues) =
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
      calc
        Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues) =
            star U * (U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues) *
              star U) * U := by
              symm
              calc
                star U * (U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues) *
                    star U) * U =
                    star U * (U * (Matrix.diagonal
                      ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues) * (star U * U))) := by
                      simp only [Matrix.mul_assoc]
                _ = star U * (U * Matrix.diagonal
                      ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues)) := by
                      rw [hstarUU, Matrix.mul_one]
                _ = (star U * U) * Matrix.diagonal
                      ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues) := by
                      rw [← Matrix.mul_assoc]
                _ = Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hherm.eigenvalues) := by
                      rw [hstarUU, Matrix.one_mul]
        _ = star U * (((1 / 2 : ℝ) •
              ((1 : Matrix (Fin d) (Fin d) ℝ) +
                (1 : Matrix (Fin d) (Fin d) ℝ).transpose))) * U := by
              rw [← hspecU]
        _ = star U * 1 * U := by rw [hA1]
        _ = 1 := by simp [hstarUU]
    have heig : hherm.eigenvalues = fun _ : Fin d => (1 : ℝ) := by
      funext i
      have hi := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hdiag
      simpa [Matrix.diagonal_apply, Matrix.one_apply] using hi
    have hDsqrt : Matrix.diagonal
        ((fun x : ℝ => Real.sqrt x) ∘ hherm.eigenvalues) = 1 := by
      rw [heig]
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hDsqrt]
    simp [hUUstar]
  have hmeasureI :
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ) =
        Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hIpsd]
    simp [hsqrtI]
  haveI hprobI : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [hmeasureI]
    infer_instance
  have hgauss_sq_integrable : Integrable (fun x : ℝ => x ^ 2)
      (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hgauss_sq_integral : ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
    have hvar := ProbabilityTheory.variance_eq_integral (μ := ProbabilityTheory.gaussianReal 0 1)
      (X := id) continuous_id.aemeasurable
    simp only [id_eq] at hvar
    rw [ProbabilityTheory.integral_id_gaussianReal] at hvar
    simp only [sub_zero] at hvar
    rw [← hvar]
    simpa using (ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1))
  have hmap_eval : ∀ i : Fin d,
      Measure.map (fun z : Vec d => z i)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
        ProbabilityTheory.gaussianReal 0 1 := by
    intro i
    rw [hmeasureI]
    simpa using Measure.pi_map_eval
      (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) i
  have hcont_sq : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have hcoord_sq_integrable : ∀ i : Fin d,
      Integrable (fun z : Vec d => (z i) ^ 2)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    intro i
    have hae : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
        (Measure.map (fun z : Vec d => z i)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))) := by
      rw [hmap_eval i]
      exact hcont_sq.aestronglyMeasurable
    have h := (MeasureTheory.integrable_map_measure (μ :=
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))
        (f := fun z : Vec d => z i) (g := fun x : ℝ => x ^ 2)
        hae (continuous_apply i).aemeasurable).mp (by
          rw [hmap_eval i]
          exact hgauss_sq_integrable)
    simpa [Function.comp_def] using h
  have hcoord_sq_integral : ∀ i : Fin d,
      ∫ z : Vec d, (z i) ^ 2
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    intro i
    have hae : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
        (Measure.map (fun z : Vec d => z i)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))) := by
      rw [hmap_eval i]
      exact hcont_sq.aestronglyMeasurable
    calc
      ∫ z : Vec d, (z i) ^ 2
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
          ∫ x : ℝ, x ^ 2 ∂Measure.map (fun z : Vec d => z i)
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
            (MeasureTheory.integral_map (μ := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))
              (φ := fun z : Vec d => z i) (f := fun x : ℝ => x ^ 2)
              (continuous_apply i).aemeasurable hae).symm
      _ = ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) := by rw [hmap_eval i]
      _ = 1 := hgauss_sq_integral
  have hprod_integrable : ∀ i j : Fin d,
      Integrable (fun z : Vec d => z i * z j)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    intro i j
    have hg : Integrable (fun z : Vec d =>
        (1 / 2 : ℝ) * (z i) ^ 2 + (1 / 2 : ℝ) * (z j) ^ 2)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      (hcoord_sq_integrable i).const_mul (1 / 2 : ℝ) |>.add
        ((hcoord_sq_integrable j).const_mul (1 / 2 : ℝ))
    have hf_ae : AEStronglyMeasurable (fun z : Vec d => z i * z j)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      exact (show Continuous (fun z : Vec d => z i * z j) by fun_prop).aestronglyMeasurable
    refine Integrable.mono' hg hf_ae ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (z i), sq_abs (z j), sq_nonneg (|z i| - |z j|)]
  have hprod_integral : ∀ i j : Fin d,
      ∫ z : Vec d, z i * z j
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
        if i = j then 1 else 0 := by
    intro i j
    let f : Fin d → ℝ → ℝ := fun k x =>
      if k = i then (if i = j then x ^ 2 else x)
      else if k = j then x else 1
    have hprod_fun : (fun z : Vec d => ∏ k : Fin d, f k (z k)) =
        fun z : Vec d => z i * z j := by
      funext z
      by_cases hij : i = j
      · subst j
        rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin d => f k (z k))
          (Finset.mem_univ i)]
        have hrest : ∏ k ∈ Finset.univ.erase i, f k (z k) = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [f, hki]
        rw [hrest]
        simp [f, pow_two]
      · rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin d => f k (z k))
          (Finset.mem_univ i)]
        have hmemj : j ∈ Finset.univ.erase i := by
          simp [Ne.symm hij]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun k : Fin d => f k (z k)) hmemj]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (z k) = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [f, hki, hkj]
        rw [hrest]
        simp [f, hij, Ne.symm hij]
    rw [← hprod_fun]
    rw [hmeasureI, MeasureTheory.integral_fintype_prod_eq_prod]
    by_cases hij : i = j
    · subst j
      have hrest : ∏ k ∈ Finset.univ.erase i,
          (∫ x : ℝ, f k x ∂(ProbabilityTheory.gaussianReal 0 1)) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [f, hki]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k : Fin d => ∫ x : ℝ, f k x ∂(ProbabilityTheory.gaussianReal 0 1))
        (Finset.mem_univ i)]
      rw [hrest]
      simp [f, hgauss_sq_integral]
    · have hmemj : j ∈ Finset.univ.erase i := by
        simp [Ne.symm hij]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
          (∫ x : ℝ, f k x ∂(ProbabilityTheory.gaussianReal 0 1)) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [f, hki, hkj]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun k : Fin d => ∫ x : ℝ, f k x ∂(ProbabilityTheory.gaussianReal 0 1))
        (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun k : Fin d => ∫ x : ℝ, f k x ∂(ProbabilityTheory.gaussianReal 0 1))
        hmemj]
      rw [hrest]
      simp [f, hij, Ne.symm hij, ProbabilityTheory.integral_id_gaussianReal]
  have hquad_expand : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (z : Vec d),
      eucDot z (B.mulVec z) = ∑ i : Fin d, ∑ j : Fin d, B i j * (z i * z j) := by
    intro B z
    simp only [eucDot, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hquad_integrable : ∀ B : Matrix (Fin d) (Fin d) ℝ,
      Integrable (fun z : Vec d => eucDot z (B.mulVec z))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    intro B
    have hterm : ∀ i j : Fin d,
        Integrable (fun z : Vec d => B i j * (z i * z j))
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      intro i j
      exact (hprod_integrable i j).const_mul (B i j)
    have hinner : ∀ i : Fin d,
        Integrable (fun z : Vec d => ∑ j : Fin d, B i j * (z i * z j))
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      intro i
      exact MeasureTheory.integrable_finset_sum Finset.univ
        (fun j _ => hterm i j)
    have hsum := MeasureTheory.integrable_finset_sum Finset.univ
      (μ := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))
      (f := fun i z => ∑ j : Fin d, B i j * (z i * z j))
      (fun i _ => hinner i)
    simpa [hquad_expand B] using hsum
  have hquad_integral : ∀ B : Matrix (Fin d) (Fin d) ℝ,
      ∫ z : Vec d, eucDot z (B.mulVec z)
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
        Matrix.trace B := by
    intro B
    rw [show (fun z : Vec d => eucDot z (B.mulVec z)) =
        fun z : Vec d => ∑ i : Fin d, ∑ j : Fin d, B i j * (z i * z j) by
          funext z
          exact hquad_expand B z]
    rw [MeasureTheory.integral_finset_sum]
    · calc
        ∑ i : Fin d, ∫ z : Vec d, (∑ j : Fin d, B i j * (z i * z j))
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
            ∑ i : Fin d, ∑ j : Fin d, B i j * (if i = j then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [MeasureTheory.integral_finset_sum]
              · apply Finset.sum_congr rfl
                intro j _
                rw [MeasureTheory.integral_const_mul, hprod_integral i j]
              · intro j _
                exact (hprod_integrable i j).const_mul (B i j)
        _ = Matrix.trace B := by
              simp [Matrix.trace, Matrix.diag]
    · intro i _
      exact MeasureTheory.integrable_finset_sum Finset.univ
        (fun j _ => (hprod_integrable i j).const_mul (B i j))
  have hquad_continuous : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      Continuous (fun z : Vec d => eucDot z (M.mulVec z)) := by
    intro M
    rw [show (fun z : Vec d => eucDot z (M.mulVec z)) =
        fun z : Vec d => ∑ i : Fin d, ∑ j : Fin d, M i j * (z i * z j) by
          funext z
          exact hquad_expand M z]
    fun_prop
  have heucNorm_sq : ∀ x : Vec d, eucNorm x ^ 2 = eucDot x x := by
    intro x
    unfold eucNorm
    rw [Real.sq_sqrt]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have heucNorm_cont : Continuous (fun z : Vec d => eucNorm z) := by
    unfold eucNorm eucDot
    fun_prop
  have heucNorm_sq_integrable : Integrable (fun G : Vec d => eucNorm G ^ 2)
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa [heucNorm_sq] using
      hquad_integrable (1 : Matrix (Fin d) (Fin d) ℝ)
  have hAG_sq_integrable : Integrable (fun G : Vec d => eucNorm (A.mulVec G) ^ 2)
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [show (fun G : Vec d => eucNorm (A.mulVec G) ^ 2) =
        fun G : Vec d => eucDot G (Sigma.mulVec G) by
          funext G
          exact (hbound G).1]
    exact hquad_integrable Sigma
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hmap]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  · intro H
    let B : Matrix (Fin d) (Fin d) ℝ := (A.transpose * H) * A
    have hAadj : ∀ x y : Vec d, dotProduct (A.mulVec x) y =
        dotProduct x (A.transpose.mulVec y) := by
      intro x y
      calc
        dotProduct (A.mulVec x) y = dotProduct y (A.mulVec x) := dotProduct_comm _ _
        _ = Matrix.vecMul y A ⬝ᵥ x := Matrix.dotProduct_mulVec y A x
        _ = x ⬝ᵥ Matrix.vecMul y A := dotProduct_comm _ _
        _ = x ⬝ᵥ A.transpose.mulVec y := by rw [Matrix.mulVec_transpose]
    have hpoint : ∀ G : Vec d,
        eucDot (A.mulVec G) (H.mulVec (A.mulVec G)) = eucDot G (B.mulVec G) := by
      intro G
      calc
        eucDot (A.mulVec G) (H.mulVec (A.mulVec G)) =
            dotProduct (A.mulVec G) (H.mulVec (A.mulVec G)) := rfl
        _ = dotProduct G (A.transpose.mulVec (H.mulVec (A.mulVec G))) := hAadj G _
        _ = dotProduct G ((A.transpose * H).mulVec (A.mulVec G)) := by
              rw [Matrix.mulVec_mulVec]
        _ = dotProduct G (((A.transpose * H) * A).mulVec G) := by
              rw [Matrix.mulVec_mulVec]
        _ = dotProduct G (B.mulVec G) := rfl
    have hphi_ae : AEMeasurable (fun G : Vec d => A.mulVec G)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      exact (show Continuous (fun G : Vec d => A.mulVec G) by fun_prop).aemeasurable
    have hf_ae : AEStronglyMeasurable (fun z : Vec d => eucDot z (H.mulVec z))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) :=
      (hquad_continuous H).aestronglyMeasurable
    have hInt : Integrable (fun z : Vec d => eucDot z (H.mulVec z))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
      rw [← hmap]
      refine (MeasureTheory.integrable_map_measure (μ :=
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))
        (f := fun G : Vec d => A.mulVec G)
        (g := fun z : Vec d => eucDot z (H.mulVec z))
        (hquad_continuous H).aestronglyMeasurable hphi_ae).mpr ?_
      change Integrable (fun G : Vec d =>
        eucDot (A.mulVec G) (H.mulVec (A.mulVec G)))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))
      rw [show (fun G : Vec d =>
          eucDot (A.mulVec G) (H.mulVec (A.mulVec G))) =
          fun G : Vec d => eucDot G (B.mulVec G) by
            funext G
            exact hpoint G]
      exact hquad_integrable B
    have htracetrans : Matrix.trace B = Matrix.trace (Sigma * H) := by
      simp only [B, hAtr]
      rw [Matrix.trace_mul_cycle, hAA]
    have hIntegral : ∫ z : Vec d, eucDot z (H.mulVec z)
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) = Matrix.trace (Sigma * H) := by
      rw [← hmap]
      rw [MeasureTheory.integral_map hphi_ae (hquad_continuous H).aestronglyMeasurable]
      have hcongr : ∫ G : Vec d, eucDot (A.mulVec G) (H.mulVec (A.mulVec G))
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) = Matrix.trace B := by
        rw [show (fun G : Vec d => eucDot (A.mulVec G) (H.mulVec (A.mulVec G))) =
            fun G : Vec d => eucDot G (B.mulVec G) by
              funext G
              exact hpoint G]
        exact hquad_integral B
      exact hcongr.trans htracetrans
    exact ⟨hInt, hIntegral⟩
  · intro L hL
    let sSigma : Set (Vec d) := {z : Vec d | L < eucNorm z}
    let sI : Set (Vec d) := {g : Vec d | L / Real.sqrt lamOver < eucNorm g}
    change (∫ z in sSigma, eucNorm z ^ 2
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)) ≤
      lamOver * ∫ g in sI, eucNorm g ^ 2
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))
    let φ : Vec d → Vec d := fun G => A.mulVec G
    have hsSigma_meas : MeasurableSet sSigma := by
      change MeasurableSet (eucNorm ⁻¹' Set.Ioi L)
      exact heucNorm_cont.measurable measurableSet_Ioi
    have hsI_meas : MeasurableSet sI := by
      change MeasurableSet (eucNorm ⁻¹' Set.Ioi (L / Real.sqrt lamOver))
      exact heucNorm_cont.measurable measurableSet_Ioi
    have hphi_cont : Continuous φ := by
      dsimp [φ]
      fun_prop
    have hphi_ae : AEMeasurable φ
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      hphi_cont.aemeasurable
    have hpre_meas : MeasurableSet (φ ⁻¹' sSigma) :=
      hphi_cont.measurable hsSigma_meas
    have heucNorm_nonneg : ∀ x : Vec d, 0 ≤ eucNorm x :=
      fun x => Real.sqrt_nonneg _
    have hnorm_le : ∀ G : Vec d,
        eucNorm (A.mulVec G) ≤ Real.sqrt lamOver * eucNorm G := by
      intro G
      have hsq : eucNorm (A.mulVec G) ^ 2 ≤ (Real.sqrt lamOver * eucNorm G) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hlam), (hbound G).1]
        exact (hbound G).2
      calc
        eucNorm (A.mulVec G) = Real.sqrt (eucNorm (A.mulVec G) ^ 2) := by
          rw [Real.sqrt_sq (heucNorm_nonneg _)]
        _ ≤ Real.sqrt ((Real.sqrt lamOver * eucNorm G) ^ 2) :=
              Real.sqrt_le_sqrt hsq
        _ = Real.sqrt lamOver * eucNorm G := by
              rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (heucNorm_nonneg _))]
    have hsub : φ ⁻¹' sSigma ⊆ sI := by
      intro G hG
      have hG' : L < eucNorm (A.mulVec G) := by
        simpa [φ, sSigma] using hG
      have hsqrt_pos : 0 < Real.sqrt lamOver := Real.sqrt_pos.mpr hlam
      change L / Real.sqrt lamOver < eucNorm G
      rw [div_lt_iff₀ hsqrt_pos]
      nlinarith [hG', hnorm_le G]
    have heuc_sq_ae : AEStronglyMeasurable (fun z : Vec d => eucNorm z ^ 2)
        (Measure.map φ
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))) := by
      exact (show Continuous (fun z : Vec d => eucNorm z ^ 2) by fun_prop).aestronglyMeasurable
    have hLHS_map :
        ∫ z in sSigma, eucNorm z ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) =
          ∫ G in φ ⁻¹' sSigma, eucNorm (A.mulVec G) ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have h := MeasureTheory.setIntegral_map (μ :=
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))
        (g := φ) (f := fun z : Vec d => eucNorm z ^ 2) (s := sSigma)
        hsSigma_meas heuc_sq_ae hphi_ae
      simpa [φ, hmap] using h
    have hf_ind_integrable : Integrable
        ((φ ⁻¹' sSigma).indicator (fun G : Vec d => eucNorm (A.mulVec G) ^ 2))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      hAG_sq_integrable.indicator hpre_meas
    have hg_ind_integrable : Integrable
        (sI.indicator (fun G : Vec d => lamOver * eucNorm G ^ 2))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      (heucNorm_sq_integrable.const_mul lamOver).indicator hsI_meas
    have hindpoint : ∀ G : Vec d,
        (φ ⁻¹' sSigma).indicator (fun G : Vec d => eucNorm (A.mulVec G) ^ 2) G ≤
          sI.indicator (fun G : Vec d => lamOver * eucNorm G ^ 2) G := by
      intro G
      by_cases hpre : G ∈ φ ⁻¹' sSigma
      · have hGin : G ∈ sI := hsub hpre
        simp [Set.indicator, hpre, hGin]
        rw [(hbound G).1]
        exact (hbound G).2
      · by_cases hGin : G ∈ sI
        · simp [Set.indicator, hpre, hGin]
          exact mul_nonneg (le_of_lt hlam) (sq_nonneg _)
        · simp [Set.indicator, hpre, hGin]
    have hcompare := MeasureTheory.integral_mono hf_ind_integrable hg_ind_integrable
      (fun G => hindpoint G)
    calc
      ∫ z in sSigma, eucNorm z ^ 2
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) =
          ∫ G in φ ⁻¹' sSigma, eucNorm (A.mulVec G) ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := hLHS_map
      _ = ∫ G : Vec d,
            (φ ⁻¹' sSigma).indicator (fun G : Vec d => eucNorm (A.mulVec G) ^ 2) G
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
            (MeasureTheory.integral_indicator hpre_meas).symm
      _ ≤ ∫ G : Vec d,
            sI.indicator (fun G : Vec d => lamOver * eucNorm G ^ 2) G
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := hcompare
      _ = ∫ G in sI, lamOver * eucNorm G ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
            MeasureTheory.integral_indicator hsI_meas
      _ = lamOver * ∫ G in sI, eucNorm G ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
            calc
              ∫ G in sI, lamOver * eucNorm G ^ 2
                  ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
                  ∫ G : Vec d,
                    sI.indicator (fun G : Vec d => lamOver * eucNorm G ^ 2) G
                    ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                      (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
                    (MeasureTheory.integral_indicator hsI_meas).symm
              _ = ∫ G : Vec d,
                    lamOver * sI.indicator (fun G : Vec d => eucNorm G ^ 2) G
                    ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                      (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
                    congr 1
                    funext G
                    by_cases hG : G ∈ sI
                    · simp [Set.indicator, hG]
                    · simp [Set.indicator, hG]
              _ = lamOver * ∫ G : Vec d,
                    sI.indicator (fun G : Vec d => eucNorm G ^ 2) G
                    ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                      (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
                    rw [MeasureTheory.integral_const_mul]
              _ = lamOver * ∫ G in sI, eucNorm G ^ 2
                    ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                      (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
                    rw [MeasureTheory.integral_indicator hsI_meas]
  · let Xr : ℝ → Vec d → ℝ := fun a G =>
        if a < eucNorm G then eucNorm G ^ 2 else 0
    have hset_meas : ∀ a : ℝ, MeasurableSet {g : Vec d | a < eucNorm g} := by
      intro a
      change MeasurableSet (eucNorm ⁻¹' Set.Ioi a)
      exact heucNorm_cont.measurable measurableSet_Ioi
    have hXr_integrable : ∀ a : ℝ, Integrable (Xr a)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      intro a
      have hfun : Xr a = ({g : Vec d | a < eucNorm g}.indicator
          (fun g : Vec d => eucNorm g ^ 2)) := by
        funext G
        simp [Xr, Set.indicator]
      rw [hfun]
      exact heucNorm_sq_integrable.indicator (hset_meas a)
    have hzero_integrable : Integrable (fun _ : Vec d => (0 : ℝ))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      simpa using (heucNorm_sq_integrable.const_mul (0 : ℝ))
    have hpointwise_limit : ∀ G : Vec d,
        Tendsto (fun a : ℝ => Xr a G) atTop (𝓝 (0 : ℝ)) := by
      intro G
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (eucNorm G)] with a ha
      have hnot : ¬ a < eucNorm G := not_lt.mpr ha
      simp [Xr, hnot]
    have hdom : ∃ Gdom : Vec d → ℝ,
        Integrable Gdom
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
          (∀ G : Vec d, 0 ≤ Gdom G) ∧
          (∀ a : ℝ, ∀ᵐ G ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)),
            |Xr a G| ≤ Gdom G) := by
      refine ⟨fun G : Vec d => eucNorm G ^ 2, heucNorm_sq_integrable,
        fun G => sq_nonneg _, ?_⟩
      intro a
      filter_upwards with G
      by_cases h : a < eucNorm G
      · simp [Xr, h, abs_of_nonneg (sq_nonneg (eucNorm G))]
      · simp [Xr, h]
        exact sq_nonneg _
    have hDCT := (statopia_math_node_2199592628_2cf2236f
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ))).2
        Xr (fun _ : Vec d => (0 : ℝ)) hXr_integrable hzero_integrable
        (by
          filter_upwards with G
          exact hpointwise_limit G)
        hdom
    have hint_eq : ∀ a : ℝ,
        ∫ g in {g : Vec d | a < eucNorm g}, eucNorm g ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
          ∫ G : Vec d, Xr a G
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      intro a
      have hfun : (fun G : Vec d =>
          ({g : Vec d | a < eucNorm g}.indicator
            (fun g : Vec d => eucNorm g ^ 2)) G) = Xr a := by
        funext G
        simp [Xr, Set.indicator]
      calc
        ∫ g in {g : Vec d | a < eucNorm g}, eucNorm g ^ 2
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) =
            ∫ G : Vec d, ({g : Vec d | a < eucNorm g}.indicator
              (fun g : Vec d => eucNorm g ^ 2)) G
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) :=
              (MeasureTheory.integral_indicator (hset_meas a)).symm
        _ = ∫ G : Vec d, Xr a G
              ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
              rw [hfun]
    simpa [hint_eq] using hDCT
  /- @proof-region region.target-node.session.eaf69a5898f40a2f end -/

end Statlib.Imported

