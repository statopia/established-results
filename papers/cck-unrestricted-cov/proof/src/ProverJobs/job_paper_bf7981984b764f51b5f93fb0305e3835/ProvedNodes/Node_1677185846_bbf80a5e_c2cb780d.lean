import Statlib.HighDim.MatrixRecovery.MatrixRipRecoveryBound
import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_2654465636_b3040886_04290921
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem logconcave_tilt_nuclear_bound_bbf80a5e : ∀ (d : ℕ) (hd : 1 ≤ d)
    (w : Support d → ℝ) (hw_meas : Measurable w)
    (hw_range : ∀ g : Support d, w g ∈ Set.Icc (0 : ℝ) 1)
    (hw_log_concave : ∀ (x y : Support d) (t : ℝ), 0 < t → t < 1 →
      Real.rpow (w x) (1 - t) * Real.rpow (w y) t ≤ w ((1 - t) • x + t • y))
    (hp : 0 < (∫ g : Support d, w g ∂(standardLaw d))),
    let pw : ℝ := ∫ g : Support d, w g ∂(standardLaw d)
    let mean : Support d := pw⁻¹ • (∫ g : Support d, w g • g ∂(standardLaw d))
    let hermite : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      ∫ g : Support d,
        let coord := EuclideanSpace.equiv (Fin d) ℝ g
        (coord i * coord j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) * w g ∂(standardLaw d)
    Statlib.HighDim.Vocabulary.nuclearNorm hermite ≤
      2 * pw * ‖mean‖ ^ (2 : ℕ) -
        (∫ g : Support d, (‖g‖ ^ (2 : ℕ) - (d : ℝ)) * w g ∂(standardLaw d)) := by
  /- @proof-region region.target-node.session.b7cd636719ccfb7b begin -/
  intro d hd w hw_meas hw_range hw_log_concave hp pw mean hermite
  let c (g : Support d) : Fin d → ℝ := EuclideanSpace.equiv (Fin d) ℝ g
  let A : Matrix (Fin d) (Fin d) ℝ := pw • Matrix.vecMulVec (c mean) (c mean)
  let B : Matrix (Fin d) (Fin d) ℝ := A - hermite
  have hA : A.PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star (c mean)
    have h' : (Matrix.vecMulVec (c mean) (c mean)).PosSemidef := by simpa using h
    exact h'.smul hp.le
  let K (g : Support d) (i j : Fin d) : ℝ :=
    (c g i * c g j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) * w g
  let e := EuclideanSpace.measurableEquiv (Fin d)
  have hc (i : Fin d) : Measurable (fun g : Support d => c g i) := by
    change Measurable (fun g : Support d => e g i)
    fun_prop
  have hexp : Integrable (fun g : Support d => Real.exp (‖c g‖)) (standardLaw d) := by
    change Integrable (fun g : Support d => Real.exp (‖e g‖))
      (Measure.map e.symm (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d))
    have hm : Measurable (fun g : Support d => Real.exp (‖e g‖)) := by fun_prop
    rw [integrable_map_measure hm.aestronglyMeasurable e.symm.measurable.aemeasurable]
    simpa [Function.comp_def] using
      Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg d (1 : ℝ) (by norm_num)
  have hcoord (g : Support d) (i : Fin d) : |c g i| ≤ ‖c g‖ := by
    change ‖c g i‖ ≤ ‖c g‖
    exact norm_le_pi_norm (c g) i
  have hK (i j : Fin d) : Integrable (fun g => K g i j) (standardLaw d) := by
    apply (hexp.const_mul 3).mono'
    · exact ((((hc i).mul (hc j)).sub measurable_const).mul hw_meas).aestronglyMeasurable
    · filter_upwards with g
      have hδ : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      have hs := Statlib.StatFoundation.RandomVariable.SubGaussian.sq_le_two_mul_exp
        (norm_nonneg (c g))
      have he : 1 ≤ Real.exp ‖c g‖ := by linarith [Real.add_one_le_exp ‖c g‖, norm_nonneg (c g)]
      simp only [K, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_range g).1]
      calc
        _ ≤ |c g i * c g j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| := by
          nlinarith [mul_nonneg (abs_nonneg (c g i * c g j - (1 : Matrix (Fin d) (Fin d) ℝ) i j))
            (sub_nonneg.mpr (hw_range g).2)]
        _ ≤ |c g i * c g j| + |(1 : Matrix (Fin d) (Fin d) ℝ) i j| := by
          simpa [sub_eq_add_neg] using abs_add_le (c g i * c g j) (-(1 : Matrix (Fin d) (Fin d) ℝ) i j)
        _ ≤ ‖c g‖ ^ (2 : ℕ) + 1 := by
          rw [abs_mul, pow_two]
          exact add_le_add (mul_le_mul (hcoord g i) (hcoord g j) (abs_nonneg _) (norm_nonneg _)) hδ
        _ ≤ _ := by linarith
  have hB : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      have hij : (1 : Matrix (Fin d) (Fin d) ℝ) j i = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        simp [Matrix.one_apply, eq_comm]
      change B j i = B i j
      change pw * (c mean j * c mean i) - (∫ g, K g j i ∂(standardLaw d)) =
        pw * (c mean i * c mean j) - (∫ g, K g i j ∂(standardLaw d))
      simp only [K, hij, mul_comm (c mean j) (c mean i), mul_comm (c _ j) (c _ i)]
    · intro x
      have hcov := logconcave_gaussian_tilt_directional_covariance_b3040886
        d hd w hw_meas hw_range hw_log_concave x hp
      change (∫ g : Support d, ((∑ i, x i * c g i) ^ (2 : ℕ) - ∑ i, x i ^ (2 : ℕ)) * w g
        ∂(standardLaw d)) ≤ pw * (∑ i, x i * c mean i) ^ (2 : ℕ) at hcov
      have houter (g : Support d) :
          (∑ i, ∑ j, x i * (c g i * c g j) * x j) = (∑ i, x i * c g i) ^ (2 : ℕ) := by
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hformA : x ⬝ᵥ A.mulVec x = pw * (∑ i, x i * c mean i) ^ (2 : ℕ) := by
        rw [← houter mean]
        change (∑ i, x i * ∑ j, (pw * (c mean i * c mean j)) * x j) = _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hformH : x ⬝ᵥ hermite.mulVec x =
          ∫ g : Support d, ((∑ i, x i * c g i) ^ (2 : ℕ) - ∑ i, x i ^ (2 : ℕ)) * w g
            ∂(standardLaw d) := by
        let F (i j : Fin d) (g : Support d) := (x i * x j) * K g i j
        have hF (i j : Fin d) : Integrable (F i j) (standardLaw d) := (hK i j).const_mul _
        change (∑ i, x i * ∑ j, (∫ g, K g i j ∂(standardLaw d)) * x j) = _
        calc
          _ = ∑ i, ∑ j, ∫ g, F i j g ∂(standardLaw d) := by
            simp only [Finset.mul_sum, F, integral_const_mul]
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = ∫ g, ∑ i, ∑ j, F i j g ∂(standardLaw d) := by
            rw [integral_finset_sum Finset.univ
              (fun i _ => integrable_finset_sum Finset.univ (fun j _ => hF i j))]
            apply Finset.sum_congr rfl
            intro i hi
            exact (integral_finset_sum Finset.univ (fun j _ => hF i j)).symm
          _ = _ := by
            congr 1
            funext g
            have hdelta : (∑ i, ∑ j, x i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * x j) =
                ∑ i, x i ^ (2 : ℕ) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
            rw [← houter g, ← hdelta, ← Finset.sum_sub_distrib, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j hj
            dsimp only [F, K]
            ring
      change 0 ≤ x ⬝ᵥ (A - hermite).mulVec x
      rw [Matrix.sub_mulVec, dotProduct_sub, hformA, hformH]
      exact sub_nonneg.mpr hcov
  have hsplit : hermite = A - B := by dsimp only [B]; abel
  have hnorm (X : Matrix (Fin d) (Fin d) ℝ) (hX : X.PosSemidef) :
      Statlib.HighDim.Vocabulary.nuclearNorm X = X.trace := by
    classical
    let h := hX.isHermitian
    let Q : Matrix (Fin d) (Fin d) ℝ := h.eigenvectorUnitary
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal h.eigenvalues
    have hQ' : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp h.eigenvectorUnitary.property
    have hD (i : Fin d) : 0 ≤ h.eigenvalues i := h.posSemidef_iff_eigenvalues_nonneg.mp hX i
    have hspec : X = Q * D * star Q := by
      simpa [Unitary.conjStarAlgAut_apply, Q, D, Function.comp_def] using h.spectral_theorem
    have htrace : X.trace = D.trace := by
      rw [hspec, Matrix.trace_mul_cycle, hQ', one_mul]
    let svd : Statlib.HighDim.Vocabulary.SVD X := by
      refine
        { U := Q
          V := Q
          sigma := D
          hU_orth := ?_
          hV_orth := ?_
          hsigma_diag := ?_
          hsigma_nonneg := ?_
          h_eq := ?_ }
      · exact hQ'
      · exact hQ'
      · intro i j hij
        have hn : i ≠ j := fun he => hij (congrArg Fin.val he)
        simp [D, Matrix.diagonal, hn]
      · intro i j
        by_cases hij : i = j
        · subst j
          simpa [D] using hD i
        · simp [D, Matrix.diagonal, hij]
      · exact hspec
    let s : Statlib.HighDim.Vocabulary.SVD X := Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists X)
    have hns : Statlib.HighDim.Vocabulary.nuclearNorm X = ∑ i, s.singularValue i :=
      Statlib.HighDim.MatrixAnalysis.nuclearNorm_eq_svd_singularValue_sum X
    obtain ⟨π, hπ⟩ := Statlib.HighDim.MatrixAnalysis.svd_singular_values_unique X s svd
    have hsum : (∑ i, s.singularValue i) = ∑ i, svd.singularValue i := by
      apply Finset.sum_equiv π (by simp)
      intro i hi
      exact hπ i
    rw [hns, hsum, htrace]
    unfold Matrix.trace
    apply Finset.sum_bijective (Fin.castLE (Nat.min_le_left d d))
    · constructor
      · intro i j hij
        apply Fin.ext
        exact congrArg (fun k : Fin d => k.val) hij
      · intro j
        refine ⟨⟨j.val, by simp [j.isLt]⟩, ?_⟩
        apply Fin.ext
        rfl
    · simp
    · intro i hi
      rfl
  have htrA : A.trace = pw * ‖mean‖ ^ (2 : ℕ) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i hi
    change pw * (c mean i * c mean i) = pw * ‖mean.ofLp i‖ ^ (2 : ℕ)
    change pw * (mean.ofLp i * mean.ofLp i) = _
    simp [Real.norm_eq_abs, pow_two]
  have htrH : hermite.trace =
      ∫ g : Support d, (‖g‖ ^ (2 : ℕ) - (d : ℝ)) * w g ∂(standardLaw d) := by
    change (∑ i : Fin d, ∫ g, K g i i ∂(standardLaw d)) = _
    rw [← integral_finset_sum Finset.univ (fun i _ => hK i i)]
    congr 1
    funext g
    simp only [K, Matrix.one_apply, ← Finset.sum_mul, Finset.sum_sub_distrib]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    simp [c, Real.norm_eq_abs, pow_two]
  have htrB : B.trace = A.trace - hermite.trace := Matrix.trace_sub _ _
  calc
    Statlib.HighDim.Vocabulary.nuclearNorm hermite =
        Statlib.HighDim.Vocabulary.nuclearNorm (A + -B) := by rw [← sub_eq_add_neg, ← hsplit]
    _ ≤ Statlib.HighDim.Vocabulary.nuclearNorm A +
        Statlib.HighDim.Vocabulary.nuclearNorm (-B) := Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le _ _
    _ = A.trace + B.trace := by rw [Statlib.HighDim.MatrixRecovery.nuclearNorm_neg, hnorm A hA, hnorm B hB]
    _ = _ := by rw [htrB, htrH, htrA]; ring
  /- @proof-region region.target-node.session.b7cd636719ccfb7b end -/

end

end Statlib.Imported

