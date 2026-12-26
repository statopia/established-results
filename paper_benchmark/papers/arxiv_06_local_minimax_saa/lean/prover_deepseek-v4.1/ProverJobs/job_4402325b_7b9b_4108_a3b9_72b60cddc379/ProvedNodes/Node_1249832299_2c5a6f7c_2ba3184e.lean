import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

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
theorem gaussian_residual_independent_of_sum_2c5a6f7c : ∀ (d : ℕ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef)
    (tau : ℝ) (htau : 0 < tau),
    let alpha : ℝ := tau ^ 2 / (1 + tau ^ 2)
    let mu : Measure (Vec d × Vec d) :=
      Measure.prod
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2) • Sigma))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma)
    IndepFun
      (fun p : Vec d × Vec d => p.1 - alpha • (p.1 + p.2))
      (fun p : Vec d × Vec d => p.1 + p.2)
      mu := by
  /- @proof-region region.target-node.session.52a25902c3003f9d begin -/
  intro d Sigma hSigma_symm hSigma_pd tau htau
  dsimp only
  have htau_pos : 0 < tau := htau
  have hden_pos : 0 < 1 + tau ^ 2 := by positivity
  have hcoef_tau : tau ^ 2 / (1 + tau ^ 2) * (1 + tau ^ 2) = tau ^ 2 := by
    field_simp
  have halpha_nonneg : 0 ≤ tau ^ 2 / (1 + tau ^ 2) := by positivity
  have htau_sq_pos : 0 < tau ^ 2 := by positivity
  haveI hPiProb : IsProbabilityMeasure
      (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal (0 : ℝ) 1) := by
    infer_instance
  have hSigma_psd : Sigma.PosSemidef := hSigma_pd.posSemidef
  haveI hStdProb : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    simpa [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi] using hPiProb
  have hG_any : ∀ (S : Matrix (Fin d) (Fin d) ℝ), S.transpose = S → S.PosSemidef →
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) S =
        Measure.map (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector S)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
    intro S hSsymm hSpsd
    have hSymmS : (1 / 2 : ℝ) • (S + Sᵀ) = S := by
      rw [hSsymm, ← two_smul ℝ S, smul_smul]
      norm_num
    have hpsdSymmS : ((1 / 2 : ℝ) • (S + Sᵀ)).PosSemidef := by
      rw [hSymmS]
      exact hSpsd
    have hsqrt_eqS : Matrix.PosSemidef.sqrt hSpsd = CFC.sqrt S := by
      rw [CFC.sqrt_eq_cfc,
        cfc_nnreal_eq_real (a := S) (ha := (Matrix.nonneg_iff_posSemidef).2 hSpsd)]
      rw [Matrix.IsHermitian.cfc_eq hSpsd.1]
      unfold Matrix.PosSemidef.sqrt Matrix.IsHermitian.cfc
      congr 2
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.diagonal, hSpsd.eigenvalues_nonneg i]
      · simp [Matrix.diagonal, hij]
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [hSymmS]
    simp only [dif_pos hSpsd, zero_add]
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
    rw [hsqrt_eqS]
  have hG : Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      (0 : Vec d) Sigma =
      Measure.map (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector Sigma)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) :=
    hG_any Sigma hSigma_symm hSigma_psd
  have htwo_ne : (2 : ℝ) ≠ 0 := by norm_num
  have htau_sq_nonneg : 0 ≤ tau ^ 2 := le_of_lt htau_sq_pos
  have hTauPSD : ((tau ^ 2) • Sigma).PosSemidef := hSigma_psd.smul htau_sq_nonneg
  have hmeasCan : ∀ S : Matrix (Fin d) (Fin d) ℝ,
      Measurable (Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector S) := by
    intro S
    rw [measurable_pi_iff]
    intro i
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (measurable_pi_apply j))
  by_cases hd : d = 0
  · subst d
    have hTauSymm : (((tau ^ 2) • Sigma).transpose) = (tau ^ 2) • Sigma := by
      simp [hSigma_symm]
    have hGTau := hG_any ((tau ^ 2) • Sigma) hTauSymm hTauPSD
    haveI hP1 : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec 0) ((tau ^ 2) • Sigma)) := by
      rw [hGTau]
      exact MeasureTheory.Measure.isProbabilityMeasure_map (hmeasCan _).aemeasurable
    haveI hP2 : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec 0) Sigma) := by
      rw [hG]
      exact MeasureTheory.Measure.isProbabilityMeasure_map (hmeasCan _).aemeasurable
    have hRconst :
        (fun p : Vec 0 × Vec 0 => p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) =
          fun _ => (0 : Vec 0) := by
      funext p
      ext i
      exact Fin.elim0 i
    have hSconst :
        (fun p : Vec 0 × Vec 0 => p.1 + p.2) = fun _ => (0 : Vec 0) := by
      funext p
      ext i
      exact Fin.elim0 i
    rw [hRconst, hSconst]
    exact ProbabilityTheory.indepFun_const_left
      (μ := Measure.prod
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec 0) ((tau ^ 2) • Sigma))
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec 0) Sigma))
      (0 : Vec 0) (fun _ : Vec 0 × Vec 0 => (0 : Vec 0))
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hTauSymm : (((tau ^ 2) • Sigma).transpose) = (tau ^ 2) • Sigma := by
      simp [hSigma_symm]
    have hGTau := hG_any ((tau ^ 2) • Sigma) hTauSymm hTauPSD
    haveI hP1 : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2) • Sigma)) := by
      rw [hGTau]
      exact MeasureTheory.Measure.isProbabilityMeasure_map (hmeasCan _).aemeasurable
    haveI hP2 : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
      rw [hG]
      exact MeasureTheory.Measure.isProbabilityMeasure_map (hmeasCan _).aemeasurable
    have centeredOfMap : ∀ S : Matrix (Fin d) (Fin d) ℝ, S.transpose = S → S.PosSemidef →
        Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) S)
          id S := by
      intro S hSsym hSpsd
      have hGS := hG_any S hSsym hSpsd
      have hStd :=
        Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
          hdpos S hSpsd
      refine ⟨measurable_id, ?_, ?_⟩
      · intro u
        rw [hGS]
        have hcont : Continuous (fun x : Vec d => Real.exp (∑ j, u j * x j)) := by
          fun_prop
        exact (MeasureTheory.integrable_map_measure hcont.aestronglyMeasurable
          (hmeasCan S).aemeasurable).2 (by
            simpa [Function.comp_def] using hStd.integrable_exp u)
      · intro u
        rw [hGS]
        simp only [id_eq]
        have hcont : Continuous (fun x : Vec d => Real.exp (∑ j, u j * x j)) := by
          fun_prop
        rw [MeasureTheory.integral_map (hmeasCan S).aemeasurable hcont.aestronglyMeasurable]
        exact hStd.mgf_eq u
    have hIdTau := centeredOfMap ((tau ^ 2) • Sigma) hTauSymm hTauPSD
    have hIdSigma := centeredOfMap Sigma hSigma_symm hSigma_psd
    let e : Fin d ⊕ Fin d ≃ Fin (d + d) := finSumFinEquiv
    let X : Vec d × Vec d → Fin (d + d) → ℝ :=
      fun p i => Sum.elim p.1 p.2 (e.symm i)
    let C : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
      (Matrix.fromBlocks ((tau ^ 2) • Sigma) 0 0 Sigma).submatrix e.symm e.symm
    have hsumX (u : Fin (d + d) → ℝ) (p : Vec d × Vec d) :
        (∑ i, u i * X p i) =
          (∑ j : Fin d, u (e (Sum.inl j)) * p.1 j) +
            (∑ j : Fin d, u (e (Sum.inr j)) * p.2 j) := by
      dsimp [X]
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_sum_type]
      simp [Sum.elim]
    have hJoint :
        Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
          (Measure.prod
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) ((tau ^ 2) • Sigma))
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) X C := by
      refine ⟨?_, ?_, ?_⟩
      · rw [measurable_pi_iff]
        intro i
        dsimp [X]
        cases h : e.symm i with
        | inl j =>
          simp only [h, Sum.elim]
          exact (measurable_pi_apply j).comp measurable_fst
        | inr j =>
          simp only [h, Sum.elim]
          exact (measurable_pi_apply j).comp measurable_snd
      · intro u
        let u1 : Fin d → ℝ := fun j => u (e (Sum.inl j))
        let u2 : Fin d → ℝ := fun j => u (e (Sum.inr j))
        have hExpEq :
            (fun p : Vec d × Vec d => Real.exp (∑ i, u i * X p i)) =
              fun p => Real.exp (∑ j, u1 j * p.1 j) *
                Real.exp (∑ j, u2 j * p.2 j) := by
          funext p
          rw [hsumX u p, Real.exp_add]
        rw [hExpEq]
        exact (hIdTau.integrable_exp u1).mul_prod (hIdSigma.integrable_exp u2)
      · intro u
        let u1 : Fin d → ℝ := fun j => u (e (Sum.inl j))
        let u2 : Fin d → ℝ := fun j => u (e (Sum.inr j))
        have hExpEq :
            (fun p : Vec d × Vec d => Real.exp (∑ i, u i * X p i)) =
              fun p => Real.exp (∑ j, u1 j * p.1 j) *
                Real.exp (∑ j, u2 j * p.2 j) := by
          funext p
          rw [hsumX u p, Real.exp_add]
        have hQuad :
            (∑ i : Fin (d + d), ∑ j : Fin (d + d), u i * C i j * u j) =
              (∑ i : Fin d, ∑ j : Fin d,
                u1 i * ((tau ^ 2) • Sigma) i j * u1 j) +
              (∑ i : Fin d, ∑ j : Fin d, u2 i * Sigma i j * u2 j) := by
          dsimp [C]
          simp_rw [← Equiv.sum_comp e]
          simp_rw [Fintype.sum_sum_type]
          simp [u1, u2, Matrix.submatrix, Matrix.fromBlocks]
        rw [hExpEq]
        rw [MeasureTheory.integral_prod_mul
          (μ := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) ((tau ^ 2) • Sigma))
          (ν := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma)
          (f := fun x : Vec d => Real.exp (∑ j, u1 j * x j))
          (g := fun y : Vec d => Real.exp (∑ j, u2 j * y j))]
        have hInt1 :
            (∫ x : Vec d, Real.exp (∑ j, u1 j * x j)
              ∂Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) ((tau ^ 2) • Sigma)) =
              Real.exp ((∑ i, ∑ j, u1 i * ((tau ^ 2) • Sigma) i j * u1 j) / 2) := by
          simpa only [id_eq] using hIdTau.mgf_eq u1
        have hInt2 :
            (∫ y : Vec d, Real.exp (∑ j, u2 j * y j)
              ∂Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma) =
              Real.exp ((∑ i, ∑ j, u2 i * Sigma i j * u2 j) / 2) := by
          simpa only [id_eq] using hIdSigma.mgf_eq u2
        rw [hInt1, hInt2]
        rw [← Real.exp_add, hQuad]
        congr 1
        ring
    have hSig_trans : ∀ a b : Fin d, Sigma b a = Sigma a b := by
      intro a b
      have h := congrFun (congrFun hSigma_symm a) b
      simpa [Matrix.transpose_apply] using h
    have hCsymm : C.transpose = C := by
      ext i j
      simp only [Matrix.transpose_apply, C, Matrix.submatrix_apply]
      cases hi : e.symm i <;> cases hj : e.symm j <;>
        simp [hi, hj, Matrix.fromBlocks, hSig_trans]
    have hCpsd_symm :=
      hJoint.posSemidef_symmetrizedCovariance (p := d + d) (by omega)
    have hCpsd : C.PosSemidef := by
      have hsymm_mat : (2 : ℝ)⁻¹ • (C + C.transpose) = C := by
        rw [hCsymm, ← two_smul ℝ C, smul_smul]
        norm_num
      simpa only [hsymm_mat] using hCpsd_symm
    let alpha : ℝ := tau ^ 2 / (1 + tau ^ 2)
    let A : Matrix (Fin d) (Fin (d + d)) ℝ :=
      fun a i => Sum.elim (fun k => if a = k then 1 - alpha else 0)
        (fun k => if a = k then -alpha else 0) (e.symm i)
    let B : Matrix (Fin d) (Fin (d + d)) ℝ :=
      fun a i => Sum.elim (fun k => if a = k then 1 else 0)
        (fun k => if a = k then 1 else 0) (e.symm i)
    have hzero : ∀ a b,
        (∑ k, ∑ l, A a k * C k l * B b l) = 0 := by
      intro a b
      dsimp [A, B, C]
      simp_rw [← Equiv.sum_comp e]
      simp_rw [Fintype.sum_sum_type]
      simp [Matrix.fromBlocks, alpha, Finset.sum_ite_eq]
      field_simp [hden_pos.ne']
      ring
    have hA_mul (p : Vec d × Vec d) :
        A.mulVec (X p) = p.1 - alpha • (p.1 + p.2) := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_sum_type]
      simp [A, X, Sum.elim, Finset.sum_ite_eq, alpha]
      ring
    have hB_mul (p : Vec d × Vec d) :
        B.mulVec (X p) = p.1 + p.2 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_sum_type]
      simp [B, X, Sum.elim, Finset.sum_ite_eq]
    have hind :=
      Statlib.StatFoundation.RandomVariable.Gaussian.centeredGaussian_linearImages_indep
        (Measure.prod
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) ((tau ^ 2) • Sigma))
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma))
        X C hJoint hCpsd A B hzero
    have hAeq : (fun p : Vec d × Vec d => A.mulVec (X p)) =
        fun p => p.1 - alpha • (p.1 + p.2) := funext hA_mul
    have hBeq : (fun p : Vec d × Vec d => B.mulVec (X p)) =
        fun p => p.1 + p.2 := funext hB_mul
    rw [hAeq, hBeq] at hind
    simpa [alpha] using hind
  /- @proof-region region.target-node.session.52a25902c3003f9d end -/

end Statlib.Imported

