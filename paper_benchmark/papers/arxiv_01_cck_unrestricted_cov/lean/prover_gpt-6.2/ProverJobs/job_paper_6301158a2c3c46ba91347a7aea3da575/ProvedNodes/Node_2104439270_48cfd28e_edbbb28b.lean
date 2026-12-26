import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Statlib.StatFoundation.Convergence.AnalysisTools.GaussianSteinGeneral

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem statopia_math_node_2104439270_48cfd28e : ∀ {ΩG : Type*} [MeasurableSpace ΩG]
    (Q : Measure ΩG) [IsProbabilityMeasure Q]
    (r : ℕ) (hr : 1 ≤ r) (G : ΩG → Support r)
    (hGMeas : Measurable G)
    (hG : Measure.map (fun omega : ΩG => EuclideanSpace.equiv (Fin r) ℝ (G omega)) Q =
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    (h : Support r → ℝ) (hh : ContDiff ℝ 1 h)
    (hProdInt : ∀ k : Fin r, Integrable
      (fun omega : ΩG => (EuclideanSpace.equiv (Fin r) ℝ (G omega)) k * h (G omega)) Q)
    (hPartialInt : ∀ k : Fin r, Integrable
      (fun omega : ΩG => fderiv ℝ h (G omega) (EuclideanSpace.basisFun (Fin r) ℝ k)) Q)
    (j : Fin r),
    (∫ omega : ΩG, (EuclideanSpace.equiv (Fin r) ℝ (G omega)) j * h (G omega) ∂Q) =
      (∫ omega : ΩG, fderiv ℝ h (G omega) (EuclideanSpace.basisFun (Fin r) ℝ j) ∂Q) := by
  /- @proof-region region.external.9a90bbc7c6efb8dbd14b37abf2ee605f begin -/
  intro ΩG _ Q _ r hr G hGMeas hG h hh hProdInt hPartialInt j
  let e := EuclideanSpace.equiv (Fin r) ℝ
  let W : ΩG → Fin r → ℝ := fun ω => e (G ω)
  let f : (Fin r → ℝ) → ℝ := fun x => h (e.symm x)
  have hW : Measurable W := e.continuous.measurable.comp hGMeas
  have hWlaw : Measure.map W Q = Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r := hG
  have hdiff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hfG (ω : ΩG) : f (W ω) = h (G ω) := by
    exact congrArg h (e.symm_apply_apply (G ω))
  have hf : ContDiff ℝ 1 (fun z : Support r => f z.ofLp) := by
    exact hh
  have hupdate (ω : ΩG) (k : Fin r) (t : ℝ) :
      e.symm (Function.update (W ω) k t) =
        G ω + (t - W ω k) • EuclideanSpace.basisFun (Fin r) ℝ k := by
    apply e.injective
    rw [e.apply_symm_apply, map_add, map_smul]
    change Function.update (W ω) k t = W ω + (t - W ω k) • e (EuclideanSpace.basisFun (Fin r) ℝ k)
    funext i
    rw [EuclideanSpace.basisFun_apply]
    change Function.update (W ω) k t i = W ω i + (t - W ω k) * (EuclideanSpace.single k 1).ofLp i
    rw [EuclideanSpace.single_apply]
    by_cases hi : i = k
    · subst i
      simp
    · simp [hi]
  have hderiv (ω : ΩG) (k : Fin r) :
      deriv (fun t => f (Function.update (W ω) k t)) (W ω k) =
        fderiv ℝ h (G ω) (EuclideanSpace.basisFun (Fin r) ℝ k) := by
    let b := EuclideanSpace.basisFun (Fin r) ℝ k
    have ha : HasDerivAt (fun t : ℝ => G ω + (t - W ω k) • b) b (W ω k) := by
      simpa only [one_smul] using
        ((((hasDerivAt_id (W ω k)).sub_const (W ω k)).smul_const b).const_add (G ω))
    have hb : G ω + (W ω k - W ω k) • b = G ω := by simp
    have hc := (hdiff (G ω)).hasFDerivAt
    rw [← hb] at hc
    have hd := hc.comp_hasDerivAt (W ω k) ha
    rw [hb] at hd
    rw [show (fun t => f (Function.update (W ω) k t)) =
      h ∘ (fun t : ℝ => G ω + (t - W ω k) • b) by
        funext t
        exact congrArg h (hupdate ω k t)]
    exact hd.deriv
  have hi (k : Fin r) : Integrable
      (fun ω => |deriv (fun t => f (Function.update (W ω) k t)) (W ω k)|) Q := by
    simpa only [hderiv] using (hPartialInt k).abs
  have hcenter : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
      Q W (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hs := Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
      hr (1 : Matrix (Fin r) (Fin r) ℝ) Matrix.PosSemidef.one
    rw [Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.identity_canonicalGaussianVector] at hs
    rcases hs with ⟨_, hsi, hse⟩
    refine ⟨hW, ?_, ?_⟩
    · intro u
      let a : (Fin r → ℝ) → ℝ := fun z => Real.exp (∑ k, u k * z k)
      have ha : Continuous a := by dsimp [a]; fun_prop
      apply (integrable_map_measure ha.measurable.aestronglyMeasurable hW.aemeasurable).mp
      rw [hWlaw]
      exact hsi u
    · intro u
      let a : (Fin r → ℝ) → ℝ := fun z => Real.exp (∑ k, u k * z k)
      have ha : Continuous a := by dsimp [a]; fun_prop
      change (∫ ω, a (W ω) ∂Q) = _
      rw [← integral_map hW.aemeasurable ha.measurable.aestronglyMeasurable, hWlaw]
      exact hse u
  have hstein := Statlib.StatFoundation.RandomVariable.Gaussian.gaussian_stein_integration_by_parts
    Q r hr W 1 hcenter f hf hi j
  let P := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
  have hP : P = Measure.pi (fun _ : Fin r => gaussianReal 0 1) := rfl
  have hmap (k : Fin r) : Measure.map (fun z : Fin r → ℝ => z k) P = gaussianReal 0 1 := by
    rw [hP]
    simpa using (Measure.pi_map_eval (fun _ : Fin r => gaussianReal 0 1) k)
  have hmean (k : Fin r) : (∫ z : Fin r → ℝ, z k ∂P) = 0 := by
    have hmeas : Measurable (fun z : Fin r → ℝ => z k) := by fun_prop
    calc
      (∫ z : Fin r → ℝ, z k ∂P) = ∫ x : ℝ, x ∂Measure.map (fun z : Fin r → ℝ => z k) P :=
        (integral_map hmeas.aemeasurable continuous_id.measurable.aestronglyMeasurable).symm
      _ = 0 := by rw [hmap, integral_id_gaussianReal]
  have hcov (k : Fin r) : (∫ ω, W ω j * W ω k ∂Q) =
      (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
    let a : (Fin r → ℝ) → ℝ := fun z => z j * z k
    have ha : Continuous a := by dsimp [a]; fun_prop
    change (∫ ω, a (W ω) ∂Q) = _
    rw [← integral_map hW.aemeasurable ha.measurable.aestronglyMeasurable, hWlaw]
    change (∫ z : Fin r → ℝ, z j * z k ∂P) = _
    by_cases hjk : j = k
    · subst k
      rw [Matrix.one_apply, if_pos rfl]
      have hmeas : Measurable (fun z : Fin r → ℝ => z j) := by fun_prop
      have hsq : Continuous (fun x : ℝ => x * x) := by fun_prop
      rw [← integral_map hmeas.aemeasurable hsq.measurable.aestronglyMeasurable, hmap]
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      have hid : AEMeasurable (fun x : ℝ => x) (gaussianReal 0 1) :=
        continuous_id.measurable.aemeasurable
      rw [variance_eq_integral hid, integral_id_gaussianReal] at hv
      simpa [pow_two] using hv
    · rw [Matrix.one_apply, if_neg hjk]
      have hind : iIndepFun (fun (k : Fin r) (z : Fin r → ℝ) => z k) P := by
        rw [hP]
        exact iIndepFun_pi (μ := fun _ : Fin r => gaussianReal 0 1)
          (X := fun (_ : Fin r) (x : ℝ) => x) (fun _ => continuous_id.measurable.aemeasurable)
      have hjm : Measurable (fun z : Fin r → ℝ => z j) := by fun_prop
      have hkm : Measurable (fun z : Fin r → ℝ => z k) := by fun_prop
      calc
        _ = (∫ z : Fin r → ℝ, z j ∂P) * (∫ z : Fin r → ℝ, z k ∂P) :=
          (hind.indepFun hjk).integral_mul_eq_mul_integral hjm.aestronglyMeasurable hkm.aestronglyMeasurable
        _ = 0 := by rw [hmean, zero_mul]
  simpa only [hfG, hderiv, hcov, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] using hstein
  /- @proof-region region.external.9a90bbc7c6efb8dbd14b37abf2ee605f end -/

end

end Statlib.Imported

