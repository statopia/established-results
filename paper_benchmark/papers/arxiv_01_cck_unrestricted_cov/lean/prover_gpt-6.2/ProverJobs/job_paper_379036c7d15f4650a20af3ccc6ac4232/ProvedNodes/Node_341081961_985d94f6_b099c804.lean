import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem standard_law_unit_residual_axial_prod_985d94f6 : ∀ (r : ℕ) (hr : 0 < r) (v : Support r) (hv : ‖v‖ = 1),
    let mu : Measure (Support r) := standardLaw r
    let L : Support r → ℝ := fun g => Inner.inner ℝ v g
    let D : Support r → Support r := fun g => g - L g • v
    Measure.map (fun g : Support r => (D g, L g)) mu =
      (Measure.map D mu).prod (ProbabilityTheory.gaussianReal 0 1) := by
  /- @proof-region region.target-node.session.0e728ef8b6b0e2ee begin -/
  intro r hr v hv
  dsimp only
  let P : StrongDual ℝ (Support r) := (InnerProductSpace.toDualMap ℝ (Support r)) v
  let R : Support r →L[ℝ] Support r :=
    ContinuousLinearMap.id ℝ (Support r) - P.smulRight v
  let T : Support r →L[ℝ] (Support r × ℝ) := R.prod P
  have hP (g : Support r) : P g = Inner.inner ℝ v g := by rfl
  have hR (g : Support r) : R g = g - P g • v := by rfl
  change Measure.map T (standardLaw r) =
    (Measure.map R (standardLaw r)).prod (gaussianReal 0 1)
  let C := EuclideanSpace.equiv (Fin r) ℝ
  let S := _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
  have hC : Measurable C.symm := C.symm.continuous.measurable
  have hproj (w : Support r) :
      Measure.map (fun g : Support r => Inner.inner ℝ w g) (standardLaw r) =
        gaussianReal 0 ⟨‖w‖ ^ 2, sq_nonneg _⟩ := by
    have hm : Measurable (fun g : Support r => Inner.inner ℝ w g) :=
      ((InnerProductSpace.toDualMap ℝ (Support r)) w).continuous.measurable
    change Measure.map _ (Measure.map C.symm S) = _
    rw [Measure.map_map hm hC]
    have he : (fun g : Support r => Inner.inner ℝ w g) ∘ C.symm =
        fun z : Fin r → ℝ => ∑ j, w.ofLp j * z j := by
      funext z
      rw [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ j : Fin r, z j * star (w.ofLp j) = _
      simp [mul_comm]
    rw [he, _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr]
    congr 1
    apply NNReal.eq
    push_cast
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  letI : IsProbabilityMeasure S := by
    dsimp [S, _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
    infer_instance
  letI : IsProbabilityMeasure (standardLaw r) :=
    Measure.isProbabilityMeasure_map hC.aemeasurable
  letI : IsProbabilityMeasure (Measure.map R (standardLaw r)) :=
    Measure.isProbabilityMeasure_map R.continuous.measurable.aemeasurable
  letI : IsProbabilityMeasure (Measure.map T (standardLaw r)) :=
    Measure.isProbabilityMeasure_map T.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  funext F
  rw [charFunDual_prod]
  let U := F.comp (ContinuousLinearMap.inl ℝ (Support r) ℝ)
  let V := F.comp (ContinuousLinearMap.inr ℝ (Support r) ℝ)
  obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℝ (Support r)).surjective U
  have hw' (x : Support r) : F (x, 0) = Inner.inner ℝ w x := by
    change U x = _
    rw [← hw]
    rfl
  let a : ℝ := F (0, 1)
  have ha (t : ℝ) : F (0, t) = a * t := by
    have he : (0, t) = t • ((0, 1) : Support r × ℝ) := by simp
    rw [he, map_smul]
    change t * a = a * t
    ring
  have hres (g : Support r) : Inner.inner ℝ w (R g) = Inner.inner ℝ (R w) g := by
    rw [hR g, hR w, inner_sub_right, inner_sub_left,
      real_inner_smul_right, real_inner_smul_left, hP g, hP w,
      real_inner_comm v w]
    ring
  have hF (g : Support r) : F (T g) = Inner.inner ℝ (R w + a • v) g := by
    change F (R g, P g) = _
    have he : (R g, P g) = (R g, 0) + (0, P g) := by simp
    rw [he, F.map_add, hw', ha, hres, inner_add_left, real_inner_smul_left, hP]
  have horth : Inner.inner ℝ (R w) v = 0 := by
    rw [hR, inner_sub_left, real_inner_smul_left, hP,
      real_inner_self_eq_norm_sq, hv, real_inner_comm v w]
    ring
  have hnorm : ‖R w + a • v‖ ^ 2 = ‖R w‖ ^ 2 + a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, ← real_inner_comm v (R w), horth,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv]
    ring
  have hleft : Measure.map F (Measure.map T (standardLaw r)) =
      gaussianReal 0 ⟨‖R w + a • v‖ ^ 2, sq_nonneg _⟩ := by
    rw [Measure.map_map F.continuous.measurable T.continuous.measurable]
    exact (congrArg (fun f => Measure.map f (standardLaw r)) (funext hF)).trans
      (hproj (R w + a • v))
  have hfirst : Measure.map U (Measure.map R (standardLaw r)) =
      gaussianReal 0 ⟨‖R w‖ ^ 2, sq_nonneg _⟩ := by
    rw [Measure.map_map U.continuous.measurable R.continuous.measurable]
    have he : (U : Support r → ℝ) ∘ R = fun g => Inner.inner ℝ (R w) g := by
      funext g
      exact (hw' (R g)).trans (hres g)
    rw [he, hproj]
  have hsecond : (V : ℝ → ℝ) = fun t => a * t := funext ha
  change charFunDual (Measure.map T (standardLaw r)) F =
    charFunDual (Measure.map R (standardLaw r)) U * charFunDual (gaussianReal 0 1) V
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one U,
    charFunDual_eq_charFun_map_one V, hleft, hfirst, hsecond, charFun_map_mul]
  simp only [charFun_gaussianReal, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
    mul_zero, zero_sub, one_pow, mul_one, NNReal.coe_one]
  rw [← Complex.exp_add]
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hnorm
  push_cast at hc ⊢
  rw [hc]
  congr 1
  ring
  /- @proof-region region.target-node.session.0e728ef8b6b0e2ee end -/

end

end Statlib.Imported

