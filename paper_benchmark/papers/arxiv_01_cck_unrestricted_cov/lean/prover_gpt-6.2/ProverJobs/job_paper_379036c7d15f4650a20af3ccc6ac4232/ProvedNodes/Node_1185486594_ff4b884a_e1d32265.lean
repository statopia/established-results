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
theorem standard_law_singleton_orthogonal_split_ff4b884a : ∀ (r : ℕ) (hr : 0 < r) (u : Support r) (hu : u ≠ 0),
    let P : Support r → Support r :=
      fun w => (Submodule.orthogonal (Submodule.span ℝ ({u} : Set (Support r)))).starProjection w
    let f : Support r → ℝ := fun w => Inner.inner ℝ u w
    let gamma := standardLaw r
    let nu := ProbabilityTheory.gaussianReal 0 (‖u‖₊ ^ (2 : ℕ))
    Measure.map (fun w : Support r => (f w, P w)) gamma =
      nu.prod (Measure.map P gamma) ∧
    Measure.map f gamma = nu := by
  /- @proof-region region.target-node.session.f3aa8fed781e8bb2 begin -/
  intro r hr u hu P f gamma nu
  let K := (Submodule.span ℝ ({u} : Set (Support r)))ᗮ
  have hscalar (x : Support r) :
      Measure.map (fun w : Support r => inner ℝ x w) gamma =
        gaussianReal 0 (‖x‖₊ ^ (2 : ℕ)) := by
    have hm : Measurable (fun w : Support r => inner ℝ x w) :=
      continuous_const.inner continuous_id |>.measurable
    have he : Measurable (EuclideanSpace.equiv (Fin r) ℝ).symm :=
      WithLp.measurable_toLp 2 (Fin r → ℝ)
    change Measure.map _ (standardLaw r) = _
    rw [standardLaw, Measure.map_map hm he]
    have hfun : (fun w : Support r => inner ℝ x w) ∘ (EuclideanSpace.equiv (Fin r) ℝ).symm =
        (fun z : Fin r → ℝ => ∑ j, x.ofLp j * z j) := by
      funext z
      rw [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hfun, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr]
    congr 1
    apply NNReal.eq
    push_cast
    simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
  have hP : Measurable P := K.starProjection.continuous.measurable
  have hf : Measurable f := (continuous_const.inner continuous_id).measurable
  have hpair : Measurable (fun w => (f w, P w)) := hf.prodMk hP
  letI : IsProbabilityMeasure gamma := by
    constructor
    have hp : (Measure.map f gamma) Set.univ = 1 := by
      change (Measure.map (fun w => inner ℝ u w) gamma) Set.univ = 1
      rw [hscalar u]
      exact measure_univ
    simpa [Measure.map_apply hf MeasurableSet.univ] using hp
  letI : IsProbabilityMeasure (Measure.map P gamma) :=
    Measure.isProbabilityMeasure_map hP.aemeasurable
  letI : IsProbabilityMeasure (Measure.map (fun w => (f w, P w)) gamma) :=
    Measure.isProbabilityMeasure_map hpair.aemeasurable
  letI : IsProbabilityMeasure nu := by dsimp [nu]; infer_instance
  have horth (z : Support r) : inner ℝ u (P z) = 0 :=
    (Submodule.mem_orthogonal _ _).1 (K.starProjection_apply_mem z) u
      (Submodule.subset_span (by simp))
  have hadj (z w : Support r) : inner ℝ z (P w) = inner ℝ (P z) w :=
    (K.inner_starProjection_left_eq_right z w).symm
  have hnorm (t : ℝ) (z : Support r) :
      ‖t • u + P z‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 + ‖P z‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, horth z, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hexp (x : Support r) :
      (∫ w, Complex.exp ((inner ℝ x w : ℂ) * Complex.I) ∂gamma) =
        Complex.exp (-(((‖x‖ : ℝ) : ℂ) ^ 2 / 2)) := by
    have hm : Measurable (fun w : Support r => inner ℝ x w) :=
      (continuous_const.inner continuous_id).measurable
    have hcont : Continuous (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) := by
      fun_prop
    rw [← integral_map hm.aemeasurable hcont.aestronglyMeasurable, hscalar x]
    have hchar := charFun_gaussianReal (μ := 0) (v := ‖x‖₊ ^ (2 : ℕ)) (1 : ℝ)
    rw [charFun_apply] at hchar
    simpa [RCLike.inner_apply] using hchar
  have hnu : Measure.map f gamma = nu := hscalar u
  refine ⟨?_, hnu⟩
  apply Measure.ext_of_charFunDual
  funext L
  let t : ℝ := L (1, 0)
  let e := InnerProductSpace.toDual ℝ (Support r)
  let z : Support r := e.symm (L.comp (ContinuousLinearMap.inr ℝ ℝ (Support r)))
  have hz (y : Support r) : L (0, y) = inner ℝ z y := by
    have hz' : e z = L.comp (ContinuousLinearMap.inr ℝ ℝ (Support r)) :=
      e.apply_symm_apply _
    rw [← InnerProductSpace.toDual_apply_apply]
    change L (0, y) = (e z) y
    rw [hz']
    rfl
  have hL (x : ℝ) (y : Support r) : L (x, y) = t * x + inner ℝ z y := by
    have hxy : (x, y) = x • ((1 : ℝ), (0 : Support r)) + (0, y) := by simp
    rw [hxy, L.map_add, L.map_smul, hz]
    change x * t + inner ℝ z y = t * x + inner ℝ z y
    rw [mul_comm x t]
  let A : ℝ → ℂ := fun x => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)
  let B : Support r → ℂ := fun y => Complex.exp ((inner ℝ z y : ℂ) * Complex.I)
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hAB (q : ℝ × Support r) :
      Complex.exp ((L q : ℂ) * Complex.I) = A q.1 * B q.2 := by
    rcases q with ⟨x, y⟩
    simp only [hL, Complex.ofReal_add, add_mul, Complex.exp_add, A, B]
  have hleft : charFunDual (Measure.map (fun w => (f w, P w)) gamma) L =
      Complex.exp (-(((‖t • u + P z‖ : ℝ) : ℂ) ^ 2 / 2)) := by
    rw [charFunDual_apply, integral_map hpair.aemeasurable]
    · convert hexp (t • u + P z) using 2
      ext w
      rw [hL, inner_add_left, real_inner_smul_left, hadj]
    · apply Continuous.aestronglyMeasurable
      fun_prop
  have hfirst : (∫ x, A x ∂nu) = Complex.exp (-(((‖t • u‖ : ℝ) : ℂ) ^ 2 / 2)) := by
    rw [← hnu, integral_map hf.aemeasurable hA.aestronglyMeasurable]
    simpa only [real_inner_smul_left, A, f] using hexp (t • u)
  have hsecond : (∫ y, B y ∂Measure.map P gamma) =
      Complex.exp (-(((‖P z‖ : ℝ) : ℂ) ^ 2 / 2)) := by
    rw [integral_map hP.aemeasurable hB.aestronglyMeasurable]
    simpa only [B, hadj] using hexp (P z)
  rw [hleft, charFunDual_apply]
  simp_rw [hAB]
  rw [integral_prod_mul, hfirst, hsecond, ← Complex.exp_add]
  congr 1
  have hs : ‖t • u + P z‖ ^ 2 = ‖t • u‖ ^ 2 + ‖P z‖ ^ 2 := by
    rw [hnorm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hs' := congrArg (fun (a : ℝ) => (a : ℂ)) hs
  push_cast at hs'
  rw [hs']
  ring

  /- @proof-region region.target-node.session.f3aa8fed781e8bb2 end -/

end

end Statlib.Imported

