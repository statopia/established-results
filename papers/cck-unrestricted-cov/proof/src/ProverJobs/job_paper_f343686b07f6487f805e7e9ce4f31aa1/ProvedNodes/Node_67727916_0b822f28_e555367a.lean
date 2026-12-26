import Statlib.StatFoundation.RandomVariable.Gaussian.Stein
import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem standard_gaussian_directional_ibp_0b822f28 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (hd : 0 < d) (Z : Ω → EuclideanSpace ℝ (Fin d))
    (hZ : Measurable Z)
    (hLaw : Measure.map (fun ω : Ω => WithLp.ofLp (Z ω)) P =
      Measure.pi (fun _ : Fin d => gaussianReal 0 1))
    (u : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f) (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfBound : ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ B)
    (hDfBound : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ f x‖ ≤ M),
    Integrable (fun ω : Ω => Inner.inner ℝ u (Z ω) * f (Z ω)) P ∧
    Integrable (fun ω : Ω => fderiv ℝ f (Z ω) u) P ∧
    (∫ ω : Ω, Inner.inner ℝ u (Z ω) * f (Z ω) ∂P) =
      (∫ ω : Ω, fderiv ℝ f (Z ω) u ∂P) := by
  /- @proof-region region.target-node.session.54803777e18fed27 begin -/
  intro Ω _ P _ d hd Z hZ hLaw u f hf B M hB hM hfBound hDfBound
  let E := EuclideanSpace ℝ (Fin d)
  let L : E ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let X : Ω → Fin d → ℝ := fun ω => L (Z ω)
  let μ : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  have hX : Measurable X := L.continuous.measurable.comp hZ
  have hμ : Measure.map X P = μ := hLaw
  have hcontD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
  let A : (Fin d → ℝ) → ℝ := fun x => Inner.inner ℝ u (L.symm x) * f (L.symm x)
  let D : (Fin d → ℝ) → ℝ := fun x => fderiv ℝ f (L.symm x) u
  have hL : Continuous (L.symm : (Fin d → ℝ) → E) := L.symm.continuous
  have hfL : Continuous (fun x => f (L.symm x)) := hf.continuous.comp hL
  have hA : Continuous A := (continuous_const.inner (𝕜 := ℝ) hL).mul hfL
  have hD : Continuous D := (hcontD.comp hL).clm_apply continuous_const
  let g : (Fin d → ℝ) → ℝ := fun x => f (L.symm x)
  let e : Fin d → E := fun j => L.symm (Pi.single j 1)
  have hcoord : ∀ j : Fin d, Integrable (fun x : Fin d → ℝ => x j) μ := by
    intro j
    have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable
    exact ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).integrable_comp
      h.aestronglyMeasurable).mpr h
  have hAg : ∀ j : Fin d, Integrable (fun x => g x * x j) μ := by
    intro j
    exact (hcoord j).bdd_mul hfL.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa [g, Real.norm_eq_abs] using hfBound (L.symm x))
  have hDb : ∀ v : E, Integrable (fun x => fderiv ℝ f (L.symm x) v) μ := by
    intro v
    have hc : Continuous (fun x => fderiv ℝ f (L.symm x) v) :=
      (hcontD.comp hL).clm_apply continuous_const
    refine (integrable_const (μ := μ) (M * ‖v‖)).mono' hc.measurable.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x =>
      ((fderiv ℝ f (L.symm x)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hDfBound _) (norm_nonneg _))
  have hdif : Differentiable ℝ f := hf.differentiable (by decide)
  let K : NNReal := ⟨M, hM⟩
  have hLip : LipschitzWith K f :=
    lipschitzWith_of_nnnorm_fderiv_le hdif (fun x => hDfBound x)
  have hgLip : LipschitzWith (K * ‖L.symm.toContinuousLinearMap‖₊) g :=
    hLip.comp L.symm.lipschitz
  have hLine (j : Fin d) (x : Fin d → ℝ) :
      lineDeriv ℝ g x (Pi.single j 1) = fderiv ℝ f (L.symm x) (e j) := by
    have hh := (hdif (L.symm x)).hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt
    exact (hh.hasLineDerivAt (Pi.single j 1)).lineDeriv
  have hCoordEq (j : Fin d) :
      (∫ x, fderiv ℝ f (L.symm x) (e j) ∂μ) = ∫ x, g x * x j ∂μ := by
    have h := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_integration_by_parts_coord
      j g _ hgLip
    change (∫ x, lineDeriv ℝ g x (Pi.single j 1) ∂μ) = ∫ x, g x * x j ∂μ at h
    simpa only [hLine] using h
  have hAsum (x : Fin d → ℝ) : A x = ∑ j, L u j * (g x * x j) := by
    dsimp only [A]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hx : (L.symm x).ofLp j = x j := congrFun (L.apply_symm_apply x) j
    rw [Pi.star_apply, TrivialStar.star_trivial, hx]
    change x j * L u j * g x = L u j * (g x * x j)
    ring
  have hIntAc (j : Fin d) : Integrable (fun x => L u j * (g x * x j)) μ :=
    (hAg j).const_mul _
  have hIntA : Integrable A μ := by
    have hfun : A = fun x => ∑ j, L u j * (g x * x j) := funext hAsum
    rw [hfun]
    exact integrable_finset_sum Finset.univ (fun j _ => hIntAc j)
  have hIntD : Integrable D μ := hDb u
  have hu : (∑ j, L u j • e j) = u := by
    apply L.injective
    rw [map_sum]
    have he (j : Fin d) : L (L u j • e j) = L u j • (Pi.single j 1 : Fin d → ℝ) := by
      rw [L.map_smul, show L (e j) = Pi.single j 1 from L.apply_symm_apply _]
    simp only [he]
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single, hj, Ne.symm hj]
    · simp
  have hDsum (x : Fin d → ℝ) : D x = ∑ j, L u j * fderiv ℝ f (L.symm x) (e j) := by
    change fderiv ℝ f (L.symm x) u = _
    conv_lhs => rw [← hu]
    simp only [map_sum, map_smul]
    rfl
  have hIntDc (j : Fin d) : Integrable (fun x => L u j * fderiv ℝ f (L.symm x) (e j)) μ :=
    (hDb (e j)).const_mul _
  have hEq : (∫ x, A x ∂μ) = ∫ x, D x ∂μ := by
    simp only [hAsum, hDsum, integral_finset_sum Finset.univ (fun j _ => hIntAc j),
      integral_finset_sum Finset.univ (fun j _ => hIntDc j), integral_const_mul, hCoordEq]
  refine ⟨?_, ?_, ?_⟩
  · have h := (integrable_map_measure hA.measurable.aestronglyMeasurable hX.aemeasurable).mp
      (hμ.symm ▸ hIntA)
    simpa [Function.comp_def, A, X] using h
  · have h := (integrable_map_measure hD.measurable.aestronglyMeasurable hX.aemeasurable).mp
      (hμ.symm ▸ hIntD)
    simpa [Function.comp_def, D, X] using h
  · have h₁ := integral_map (μ := P) hX.aemeasurable hA.measurable.aestronglyMeasurable
    have h₂ := integral_map (μ := P) hX.aemeasurable hD.measurable.aestronglyMeasurable
    rw [hμ] at h₁ h₂
    rw [h₁, h₂] at hEq
    simpa [A, D, X] using hEq
  /- @proof-region region.target-node.session.54803777e18fed27 end -/

end Statlib.Imported

