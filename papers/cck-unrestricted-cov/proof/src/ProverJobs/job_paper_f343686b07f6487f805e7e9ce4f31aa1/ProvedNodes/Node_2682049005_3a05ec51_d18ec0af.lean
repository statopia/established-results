import Statlib.StatFoundation.Convergence.AnalysisTools.CramerWold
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
theorem centered_gaussian_standard_linear_representation_3a05ec51 : ∀ (r : ℕ) (hr : 0 < r),
    let E := EuclideanSpace ℝ (Fin r)
    let X := Fin r → ℝ
    let e : E ≃L[ℝ] X := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)
    let gamma : Measure X := Measure.pi (fun _ : Fin r => gaussianReal 0 1)
    (∀ w : E, Measure.map (fun z : X => Inner.inner ℝ w (e.symm z)) gamma =
      gaussianReal 0 (‖w‖₊ ^ (2 : ℕ))) ∧
    (∀ mu : Measure X, IsGaussian mu → (∫ x : X, x ∂mu) = 0 →
      ∃ A : E →L[ℝ] X, Measure.map (fun z : X => A (e.symm z)) gamma = mu) := by
  /- @proof-region region.target-node.session.7ded2e86acddd812 begin -/
  intro r hr E X e gamma
  have heval (i : Fin r) : Measure.map (fun z : X => z i) gamma = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) i).map_eq
  have hproj : ∀ w : E, Measure.map (fun z : X => Inner.inner ℝ w (e.symm z)) gamma =
      gaussianReal 0 (‖w‖₊ ^ (2 : ℕ)) := by
    intro w
    have hind : iIndepFun (fun i (z : X) => (e w i) * z i) gamma := by
      apply iIndepFun_pi (X := fun i (x : ℝ) => (e w i) * x)
      intro i
      exact (measurable_const.mul measurable_id).aemeasurable
    let f : Fin r → X → ℝ := fun i z => (e w i) * z i
    let v : Fin r → NNReal := fun i => ⟨(e w i) ^ 2, sq_nonneg _⟩
    have hf (i : Fin r) : Measurable (f i) :=
      measurable_const.mul (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) i).measurable
    have hfmap (i : Fin r) : Measure.map (f i) gamma = gaussianReal 0 (v i) := by
      change Measure.map ((fun x : ℝ => (e w i) * x) ∘ (fun z : X => z i)) gamma = _
      have hm : Measurable (fun x : ℝ => (e w i) * x) := measurable_const.mul measurable_id
      have hz : Measurable (fun z : X => z i) :=
        (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) i).measurable
      rw [← Measure.map_map hm hz, heval]
      simpa [v] using (gaussianReal_map_const_mul (μ := 0) (v := 1) (e w i))
    have hsum (s : Finset (Fin r)) :
        Measure.map (∑ i ∈ s, f i) gamma = gaussianReal 0 (∑ i ∈ s, v i) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        letI : IsProbabilityMeasure gamma := inferInstanceAs
          (IsProbabilityMeasure (Measure.pi (fun _ : Fin r => gaussianReal 0 1)))
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        change Measure.map (fun _ : X => (0 : ℝ)) gamma = _
        simp [Measure.map_const]
      | @insert i s hi ih =>
        have hin := hind.indepFun_finset_sum_of_notMem hf hi
        have hadd := gaussianReal_add_gaussianReal_of_indepFun hin ih (hfmap i)
        simpa [Finset.sum_insert hi, add_comm] using hadd
    have hfun : (fun z : X => Inner.inner ℝ w (e.symm z)) = ∑ i ∈ Finset.univ, f i := by
      funext z
      rw [Finset.sum_apply, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [RCLike.inner_apply]
      change z i * e w i = e w i * z i
      exact mul_comm _ _
    rw [hfun, hsum]
    congr 1
    apply NNReal.eq
    push_cast
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, Real.norm_eq_abs, sq_abs]
    rfl
  refine ⟨hproj, ?_⟩
  intro mu hmu hmean
  letI : IsGaussian mu := hmu
  letI : IsProbabilityMeasure gamma := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : Fin r => gaussianReal 0 1)))
  let nu : Measure E := Measure.map e.symm mu
  have hback : Measure.map e nu = mu := by
    change Measure.map e (Measure.map e.symm mu) = mu
    rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    have hid : (e : E → X) ∘ (e.symm : X → E) = id := by
      funext x
      exact e.apply_symm_apply x
    rw [hid, Measure.map_id]
  letI : IsGaussian nu := isGaussian_map e.symm.toContinuousLinearMap
  have hmu_int : Integrable id mu := by
    have h := IsGaussian.memLp_id mu 1 (by simp)
    exact memLp_one_iff_integrable.mp h
  have hnu_mean : (∫ x : E, x ∂nu) = 0 := by
    change (∫ x : E, id x ∂Measure.map e.symm mu) = 0
    rw [integral_map e.symm.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable]
    change (∫ x : X, e.symm.toContinuousLinearMap (id x) ∂mu) = 0
    rw [e.symm.toContinuousLinearMap.integral_comp_comm hmu_int]
    change e.symm.toContinuousLinearMap (∫ x : X, x ∂mu) = 0
    rw [hmean, map_zero]
  have hnu2 : MemLp id 2 nu := IsGaussian.memLp_id nu 2 (by simp)
  let C : E →L[ℝ] E := covarianceOperator nu
  have hC (x y : E) : Inner.inner ℝ (C x) y = covarianceBilin nu x y := by
    change Inner.inner ℝ (covarianceOperator nu x) y = covarianceBilin nu x y
    rw [covarianceOperator_inner hnu2, covarianceBilin_apply hnu2]
    change _ = ∫ z : E, Inner.inner ℝ x (z - ∫ t : E, t ∂nu) *
      Inner.inner ℝ y (z - ∫ t : E, t ∂nu) ∂nu
    rw [hnu_mean]
    simp only [sub_zero]
  have hpos : C.toLinearMap.IsPositive := by
    constructor
    · intro x y
      change Inner.inner ℝ (C x) y = Inner.inner ℝ x (C y)
      calc
        Inner.inner ℝ (C x) y = covarianceBilin nu x y := hC x y
        _ = covarianceBilin nu y x := covarianceBilin_comm x y
        _ = Inner.inner ℝ (C y) x := (hC y x).symm
        _ = Inner.inner ℝ x (C y) := real_inner_comm _ _
    · intro x
      first
      | change 0 ≤ Inner.inner ℝ (C x) x
      | change 0 ≤ Inner.inner ℝ x (C x)
        rw [real_inner_comm x (C x)]
      rw [hC]
      exact covarianceBilin_self_nonneg x
  let b : OrthonormalBasis (Fin r) ℝ E := EuclideanSpace.basisFun (Fin r) ℝ
  let T := LinearMap.toMatrix b.toBasis b.toBasis
  have hmat : (T C.toLinearMap).PosSemidef := (LinearMap.posSemidef_toMatrix_iff b).2 hpos
  obtain ⟨M, hM⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hmat
  let D : E →ₗ[ℝ] E := T.symm M
  have hD : T D = M := T.apply_symm_apply M
  have hfact : C.toLinearMap = (LinearMap.adjoint D) * D := by
    apply T.injective
    have hm : T ((LinearMap.adjoint D) * D) = T (LinearMap.adjoint D) * T D :=
      LinearMap.toMatrix_mul b.toBasis _ _
    have ha : T (LinearMap.adjoint D) = (T D).conjTranspose :=
      LinearMap.toMatrix_adjoint b b D
    rw [hm, ha, hD]
    exact hM
  have hvar (w : E) : (‖D w‖ : ℝ) ^ 2 = covarianceBilin nu w w := by
    have he : C w = (LinearMap.adjoint D) (D w) := by
      exact congrArg (fun L : E →ₗ[ℝ] E => L w) hfact
    calc
      ‖D w‖ ^ 2 = Inner.inner ℝ (D w) (D w) := (real_inner_self_eq_norm_sq _).symm
      _ = Inner.inner ℝ ((LinearMap.adjoint D) (D w)) w :=
        (LinearMap.adjoint_inner_left D w (D w)).symm
      _ = covarianceBilin nu w w := by rw [← he, hC]
  have hrepr : ∃ B : E →L[ℝ] E,
      Measure.map (fun z : X => B (e.symm z)) gamma = nu := by
    let B : E →L[ℝ] E := (LinearMap.adjoint D).toContinuousLinearMap
    refine ⟨B, ?_⟩
    let η : Measure E := Measure.map (fun z : X => B (e.symm z)) gamma
    change η = nu
    have hBmeas : Measurable (fun z : X => B (e.symm z)) :=
      (B.continuous.comp e.symm.continuous).measurable
    have hη (w : E) : Measure.map (innerSL ℝ w) η = gaussianReal 0 (‖D w‖₊ ^ 2) := by
      change Measure.map (innerSL ℝ w) (Measure.map (fun z : X => B (e.symm z)) gamma) = _
      rw [Measure.map_map (innerSL ℝ w).continuous.measurable hBmeas]
      have heq : ((innerSL ℝ w : E →L[ℝ] ℝ) : E → ℝ) ∘ (fun z : X => B (e.symm z)) =
          (fun z : X => Inner.inner ℝ (D w) (e.symm z)) := by
        funext z
        change Inner.inner ℝ w ((LinearMap.adjoint D) (e.symm z)) = _
        calc
          Inner.inner ℝ w ((LinearMap.adjoint D) (e.symm z)) =
              Inner.inner ℝ ((LinearMap.adjoint D) (e.symm z)) w := real_inner_comm _ _
          _ = Inner.inner ℝ (e.symm z) (D w) := LinearMap.adjoint_inner_left D w (e.symm z)
          _ = Inner.inner ℝ (D w) (e.symm z) := real_inner_comm _ _
      rw [heq, hproj]
    have hnu_int : Integrable id nu :=
      memLp_one_iff_integrable.mp (IsGaussian.memLp_id nu 1 (by simp))
    have hν (w : E) : Measure.map (innerSL ℝ w) nu = gaussianReal 0 (‖D w‖₊ ^ 2) := by
      have hLmean : (∫ x : E, (innerSL ℝ w : E →L[ℝ] ℝ) x ∂nu) = 0 := by
        calc
          (∫ x : E, (innerSL ℝ w : E →L[ℝ] ℝ) x ∂nu) =
              (innerSL ℝ w : E →L[ℝ] ℝ) (∫ x : E, id x ∂nu) :=
            (innerSL ℝ w : E →L[ℝ] ℝ).integral_comp_comm hnu_int
          _ = 0 := by
            change (innerSL ℝ w : E →L[ℝ] ℝ) (∫ x : E, x ∂nu) = 0
            rw [hnu_mean, map_zero]
      have heq := IsGaussian.map_eq_gaussianReal (μ := nu) (innerSL ℝ w)
      rw [hLmean] at heq
      rw [heq]
      congr 1
      have hreal : (↑(‖D w‖₊ ^ (2 : ℕ)) : ℝ) = covarianceBilin nu w w := by
        exact_mod_cast hvar w
      simpa only [Real.toNNReal_coe] using
        (congrArg Real.toNNReal (hreal.trans (covarianceBilin_self hnu2 w))).symm
    apply Measure.ext_of_charFun
    funext w
    simpa only [Statlib.StatFoundation.Convergence.CramerWold.charFun_map_innerSL,
      one_smul] using congrArg (fun ρ : Measure ℝ => charFun ρ 1) ((hη w).trans (hν w).symm)
  obtain ⟨B, hB⟩ := hrepr
  refine ⟨e.toContinuousLinearMap.comp B, ?_⟩
  have hmeas : Measurable (fun z : X => B (e.symm z)) :=
    (B.continuous.comp e.symm.continuous).measurable
  rw [← hback, ← hB, Measure.map_map e.continuous.measurable hmeas]
  rfl
  /- @proof-region region.target-node.session.7ded2e86acddd812 end -/

end Statlib.Imported

