import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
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
universe u v

set_option autoImplicit false in
theorem standard_gaussian_orthogonal_residual_joint_law_f53a5744 : ∀ (r : ℕ) (hr : 1 ≤ r) (u v : EuclideanSpace ℝ (Fin r))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1),
    let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
      Measure.map (EuclideanSpace.measurableEquiv (Fin r)).symm
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
    let rho : ℝ := Inner.inner ℝ u v
    let w : EuclideanSpace ℝ (Fin r) := v - rho • u
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ q = ‖w‖ ^ (2 : ℕ) ∧ q = 1 - rho ^ (2 : ℕ) ∧
      Measure.map (fun y : EuclideanSpace ℝ (Fin r) =>
        (Inner.inner ℝ u y, Inner.inner ℝ w y)) gamma =
        (gaussianReal 0 1).prod (gaussianReal 0 (Real.toNNReal q)) := by
  /- @proof-region region.target-node.session.69fd9eff4f66d4c3 begin -/
  intro r hr u v hu hv gamma rho w
  have huu : Inner.inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : Inner.inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have huw : Inner.inner ℝ u w = 0 := by
    change Inner.inner ℝ u (v - rho • u) = 0
    rw [inner_sub_right, real_inner_smul_right, huu]
    change rho - rho * 1 = 0
    ring
  have hvu : Inner.inner ℝ v u = rho := real_inner_comm u v
  have hw : ‖w‖ ^ 2 = 1 - rho ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change Inner.inner ℝ (v - rho • u) (v - rho • u) = _
    rw [inner_sub_left, real_inner_smul_left, huw, inner_sub_right,
      real_inner_smul_right, hvv, hvu]
    ring
  refine ⟨‖w‖ ^ 2, sq_nonneg _, ?_, rfl, hw, ?_⟩
  · rw [hw]
    nlinarith [sq_nonneg rho]
  · have hgamma_prod (t : EuclideanSpace ℝ (Fin r)) :
        charFun gamma t = ∏ i, charFun (gaussianReal 0 1) (t.ofLp i) := by
      change charFun (Measure.map (WithLp.toLp 2)
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))) t = _
      exact charFun_pi t
    have hscalar (s : ℝ) (V : NNReal) :
        charFun (gaussianReal 0 V) s =
          Complex.exp (-(↑(V : ℝ) * (s : ℂ) ^ 2) / 2) := by
      simp [charFun_gaussianReal, neg_div]
    have hgamma (t : EuclideanSpace ℝ (Fin r)) :
        charFun gamma t = Complex.exp (-(↑(‖t‖ ^ 2) : ℂ) / 2) := by
      rw [hgamma_prod, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hscalar, NNReal.coe_one, Complex.ofReal_one, one_mul]
      rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum]
      push_cast
      rfl
    have hnorm (a b : ℝ) : ‖a • u + b • w‖ ^ 2 = a ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
      have hwu : Inner.inner ℝ w u = 0 := (real_inner_comm u w).trans huw
      rw [← real_inner_self_eq_norm_sq (a • u + b • w), inner_add_left]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
        huu, huw, hwu, real_inner_self_eq_norm_sq w]
      ring
    let D := InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin r))
    let f := (D u).prod (D w)
    change Measure.map (⇑f) gamma = _
    haveI : IsFiniteMeasure gamma := by dsimp [gamma]; infer_instance
    haveI : IsFiniteMeasure (Measure.map f gamma) := by infer_instance
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_map, charFunDual_prod]
    let a : ℝ := L (1, 0)
    let b : ℝ := L (0, 1)
    have hL (x y : ℝ) : L (x, y) = a * x + b * y := by
      have hp : x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) = (x, y) := by
        change (x * 1 + y * 0, x * 0 + y * 1) = (x, y)
        simp
      calc
        L (x, y) = L (x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ)) :=
          congrArg (fun z => L z) hp.symm
        _ = a * x + b * y := by
          rw [map_add, map_smul, map_smul]
          change x * a + y * b = a * x + b * y
          ring
    have hcomp : L.comp f = D (a • u + b • w) := by
      ext y
      simp only [ContinuousLinearMap.comp_apply, f, ContinuousLinearMap.prod_apply, D,
        InnerProductSpace.toDualMap_apply_apply, inner_add_left, real_inner_smul_left, hL]
    rw [hcomp]
    change charFunDual gamma ((InnerProductSpace.toDualMap ℝ _) (a • u + b • w)) = _
    rw [← charFun_eq_charFunDual_toDualMap, hgamma, hnorm]
    have ha : L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ) = InnerProductSpace.toDualMap ℝ ℝ a := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        InnerProductSpace.toDualMap_apply_apply, RCLike.inner_apply, hL]
      change a * x + b * 0 = x * a
      ring
    have hb : L.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) = InnerProductSpace.toDualMap ℝ ℝ b := by
      apply ContinuousLinearMap.ext
      intro x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        InnerProductSpace.toDualMap_apply_apply, RCLike.inner_apply, hL]
      change a * 0 + b * x = x * b
      ring
    rw [ha, hb, ← charFun_eq_charFunDual_toDualMap, ← charFun_eq_charFunDual_toDualMap,
      hscalar, hscalar, ← Complex.exp_add]
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    congr 1
    push_cast
    ring
  /- @proof-region region.target-node.session.69fd9eff4f66d4c3 end -/

end Statlib.Imported

