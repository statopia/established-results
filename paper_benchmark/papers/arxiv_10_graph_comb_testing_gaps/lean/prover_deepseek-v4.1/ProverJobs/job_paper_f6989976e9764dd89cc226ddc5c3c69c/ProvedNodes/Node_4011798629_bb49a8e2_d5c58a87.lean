import Lean
import ProverJobs.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Vocabulary
import ProverJobs.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Base

namespace PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported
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
theorem gaussian_tail_two_sided_bb49a8e2 : ∀ (a : ℝ) (v : NNReal) (hv : 0 < v) (x : ℝ),
    (a ≤ x →
      (gaussianReal a v) {y : ℝ | x ≤ y} ≤
        ENNReal.ofReal (Real.exp (-(((x - a) ^ 2) / (2 * (v : ℝ)))))) ∧
    (x ≤ a →
      (gaussianReal a v) {y : ℝ | y ≤ x} ≤
        ENNReal.ofReal (Real.exp (-(((a - x) ^ 2) / (2 * (v : ℝ)))))) := by
  /- @proof-region region.target-node.session.e6cf6dfab9f4be3e begin -/
  intro a v hv x
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  let c : ℝ := (x - a) / (v : ℝ)
  have hBaseInt : Integrable (fun y : ℝ => Real.exp (c * y)) (gaussianReal a v) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal c
  have hInt : Integrable (fun y : ℝ => Real.exp (c * (y - x))) (gaussianReal a v) := by
    have h := hBaseInt.const_mul (Real.exp (-(c * x)))
    convert h using 1
    ext y
    rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_comm]
  have hBaseIntegral :
      ∫ y : ℝ, Real.exp (c * y) ∂(gaussianReal a v) =
        Real.exp (a * c + (v : ℝ) * c ^ 2 / 2) := by
    simpa [ProbabilityTheory.mgf] using
      congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := a) (v := v)) c
  have hExpEq :
      -(c * x) + (a * c + (v : ℝ) * c ^ 2 / 2) =
        -(((x - a) ^ 2) / (2 * (v : ℝ))) := by
    dsimp only [c]
    field_simp [hvR.ne']
    ring
  have hIntVal :
      ∫ y : ℝ, Real.exp (c * (y - x)) ∂(gaussianReal a v) =
        Real.exp (-(((x - a) ^ 2) / (2 * (v : ℝ)))) := by
    calc
      ∫ y : ℝ, Real.exp (c * (y - x)) ∂(gaussianReal a v)
          = ∫ y : ℝ, Real.exp (-(c * x)) * Real.exp (c * y) ∂(gaussianReal a v) := by
              congr 1
              ext y
              rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_comm]
      _ = Real.exp (-(c * x)) *
            ∫ y : ℝ, Real.exp (c * y) ∂(gaussianReal a v) := by
              rw [MeasureTheory.integral_const_mul]
      _ = Real.exp (-(c * x)) *
            Real.exp (a * c + (v : ℝ) * c ^ 2 / 2) := by
              rw [hBaseIntegral]
      _ = Real.exp (-(c * x) + (a * c + (v : ℝ) * c ^ 2 / 2)) := by
              rw [← Real.exp_add]
      _ = Real.exp (-(((x - a) ^ 2) / (2 * (v : ℝ)))) := by
              rw [hExpEq]
  have hAe : 0 ≤ᶠ[ae (gaussianReal a v)]
      (fun y : ℝ => Real.exp (c * (y - x))) :=
    Filter.Eventually.of_forall fun y => (Real.exp_pos _).le
  constructor
  · intro h
    have hc : 0 ≤ c := by
      dsimp only [c]
      exact div_nonneg (sub_nonneg.mpr h) hvR.le
    have hm := MeasureTheory.Integrable.measure_le_integral hInt hAe
      (s := {y : ℝ | x ≤ y}) (fun y hy => by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonneg hc (sub_nonneg.mpr hy)))
    rwa [hIntVal] at hm
  · intro h
    have hc : c ≤ 0 := by
      dsimp only [c]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hvR.le
    have hm := MeasureTheory.Integrable.measure_le_integral hInt hAe
      (s := {y : ℝ | y ≤ x}) (fun y hy => by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr
          (mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hy)))
    have hsq : (x - a) ^ 2 = (a - x) ^ 2 := by ring
    rwa [hIntVal, hsq] at hm
  /- @proof-region region.target-node.session.e6cf6dfab9f4be3e end -/

end Statlib.Imported

