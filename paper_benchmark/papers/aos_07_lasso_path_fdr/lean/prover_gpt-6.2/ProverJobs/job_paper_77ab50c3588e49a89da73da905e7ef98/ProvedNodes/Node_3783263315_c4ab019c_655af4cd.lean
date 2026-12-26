import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_design_map_mul_transpose_orthogonal_c4ab019c : ∀ (n p : ℕ) (s : ℝ≥0) (hs : 0 < s)
    (Q : LassoDesign p p) (hQ : Q.transpose * Q = 1),
    let gamma : Measure (LassoDesign n p) :=
      Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin p => gaussianReal 0 s))
    Measure.map (fun X : LassoDesign n p => X * Q.transpose) gamma = gamma := by
  /- @proof-region region.target-node.session.d9911af4f709350d begin -/
  intro n p s hs Q hQ
  classical
  let μ : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => gaussianReal 0 s)
  let f : (Fin p → ℝ) → (Fin p → ℝ) := fun x => Q.mulVec x
  have hfm : Measurable f := by
    change Measurable (fun x : Fin p → ℝ => fun j : Fin p => ∑ k : Fin p, Q j k * x k)
    fun_prop
  have hf : MeasurePreserving f μ μ := by
    refine ⟨hfm, ?_⟩
    let e := MeasurableEquiv.toLp 2 (Fin p → ℝ)
    let ν : Measure (EuclideanSpace ℝ (Fin p)) := Measure.map e μ
    have hchar (t : EuclideanSpace ℝ (Fin p)) :
        charFun ν t = ∏ j : Fin p, Complex.exp (-(s : ℝ) * (t.ofLp j : ℝ)^2 / 2 : ℂ) := by
      rw [show charFun ν t = ∏ j : Fin p, charFun (gaussianReal 0 s) (t.ofLp j) from
        charFun_pi (μ := fun _ : Fin p => gaussianReal 0 s) t]
      congr 1
      funext j
      rw [charFun_gaussianReal]
      push_cast
      ring_nf
    have hcharSum (t : EuclideanSpace ℝ (Fin p)) :
        charFun ν t = Complex.exp (↑(-(s : ℝ) * (∑ j : Fin p, (t.ofLp j)^2) / 2)) := by
      rw [hchar, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
    have hQQ : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
    have hsq (v : Fin p → ℝ) :
        (∑ j : Fin p, (Q.transpose.mulVec v j)^2) = ∑ j : Fin p, (v j)^2 := by
      simp only [pow_two]
      change dotProduct (Q.transpose.mulVec v) (Q.transpose.mulVec v) = dotProduct v v
      calc
        _ = dotProduct (Q.mulVec (Q.transpose.mulVec v)) v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = _ := by rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
    have hinn (x : Fin p → ℝ) (t : EuclideanSpace ℝ (Fin p)) :
        inner ℝ (e (f x)) t = inner ℝ (e x) (e (Q.transpose.mulVec t.ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change dotProduct t.ofLp (Q.mulVec x) = dotProduct (Q.transpose.mulVec t.ofLp) x
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hint (g : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) (hg : Measurable g)
        (t : EuclideanSpace ℝ (Fin p)) :
        charFun (Measure.map g μ) t =
          ∫ x, Complex.exp (↑(inner ℝ (g x) t) * Complex.I) ∂μ := by
      rw [charFun_apply, integral_map hg.aemeasurable]
      apply Measurable.aestronglyMeasurable
      fun_prop
    have hmap : Measure.map e (Measure.map f μ) = ν := by
      apply Measure.ext_of_charFun
      funext t
      rw [Measure.map_map e.measurable hfm, hint (e ∘ f) (e.measurable.comp hfm)]
      simp only [Function.comp_apply, hinn]
      rw [← hint e e.measurable]
      change charFun ν (e (Q.transpose.mulVec t.ofLp)) = charFun ν t
      rw [hcharSum, hcharSum]
      change Complex.exp (↑(-(s : ℝ) * (∑ j : Fin p, (Q.transpose.mulVec t.ofLp j)^2) / 2)) = _
      rw [hsq]
    have hinv (ρ : Measure (Fin p → ℝ)) : Measure.map e.symm (Measure.map e ρ) = ρ := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      rw [show (e.symm ∘ e : (Fin p → ℝ) → (Fin p → ℝ)) = id by funext x; simp,
        Measure.map_id]
    calc
      Measure.map f μ = Measure.map e.symm (Measure.map e (Measure.map f μ)) := (hinv _).symm
      _ = μ := by rw [hmap]; exact hinv μ
  have h := measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => μ)
    (f := fun _ => f) (fun _ => hf)
  have hfun : (fun X : LassoDesign n p => X * Q.transpose) = (fun X i => f (X i)) := by
    funext X i j
    change (∑ k : Fin p, X i k * Q j k) = ∑ k : Fin p, Q j k * X i k
    simp only [mul_comm]
  rw [hfun]
  exact h.map_eq
  /- @proof-region region.target-node.session.d9911af4f709350d end -/

end

end Statlib.Imported

