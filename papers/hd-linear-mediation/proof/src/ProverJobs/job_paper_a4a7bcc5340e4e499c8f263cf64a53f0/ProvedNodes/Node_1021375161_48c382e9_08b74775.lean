import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open WishartD5

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open Statlib.RandomMatrix.Vocabulary (mpMeasure)

set_option autoImplicit false in
theorem iid_standard_gaussian_matrix_right_orthogonal_48c382e9 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n p : ℕ} (L : Ω → Matrix (Fin n) (Fin p) ℝ)
    (hLmeas : Measurable L)
    (hLindep : iIndepFun (fun (ij : Fin n × Fin p) (ω : Ω) => L ω ij.1 ij.2) μ)
    (hLlaw : ∀ (i : Fin n) (j : Fin p),
      Measure.map (fun ω : Ω => L ω i j) μ = gaussianReal 0 1)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ),
    Measure.map (fun ω : Ω => L ω * (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ) μ =
      Measure.map L μ := by
  /- @proof-region region.target-node.session.9ddb4dc026167f6d begin -/
  intro Ω _ μ _ n p L hLmeas hLindep hLlaw Q
  let I := Fin n × Fin p
  let F : Matrix (Fin n) (Fin p) ℝ → (I → ℝ) := fun A ij => A ij.1 ij.2
  have hF : Measurable F := by
    exact measurable_pi_lambda _ (fun ij => (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1))
  have hprod : Measure.map (F ∘ L) μ = Measure.pi (fun _ : I => gaussianReal 0 1) := by
    have hm : ∀ ij : I, AEMeasurable (fun ω => L ω ij.1 ij.2) μ := fun ij =>
      ((measurable_pi_apply ij).comp (hF.comp hLmeas)).aemeasurable
    have h := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hLindep
    simpa only [hLlaw] using h
  let E := EuclideanSpace ℝ I
  let e : E ≃ᵐ (I → ℝ) := (MeasurableEquiv.toLp 2 (I → ℝ)).symm
  let X : Ω → E := e.symm ∘ F ∘ L
  have hX : Measurable X := e.symm.measurable.comp (hF.comp hLmeas)
  have hXlaw : Measure.map X μ = Measure.map (WithLp.toLp 2)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
    rw [show X = e.symm ∘ (F ∘ L) by rfl,
      ← Measure.map_map e.symm.measurable (hF.comp hLmeas), hprod]
    rfl
  have hchar (t : E) : charFun (Measure.map X μ) t =
      ∏ ij : I, Complex.exp (-(↑((t.ofLp ij) ^ 2) / 2)) := by
    rw [hXlaw, charFun_pi]
    exact Finset.prod_congr rfl (fun ij _ =>
      Statlib.StatFoundation.Convergence.BerryEsseen.charFun_gaussianReal_standard (t.ofLp ij))
  let G : (I → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun a i j => a (i, j)
  let q : Matrix (Fin p) (Fin p) ℝ := Q
  let S (b : Matrix (Fin p) (Fin p) ℝ) (x : E) : E := e.symm (F (G (e x) * b))
  have hG : Measurable G := by
    exact measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => measurable_pi_apply (i, j)))
  have hmul (b : Matrix (Fin p) (Fin p) ℝ) :
      Measurable (fun A : Matrix (Fin n) (Fin p) ℝ => A * b) := by
    apply measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => ?_))
    simp only [Matrix.mul_apply]
    fun_prop
  have hS (b : Matrix (Fin p) (Fin p) ℝ) : Measurable (S b) :=
    e.symm.measurable.comp (hF.comp ((hmul b).comp (hG.comp e.measurable)))
  have hcoord (b : Matrix (Fin p) (Fin p) ℝ) (x : E) (i : Fin n) (j : Fin p) :
      (S b x).ofLp (i, j) = ∑ k, x.ofLp (i, k) * b k j := by
    change (G (e x) * b) i j = _
    rw [Matrix.mul_apply]
    rfl
  have hinner (x y : E) : inner ℝ x y = ∑ ij : I, x.ofLp ij * y.ofLp ij := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro ij _
    rw [RCLike.inner_apply]
    simp [mul_comm]
  have hadj (b : Matrix (Fin p) (Fin p) ℝ) (x y : E) :
      inner ℝ (S b x) y = inner ℝ x (S bᵀ y) := by
    simp only [hinner, I, Fintype.sum_prod_type, hcoord]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    change (x.ofLp (i, k) * b k j) * y.ofLp (i, j) = x.ofLp (i, k) * (y.ofLp (i, j) * b k j)
    ring
  have hq : q * qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp Q.property
  have hcancel (x : E) : S qᵀ (S q x) = x := by
    change e.symm (F (G (e (e.symm (F (G (e x) * q)))) * qᵀ)) = x
    rw [e.apply_symm_apply]
    change e.symm (F ((G (e x) * q) * qᵀ)) = x
    rw [Matrix.mul_assoc, hq, Matrix.mul_one]
    exact e.symm_apply_apply x
  have hrad (t : E) : charFun (Measure.map X μ) t =
      Complex.exp (-(↑(inner ℝ t t) / 2)) := by
    rw [hchar, ← Complex.exp_sum, hinner, Complex.ofReal_sum, Finset.sum_div,
      ← Finset.sum_neg_distrib]
    simp only [pow_two]
  have hpres (t : E) : charFun (Measure.map X μ) (S q t) = charFun (Measure.map X μ) t := by
    rw [hrad, hrad, hadj, hcancel]
  let Y : Ω → E := S qᵀ ∘ X
  have hY : Measurable Y := (hS qᵀ).comp hX
  letI : IsProbabilityMeasure (Measure.map X μ) := Measure.isProbabilityMeasure_map hX.aemeasurable
  letI : IsProbabilityMeasure (Measure.map Y μ) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hEq : Measure.map Y μ = Measure.map X μ := by
    apply Measure.ext_of_charFun
    funext t
    rw [← hpres t]
    simp only [charFun_apply]
    have hg (v : E) : Continuous (fun x : E => Complex.exp (↑(inner ℝ x v) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).mul continuous_const)
    rw [integral_map hY.aemeasurable (hg t).aestronglyMeasurable,
      integral_map hX.aemeasurable (hg (S q t)).aestronglyMeasurable]
    congr 1
    funext ω
    change Complex.exp (↑(inner ℝ (S qᵀ (X ω)) t) * Complex.I) = _
    rw [hadj, Matrix.transpose_transpose]
  have hBackX : (G ∘ e) ∘ X = L := by
    funext ω
    change G (e (e.symm (F (L ω)))) = L ω
    rw [e.apply_symm_apply]
  have hBackY : (G ∘ e) ∘ Y = (fun ω => L ω * qᵀ) := by
    funext ω
    change G (e (e.symm (F (G (e (X ω)) * qᵀ)))) = _
    rw [e.apply_symm_apply]
    exact congrArg (fun A : Matrix (Fin n) (Fin p) ℝ => A * qᵀ) (congrFun hBackX ω)
  have hb := congrArg (Measure.map (G ∘ e)) hEq
  rw [Measure.map_map (hG.comp e.measurable) hY, Measure.map_map (hG.comp e.measurable) hX,
    hBackY, hBackX] at hb
  exact hb
  /- @proof-region region.target-node.session.9ddb4dc026167f6d end -/

end Statlib.Imported

