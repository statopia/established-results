import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_2990917526_80872300 : ∀ (d1 d2 : ℕ)
    (A : Fin d1 → Fin d2 → ℝ),
    wobMatOpNorm
        (fun a b : Fin (d1 + d2) =>
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | Sum.inl x, Sum.inr y => A x y
          | Sum.inr y, Sum.inl x => A x y
          | _, _ => 0)
      = wobMatOpNorm A := by
  /- @proof-region region.target-node.session.9427d9df9253cbc4 begin -/
  intro d1 d2 A
  set B : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ :=
    (fun a b =>
      match (finSumFinEquiv (m := d1) (n := d2)).symm a,
          (finSumFinEquiv (m := d1) (n := d2)).symm b with
      | Sum.inl x, Sum.inr y => A x y
      | Sum.inr y, Sum.inl x => A x y
      | _, _ => 0) with hB
  simp only [wobMatOpNorm]
  let φB : EuclideanSpace ℝ (Fin (d1 + d2)) →L[ℝ] EuclideanSpace ℝ (Fin (d1 + d2)) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B
  let φA : EuclideanSpace ℝ (Fin d2) →L[ℝ] EuclideanSpace ℝ (Fin d1) :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A : Matrix (Fin d1) (Fin d2) ℝ)
  have hBnorm : Statlib.HighDim.MatrixAnalysis.opNorm B = ‖φB‖ := by
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact Matrix.l2_opNorm_def B
  have hAnorm :
      Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) = ‖φA‖ := by
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact Matrix.l2_opNorm_def (A : Matrix (Fin d1) (Fin d2) ℝ)
  have hle1 : Statlib.HighDim.MatrixAnalysis.opNorm B
      ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) := by
    rw [hBnorm]
    rw [ContinuousLinearMap.opNorm_le_iff
      (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (A : Matrix (Fin d1) (Fin d2) ℝ))]
    intro x
    change ‖(Matrix.toEuclideanLin B) x‖
      ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖x‖
    let e := finSumFinEquiv (m := d1) (n := d2)
    let u : EuclideanSpace ℝ (Fin d1) := WithLp.toLp 2 (fun a => x.ofLp (e (Sum.inl a)))
    let v : EuclideanSpace ℝ (Fin d2) := WithLp.toLp 2 (fun b => x.ofLp (e (Sum.inr b)))
    have hu : ∀ a : Fin d1, u.ofLp a = x.ofLp (e (Sum.inl a)) := fun a => rfl
    have hv : ∀ b : Fin d2, v.ofLp b = x.ofLp (e (Sum.inr b)) := fun b => rfl
    have hsum_split : ∀ (g : Fin (d1 + d2) → ℝ),
        (∑ i : Fin (d1 + d2), g i)
          = (∑ a : Fin d1, g (e (Sum.inl a))) + (∑ b : Fin d2, g (e (Sum.inr b))) := by
      intro g
      rw [← Equiv.sum_comp e g]
      conv_lhs => rw [Fintype.sum_sum_type]
    have hx : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq x, EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq v]
      simp only [hu, hv]
      rw [hsum_split (fun i => ‖x.ofLp i‖ ^ 2)]
    have hs_inl : ∀ a : Fin d1, finSumFinEquiv.symm (e (Sum.inl a)) = Sum.inl a :=
      fun a => Equiv.symm_apply_apply e (Sum.inl a)
    have hs_inr : ∀ b : Fin d2, finSumFinEquiv.symm (e (Sum.inr b)) = Sum.inr b :=
      fun b => Equiv.symm_apply_apply e (Sum.inr b)
    have h00 : ∀ a a' : Fin d1, B (e (Sum.inl a)) (e (Sum.inl a')) = 0 := by
      intro a a'; simp only [hB]; rw [hs_inl a, hs_inl a']
    have h01 : ∀ (a : Fin d1) (b : Fin d2), B (e (Sum.inl a)) (e (Sum.inr b)) = A a b := by
      intro a b; simp only [hB]; rw [hs_inl a, hs_inr b]
    have h10 : ∀ (b : Fin d2) (a : Fin d1), B (e (Sum.inr b)) (e (Sum.inl a)) = A a b := by
      intro b a; simp only [hB]; rw [hs_inr b, hs_inl a]
    have h11 : ∀ b b' : Fin d2, B (e (Sum.inr b)) (e (Sum.inr b')) = 0 := by
      intro b b'; simp only [hB]; rw [hs_inr b, hs_inr b']
    have hy_inl : ∀ a : Fin d1,
        ((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inl a))
          = ((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v).ofLp a := by
      intro a
      simp only [Matrix.ofLp_toEuclideanLin_apply]
      show (∑ j : Fin (d1 + d2), B (e (Sum.inl a)) j * x.ofLp j)
          = ∑ b : Fin d2, (A : Matrix (Fin d1) (Fin d2) ℝ) a b * v.ofLp b
      rw [hsum_split (fun j => B (e (Sum.inl a)) j * x.ofLp j)]
      simp [h00, h01, hv]
    have hy_inr : ∀ b : Fin d2,
        ((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inr b))
          = ((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u).ofLp b := by
      intro b
      simp only [Matrix.ofLp_toEuclideanLin_apply]
      show (∑ j : Fin (d1 + d2), B (e (Sum.inr b)) j * x.ofLp j)
          = ∑ a : Fin d1, (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ)) b a * u.ofLp a
      rw [hsum_split (fun j => B (e (Sum.inr b)) j * x.ofLp j)]
      simp [h10, h11, hu, Matrix.transpose_apply]
    have hy : ‖((Matrix.toEuclideanLin B) x)‖ ^ 2
        = ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖ ^ 2
          + ‖((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq ((Matrix.toEuclideanLin B) x),
        EuclideanSpace.norm_sq_eq (((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)),
        EuclideanSpace.norm_sq_eq (((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u))]
      rw [hsum_split (fun i => ‖((Matrix.toEuclideanLin B) x).ofLp i‖ ^ 2)]
      have e1 : (∑ a : Fin d1, ‖((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inl a))‖ ^ 2)
          = ∑ a : Fin d1,
              ‖(((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v).ofLp a)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro a _; rw [hy_inl a]
      have e2 : (∑ b : Fin d2, ‖((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inr b))‖ ^ 2)
          = ∑ b : Fin d2,
              ‖(((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u).ofLp b)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro b _; rw [hy_inr b]
      rw [e1, e2]
    have hbv : ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖v‖ :=
      Statlib.HighDim.MatrixAnalysis.opNorm_vec_le (A : Matrix (Fin d1) (Fin d2) ℝ) v
    have hbu : ‖((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u)‖
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖u‖ :=
      Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le (A : Matrix (Fin d1) (Fin d2) ℝ) u
    have hbv2 : ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖ ^ 2
        ≤ (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ)) ^ 2 * ‖v‖ ^ 2 := by
      calc ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖ ^ 2
          = ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖
              * ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖ := by rw [pow_two]
        _ ≤ (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖v‖)
              * (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖v‖) :=
            mul_le_mul hbv hbv (norm_nonneg _)
              (mul_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (A : Matrix (Fin d1) (Fin d2) ℝ))
                (norm_nonneg v))
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ)) ^ 2 * ‖v‖ ^ 2 := by
            ring
    have hbu2 : ‖((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u)‖ ^ 2
        ≤ (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ)) ^ 2 * ‖u‖ ^ 2 := by
      calc ‖((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u)‖ ^ 2
          = ‖((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u)‖
              * ‖((Matrix.toEuclideanLin (Matrix.transpose (A : Matrix (Fin d1) (Fin d2) ℝ))) u)‖ := by rw [pow_two]
        _ ≤ (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖u‖)
              * (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖u‖) :=
            mul_le_mul hbu hbu (norm_nonneg _)
              (mul_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (A : Matrix (Fin d1) (Fin d2) ℝ))
                (norm_nonneg u))
        _ = (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ)) ^ 2 * ‖u‖ ^ 2 := by
            ring
    have key : ‖((Matrix.toEuclideanLin B) x)‖ ^ 2
        ≤ (Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ)) ^ 2 * ‖x‖ ^ 2 := by
      rw [hy, hx, mul_add]
      nlinarith [hbv2, hbu2]
    have h0 : (0 : ℝ) ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖x‖ :=
      mul_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (A : Matrix (Fin d1) (Fin d2) ℝ))
        (norm_nonneg x)
    calc ‖((Matrix.toEuclideanLin B) x)‖
        = Real.sqrt (‖((Matrix.toEuclideanLin B) x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖x‖) ^ 2) := by
            apply Real.sqrt_le_sqrt; rw [mul_pow]; exact key
      _ = Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ) * ‖x‖ := Real.sqrt_sq h0
  have hle2 : Statlib.HighDim.MatrixAnalysis.opNorm (A : Matrix (Fin d1) (Fin d2) ℝ)
      ≤ Statlib.HighDim.MatrixAnalysis.opNorm B := by
    rw [hAnorm]
    rw [ContinuousLinearMap.opNorm_le_iff (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg B)]
    intro v
    change ‖(Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v‖
      ≤ Statlib.HighDim.MatrixAnalysis.opNorm B * ‖v‖
    let e := finSumFinEquiv (m := d1) (n := d2)
    let x : EuclideanSpace ℝ (Fin (d1 + d2)) :=
      WithLp.toLp 2 (fun j =>
        match e.symm j with
        | Sum.inl _ => 0
        | Sum.inr b => v.ofLp b)
    have hsum_split : ∀ (g : Fin (d1 + d2) → ℝ),
        (∑ i : Fin (d1 + d2), g i)
          = (∑ a : Fin d1, g (e (Sum.inl a))) + (∑ b : Fin d2, g (e (Sum.inr b))) := by
      intro g
      rw [← Equiv.sum_comp e g]
      conv_lhs => rw [Fintype.sum_sum_type]
    have hs_inl : ∀ a : Fin d1, finSumFinEquiv.symm (e (Sum.inl a)) = Sum.inl a :=
      fun a => Equiv.symm_apply_apply e (Sum.inl a)
    have hs_inr : ∀ b : Fin d2, finSumFinEquiv.symm (e (Sum.inr b)) = Sum.inr b :=
      fun b => Equiv.symm_apply_apply e (Sum.inr b)
    have h00 : ∀ a a' : Fin d1, B (e (Sum.inl a)) (e (Sum.inl a')) = 0 := by
      intro a a'; simp only [hB]; rw [hs_inl a, hs_inl a']
    have h01 : ∀ (a : Fin d1) (b : Fin d2), B (e (Sum.inl a)) (e (Sum.inr b)) = A a b := by
      intro a b; simp only [hB]; rw [hs_inl a, hs_inr b]
    have h10 : ∀ (b : Fin d2) (a : Fin d1), B (e (Sum.inr b)) (e (Sum.inl a)) = A a b := by
      intro b a; simp only [hB]; rw [hs_inr b, hs_inl a]
    have h11 : ∀ b b' : Fin d2, B (e (Sum.inr b)) (e (Sum.inr b')) = 0 := by
      intro b b'; simp only [hB]; rw [hs_inr b, hs_inr b']
    have hx_inl : ∀ a : Fin d1, x.ofLp (e (Sum.inl a)) = 0 := by
      intro a
      show (match e.symm (e (Sum.inl a)) with
        | Sum.inl _ => (0 : ℝ)
        | Sum.inr b => v.ofLp b) = 0
      rw [hs_inl a]
    have hx_inr : ∀ b : Fin d2, x.ofLp (e (Sum.inr b)) = v.ofLp b := by
      intro b
      show (match e.symm (e (Sum.inr b)) with
        | Sum.inl _ => (0 : ℝ)
        | Sum.inr b => v.ofLp b) = v.ofLp b
      rw [hs_inr b]
    have hBx_inl : ∀ a : Fin d1,
        ((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inl a))
          = ((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v).ofLp a := by
      intro a
      simp only [Matrix.ofLp_toEuclideanLin_apply]
      show (∑ j : Fin (d1 + d2), B (e (Sum.inl a)) j * x.ofLp j)
          = ∑ b : Fin d2, (A : Matrix (Fin d1) (Fin d2) ℝ) a b * v.ofLp b
      rw [hsum_split (fun j => B (e (Sum.inl a)) j * x.ofLp j)]
      simp [h00, h01, hx_inr]
    have hBx_inr : ∀ b : Fin d2,
        ((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inr b)) = 0 := by
      intro b
      simp only [Matrix.ofLp_toEuclideanLin_apply]
      show (∑ j : Fin (d1 + d2), B (e (Sum.inr b)) j * x.ofLp j) = 0
      rw [hsum_split (fun j => B (e (Sum.inr b)) j * x.ofLp j)]
      simp [h10, h11, hx_inl]
    have hx_norm : ‖x‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq x, EuclideanSpace.norm_sq_eq v]
      rw [hsum_split (fun i => ‖x.ofLp i‖ ^ 2)]
      simp [hx_inl, hx_inr]
    have hBx_norm : ‖((Matrix.toEuclideanLin B) x)‖ ^ 2
        = ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq ((Matrix.toEuclideanLin B) x),
        EuclideanSpace.norm_sq_eq (((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v))]
      rw [hsum_split (fun i => ‖((Matrix.toEuclideanLin B) x).ofLp i‖ ^ 2)]
      have e1 : (∑ a : Fin d1, ‖((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inl a))‖ ^ 2)
          = ∑ a : Fin d1,
              ‖(((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v).ofLp a)‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro a _; rw [hBx_inl a]
      have e2 : (∑ b : Fin d2, ‖((Matrix.toEuclideanLin B) x).ofLp (e (Sum.inr b))‖ ^ 2) = 0 := by
        simp [hBx_inr]
      rw [e1, e2]
      simp
    have hbound : ‖((Matrix.toEuclideanLin B) x)‖
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm B * ‖x‖ :=
      Statlib.HighDim.MatrixAnalysis.opNorm_vec_le B x
    have hxnorm : ‖x‖ = ‖v‖ := by
      have e1 : ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      have e2 : ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      rw [e1, e2, hx_norm]
    have hAv_eq : ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖
        = ‖((Matrix.toEuclideanLin B) x)‖ := by
      have e1 : ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖
          = Real.sqrt (‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      have e2 : ‖((Matrix.toEuclideanLin B) x)‖
          = Real.sqrt (‖((Matrix.toEuclideanLin B) x)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      rw [e1, e2, hBx_norm]
    calc ‖((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) v)‖
        = ‖((Matrix.toEuclideanLin B) x)‖ := hAv_eq
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm B * ‖x‖ := hbound
      _ = Statlib.HighDim.MatrixAnalysis.opNorm B * ‖v‖ := by rw [hxnorm]
  apply le_antisymm
  · exact hle1
  · exact hle2
  /- @proof-region region.target-node.session.9427d9df9253cbc4 end -/

end Statlib.Imported
end

