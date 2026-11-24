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
theorem statopia_math_node_3268098581_a2b34f35 : ∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (c : Fin m → ℝ) (σ : ℝ)
    (A : Fin m → Fin d1 → Fin d1 → ℝ) (B : Fin m → Fin d2 → Fin d2 → ℝ)
    (hA : ∀ i, wobMatOpNorm (A i) ≤ σ ^ 2)
    (hB : ∀ i, wobMatOpNorm (B i) ≤ σ ^ 2),
    wobMatOpNorm (fun a b : Fin (d1 + d2) =>
      match (finSumFinEquiv (m := d1) (n := d2)).symm a,
            (finSumFinEquiv (m := d1) (n := d2)).symm b with
      | Sum.inl x, Sum.inl y => ∑ i, c i ^ 2 * A i x y
      | Sum.inr x, Sum.inr y => ∑ i, c i ^ 2 * B i x y
      | _, _ => 0)
    ≤ (σ * wobCoeffL2 c) ^ 2 := by
  /- @proof-region region.target-node.session.61122d3cf3889162 begin -/
  intro d1 d2 m hd1 hd2 c σ A B hA hB
  set Sb : ℝ := ∑ i, c i ^ 2 with hSb
  have hSbnn : 0 ≤ Sb := by
    rw [hSb]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (c i)
  set Cb : ℝ := (σ * wobCoeffL2 c) ^ 2 with hCb
  have hCbeq : Cb = σ ^ 2 * Sb := by
    rw [hCb, wobCoeffL2, ← hSb, mul_pow, Real.sq_sqrt hSbnn]
  have hCbnn : 0 ≤ Cb := by
    rw [hCbeq]
    exact mul_nonneg (sq_nonneg σ) hSbnn
  set L : Matrix (Fin d1) (Fin d1) ℝ := ∑ i, (c i ^ 2) • A i with hL
  set R : Matrix (Fin d2) (Fin d2) ℝ := ∑ i, (c i ^ 2) • B i with hR
  set G : Matrix (Fin (d1 + d2)) (Fin (d1 + d2)) ℝ :=
    fun a b =>
      match (finSumFinEquiv (m := d1) (n := d2)).symm a,
            (finSumFinEquiv (m := d1) (n := d2)).symm b with
      | Sum.inl x, Sum.inl y => ∑ i, c i ^ 2 * A i x y
      | Sum.inr x, Sum.inr y => ∑ i, c i ^ 2 * B i x y
      | _, _ => 0 with hG
  have hGL : ∀ (x y : Fin d1),
      G (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl y)) = L x y := by
    intro x y
    simp [hG, hL, Matrix.sum_apply, Matrix.smul_apply]
  have hGR : ∀ (x y : Fin d2),
      G (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr y)) = R x y := by
    intro x y
    simp [hG, hR, Matrix.sum_apply, Matrix.smul_apply]
  have hAvec : ∀ (i : Fin m) (v : EuclideanSpace ℝ (Fin d1)),
      ‖(EuclideanSpace.equiv (Fin d1) ℝ).symm (Matrix.mulVec (A i) v.ofLp)‖ ≤ σ ^ 2 * ‖v‖ := by
    intro i v
    refine le_trans (Matrix.l2_opNorm_mulVec (A i : Matrix (Fin d1) (Fin d1) ℝ) v) ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    simpa only [wobMatOpNorm, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2] using hA i
  have hBvec : ∀ (i : Fin m) (v : EuclideanSpace ℝ (Fin d2)),
      ‖(EuclideanSpace.equiv (Fin d2) ℝ).symm (Matrix.mulVec (B i) v.ofLp)‖ ≤ σ ^ 2 * ‖v‖ := by
    intro i v
    refine le_trans (Matrix.l2_opNorm_mulVec (B i : Matrix (Fin d2) (Fin d2) ℝ) v) ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    simpa only [wobMatOpNorm, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2] using hB i
  have hmulVec_sumA : ∀ (v : Fin d1 → ℝ),
      Matrix.mulVec ((∑ k, (c k ^ 2) • A k : Matrix (Fin d1) (Fin d1) ℝ)) v
        = ∑ k, (c k ^ 2) • Matrix.mulVec (A k) v := by
    intro v
    funext u
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
  have hmulVec_sumB : ∀ (v : Fin d2 → ℝ),
      Matrix.mulVec ((∑ k, (c k ^ 2) • B k : Matrix (Fin d2) (Fin d2) ℝ)) v
        = ∑ k, (c k ^ 2) • Matrix.mulVec (B k) v := by
    intro v
    funext u
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
  have hLblk : ∀ (v : EuclideanSpace ℝ (Fin d1)),
      ‖(EuclideanSpace.equiv (Fin d1) ℝ).symm (Matrix.mulVec L v.ofLp)‖ ≤ Cb * ‖v‖ := by
    intro v
    rw [hL]
    rw [hmulVec_sumA]
    have hlin : (EuclideanSpace.equiv (Fin d1) ℝ).symm
          (∑ k, (c k ^ 2) • Matrix.mulVec (A k) v.ofLp)
        = ∑ k, (c k ^ 2) •
            ((EuclideanSpace.equiv (Fin d1) ℝ).symm (Matrix.mulVec (A k) v.ofLp)) := by
      rw [map_sum]
      simp only [map_smul]
    rw [hlin]
    calc ‖∑ k, (c k ^ 2) •
          ((EuclideanSpace.equiv (Fin d1) ℝ).symm (Matrix.mulVec (A k) v.ofLp))‖
        ≤ ∑ k, ‖(c k ^ 2) •
            ((EuclideanSpace.equiv (Fin d1) ℝ).symm (Matrix.mulVec (A k) v.ofLp))‖ :=
          norm_sum_le Finset.univ _
      _ = ∑ k, c k ^ 2 *
            ‖(EuclideanSpace.equiv (Fin d1) ℝ).symm (Matrix.mulVec (A k) v.ofLp)‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (c k))]
      _ ≤ ∑ k, c k ^ 2 * (σ ^ 2 * ‖v‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (hAvec k v) (sq_nonneg (c k))
      _ = Sb * (σ ^ 2 * ‖v‖) := by rw [← Finset.sum_mul, ← hSb]
      _ = Cb * ‖v‖ := by rw [hCbeq]; ring
  have hRblk : ∀ (v : EuclideanSpace ℝ (Fin d2)),
      ‖(EuclideanSpace.equiv (Fin d2) ℝ).symm (Matrix.mulVec R v.ofLp)‖ ≤ Cb * ‖v‖ := by
    intro v
    rw [hR]
    rw [hmulVec_sumB]
    have hlin : (EuclideanSpace.equiv (Fin d2) ℝ).symm
          (∑ k, (c k ^ 2) • Matrix.mulVec (B k) v.ofLp)
        = ∑ k, (c k ^ 2) •
            ((EuclideanSpace.equiv (Fin d2) ℝ).symm (Matrix.mulVec (B k) v.ofLp)) := by
      rw [map_sum]
      simp only [map_smul]
    rw [hlin]
    calc ‖∑ k, (c k ^ 2) •
          ((EuclideanSpace.equiv (Fin d2) ℝ).symm (Matrix.mulVec (B k) v.ofLp))‖
        ≤ ∑ k, ‖(c k ^ 2) •
            ((EuclideanSpace.equiv (Fin d2) ℝ).symm (Matrix.mulVec (B k) v.ofLp))‖ :=
          norm_sum_le Finset.univ _
      _ = ∑ k, c k ^ 2 *
            ‖(EuclideanSpace.equiv (Fin d2) ℝ).symm (Matrix.mulVec (B k) v.ofLp)‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (c k))]
      _ ≤ ∑ k, c k ^ 2 * (σ ^ 2 * ‖v‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_left (hBvec k v) (sq_nonneg (c k))
      _ = Sb * (σ ^ 2 * ‖v‖) := by rw [← Finset.sum_mul, ← hSb]
      _ = Cb * ‖v‖ := by rw [hCbeq]; ring
  have hsplit2 : ∀ (w : Fin (d1 + d2) → ℝ),
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin (d1 + d2)))‖ ^ 2
        = ‖(WithLp.toLp 2 (fun i => w (finSumFinEquiv (Sum.inl i))) :
              EuclideanSpace ℝ (Fin d1))‖ ^ 2
          + ‖(WithLp.toLp 2 (fun j => w (finSumFinEquiv (Sum.inr j))) :
              EuclideanSpace ℝ (Fin d2))‖ ^ 2 := by
    intro w
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rw [← Fintype.sum_equiv (finSumFinEquiv (m := d1) (n := d2))
          (fun s : Sum (Fin d1) (Fin d2) => ‖w (finSumFinEquiv s)‖ ^ 2)
          (fun i : Fin (d1 + d2) => ‖w i‖ ^ 2) (fun s => rfl),
        Fintype.sum_sum_type]
  have hinl_inr : ∀ (i : Fin d1) (y : Fin d2),
      G (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr y)) = 0 := by
    intro i y
    simp [hG]
  have hinr_inl : ∀ (i : Fin d2) (y : Fin d1),
      G (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl y)) = 0 := by
    intro i y
    simp [hG]
  have hGA : ∀ (i : Fin d1) (x : Fin (d1 + d2) → ℝ),
      (G.mulVec x) (finSumFinEquiv (Sum.inl i))
        = (Matrix.mulVec L (fun y => x (finSumFinEquiv (Sum.inl y)))) i := by
    intro i x
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fintype.sum_equiv (finSumFinEquiv (m := d1) (n := d2))
          (fun s : Sum (Fin d1) (Fin d2) =>
            G (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv s) * x (finSumFinEquiv s))
          (fun z : Fin (d1 + d2) => G (finSumFinEquiv (Sum.inl i)) z * x z) (fun s => rfl)]
    rw [Fintype.sum_sum_type]
    rw [show (∑ y : Fin d2, G (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr y)) *
          x (finSumFinEquiv (Sum.inr y))) = 0 from by
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [hinl_inr i y, zero_mul]]
    rw [add_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hGL i y]
  have hGB : ∀ (i : Fin d2) (x : Fin (d1 + d2) → ℝ),
      (G.mulVec x) (finSumFinEquiv (Sum.inr i))
        = (Matrix.mulVec R (fun y => x (finSumFinEquiv (Sum.inr y)))) i := by
    intro i x
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fintype.sum_equiv (finSumFinEquiv (m := d1) (n := d2))
          (fun s : Sum (Fin d1) (Fin d2) =>
            G (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv s) * x (finSumFinEquiv s))
          (fun z : Fin (d1 + d2) => G (finSumFinEquiv (Sum.inr i)) z * x z) (fun s => rfl)]
    rw [Fintype.sum_sum_type]
    rw [show (∑ y : Fin d1, G (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl y)) *
          x (finSumFinEquiv (Sum.inl y))) = 0 from by
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [hinr_inl i y, zero_mul]]
    rw [zero_add]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hGR i y]
  have hmain : ‖G‖ ≤ Cb := by
    set M : EuclideanSpace ℝ (Fin (d1 + d2)) →L[ℝ] EuclideanSpace ℝ (Fin (d1 + d2)) :=
      (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) G with hM
    have hMn : ‖G‖ = ‖M‖ := by
      rw [hM]
      exact Matrix.l2_opNorm_def G
    rw [hMn]
    refine ContinuousLinearMap.opNorm_le_bound M hCbnn ?_
    intro x
    have happ : M x = WithLp.toLp 2 (G.mulVec x.ofLp) := by
      rw [hM]
      show (Matrix.toEuclideanLin G) x = WithLp.toLp 2 (G.mulVec x.ofLp)
      rw [Matrix.toEuclideanLin_apply]
    rw [happ]
    set fa : Fin d1 → ℝ := fun i => x.ofLp (finSumFinEquiv (Sum.inl i)) with hfa
    set fb : Fin d2 → ℝ := fun j => x.ofLp (finSumFinEquiv (Sum.inr j)) with hfb
    have hx : ‖x‖ ^ 2
        = ‖(WithLp.toLp 2 fa : EuclideanSpace ℝ (Fin d1))‖ ^ 2
          + ‖(WithLp.toLp 2 fb : EuclideanSpace ℝ (Fin d2))‖ ^ 2 := by
      have h := hsplit2 x.ofLp
      rw [WithLp.toLp_ofLp, ← hfa, ← hfb] at h
      exact h
    have hY : ‖(WithLp.toLp 2 (G.mulVec x.ofLp) : EuclideanSpace ℝ (Fin (d1 + d2)))‖ ^ 2
        = ‖(WithLp.toLp 2 (Matrix.mulVec L fa) : EuclideanSpace ℝ (Fin d1))‖ ^ 2
          + ‖(WithLp.toLp 2 (Matrix.mulVec R fb) : EuclideanSpace ℝ (Fin d2))‖ ^ 2 := by
      have h := hsplit2 (G.mulVec x.ofLp)
      have k1 : (fun i => (G.mulVec x.ofLp) (finSumFinEquiv (Sum.inl i))) = Matrix.mulVec L fa := by
        funext i
        rw [hGA i x.ofLp, ← hfa]
      have k2 : (fun j => (G.mulVec x.ofLp) (finSumFinEquiv (Sum.inr j))) = Matrix.mulVec R fb := by
        funext j
        rw [hGB j x.ofLp, ← hfb]
      rw [k1, k2] at h
      exact h
    have h1 : ‖(WithLp.toLp 2 (Matrix.mulVec L fa) : EuclideanSpace ℝ (Fin d1))‖
        ≤ Cb * ‖(WithLp.toLp 2 fa : EuclideanSpace ℝ (Fin d1))‖ := by
      have h := hLblk (WithLp.toLp 2 fa : EuclideanSpace ℝ (Fin d1))
      simpa only [WithLp.ofLp_toLp] using h
    have h2 : ‖(WithLp.toLp 2 (Matrix.mulVec R fb) : EuclideanSpace ℝ (Fin d2))‖
        ≤ Cb * ‖(WithLp.toLp 2 fb : EuclideanSpace ℝ (Fin d2))‖ := by
      have h := hRblk (WithLp.toLp 2 fb : EuclideanSpace ℝ (Fin d2))
      simpa only [WithLp.ofLp_toLp] using h
    have h1' : ‖(WithLp.toLp 2 (Matrix.mulVec L fa) : EuclideanSpace ℝ (Fin d1))‖ ^ 2
        ≤ (Cb * ‖(WithLp.toLp 2 fa : EuclideanSpace ℝ (Fin d1))‖) ^ 2 := by
      have h := mul_self_le_mul_self
        (norm_nonneg (WithLp.toLp 2 (Matrix.mulVec L fa) : EuclideanSpace ℝ (Fin d1))) h1
      simpa only [pow_two] using h
    have h2' : ‖(WithLp.toLp 2 (Matrix.mulVec R fb) : EuclideanSpace ℝ (Fin d2))‖ ^ 2
        ≤ (Cb * ‖(WithLp.toLp 2 fb : EuclideanSpace ℝ (Fin d2))‖) ^ 2 := by
      have h := mul_self_le_mul_self
        (norm_nonneg (WithLp.toLp 2 (Matrix.mulVec R fb) : EuclideanSpace ℝ (Fin d2))) h2
      simpa only [pow_two] using h
    have hsq : ‖(WithLp.toLp 2 (G.mulVec x.ofLp) : EuclideanSpace ℝ (Fin (d1 + d2)))‖ ^ 2
        ≤ (Cb * ‖x‖) ^ 2 := by
      have hexp : (Cb * ‖x‖) ^ 2
          = Cb ^ 2 * (‖(WithLp.toLp 2 fa : EuclideanSpace ℝ (Fin d1))‖ ^ 2
              + ‖(WithLp.toLp 2 fb : EuclideanSpace ℝ (Fin d2))‖ ^ 2) := by
        rw [mul_pow, hx]
      rw [hexp, hY]
      nlinarith [h1', h2']
    have hb : 0 ≤ Cb * ‖x‖ := mul_nonneg hCbnn (norm_nonneg x)
    have hfin := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (G.mulVec x.ofLp) :
      EuclideanSpace ℝ (Fin (d1 + d2)))), Real.sqrt_sq hb] at hfin
  rw [wobMatOpNorm, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
  exact hmain
  /- @proof-region region.target-node.session.61122d3cf3889162 end -/

end Statlib.Imported
end

