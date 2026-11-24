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
theorem statopia_math_node_2914098575_3a47d45b : ∀ (d1 d2 : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (A : Fin d1 → Fin d2 → ℝ),
    
    (∀ u v : Sum (Fin d1) (Fin d2) → ℝ,
        (∑ s : Sum (Fin d1) (Fin d2),
            (Sum.elim
                (fun a : Fin d1 => ∑ b : Fin d2, A a b * u (Sum.inr b))
                (fun b : Fin d2 => ∑ a : Fin d1, A a b * u (Sum.inl a)) s) * v s)
          = ∑ s : Sum (Fin d1) (Fin d2),
              u s * (Sum.elim
                (fun a : Fin d1 => ∑ b : Fin d2, A a b * v (Sum.inr b))
                (fun b : Fin d2 => ∑ a : Fin d1, A a b * v (Sum.inl a)) s)) ∧
    
    (∀ (A' : Fin d1 → Fin d2 → ℝ) (u : Sum (Fin d1) (Fin d2) → ℝ)
        (s : Sum (Fin d1) (Fin d2)),
        (Sum.elim
            (fun a : Fin d1 => ∑ b : Fin d2, (A a b + A' a b) * u (Sum.inr b))
            (fun b : Fin d2 => ∑ a : Fin d1, (A a b + A' a b) * u (Sum.inl a)) s)
          = (Sum.elim
                (fun a : Fin d1 => ∑ b : Fin d2, A a b * u (Sum.inr b))
                (fun b : Fin d2 => ∑ a : Fin d1, A a b * u (Sum.inl a)) s)
            + (Sum.elim
                (fun a : Fin d1 => ∑ b : Fin d2, A' a b * u (Sum.inr b))
                (fun b : Fin d2 => ∑ a : Fin d1, A' a b * u (Sum.inl a)) s)) ∧
    
    (∀ (t : ℝ) (u : Sum (Fin d1) (Fin d2) → ℝ) (s : Sum (Fin d1) (Fin d2)),
        (Sum.elim
            (fun a : Fin d1 => ∑ b : Fin d2, t * A a b * u (Sum.inr b))
            (fun b : Fin d2 => ∑ a : Fin d1, t * A a b * u (Sum.inl a)) s)
          = t * (Sum.elim
                (fun a : Fin d1 => ∑ b : Fin d2, A a b * u (Sum.inr b))
                (fun b : Fin d2 => ∑ a : Fin d1, A a b * u (Sum.inl a)) s)) ∧
    
    (∀ (u : Sum (Fin d1) (Fin d2) → ℝ) (s : Sum (Fin d1) (Fin d2)),
        (Sum.elim
            (fun a : Fin d1 => ∑ b : Fin d2, A a b *
                (Sum.elim
                  (fun a' : Fin d1 => ∑ b' : Fin d2, A a' b' * u (Sum.inr b'))
                  (fun b' : Fin d2 => ∑ a' : Fin d1, A a' b' * u (Sum.inl a'))
                  (Sum.inr b)))
            (fun b : Fin d2 => ∑ a : Fin d1, A a b *
                (Sum.elim
                  (fun a' : Fin d1 => ∑ b' : Fin d2, A a' b' * u (Sum.inr b'))
                  (fun b' : Fin d2 => ∑ a' : Fin d1, A a' b' * u (Sum.inl a'))
                  (Sum.inl a))) s)
          = Sum.elim
              (fun a : Fin d1 => ∑ a' : Fin d1, wobMatMulTranspose A A a a' * u (Sum.inl a'))
              (fun b : Fin d2 => ∑ b' : Fin d2, wobMatTransposeMul A A b b' * u (Sum.inr b')) s) ∧
    
    (sSup {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
        r = (∑ s : Sum (Fin d1) (Fin d2),
              (Sum.elim
                (fun a : Fin d1 => ∑ b : Fin d2, A a b * u (Sum.inr b))
                (fun b : Fin d2 => ∑ a : Fin d1, A a b * u (Sum.inl a)) s) * u s)
            / (∑ s : Sum (Fin d1) (Fin d2), u s * u s)})
      = wobMatOpNorm A := by
  /- @proof-region region.target-node.session.23d228a06572af3c begin -/
  intro d1 d2 hd1 hd2 A
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [add_comm]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    · conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
  · intro A' u s
    cases s with
    | inl a => simp only [Sum.elim_inl, add_mul, Finset.sum_add_distrib]
    | inr b => simp only [Sum.elim_inr, add_mul, Finset.sum_add_distrib]
  · intro t u s
    cases s with
    | inl a => simp only [Sum.elim_inl, Finset.mul_sum, mul_assoc]
    | inr b => simp only [Sum.elim_inr, Finset.mul_sum, mul_assoc]
  · intro u s
    cases s with
    | inl a =>
      simp only [Sum.elim_inl, Sum.elim_inr, wobMatMulTranspose, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    | inr b =>
      simp only [Sum.elim_inl, Sum.elim_inr, wobMatTransposeMul, Finset.mul_sum, Finset.sum_mul]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a _ => ?_))
      ring
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul]
    have hbd : ∀ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 →
        ((∑ a : Fin d1, ∑ b : Fin d2, (A a b * u (Sum.inr b)) * u (Sum.inl a))
            + (∑ b : Fin d2, ∑ a : Fin d1, (A a b * u (Sum.inl a)) * u (Sum.inr b)))
          / ((∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a)) + ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b))
          ≤ wobMatOpNorm A := by
        intro u hu
        have hX : (∑ b : Fin d2, ∑ a : Fin d1, (A a b * u (Sum.inl a)) * u (Sum.inr b))
            = ∑ a : Fin d1, ∑ b : Fin d2, (A a b * u (Sum.inr b)) * u (Sum.inl a) := by
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
          ring
        rw [hX]
        have h2 : (∑ a : Fin d1, ∑ b : Fin d2, (A a b * u (Sum.inr b)) * u (Sum.inl a))
            + (∑ a : Fin d1, ∑ b : Fin d2, (A a b * u (Sum.inr b)) * u (Sum.inl a))
            = 2 * ∑ a : Fin d1, ∑ b : Fin d2, (A a b * u (Sum.inr b)) * u (Sum.inl a) := by
          ring
        rw [h2]
        have hsplit : (∑ a : Fin d1, ∑ b : Fin d2, (A a b * u (Sum.inr b)) * u (Sum.inl a))
            = ∑ a : Fin d1, u (Sum.inl a) * (∑ b : Fin d2, A a b * u (Sum.inr b)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          ring
        have hDpos : 0 < (∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a)) + ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b) := by
          have hne : ∃ s : Sum (Fin d1) (Fin d2), u s ≠ 0 := by
            have h : ¬ ∀ s, u s = 0 := fun hall => hu (funext hall)
            rw [not_forall] at h
            exact h
          obtain ⟨s, hs⟩ := hne
          have hs2 : 0 < u s * u s := mul_self_pos.mpr hs
          cases s with
          | inl i =>
            have h1 : u (Sum.inl i) * u (Sum.inl i) ≤ ∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a) :=
              Finset.single_le_sum (f := fun a => u (Sum.inl a) * u (Sum.inl a))
                (fun a _ => mul_self_nonneg _) (Finset.mem_univ i)
            have h2 : 0 ≤ ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b) :=
              Finset.sum_nonneg (fun b _ => mul_self_nonneg _)
            linarith
          | inr j =>
            have h2 : u (Sum.inr j) * u (Sum.inr j) ≤ ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b) :=
              Finset.single_le_sum (f := fun b => u (Sum.inr b) * u (Sum.inr b))
                (fun b _ => mul_self_nonneg _) (Finset.mem_univ j)
            have h1 : 0 ≤ ∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a) :=
              Finset.sum_nonneg (fun a _ => mul_self_nonneg _)
            linarith
        have hkey : 2 * (∑ a : Fin d1, u (Sum.inl a) * (∑ b : Fin d2, A a b * u (Sum.inr b)))
            ≤ wobMatOpNorm A * ((∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a)) + ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b)) := by
          let xv : EuclideanSpace ℝ (Fin d1) := WithLp.toLp 2 (fun a => u (Sum.inl a))
          let yv : EuclideanSpace ℝ (Fin d2) := WithLp.toLp 2 (fun b => u (Sum.inr b))
          have hstar1 : star (fun a : Fin d1 => u (Sum.inl a)) = (fun a => u (Sum.inl a)) := by
            funext a
            simp
          have hinner : (∑ a : Fin d1, u (Sum.inl a) * (∑ b : Fin d2, A a b * u (Sum.inr b)))
              = inner ℝ xv ((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) yv) := by
            show (∑ a : Fin d1, u (Sum.inl a) * (∑ b : Fin d2, A a b * u (Sum.inr b)))
              = inner ℝ (WithLp.toLp 2 (fun a : Fin d1 => u (Sum.inl a)))
                  ((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ))
                    (WithLp.toLp 2 (fun b : Fin d2 => u (Sum.inr b))))
            rw [Matrix.toEuclideanLin_apply_piLp_toLp, EuclideanSpace.inner_toLp_toLp, hstar1]
            simp only [dotProduct, Matrix.mulVec]
            exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
          have hnorm : ‖(Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) yv‖
              ≤ wobMatOpNorm A * ‖yv‖ :=
            Statlib.HighDim.MatrixAnalysis.opNorm_vec_le (A : Matrix (Fin d1) (Fin d2) ℝ) yv
          have hnnX : (0 : ℝ) ≤ ∑ i : Fin d1,
              ‖(WithLp.toLp 2 (fun a : Fin d1 => u (Sum.inl a)) : EuclideanSpace ℝ (Fin d1)).ofLp i‖ ^ 2 :=
            Finset.sum_nonneg (fun i _ => sq_nonneg _)
          have hnnY : (0 : ℝ) ≤ ∑ i : Fin d2,
              ‖(WithLp.toLp 2 (fun b : Fin d2 => u (Sum.inr b)) : EuclideanSpace ℝ (Fin d2)).ofLp i‖ ^ 2 :=
            Finset.sum_nonneg (fun i _ => sq_nonneg _)
          have hXnorm : ‖xv‖ ^ 2 = ∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a) := by
            show ‖(WithLp.toLp 2 (fun a : Fin d1 => u (Sum.inl a)) : EuclideanSpace ℝ (Fin d1))‖ ^ 2
              = ∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a)
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnnX]
            exact Finset.sum_congr rfl (fun a _ => by rw [Real.norm_eq_abs, sq_abs, pow_two])
          have hYnorm : ‖yv‖ ^ 2 = ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b) := by
            show ‖(WithLp.toLp 2 (fun b : Fin d2 => u (Sum.inr b)) : EuclideanSpace ℝ (Fin d2))‖ ^ 2
              = ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b)
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnnY]
            exact Finset.sum_congr rfl (fun b _ => by rw [Real.norm_eq_abs, sq_abs, pow_two])
          have hAM : 2 * (‖xv‖ * ‖yv‖) ≤ ‖xv‖ ^ 2 + ‖yv‖ ^ 2 := by
            nlinarith [sq_nonneg (‖xv‖ - ‖yv‖)]
          have hchain : 2 * inner ℝ xv ((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) yv)
              ≤ wobMatOpNorm A * (‖xv‖ ^ 2 + ‖yv‖ ^ 2) := by
            have h1 : inner ℝ xv ((Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) yv)
                ≤ ‖xv‖ * ‖(Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) yv‖ :=
              real_inner_le_norm _ _
            have h2 : ‖xv‖ * ‖(Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) yv‖
                ≤ ‖xv‖ * (wobMatOpNorm A * ‖yv‖) :=
              mul_le_mul_of_nonneg_left hnorm (norm_nonneg xv)
            have h3 : 2 * (‖xv‖ * (wobMatOpNorm A * ‖yv‖))
                ≤ wobMatOpNorm A * (‖xv‖ ^ 2 + ‖yv‖ ^ 2) := by
              have h4 : wobMatOpNorm A * (2 * (‖xv‖ * ‖yv‖))
                  ≤ wobMatOpNorm A * (‖xv‖ ^ 2 + ‖yv‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hAM (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg A)
              calc 2 * (‖xv‖ * (wobMatOpNorm A * ‖yv‖))
                  = wobMatOpNorm A * (2 * (‖xv‖ * ‖yv‖)) := by ring
                _ ≤ wobMatOpNorm A * (‖xv‖ ^ 2 + ‖yv‖ ^ 2) := h4
            linarith [h1, h2, h3]
          rw [hinner, ← hXnorm, ← hYnorm]
          exact hchain
        rw [hsplit, div_le_iff₀ hDpos]
        exact hkey
    have hbdd : BddAbove {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
          r = ((∑ a : Fin d1, ∑ b : Fin d2, (A a b * u (Sum.inr b)) * u (Sum.inl a))
            + (∑ b : Fin d2, ∑ a : Fin d1, (A a b * u (Sum.inl a)) * u (Sum.inr b)))
          / ((∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a)) + ∑ b : Fin d2, u (Sum.inr b) * u (Sum.inr b))} := by
      refine ⟨wobMatOpNorm A, ?_⟩
      rintro r ⟨u, hu, rfl⟩
      exact hbd u hu
    refine le_antisymm ?_ ?_
    · refine csSup_le ?_ ?_
      · refine ⟨_, ⟨Sum.elim (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)), ?_, rfl⟩⟩
        intro h
        have h0 := congrFun h (Sum.inl ⟨0, hd1⟩)
        simp at h0
      · rintro r ⟨u, hu, rfl⟩
        exact hbd u hu
    · have hf : wobMatOpNorm A
          = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A : Matrix (Fin d1) (Fin d2) ℝ)‖ := by
        simp only [wobMatOpNorm, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
      rw [hf, ← ContinuousLinearMap.sSup_sphere_eq_norm
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A : Matrix (Fin d1) (Fin d2) ℝ))]
      refine csSup_le ?_ ?_
      · refine ⟨_, ⟨WithLp.toLp 2 (fun b : Fin d2 => if b = (⟨0, hd2⟩ : Fin d2) then (1 : ℝ) else 0), ?_, rfl⟩⟩
        rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
        have h : (∑ i : Fin d2, ‖(WithLp.toLp 2 (fun b : Fin d2 => if b = (⟨0, hd2⟩ : Fin d2) then (1 : ℝ) else 0) : EuclideanSpace ℝ (Fin d2)).ofLp i‖ ^ 2) = 1 := by
          have hterm : ∀ i : Fin d2,
              ‖(WithLp.toLp 2 (fun b : Fin d2 => if b = (⟨0, hd2⟩ : Fin d2) then (1 : ℝ) else 0) : EuclideanSpace ℝ (Fin d2)).ofLp i‖ ^ 2
                = (if i = (⟨0, hd2⟩ : Fin d2) then (1 : ℝ) else 0) := by
            intro i
            have h1 : (WithLp.toLp 2 (fun b : Fin d2 => if b = (⟨0, hd2⟩ : Fin d2) then (1 : ℝ) else 0) : EuclideanSpace ℝ (Fin d2)).ofLp i
                = (if i = (⟨0, hd2⟩ : Fin d2) then (1 : ℝ) else 0) := rfl
            rw [h1]
            split <;> simp
          rw [Finset.sum_congr rfl (fun i _ => hterm i)]
          rw [Finset.sum_ite_eq']
          simp
        rw [h, Real.sqrt_one]
      · rintro b ⟨y, hy, rfl⟩
        have hy1 : ‖y‖ = 1 := by
          rw [Metric.mem_sphere, dist_zero_right] at hy
          exact hy
        have hynorm : (∑ i : Fin d2, y.ofLp i * y.ofLp i) = 1 := by
          have hnn : (0 : ℝ) ≤ ∑ i : Fin d2, ‖y.ofLp i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
          have h2 : ‖y‖ ^ 2 = ∑ i : Fin d2, ‖y.ofLp i‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnn]
          have h3 : (∑ i : Fin d2, ‖y.ofLp i‖ ^ 2) = 1 := by
            rw [← h2, hy1]
            norm_num
          rw [← h3]
          exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs, pow_two])
        rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
        have hc : ‖(Matrix.toEuclideanLin (A : Matrix (Fin d1) (Fin d2) ℝ)) y‖
            = Real.sqrt (∑ a : Fin d1, (∑ i : Fin d2, A a i * y.ofLp i) ^ 2) := by
          rw [EuclideanSpace.norm_eq]
          congr 1
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs, pow_two]
          simp only [Matrix.mulVec, dotProduct]
          ring
        simp only [hc]
        set fy : Fin d1 → ℝ := fun a => ∑ i : Fin d2, A a i * y.ofLp i with hfydef
        set c : ℝ := Real.sqrt (∑ a : Fin d1, fy a ^ 2) with hcdef
        have hcnonneg : (0 : ℝ) ≤ ∑ a : Fin d1, fy a ^ 2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
        have hcsq : c ^ 2 = ∑ a : Fin d1, fy a ^ 2 := by
          rw [hcdef, Real.sq_sqrt hcnonneg]
        by_cases hzero : (∑ a : Fin d1, fy a ^ 2) = 0
        · have hc0 : c = 0 := by rw [hcdef, hzero, Real.sqrt_zero]
          rw [hc0]
          let w : Sum (Fin d1) (Fin d2) → ℝ := fun s =>
            match s with
            | Sum.inl _ => 0
            | Sum.inr i => y.ofLp i
          refine le_csSup hbdd ⟨w, ?_, ?_⟩
          · intro h
            have h1 : y.ofLp = (0 : Fin d2 → ℝ) := funext (fun i => by
              have h2 := congrFun h (Sum.inr i)
              dsimp only [w] at h2
              exact h2)
            have hsum0 : (∑ i : Fin d2, y.ofLp i * y.ofLp i) = 0 := by
              rw [h1]
              simp
            rw [hynorm] at hsum0
            exact one_ne_zero hsum0
          · dsimp only [w]
            simp [hynorm]
        · have hpos : 0 < ∑ a : Fin d1, fy a ^ 2 := lt_of_le_of_ne hcnonneg (Ne.symm hzero)
          have hcpos : 0 < c := by
            rw [hcdef]
            exact Real.sqrt_pos.mpr hpos
          have hfyval : ∀ x : Fin d1, fy x = ∑ i : Fin d2, A x i * y.ofLp i := fun x => congrFun hfydef x
          let u : Sum (Fin d1) (Fin d2) → ℝ := fun s =>
            match s with
            | Sum.inl a => fy a
            | Sum.inr i => c * y.ofLp i
          have hu_inl : ∀ a : Fin d1, u (Sum.inl a) = fy a := fun a => rfl
          have hu_inr : ∀ i : Fin d2, u (Sum.inr i) = c * y.ofLp i := fun i => rfl
          have hs : (∑ x : Fin d1, fy x * fy x) = c ^ 2 := by
            have h2 : (∑ x : Fin d1, fy x * fy x) = ∑ a : Fin d1, fy a ^ 2 :=
              Finset.sum_congr rfl (fun a _ => (pow_two (fy a)).symm)
            rw [h2, hcsq]
          have hN1 : (∑ x : Fin d1, ∑ i : Fin d2, (A x i * u (Sum.inr i)) * u (Sum.inl x)) = c * c ^ 2 := by
            have hstep : ∀ x : Fin d1,
                (∑ i : Fin d2, (A x i * u (Sum.inr i)) * u (Sum.inl x)) = c * (fy x * fy x) := by
              intro x
              have hterm : ∀ i : Fin d2,
                  (A x i * u (Sum.inr i)) * u (Sum.inl x) = (c * fy x) * (A x i * y.ofLp i) := by
                intro i
                rw [hu_inr i, hu_inl x]
                ring
              rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, ← hfyval x]
              ring
            rw [Finset.sum_congr rfl (fun x _ => hstep x), ← Finset.mul_sum, hs]
          have hX2 : (∑ x : Fin d2, ∑ i : Fin d1, (A i x * u (Sum.inl i)) * u (Sum.inr x))
              = ∑ x : Fin d1, ∑ i : Fin d2, (A x i * u (Sum.inr i)) * u (Sum.inl x) := by
            conv_lhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => ?_))
            ring
          have hD1 : (∑ a : Fin d1, u (Sum.inl a) * u (Sum.inl a)) = c ^ 2 := by
            have hterm : ∀ a : Fin d1, u (Sum.inl a) * u (Sum.inl a) = fy a ^ 2 := by
              intro a
              rw [hu_inl a, pow_two]
            rw [Finset.sum_congr rfl (fun a _ => hterm a), hcsq]
          have hD2 : (∑ i : Fin d2, u (Sum.inr i) * u (Sum.inr i)) = c ^ 2 := by
            have hterm : ∀ i : Fin d2,
                u (Sum.inr i) * u (Sum.inr i) = c ^ 2 * (y.ofLp i * y.ofLp i) := by
              intro i
              rw [hu_inr i]
              ring
            rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, hynorm, mul_one]
          refine le_csSup hbdd ⟨u, ?_, ?_⟩
          · intro h
            have h1 : y.ofLp = (0 : Fin d2 → ℝ) := funext (fun i => by
              have h2 := congrFun h (Sum.inr i)
              dsimp only [u] at h2
              exact (mul_eq_zero.mp h2).resolve_left (ne_of_gt hcpos))
            have h3 : (∑ i : Fin d2, y.ofLp i * y.ofLp i) = 0 := by
              rw [h1]
              simp
            rw [hynorm] at h3
            exact one_ne_zero h3
          · have hden : c ^ 2 + c ^ 2 ≠ 0 := by
              have h2 : (0 : ℝ) < c ^ 2 := pow_pos hcpos 2
              have h3 : (0 : ℝ) < c ^ 2 + c ^ 2 := by linarith
              exact ne_of_gt h3
            rw [hX2, hN1, hD1, hD2, eq_div_iff hden]
            ring
  /- @proof-region region.target-node.session.23d228a06572af3c end -/

end Statlib.Imported
end

