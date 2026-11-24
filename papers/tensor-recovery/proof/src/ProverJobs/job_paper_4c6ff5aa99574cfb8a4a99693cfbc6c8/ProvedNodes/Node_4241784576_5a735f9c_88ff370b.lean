import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2914098575_3a47d45b_6cfa7b73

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
theorem statopia_math_node_4241784576_5a735f9c : ∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
    (Omega : Type*) [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (c : Fin m → ℝ) (sigma : ℝ) (hsigma : 0 < sigma)
    (Z : Fin m → Omega → Fin d1 → Fin d2 → ℝ)
    (hZmeas : ∀ i, Measurable (Z i))
    (hZgramL : ∀ i, Integrable (fun omega => wobMatMulTranspose (Z i omega) (Z i omega)) mu)
    (hZgramR : ∀ i, Integrable (fun omega => wobMatTransposeMul (Z i omega) (Z i omega)) mu)
    (hZsecond : ∀ i,
      max (wobMatOpNorm (∫ omega, wobMatMulTranspose (Z i omega) (Z i omega) ∂mu))
        (wobMatOpNorm (∫ omega, wobMatTransposeMul (Z i omega) (Z i omega) ∂mu))
        ≤ sigma ^ 2),
    let X : Fin m → Omega → (Sum (Fin d1) (Fin d2)) → (Sum (Fin d1) (Fin d2)) → ℝ :=
      fun i omega s t =>
        match s, t with
        | Sum.inl a, Sum.inr b => c i * Z i omega a b
        | Sum.inr b, Sum.inl a => c i * Z i omega a b
        | _, _ => 0
    sSup {r : ℝ | ∃ u : (Sum (Fin d1) (Fin d2)) → ℝ, u ≠ 0 ∧
        r = (∑ s, (∑ t, (∑ i, ∫ omega, (∑ k, X i omega s k * X i omega k t) ∂mu) * u t) * u s)
            / (∑ s, u s * u s)}
      ≤ (sigma * wobCoeffL2 c) ^ 2 := by
  /- @proof-region region.target-node.session.7f8f59f72de5f3ba begin -/
  intro d1 d2 m hd1 hd2 hm Omega iOmega mu iMu c sigma hsigma Z hZmeas hZgramL hZgramR hZsecond X
  have hX_LL : ∀ (i : Fin m) (ω : Omega) (a a' : Fin d1), X i ω (Sum.inl a) (Sum.inl a') = 0 := by
    intro i ω a a'
    simp [X]
  have hX_RR : ∀ (i : Fin m) (ω : Omega) (b b' : Fin d2), X i ω (Sum.inr b) (Sum.inr b') = 0 := by
    intro i ω b b'
    simp [X]
  have hX_LR : ∀ (i : Fin m) (ω : Omega) (a : Fin d1) (b : Fin d2),
      X i ω (Sum.inl a) (Sum.inr b) = c i * Z i ω a b := by
    intro i ω a b
    simp [X]
  have hX_RL : ∀ (i : Fin m) (ω : Omega) (b : Fin d2) (a : Fin d1),
      X i ω (Sum.inr b) (Sum.inl a) = c i * Z i ω a b := by
    intro i ω b a
    simp [X]
  have hsq_LL : ∀ (i : Fin m) (ω : Omega) (a a' : Fin d1),
      (∑ r, X i ω (Sum.inl a) r * X i ω r (Sum.inl a'))
        = c i ^ 2 * wobMatMulTranspose (Z i ω) (Z i ω) a a' := by
    intro i ω a a'
    rw [Fintype.sum_sum_type]
    simp only [hX_LL, hX_LR, hX_RL, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
      wobMatMulTranspose, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  have hsq_RR : ∀ (i : Fin m) (ω : Omega) (b b' : Fin d2),
      (∑ r, X i ω (Sum.inr b) r * X i ω r (Sum.inr b'))
        = c i ^ 2 * wobMatTransposeMul (Z i ω) (Z i ω) b b' := by
    intro i ω b b'
    rw [Fintype.sum_sum_type]
    simp only [hX_RR, hX_LR, hX_RL, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      wobMatTransposeMul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  have hsq_LR : ∀ (i : Fin m) (ω : Omega) (a : Fin d1) (b : Fin d2),
      (∑ r, X i ω (Sum.inl a) r * X i ω r (Sum.inr b)) = 0 := by
    intro i ω a b
    rw [Fintype.sum_sum_type]
    simp only [hX_LL, hX_RR, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hsq_RL : ∀ (i : Fin m) (ω : Omega) (b : Fin d2) (a : Fin d1),
      (∑ r, X i ω (Sum.inr b) r * X i ω r (Sum.inl a)) = 0 := by
    intro i ω b a
    rw [Fintype.sum_sum_type]
    simp only [hX_RR, hX_LL, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hLint : ∀ (i : Fin m) (a a' : Fin d1),
      Integrable (fun ω => wobMatMulTranspose (Z i ω) (Z i ω) a a') mu := by
    intro i a a'
    exact MeasureTheory.integrable_pi_iff.mp (MeasureTheory.integrable_pi_iff.mp (hZgramL i) a) a'
  have hRint : ∀ (i : Fin m) (b b' : Fin d2),
      Integrable (fun ω => wobMatTransposeMul (Z i ω) (Z i ω) b b') mu := by
    intro i b b'
    exact MeasureTheory.integrable_pi_iff.mp (MeasureTheory.integrable_pi_iff.mp (hZgramR i) b) b'
  have hentryL : ∀ (i : Fin m) (a a' : Fin d1),
      (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂mu) a a'
        = ∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) a a' ∂mu := by
    intro i a a'
    have hb : ∀ g : Fin d1 → Fin d1 → ℝ, ‖g a a'‖ ≤ (1 : ℝ) * ‖g‖ := by
      intro g
      have h1 : ‖g a‖ ≤ ‖g‖ := norm_le_pi_norm g a
      have h2 : ‖g a a'‖ ≤ ‖g a‖ := norm_le_pi_norm (g a) a'
      rw [one_mul]
      exact le_trans h2 h1
    let LM : (Fin d1 → Fin d1 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun g => g a a'
        map_add' := fun g h => rfl
        map_smul' := fun r g => rfl }
    let L : (Fin d1 → Fin d1 → ℝ) →L[ℝ] ℝ := LM.mkContinuous 1 hb
    have h := ContinuousLinearMap.integral_comp_comm L (hZgramL i)
    have h1 : ∀ ω : Omega, L (wobMatMulTranspose (Z i ω) (Z i ω))
        = wobMatMulTranspose (Z i ω) (Z i ω) a a' := fun ω => rfl
    have h2 : L (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂mu)
        = (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂mu) a a' := rfl
    simp only [h1, h2] at h
    exact h.symm
  have hentryR : ∀ (i : Fin m) (b b' : Fin d2),
      (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂mu) b b'
        = ∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) b b' ∂mu := by
    intro i b b'
    have hb : ∀ g : Fin d2 → Fin d2 → ℝ, ‖g b b'‖ ≤ (1 : ℝ) * ‖g‖ := by
      intro g
      have h1 : ‖g b‖ ≤ ‖g‖ := norm_le_pi_norm g b
      have h2 : ‖g b b'‖ ≤ ‖g b‖ := norm_le_pi_norm (g b) b'
      rw [one_mul]
      exact le_trans h2 h1
    let LM : (Fin d2 → Fin d2 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun g => g b b'
        map_add' := fun g h => rfl
        map_smul' := fun r g => rfl }
    let L : (Fin d2 → Fin d2 → ℝ) →L[ℝ] ℝ := LM.mkContinuous 1 hb
    have h := ContinuousLinearMap.integral_comp_comm L (hZgramR i)
    have h1 : ∀ ω : Omega, L (wobMatTransposeMul (Z i ω) (Z i ω))
        = wobMatTransposeMul (Z i ω) (Z i ω) b b' := fun ω => rfl
    have h2 : L (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂mu)
        = (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂mu) b b' := rfl
    simp only [h1, h2] at h
    exact h.symm
  set S : (Sum (Fin d1) (Fin d2)) → (Sum (Fin d1) (Fin d2)) → ℝ :=
    fun s t => ∑ i, ∫ omega, (∑ r, X i omega s r * X i omega r t) ∂mu with hS
  let gramL : Fin m → Fin d1 → Fin d1 → ℝ :=
    fun i => ∫ omega, wobMatMulTranspose (Z i omega) (Z i omega) ∂mu
  let gramR : Fin m → Fin d2 → Fin d2 → ℝ :=
    fun i => ∫ omega, wobMatTransposeMul (Z i omega) (Z i omega) ∂mu
  let PL : Matrix (Fin d1) (Fin d1) ℝ := ∑ i, c i ^ 2 • (gramL i : Matrix (Fin d1) (Fin d1) ℝ)
  let PR : Matrix (Fin d2) (Fin d2) ℝ := ∑ i, c i ^ 2 • (gramR i : Matrix (Fin d2) (Fin d2) ℝ)
  have hPLentry : ∀ a a' : Fin d1, PL a a' = ∑ i, c i ^ 2 * gramL i a a' := by
    intro a a'
    have hPL : PL = ∑ i, c i ^ 2 • (gramL i : Matrix (Fin d1) (Fin d1) ℝ) := rfl
    rw [hPL, Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [Matrix.smul_apply, smul_eq_mul])
  have hPREntry : ∀ b b' : Fin d2, PR b b' = ∑ i, c i ^ 2 * gramR i b b' := by
    intro b b'
    have hPR : PR = ∑ i, c i ^ 2 • (gramR i : Matrix (Fin d2) (Fin d2) ℝ) := rfl
    rw [hPR, Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [Matrix.smul_apply, smul_eq_mul])
  have hI_LL : ∀ (i : Fin m) (a a' : Fin d1),
      (∫ omega, (∑ r, X i omega (Sum.inl a) r * X i omega r (Sum.inl a')) ∂mu)
        = c i ^ 2 * (∫ omega, wobMatMulTranspose (Z i omega) (Z i omega) ∂mu) a a' := by
    intro i a a'
    rw [show (fun omega => (∑ r, X i omega (Sum.inl a) r * X i omega r (Sum.inl a')))
        = fun omega => c i ^ 2 * wobMatMulTranspose (Z i omega) (Z i omega) a a' from
      funext (fun omega => hsq_LL i omega a a')]
    rw [integral_const_mul_of_integrable (hLint i a a')]
    rw [hentryL i a a']
  have hI_RR : ∀ (i : Fin m) (b b' : Fin d2),
      (∫ omega, (∑ r, X i omega (Sum.inr b) r * X i omega r (Sum.inr b')) ∂mu)
        = c i ^ 2 * (∫ omega, wobMatTransposeMul (Z i omega) (Z i omega) ∂mu) b b' := by
    intro i b b'
    rw [show (fun omega => (∑ r, X i omega (Sum.inr b) r * X i omega r (Sum.inr b')))
        = fun omega => c i ^ 2 * wobMatTransposeMul (Z i omega) (Z i omega) b b' from
      funext (fun omega => hsq_RR i omega b b')]
    rw [integral_const_mul_of_integrable (hRint i b b')]
    rw [hentryR i b b']
  have hS_LL : ∀ a a' : Fin d1, S (Sum.inl a) (Sum.inl a') = PL a a' := by
    intro a a'
    rw [hS, hPLentry a a']
    exact Finset.sum_congr rfl (fun i _ => hI_LL i a a')
  have hS_RR : ∀ b b' : Fin d2, S (Sum.inr b) (Sum.inr b') = PR b b' := by
    intro b b'
    rw [hS, hPREntry b b']
    exact Finset.sum_congr rfl (fun i _ => hI_RR i b b')
  have hS_LR : ∀ (a : Fin d1) (b : Fin d2), S (Sum.inl a) (Sum.inr b) = 0 := by
    intro a b
    rw [hS]
    simp only [hsq_LR, integral_zero, Finset.sum_const_zero]
  have hS_RL : ∀ (b : Fin d2) (a : Fin d1), S (Sum.inr b) (Sum.inl a) = 0 := by
    intro b a
    rw [hS]
    simp only [hsq_RL, integral_zero, Finset.sum_const_zero]

  have hray : ∀ (n : ℕ) (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ),
      (∑ a, (∑ a', T a a' * v a') * v a) ≤ wobMatOpNorm T * ∑ a, v a ^ 2 := by
    intro n T v
    have hcs : (∑ a, (∑ a', T a a' * v a') * v a)
        ≤ Real.sqrt (∑ a, (∑ a', T a a' * v a') ^ 2) * Real.sqrt (∑ a, v a ^ 2) := by
      have h2 : (∑ a, (∑ a', T a a' * v a') * v a) ^ 2
          ≤ (∑ a, (∑ a', T a a' * v a') ^ 2) * (∑ a, v a ^ 2) := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun a => ∑ a', T a a' * v a') v
      have hA : (0 : ℝ) ≤ ∑ a, (∑ a', T a a' * v a') ^ 2 :=
        Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have h3 : Real.sqrt ((∑ a, (∑ a', T a a' * v a') * v a) ^ 2)
          ≤ Real.sqrt ((∑ a, (∑ a', T a a' * v a') ^ 2) * (∑ a, v a ^ 2)) :=
        Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hA] at h3
      exact le_trans (le_abs_self _) h3
    have hnv : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ a, v a ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hnw : ‖(WithLp.toLp 2 (fun a => ∑ a', T a a' * v a') : EuclideanSpace ℝ (Fin n))‖ ^ 2
        = ∑ a, (∑ a', T a a' * v a') ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hop : ‖(WithLp.toLp 2 (fun a => ∑ a', T a a' * v a') : EuclideanSpace ℝ (Fin n))‖
        ≤ wobMatOpNorm T * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
      have h := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le (T : Matrix (Fin n) (Fin n) ℝ)
        (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))
      have hmv : Matrix.mulVec (T : Matrix (Fin n) (Fin n) ℝ) v = fun a => ∑ a', T a a' * v a' := rfl
      rw [Matrix.toEuclideanLin_apply_piLp_toLp, hmv] at h
      exact h
    have hsqr : Real.sqrt (∑ a, (∑ a', T a a' * v a') ^ 2) * Real.sqrt (∑ a, v a ^ 2)
        = ‖(WithLp.toLp 2 (fun a => ∑ a', T a a' * v a') : EuclideanSpace ℝ (Fin n))‖
          * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
      rw [← hnw, ← hnv, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hprod : ‖(WithLp.toLp 2 (fun a => ∑ a', T a a' * v a') : EuclideanSpace ℝ (Fin n))‖
        * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤ wobMatOpNorm T * ∑ a, v a ^ 2 := by
      have h1 : ‖(WithLp.toLp 2 (fun a => ∑ a', T a a' * v a') : EuclideanSpace ℝ (Fin n))‖
          * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖
          ≤ (wobMatOpNorm T * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖)
            * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ :=
        mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      have h2 : (wobMatOpNorm T * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖)
          * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ = wobMatOpNorm T * ∑ a, v a ^ 2 := by
        rw [mul_assoc, ← hnv]
        ring
      rw [h2] at h1
      exact h1
    exact le_trans hcs (le_trans (le_of_eq hsqr) hprod)
  have hquadL : ∀ x : Fin d1 → ℝ,
      (∑ a, (∑ a', PL a a' * x a') * x a)
        ≤ (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ a, x a * x a) := by
    intro x
    have hexp : (∑ a, (∑ a', PL a a' * x a') * x a)
        = ∑ i, c i ^ 2 * (∑ a, (∑ a', gramL i a a' * x a') * x a) := by
      have step3 : (∑ a, (∑ a', PL a a' * x a') * x a)
          = ∑ a, ∑ a', ∑ i, c i ^ 2 * (gramL i a a' * (x a' * x a)) := by
        simp only [hPLentry, Finset.sum_mul, mul_assoc]
      have step2 : (∑ a, ∑ a', ∑ i, c i ^ 2 * (gramL i a a' * (x a' * x a)))
          = ∑ i, ∑ a, ∑ a', c i ^ 2 * (gramL i a a' * (x a' * x a)) := by
        refine Eq.trans (b := ∑ a, ∑ i, ∑ a', c i ^ 2 * (gramL i a a' * (x a' * x a))) ?_ ?_
        · exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        · exact Finset.sum_comm
      have step1 : (∑ i, ∑ a, ∑ a', c i ^ 2 * (gramL i a a' * (x a' * x a)))
          = ∑ i, c i ^ 2 * (∑ a, (∑ a', gramL i a a' * x a') * x a) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [step3, step2, step1]
    rw [hexp]
    have hb1 : ∀ i : Fin m,
        c i ^ 2 * (∑ a, (∑ a', gramL i a a' * x a') * x a)
          ≤ c i ^ 2 * (wobMatOpNorm (gramL i) * ∑ a, x a ^ 2) :=
      fun i => mul_le_mul_of_nonneg_left (hray d1 (gramL i) x) (sq_nonneg (c i))
    have hb2 : ∀ i : Fin m,
        c i ^ 2 * (wobMatOpNorm (gramL i) * ∑ a, x a ^ 2)
          ≤ c i ^ 2 * (sigma ^ 2 * ∑ a, x a ^ 2) :=
      fun i => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (hZsecond i))
          (Finset.sum_nonneg (fun a _ => sq_nonneg _)))
        (sq_nonneg (c i))
    refine le_trans (le_trans (Finset.sum_le_sum (fun i _ => hb1 i))
      (Finset.sum_le_sum (fun i _ => hb2 i))) ?_
    rw [← Finset.sum_mul]
    refine le_of_eq ?_
    rw [show (∑ i, c i ^ 2) * (sigma ^ 2 * ∑ a, x a ^ 2)
        = (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ a, x a ^ 2) from by ring]
    simp only [pow_two]
  have hquadR : ∀ y : Fin d2 → ℝ,
      (∑ b, (∑ b', PR b b' * y b') * y b)
        ≤ (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ b, y b * y b) := by
    intro y
    have hexp : (∑ b, (∑ b', PR b b' * y b') * y b)
        = ∑ i, c i ^ 2 * (∑ b, (∑ b', gramR i b b' * y b') * y b) := by
      have step3 : (∑ b, (∑ b', PR b b' * y b') * y b)
          = ∑ b, ∑ b', ∑ i, c i ^ 2 * (gramR i b b' * (y b' * y b)) := by
        simp only [hPREntry, Finset.sum_mul, mul_assoc]
      have step2 : (∑ b, ∑ b', ∑ i, c i ^ 2 * (gramR i b b' * (y b' * y b)))
          = ∑ i, ∑ b, ∑ b', c i ^ 2 * (gramR i b b' * (y b' * y b)) := by
        refine Eq.trans (b := ∑ b, ∑ i, ∑ b', c i ^ 2 * (gramR i b b' * (y b' * y b))) ?_ ?_
        · refine Finset.sum_congr rfl (fun b _ => ?_)
          exact Finset.sum_comm
        · exact Finset.sum_comm
      have step1 : (∑ i, ∑ b, ∑ b', c i ^ 2 * (gramR i b b' * (y b' * y b)))
          = ∑ i, c i ^ 2 * (∑ b, (∑ b', gramR i b b' * y b') * y b) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [step3, step2, step1]
    rw [hexp]
    have hb1 : ∀ i : Fin m,
        c i ^ 2 * (∑ b, (∑ b', gramR i b b' * y b') * y b)
          ≤ c i ^ 2 * (wobMatOpNorm (gramR i) * ∑ b, y b ^ 2) :=
      fun i => mul_le_mul_of_nonneg_left (hray d2 (gramR i) y) (sq_nonneg (c i))
    have hb2 : ∀ i : Fin m,
        c i ^ 2 * (wobMatOpNorm (gramR i) * ∑ b, y b ^ 2)
          ≤ c i ^ 2 * (sigma ^ 2 * ∑ b, y b ^ 2) :=
      fun i => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (hZsecond i))
          (Finset.sum_nonneg (fun b _ => sq_nonneg _)))
        (sq_nonneg (c i))
    refine le_trans (le_trans (Finset.sum_le_sum (fun i _ => hb1 i))
      (Finset.sum_le_sum (fun i _ => hb2 i))) ?_
    rw [← Finset.sum_mul]
    refine le_of_eq ?_
    rw [show (∑ i, c i ^ 2) * (sigma ^ 2 * ∑ b, y b ^ 2)
        = (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ b, y b ^ 2) from by ring]
    simp only [pow_two]
  have hQform : ∀ u : (Sum (Fin d1) (Fin d2)) → ℝ,
      (∑ s, (∑ t, S s t * u t) * u s) ≤ (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ s, u s * u s) := by
    intro u
    have hLL : (∑ a, (∑ a', PL a a' * u (Sum.inl a')) * u (Sum.inl a))
        ≤ (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ a, u (Sum.inl a) * u (Sum.inl a)) :=
      hquadL (fun a => u (Sum.inl a))
    have hRR : (∑ b, (∑ b', PR b b' * u (Sum.inr b')) * u (Sum.inr b))
        ≤ (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ b, u (Sum.inr b) * u (Sum.inr b)) :=
      hquadR (fun b => u (Sum.inr b))
    have hsplit : (∑ s, (∑ t, S s t * u t) * u s)
        = (∑ a, (∑ a', PL a a' * u (Sum.inl a')) * u (Sum.inl a))
          + (∑ b, (∑ b', PR b b' * u (Sum.inr b')) * u (Sum.inr b)) := by
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_sum_type, hS_LL, hS_RR, hS_LR, hS_RL, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
    have hRHS : (∑ s, u s * u s)
        = (∑ a, u (Sum.inl a) * u (Sum.inl a)) + (∑ b, u (Sum.inr b) * u (Sum.inr b)) := by
      rw [Fintype.sum_sum_type]
    rw [hsplit, hRHS]
    have hcomb : (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ a, u (Sum.inl a) * u (Sum.inl a))
        + (sigma ^ 2 * ∑ i, c i ^ 2) * (∑ b, u (Sum.inr b) * u (Sum.inr b))
        = (sigma ^ 2 * ∑ i, c i ^ 2)
            * ((∑ a, u (Sum.inl a) * u (Sum.inl a)) + (∑ b, u (Sum.inr b) * u (Sum.inr b))) := by
      ring
    rw [← hcomb]
    exact add_le_add hLL hRR
  have hAle : (sigma * wobCoeffL2 c) ^ 2 = sigma ^ 2 * ∑ i, c i ^ 2 := by
    rw [wobCoeffL2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (c i)))]
  rw [hAle]
  have hnn : (0 : ℝ) ≤ sigma ^ 2 * ∑ i, c i ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  refine Real.sSup_le (fun r hr => ?_) hnn
  obtain ⟨u, hu, rfl⟩ := hr
  have hpos : 0 < ∑ s, u s * u s := by
    have hne : ∃ s, u s ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (funext h)
    obtain ⟨s0, hs0⟩ := hne
    refine lt_of_lt_of_le (mul_self_pos.mpr hs0) ?_
    exact Finset.single_le_sum (f := fun s => u s * u s) (fun s _ => mul_self_nonneg _)
      (Finset.mem_univ s0)
  exact (div_le_iff₀ hpos).mpr (hQform u)
  /- @proof-region region.target-node.session.7f8f59f72de5f3ba end -/

end Statlib.Imported
end

