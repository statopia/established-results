import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2914098575_3a47d45b_6cfa7b73
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_4241784576_5a735f9c_88ff370b
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_897016017_c52adb6b_43163e53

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
theorem statopia_math_node_4024384325_30aa46c5 : ∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
    (Omega : Type*) [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    (c : Fin m → ℝ) (hc : c ≠ 0)
    (K sigma : ℝ) (hK : 0 < K) (hsigma : 0 < sigma)
    (Z : Fin m → Omega → Fin d1 → Fin d2 → ℝ)
    (hZmeas : ∀ i, Measurable (Z i))
    (hZindep : iIndepFun (fun i => Z i) mu)
    (hZint : ∀ i, Integrable (Z i) mu)
    (hZ2 : ∀ i, MemLp (Z i) 2 mu)
    (hZcenter : ∀ i, ∫ ω, Z i ω ∂mu = 0)
    (hZpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (Z i ω)) mu ≤ ENNReal.ofReal K)
    (hZgramL : ∀ i, Integrable (fun ω => wobMatMulTranspose (Z i ω) (Z i ω)) mu)
    (hZgramR : ∀ i, Integrable (fun ω => wobMatTransposeMul (Z i ω) (Z i ω)) mu)
    (hZsecond : ∀ i,
      max (wobMatOpNorm (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂mu))
        (wobMatOpNorm (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂mu)) ≤ sigma ^ 2)
    (X : Fin m → Omega → (Sum (Fin d1) (Fin d2)) → (Sum (Fin d1) (Fin d2)) → ℝ)
    (hX : ∀ (i : Fin m) (ω : Omega) (s t : Sum (Fin d1) (Fin d2)),
      X i ω s t = (match s, t with
        | Sum.inl a, Sum.inr b => c i * Z i ω a b
        | Sum.inr b, Sum.inl a => c i * Z i ω a b
        | _, _ => 0)),
    (0 < sigma * wobCoeffL2 c ∧ 0 < K * wobCoeffLinf c) ∧
    (∀ i : Fin m, ∀ᵐ ω ∂mu, ∀ s t : Sum (Fin d1) (Fin d2), X i ω s t = X i ω t s) ∧
    iIndepFun (fun i => X i) mu ∧
    (∀ i : Fin m, ∫ ω, X i ω ∂mu = 0) ∧
    (∀ i : Fin m, Integrable (fun ω =>
      (sSup {r : ℝ | ∃ u : (Sum (Fin d1) (Fin d2)) → ℝ, u ≠ 0 ∧
        r = (∑ s : Sum (Fin d1) (Fin d2),
              (∑ t : Sum (Fin d1) (Fin d2), X i ω s t * u t) * u s)
            / (∑ s : Sum (Fin d1) (Fin d2), u s * u s)}) ^ 2) mu) ∧
    (sSup {r : ℝ | ∃ u : (Sum (Fin d1) (Fin d2)) → ℝ, u ≠ 0 ∧
        r = (∑ s : Sum (Fin d1) (Fin d2),
              (∑ t : Sum (Fin d1) (Fin d2),
                (∑ i : Fin m, ∫ ω,
                  (∑ k : Sum (Fin d1) (Fin d2), X i ω s k * X i ω k t) ∂mu) * u t) * u s)
            / (∑ s : Sum (Fin d1) (Fin d2), u s * u s)}
      ≤ (sigma * wobCoeffL2 c) ^ 2) ∧
    (∀ i : Fin m, wobPsi1Norm (fun ω =>
      sSup {r : ℝ | ∃ u : (Sum (Fin d1) (Fin d2)) → ℝ, u ≠ 0 ∧
        r = (∑ s : Sum (Fin d1) (Fin d2),
              (∑ t : Sum (Fin d1) (Fin d2), X i ω s t * u t) * u s)
            / (∑ s : Sum (Fin d1) (Fin d2), u s * u s)}) mu
      ≤ ENNReal.ofReal (K * wobCoeffLinf c)) := by
  /- @proof-region region.target-node.session.d95294085163d454 begin -/
  intro d1 d2 m hd1 hd2 hm Ω hΩ μ hμ c hc K σ hK hσ Z hZmeas hZindep hZint hZ2 hZcenter hZpsi hZgramL hZgramR hZsecond X hX
  have hXfun : X = (fun i ω s t =>
      match s, t with
      | Sum.inl a, Sum.inr b => c i * Z i ω a b
      | Sum.inr b, Sum.inl a => c i * Z i ω a b
      | _, _ => 0) := by
    funext i ω s t
    exact hX i ω s t
  subst hXfun
  let X : Fin m → Ω → Sum (Fin d1) (Fin d2) → Sum (Fin d1) (Fin d2) → ℝ :=
    fun i ω s t =>
      match s, t with
      | Sum.inl a, Sum.inr b => c i * Z i ω a b
      | Sum.inr b, Sum.inl a => c i * Z i ω a b
      | _, _ => 0
  let opN : (Sum (Fin d1) (Fin d2) → Sum (Fin d1) (Fin d2) → ℝ) → ℝ :=
    fun S => sSup {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
      r = (∑ s, (∑ t, S s t * u t) * u s) / (∑ s, u s * u s)}
  change (0 < σ * wobCoeffL2 c ∧ 0 < K * wobCoeffLinf c) ∧
    (∀ i, ∀ᵐ ω ∂μ, ∀ s t : Sum (Fin d1) (Fin d2), X i ω s t = X i ω t s) ∧
    iIndepFun (fun i => X i) μ ∧
    (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
    (∀ i, Integrable (fun ω => (opN (X i ω)) ^ 2) μ) ∧
    opN (fun s t => ∑ i, ∫ ω, (∑ r, X i ω s r * X i ω r t) ∂μ) ≤ (σ * wobCoeffL2 c) ^ 2 ∧
    (∀ i, wobPsi1Norm (fun ω => opN (X i ω)) μ ≤ ENNReal.ofReal (K * wobCoeffLinf c))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL2 : 0 < wobCoeffL2 c := by
      rw [wobCoeffL2, Real.sqrt_pos]
      have hc' : ∃ i, c i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hc (funext h)
      obtain ⟨i, hi⟩ := hc'
      exact Finset.sum_pos' (fun j _ => sq_nonneg (c j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    exact mul_pos hσ hL2
  · have hU : 0 < wobCoeffLinf c := by
      haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      rw [wobCoeffLinf]
      have hc' : ∃ i, c i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hc (funext h)
      obtain ⟨i, hi⟩ := hc'
      have hbdd : BddAbove (Set.range (fun j : Fin m => |c j|)) :=
        (Set.finite_range (fun j : Fin m => |c j|)).bddAbove
      exact lt_of_lt_of_le (abs_pos.mpr hi) (le_ciSup hbdd i)
    exact mul_pos hK hU
  · intro i
    filter_upwards with ω s t
    cases s <;> cases t <;> simp [X]
  · let g : Fin m → (Fin d1 → Fin d2 → ℝ) →
        (Sum (Fin d1) (Fin d2) → Sum (Fin d1) (Fin d2) → ℝ) :=
      fun i A s t =>
        match s, t with
        | Sum.inl a, Sum.inr b => c i * A a b
        | Sum.inr b, Sum.inl a => c i * A a b
        | _, _ => 0
    have hg : ∀ i, Measurable (g i) := by
      intro i
      apply measurable_pi_iff.2
      intro s
      apply measurable_pi_iff.2
      intro t
      cases s <;> cases t <;> dsimp only [g] <;> measurability
    exact hZindep.comp g hg
  · intro i
    let T : (Fin d1 → Fin d2 → ℝ) →L[ℝ]
        (Sum (Fin d1) (Fin d2) → Sum (Fin d1) (Fin d2) → ℝ) :=
      ContinuousLinearMap.pi (fun s =>
        ContinuousLinearMap.pi (fun t =>
          match s, t with
          | Sum.inl a, Sum.inr b =>
              c i • ((ContinuousLinearMap.proj (φ := fun _ : Fin d2 => ℝ) b).comp
                (ContinuousLinearMap.proj (φ := fun _ : Fin d1 => Fin d2 → ℝ) a))
          | Sum.inr b, Sum.inl a =>
              c i • ((ContinuousLinearMap.proj (φ := fun _ : Fin d2 => ℝ) b).comp
                (ContinuousLinearMap.proj (φ := fun _ : Fin d1 => Fin d2 → ℝ) a))
          | _, _ => 0))
    have hTX : ∀ ω, X i ω = T (Z i ω) := by
      intro ω
      funext s t
      cases s <;> cases t <;>
        simp [X, T, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    calc ∫ ω, X i ω ∂μ = ∫ ω, T (Z i ω) ∂μ := by simp only [hTX]
      _ = T (∫ ω, Z i ω ∂μ) := ContinuousLinearMap.integral_comp_comm T (hZint i)
      _ = T 0 := by rw [hZcenter i]
      _ = 0 := by simp
  · intro i
    have hXop : ∀ ω : Ω, opN (X i ω) = wobMatOpNorm (c i • Z i ω) := by
      intro ω
      have hdep := statopia_math_node_2914098575_3a47d45b d1 d2 hd1 hd2 (c i • Z i ω)
      have hlast := hdep.2.2.2.2
      have hnum : ∀ u : Sum (Fin d1) (Fin d2) → ℝ,
          (∑ s, (∑ t, X i ω s t * u t) * u s) =
            ∑ s, (Sum.elim (fun a : Fin d1 => ∑ b, (c i • Z i ω) a b * u (Sum.inr b))
              (fun b : Fin d2 => ∑ a, (c i • Z i ω) a b * u (Sum.inl a)) s) * u s := by
        intro u
        apply Finset.sum_congr rfl
        intro s _
        cases s with
        | inl a =>
          rw [Fintype.sum_sum_type]
          simp [X, Pi.smul_apply, smul_eq_mul]
        | inr b =>
          rw [Fintype.sum_sum_type]
          simp [X, Pi.smul_apply, smul_eq_mul]
      have hset : {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
            r = (∑ s, (∑ t, X i ω s t * u t) * u s) / (∑ s, u s * u s)} =
          {r : ℝ | ∃ u : Sum (Fin d1) (Fin d2) → ℝ, u ≠ 0 ∧
            r = (∑ s, (Sum.elim (fun a : Fin d1 => ∑ b, (c i • Z i ω) a b * u (Sum.inr b))
              (fun b : Fin d2 => ∑ a, (c i • Z i ω) a b * u (Sum.inl a)) s) * u s) / (∑ s, u s * u s)} := by
        ext r
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨u, hu, hr⟩
          exact ⟨u, hu, by rw [hr, hnum u]⟩
        · rintro ⟨u, hu, hr⟩
          exact ⟨u, hu, by rw [hr, ← hnum u]⟩
      simp only [opN]
      rw [hset]
      exact hlast
    simp only [hXop]
    let Lₗ : (Fin d1 → Fin d2 → ℝ) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin d2) →L[ℝ] EuclideanSpace ℝ (Fin d1)) :=
      Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap
    let L : (Fin d1 → Fin d2 → ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin d2) →L[ℝ] EuclideanSpace ℝ (Fin d1)) :=
      Lₗ.toLinearMap.toContinuousLinearMap
    have hLnorm : ∀ A : Fin d1 → Fin d2 → ℝ, ‖L A‖ = wobMatOpNorm A := by
      intro A
      rw [wobMatOpNorm, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
      rfl
    have hmem : MemLp (fun ω => L (Z i ω)) 2 μ :=
      ContinuousLinearMap.comp_memLp' L (hZ2 i)
    have hint : Integrable (fun ω => ‖L (Z i ω)‖ ^ 2) μ :=
      (MeasureTheory.memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    have hkey : ∀ ω, wobMatOpNorm (c i • Z i ω) ^ 2 = (c i) ^ 2 * ‖L (Z i ω)‖ ^ 2 := by
      intro ω
      rw [← hLnorm, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [show (fun ω => wobMatOpNorm (c i • Z i ω) ^ 2)
          = (fun ω => (c i) ^ 2 * ‖L (Z i ω)‖ ^ 2) from funext hkey]
    exact hint.const_mul ((c i) ^ 2)
  · exact statopia_math_node_4241784576_5a735f9c d1 d2 m hd1 hd2 hm Ω μ c σ hσ Z hZmeas hZgramL hZgramR hZsecond
  · exact @statopia_math_node_897016017_c52adb6b d1 d2 m hd1 hd2 hm Ω hΩ μ hμ c K hK Z hZmeas hZpsi
  /- @proof-region region.target-node.session.d95294085163d454 end -/

end Statlib.Imported
end

