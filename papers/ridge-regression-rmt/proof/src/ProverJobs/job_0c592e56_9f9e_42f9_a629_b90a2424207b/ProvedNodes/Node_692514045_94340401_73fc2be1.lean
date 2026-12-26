import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_test_covariance_94340401 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d m : ℕ} (hd : 0 < d)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hSigma : Sigma.PosSemidef)
    (z x : Ω → Fin d → ℝ) (h : Ω → Fin m → ℝ) (y Y : Ω → ℝ)
    (hzMeas : Measurable z) (hxMeas : Measurable x) (hhMeas : Measurable h)
    (hyMeas : Measurable y) (hYMeas : Measurable Y)
    (hzIndep : iIndepFun (fun (i : Fin d) (ω : Ω) => z ω i) μ)
    (hzMean : ∀ i : Fin d, (∫ ω, z ω i ∂μ) = 0)
    (hzVariance : ∀ i : Fin d, variance (fun ω => z ω i) μ = 1)
    (hzTwelfth : ∀ i : Fin d, Integrable (fun ω => z ω i ^ (12 : ℕ)) μ)
    (hLaw : ridgeSameConditionalLaw μ h
      (fun ω => (x ω, y ω)) (fun ω => (hSigma.sqrt.mulVec (z ω), Y ω))),
    ∀ i j : Fin d, Integrable (fun ω => x ω i * x ω j) μ ∧
      (∫ ω, x ω i * x ω j ∂μ) = Sigma i j := by
  /- @proof-region region.target-node.session.8a0571dba5cd104f begin -/
  classical
  intro Ω _ μ _ d m hd Sigma hSigma z x h y Y hzMeas hxMeas hhMeas hyMeas hYMeas
    hzIndep hzMean hzVariance hzTwelfth hLaw
  let A := hSigma.sqrt
  let w : Ω → Fin d → ℝ := fun ω => A.mulVec (z ω)
  have hz : ∀ a : Fin d, Measurable (fun ω => z ω a) := measurable_pi_iff.mp hzMeas
  have hw : Measurable w := by
    apply measurable_pi_iff.mpr
    intro a
    change Measurable (fun ω => ∑ b : Fin d, A a b * z ω b)
    fun_prop
  have hlaw : Measure.map x μ = Measure.map w μ := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hxMeas hB, Measure.map_apply hw hB]
    have hpreX := hB.preimage hxMeas
    have hpreW := hB.preimage hw
    have eX : (fun ω => (Prod.fst ⁻¹' B).indicator (fun _ : (Fin d → ℝ) × ℝ => (1 : ℝ))
        (x ω, y ω)) = (x ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hω : x ω ∈ B <;> simp [Set.indicator, hω]
    have eW : (fun ω => (Prod.fst ⁻¹' B).indicator (fun _ : (Fin d → ℝ) × ℝ => (1 : ℝ))
        (w ω, Y ω)) = (w ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hω : w ω ∈ B <;> simp [Set.indicator, hω]
    have hc := hLaw (Prod.fst ⁻¹' B) (hB.preimage measurable_fst)
    change condExp _ μ (fun ω => (Prod.fst ⁻¹' B).indicator (fun _ => (1 : ℝ)) (x ω, y ω))
      =ᵐ[μ] condExp _ μ (fun ω => (Prod.fst ⁻¹' B).indicator (fun _ => (1 : ℝ)) (w ω, Y ω)) at hc
    rw [eX, eW] at hc
    have hi := integral_congr_ae hc
    rw [integral_condExp hhMeas.comap_le, integral_condExp hhMeas.comap_le,
      integral_indicator_const 1 hpreX, integral_indicator_const 1 hpreW] at hi
    apply (ENNReal.toReal_eq_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
    simpa [measureReal_def] using hi
  have hsecond (a : Fin d) : (∫ ω, z ω a ^ 2 ∂μ) = 1 := by
    have hv := variance_eq_integral (μ := μ) (hz a).aemeasurable
    rw [hzVariance a, hzMean a] at hv
    simpa using hv.symm
  have hzsq (a : Fin d) : Integrable (fun ω => z ω a ^ 2) μ := by
    by_contra hnot
    have hzero := integral_undef hnot
    rw [hsecond a] at hzero
    norm_num at hzero
  have hzint (a : Fin d) : Integrable (fun ω => z ω a) μ := by
    have hg : Integrable (fun ω => (1 : ℝ) + z ω a ^ 2) μ :=
      (integrable_const 1).add (hzsq a)
    apply hg.mono' (hz a).aestronglyMeasurable
    filter_upwards [] with ω
    change ‖z ω a‖ ≤ 1 + z ω a ^ 2
    rw [Real.norm_eq_abs]
    by_cases ha : 0 ≤ z ω a
    · rw [abs_of_nonneg ha]
      nlinarith [sq_nonneg (z ω a - 1)]
    · rw [abs_of_neg (lt_of_not_ge ha)]
      nlinarith [sq_nonneg (z ω a + 1)]
  have hzz : ∀ a b : Fin d, Integrable (fun ω => z ω a * z ω b) μ ∧
      (∫ ω, z ω a * z ω b ∂μ) = if a = b then 1 else 0 := by
    intro a b
    by_cases hab : a = b
    · subst b
      simpa [pow_two] using And.intro (hzsq a) (hsecond a)
    · have hind := hzIndep.indepFun hab
      refine ⟨hind.integrable_mul (hzint a) (hzint b), ?_⟩
      have hi := hind.integral_mul_eq_mul_integral (hz a).aestronglyMeasurable
        (hz b).aestronglyMeasurable
      rw [hzMean a, hzMean b, mul_zero] at hi
      simpa [hab] using hi
  have hww : ∀ i j : Fin d, Integrable (fun ω => w ω i * w ω j) μ ∧
      (∫ ω, w ω i * w ω j ∂μ) = Sigma i j := by
    intro i j
    let F (a b : Fin d) (ω : Ω) : ℝ := (A i a * A j b) * (z ω a * z ω b)
    have hF (a b : Fin d) : Integrable (F a b) μ :=
      (hzz a b).1.const_mul (A i a * A j b)
    have hrow (a : Fin d) : Integrable (fun ω => ∑ b : Fin d, F a b ω) μ :=
      integrable_finset_sum Finset.univ (fun b _ => hF a b)
    have hexpand : (fun ω => w ω i * w ω j) =
        fun ω => ∑ a : Fin d, ∑ b : Fin d, F a b ω := by
      funext ω
      change (∑ a : Fin d, A i a * z ω a) * (∑ b : Fin d, A j b * z ω b) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      dsimp [F]
      ring
    rw [hexpand]
    refine ⟨integrable_finset_sum Finset.univ (fun a _ => hrow a), ?_⟩
    rw [integral_finset_sum Finset.univ (fun a _ => hrow a)]
    have hrowval (a : Fin d) :
        (∫ ω, ∑ b : Fin d, F a b ω ∂μ) = A i a * A j a := by
      rw [integral_finset_sum Finset.univ (fun b _ => hF a b)]
      calc
        (∑ b : Fin d, ∫ ω, F a b ω ∂μ) =
            ∑ b : Fin d, if b = a then A i a * A j a else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          change (∫ ω, (A i a * A j b) * (z ω a * z ω b) ∂μ) = _
          rw [integral_const_mul, (hzz a b).2]
          by_cases hb : b = a
          · subst b
            simp
          · simp [hb, Ne.symm hb]
        _ = _ := by simp
    simp_rw [hrowval]
    have hnonneg : 0 ≤ Sigma := Matrix.nonneg_iff_posSemidef.mpr hSigma
    have heq : A = CFC.sqrt Sigma := by
      rw [CFC.sqrt_eq_real_sqrt Sigma hnonneg,
        cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero,
        Matrix.IsHermitian.cfc_eq hSigma.isHermitian]
      rfl
    have hsq : A * A = Sigma := by
      rw [heq]
      exact CFC.sqrt_mul_sqrt_self Sigma hnonneg
    have hsym (a b : Fin d) : A a b = A b a := by
      have hA : A.PosSemidef := by
        rw [heq]
        exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Sigma)
      simpa using hA.isHermitian.apply b a
    calc
      (∑ a : Fin d, A i a * A j a) = ∑ a : Fin d, A i a * A a j := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hsym j a]
      _ = (A * A) i j := Matrix.mul_apply.symm
      _ = Sigma i j := by rw [hsq]
  intro i j
  let f : (Fin d → ℝ) → ℝ := fun v => v i * v j
  have hf : Measurable f := (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hfi : Integrable f (Measure.map w μ) :=
    (integrable_map_measure hf.aestronglyMeasurable hw.aemeasurable).mpr (hww i j).1
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable hxMeas.aemeasurable).mp
    rw [hlaw]
    exact hfi
  · change (∫ ω, f (x ω) ∂μ) = Sigma i j
    rw [← integral_map hxMeas.aemeasurable hf.aestronglyMeasurable, hlaw,
      integral_map hw.aemeasurable hf.aestronglyMeasurable]
    exact (hww i j).2
  /- @proof-region region.target-node.session.8a0571dba5cd104f end -/

end Statlib.Imported

