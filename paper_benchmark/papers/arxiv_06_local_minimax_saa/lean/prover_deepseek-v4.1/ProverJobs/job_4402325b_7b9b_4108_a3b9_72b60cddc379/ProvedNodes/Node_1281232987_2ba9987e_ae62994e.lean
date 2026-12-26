import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem local_minimax_non_psd_zero_measure_case_2ba9987e : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_not_psd : ¬ Sigma.PosSemidef),
    R n M Sigma mu Omega = 0 ∧
    R n M Sigma mu Omega ≤
      sSup { r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧
        r = sInf { s : ℝ | ∃ π : Policy d n Omega,
          s = ∫ t : Vec d,
            (∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (π.1 x).1 (localMean n mu t))
              ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂τ } } ∧
    ({ r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧
        r = sInf { s : ℝ | ∃ π : Policy d n Omega,
          s = ∫ t : Vec d,
            (∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (π.1 x).1 (localMean n mu t))
              ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂τ } } = {0}) := by
  /- @proof-region region.target-node.session.6d2dd92ae9e39e2b begin -/
  intro d Omega hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_not_psd
  have hsymm_cov : (1 / 2 : ℝ) • (Sigma + Sigma.transpose) = Sigma := by
    rw [hSigma_symm]
    ext i j
    simp [Matrix.smul_apply, Matrix.add_apply]
    ring
  have hcoord : ∀ m : Vec d,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma = 0 := by
    intro m
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    have hnot : ¬ ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
      rwa [hsymm_cov]
    simp only [dif_neg hnot]
  have hsample : ∀ t : Vec d, sampleMeasure n (localMean n mu t) Sigma = 0 := by
    intro t
    unfold sampleMeasure
    have hfun : (fun _ : Fin n =>
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (localMean n mu t) Sigma) = fun _ : Fin n => (0 : Measure (Vec d)) := by
      funext i
      exact hcoord _
    rw [hfun]
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
    apply Measure.ext
    intro A hA
    apply le_antisymm
    · calc
        (Measure.pi fun _ : Fin n => (0 : Measure (Vec d))) A
            ≤ (Measure.pi fun _ : Fin n => (0 : Measure (Vec d))) Set.univ :=
              MeasureTheory.measure_mono (Set.subset_univ A)
        _ = ∏ i : Fin n, (0 : Measure (Vec d)) Set.univ := by
              rw [Measure.pi_univ]
        _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) (by simp)
    · simp
  have hzero_mem_ball : (0 : Vec d) ∈ localBall M := by
    unfold localBall
    simp [eucNorm, eucDot, hM.le]
  have hex : Nonempty (Policy d n Omega) := by
    exact ⟨⟨fun _ => ⟨0, hOmega_zero⟩, measurable_const⟩⟩
  have hrisk : ∀ π : Policy d n Omega,
      policyRisk n M Sigma mu Omega π = 0 := by
    intro π
    unfold policyRisk
    have hset : {r : ℝ | ∃ t : Vec d, t ∈ localBall M ∧
        r = ∫ x : Fin n → Vec d,
          (supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          ∂(sampleMeasure n (localMean n mu t) Sigma)} = {0} := by
      ext r
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [hsample t, MeasureTheory.integral_zero_measure]
        simp
      · intro hr
        rw [Set.mem_singleton_iff] at hr
        subst r
        refine ⟨0, hzero_mem_ball, ?_⟩
        rw [hsample 0, MeasureTheory.integral_zero_measure]
    rw [hset]
    simp
  have hR : R n M Sigma mu Omega = 0 := by
    unfold R
    have hset : {r : ℝ | ∃ π : Policy d n Omega,
        r = policyRisk n M Sigma mu Omega π} = {0} := by
      ext r
      constructor
      · rintro ⟨π, rfl⟩
        rw [hrisk π]
        simp
      · intro hr
        rw [Set.mem_singleton_iff] at hr
        subst r
        obtain ⟨π⟩ := hex
        exact ⟨π, by rw [hrisk π]⟩
    rw [hset]
    simp
  have hinter : ∀ τ : Measure (Vec d),
      sInf {s : ℝ | ∃ π : Policy d n Omega,
        s = ∫ t : Vec d,
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂τ} = 0 := by
    intro τ
    have hset : {s : ℝ | ∃ π : Policy d n Omega,
        s = ∫ t : Vec d,
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂τ} = {0} := by
      ext s
      constructor
      · rintro ⟨π, rfl⟩
        simp_rw [hsample, MeasureTheory.integral_zero_measure]
        simp
      · intro hs
        rw [Set.mem_singleton_iff] at hs
        subst s
        obtain ⟨π⟩ := hex
        refine ⟨π, ?_⟩
        simp_rw [hsample, MeasureTheory.integral_zero_measure]
        simp
    rw [hset]
    simp
  have hC : ({r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧
      r = sInf {s : ℝ | ∃ π : Policy d n Omega,
        s = ∫ t : Vec d,
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂τ}} : Set ℝ) = {0} := by
    ext r
    constructor
    · rintro ⟨τ, hprior, rfl⟩
      rw [hinter τ]
      simp
    · intro hr
      rw [Set.mem_singleton_iff] at hr
      subst r
      have hprior0 : Prior M (Measure.dirac (0 : Vec d)) := by
        constructor
        · infer_instance
        · simp [hzero_mem_ball]
      refine ⟨Measure.dirac (0 : Vec d), hprior0, ?_⟩
      rw [hinter]
  refine ⟨hR, ?_, hC⟩
  rw [hR, hC]
  simp
  /- @proof-region region.target-node.session.6d2dd92ae9e39e2b end -/

end Statlib.Imported

