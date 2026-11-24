import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_1489401021_bd1f5bde_f9647c8a
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_2791428716_9fa4571d_1ff01a9e
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ExternalNodes.Node_2432a31a352d451faa8b

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported
open MeasureTheory ProbabilityTheory

universe u_3 u_4
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_3686617235_26e3f5ac : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
    (hnrow : ∀ r : Fin k, 0 < F.nrows r)
    (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
    (I_LR I_SP : Finset (Fin k)) (KLRl KSPp : Fin k → ℝ) (KF : ℝ)
    (t : ℝ) (ht : 1 ≤ t)
    (c1 c0 C1 C : ℝ) (hc1 : 0 < c1) (hc0 : 0 < c0) (hC1 : 0 < C1) (hC : 0 < C)
    (hC1_eq_c1 : C1 = c1)
    (sigmaF : ℝ) (hsigmaF_nn : 0 ≤ sigmaF)
    (hJ : (Jidx D).Nonempty)
    (hafun_nn : ∀ j ∈ Jidx D, 0 ≤ afun D j)
    (hafun_sum : ∑ j ∈ Jidx D, afun D j = 1)
    (hmean : ∀ j ∈ Jidx D, ∫ ω, centeredScore D X y P j ω ∂P = 0)
    (hU2 : ∀ j ∈ Jidx D, MemLp (centeredScore D X y P j) 2 P)
    (hindep : iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
      centeredScore D X y P (j : HetIdx D)) P)
    (hvar : ∀ j ∈ Jidx D, ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P ≤ sigmaF ^ 2)
    (homega_nn : 0 ≤ omegaF D F.toTensorFrame X y P KF C C1 t)
    (homega : 0 < sigmaF →
      2 * c0 * (sigmaF * Real.sqrt (t / mEff D)
          + KF * (1 + logPlus (c1 * KF / sigmaF)) * aMax D * t)
        ≤ omegaF D F.toTensorFrame X y P KF C C1 t)
    (hzscore : ∀ ω : Ω,
      Zscore D X y P ω
        = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω)
    (hbern : 0 < sigmaF →
      P {ω | ‖∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω‖
            > c0 * (sigmaF * Real.sqrt (t / mEff D)
                + KF * (1 + logPlus (c1 * KF / sigmaF)) * aMax D * t)}
        ≤ ENNReal.ofReal (2 * Real.exp (-t))),
    (0 ≤ KF ∧ ∀ j ∈ Jidx D,
        psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
      P {ω | ‖Zscore D X y P ω‖ > omegaF D F.toTensorFrame X y P KF C C1 t}
        ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  /- @proof-region region.target-node.session.5c6604105fb3b23c begin -/
  intro k d E _ _ _ _ _ Ω _ P _ D F hk hnrow X y I_LR I_SP KLRl KSPp KF t ht c1 c0 C1 C hc1 hc0 hC1 hC hC1_eq_c1 sigmaF hsigmaF_nn
  intro hJ hafun_nn hafun_sum hmean hU2 hindep hvar homega_nn homega hzscore hbern
  rintro ⟨hKF_nn, hpsi⟩
  by_cases hsigmaF : 0 < sigmaF
  · have hB := homega hsigmaF
    have hsub : {ω : Ω | ‖Zscore D X y P ω‖ > omegaF D F.toTensorFrame X y P KF C C1 t}
        ⊆ {ω : Ω | ‖∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω‖
              > c0 * (sigmaF * Real.sqrt (t / mEff D)
                  + KF * (1 + logPlus (c1 * KF / sigmaF)) * aMax D * t)} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have hnorm : ‖Zscore D X y P ω‖
          = 2 * ‖∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω‖ := by
        rw [hzscore ω, norm_smul, Real.norm_eq_abs]
        norm_num
      rw [hnorm] at hω
      nlinarith [hB, hω]
    exact le_trans (measure_mono hsub) (hbern hsigmaF)
  · have hsigmaF0 : sigmaF = 0 := le_antisymm (le_of_not_gt hsigmaF) hsigmaF_nn
    have hUae : ∀ j ∈ Jidx D, centeredScore D X y P j =ᵐ[P] 0 := by
      intro j hj
      have hInt : Integrable (fun ω => ‖centeredScore D X y P j ω‖ ^ 2) P :=
        MeasureTheory.MemLp.integrable_norm_pow (hU2 j hj) (by norm_num : (2:ℕ) ≠ 0)
      have hle : ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P ≤ 0 := by
        have h := hvar j hj
        rw [hsigmaF0] at h
        simpa using h
      have hge : 0 ≤ ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P :=
        integral_nonneg (fun ω => sq_nonneg _)
      have hzero : ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P = 0 := le_antisymm hle hge
      have hsq : (fun ω => ‖centeredScore D X y P j ω‖ ^ 2) =ᵐ[P] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hInt).mp hzero
      filter_upwards [hsq] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      exact norm_eq_zero.mp (by nlinarith [hω, norm_nonneg (centeredScore D X y P j ω)])
    have hsum_ae : (fun ω => ∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω) =ᵐ[P] 0 := by
      have key : ∀ s : Finset (HetIdx D), (∀ j ∈ s, centeredScore D X y P j =ᵐ[P] 0) →
          (fun ω => ∑ j ∈ s, (afun D j) • centeredScore D X y P j ω) =ᵐ[P] 0 := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro _
          filter_upwards with ω
          simp
        | insert a s ha ih =>
          intro hs
          have ha0 : centeredScore D X y P a =ᵐ[P] 0 := hs a (Finset.mem_insert_self a s)
          have hs' : ∀ j ∈ s, centeredScore D X y P j =ᵐ[P] 0 :=
            fun j hj => hs j (Finset.mem_insert_of_mem hj)
          have h1 : (fun ω => (afun D a) • centeredScore D X y P a ω) =ᵐ[P] 0 := by
            filter_upwards [ha0] with ω hω
            simp only [Pi.zero_apply] at hω ⊢
            rw [hω, smul_zero]
          have h2 := ih hs'
          have h3 : (fun ω => (afun D a) • centeredScore D X y P a ω
              + ∑ j ∈ s, (afun D j) • centeredScore D X y P j ω) =ᵐ[P] 0 := by
            filter_upwards [h1, h2] with ω hω1 hω2
            simp only [Pi.zero_apply] at hω1 hω2 ⊢
            rw [hω1, hω2, add_zero]
          have heq : (fun ω => ∑ j ∈ insert a s, (afun D j) • centeredScore D X y P j ω)
              = (fun ω => (afun D a) • centeredScore D X y P a ω
                  + ∑ j ∈ s, (afun D j) • centeredScore D X y P j ω) := by
            funext ω
            rw [Finset.sum_insert ha]
          rw [heq]
          exact h3
      exact key (Jidx D) hUae
    have hZae : Zscore D X y P =ᵐ[P] 0 := by
      filter_upwards [hsum_ae] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      rw [hzscore ω, hω, smul_zero]
    have hbad : ∀ᵐ ω ∂P, ‖Zscore D X y P ω‖ ≤ omegaF D F.toTensorFrame X y P KF C C1 t := by
      filter_upwards [hZae] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      rw [hω, norm_zero]
      exact homega_nn
    have hzero_measure : P {ω | ‖Zscore D X y P ω‖ > omegaF D F.toTensorFrame X y P KF C C1 t} = 0 := by
      have hset : {ω : Ω | ‖Zscore D X y P ω‖ > omegaF D F.toTensorFrame X y P KF C C1 t}
          = {ω : Ω | ¬ (‖Zscore D X y P ω‖ ≤ omegaF D F.toTensorFrame X y P KF C C1 t)} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        exact not_le.symm
      rw [hset]
      exact MeasureTheory.ae_iff.mp hbad
    rw [hzero_measure]
    exact zero_le _
  /- @proof-region region.target-node.session.5c6604105fb3b23c end -/

end Statlib.Imported

