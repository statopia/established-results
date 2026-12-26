import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported
open Filter Topology

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_smooth_expanding_cutoffs_2b8f45d4 : ∀ (d : ℕ),
    ∃ (f : ℕ → HKSpace d → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n) ∧
        ∀ x : HKSpace d, 0 ≤ f n x ∧ f n x ≤ 1 ∧
          ‖fderiv ℝ (f n) x‖ ≤ C / ((n : ℝ) + 1)) ∧
      (∀ x : HKSpace d, Tendsto (fun n : ℕ => f n x) atTop (𝓝 (1 : ℝ))) := by
  /- @proof-region region.target-node.session.d9750fa539accdbf begin -/
  intro d
  let b : ContDiffBump (0 : HKSpace d) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : HKSpace d → ℝ := b
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := b.contDiff
  have hgs : HasCompactSupport g := b.hasCompactSupport
  obtain ⟨C, hC⟩ := (hgs.fderiv ℝ).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 < a n := by
    dsimp [a]
    positivity
  let L (n : ℕ) : HKSpace d →L[ℝ] HKSpace d := a n • ContinuousLinearMap.id ℝ (HKSpace d)
  have hLn (n : ℕ) (x : HKSpace d) : ‖L n x‖ = a n * ‖x‖ := by
    change ‖a n • x‖ = a n * ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha n)]
  refine ⟨fun n => g ∘ L n, C, (norm_nonneg _).trans (hC 0), ?_, ?_⟩
  · intro n
    refine ⟨hg.comp (L n).contDiff, ?_, ?_⟩
    · change IsCompact (closure (Function.support (g ∘ L n)))
      apply (ProperSpace.isCompact_closedBall (0 : HKSpace d) (2 / a n)).of_isClosed_subset
        isClosed_closure
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      have hx' : L n x ∈ Function.support (b : HKSpace d → ℝ) := hx
      rw [b.support_eq, Metric.mem_ball] at hx'
      rw [Metric.mem_closedBall]
      simp only [dist_zero_right] at hx' ⊢
      change ‖L n x‖ < 2 at hx'
      rw [hLn] at hx'
      apply (le_div_iff₀ (ha n)).2
      rw [mul_comm]
      exact hx'.le
    · intro x
      refine ⟨b.nonneg, b.le_one, ?_⟩
      have hL : ‖L n‖ ≤ a n := (L n).opNorm_le_bound (ha n).le (fun y => (hLn n y).le)
      have hd : Differentiable ℝ g := hg.differentiable (by simp)
      have hchain := ((hd (L n x)).hasFDerivAt.comp x (L n).hasFDerivAt).fderiv
      rw [hchain]
      calc
        ‖(fderiv ℝ g (L n x)).comp (L n)‖ ≤ ‖fderiv ℝ g (L n x)‖ * ‖L n‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C * a n := mul_le_mul (hC (L n x)) hL (norm_nonneg _)
          ((norm_nonneg _).trans (hC 0))
        _ = C / ((n : ℝ) + 1) := by rfl
  · intro x
    have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    have hA : Tendsto a atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero.comp hN
    have hX : Tendsto (fun n => L n x) atTop (𝓝 (0 : HKSpace d)) := by
      change Tendsto (fun n => a n • x) atTop (𝓝 (0 : HKSpace d))
      simpa only [zero_smul] using hA.smul_const x
    have hb : g 0 = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall]
      change dist (0 : HKSpace d) 0 ≤ 1
      simp)
    rw [← hb]
    exact (b.continuous.tendsto (0 : HKSpace d)).comp hX
  /- @proof-region region.target-node.session.d9750fa539accdbf end -/

end

end Statlib.Imported

