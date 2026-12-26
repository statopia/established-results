import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem mollifier_sequence_l1_ae_ones_6bac3637 : ∀ {d n : ℕ} (hn : 0 < n),
    ∃ ρ : ℕ → ((Fin n → DataSpace d) → ℝ),
      (∀ m : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ m)) ∧
      (∀ m : ℕ, HasCompactSupport (ρ m)) ∧
      (∀ m : ℕ, ∀ w : Fin n → DataSpace d, 0 ≤ ρ m w) ∧
      (∀ m : ℕ, Integrable (ρ m) (volume : Measure (Fin n → DataSpace d))) ∧
      (∀ m : ℕ,
        ∫ w : Fin n → DataSpace d, ρ m w ∂(volume : Measure (Fin n → DataSpace d)) = 1) ∧
      (∀ g : (Fin n → DataSpace d) → ℝ,
        Integrable g (volume : Measure (Fin n → DataSpace d)) →
        ∃ N : Set (Fin n → DataSpace d),
          (volume : Measure (Fin n → DataSpace d)) N = 0 ∧
          ∀ x : Fin n → DataSpace d, x ∉ N →
            Tendsto (fun m : ℕ =>
                ∫ w : Fin n → DataSpace d, g (x - w) * ρ m w
                  ∂(volume : Measure (Fin n → DataSpace d)))
              atTop (𝓝 (g x))) := by
  /- @proof-region region.target-node.session.e824dca0260fbc78 begin -/
  intro d n hn
  let X := Fin n → DataSpace d
  let φ : ℕ → ContDiffBump (0 : X) := fun m =>
    { rIn := (2 * ((m : ℝ) + 1))⁻¹
      rOut := ((m : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        field_simp [hm.ne']
        linarith }
  let ρ : ℕ → X → ℝ := fun m => (φ m).normed (volume : Measure X)
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (φ m).contDiff_normed
  · intro m
    exact (φ m).hasCompactSupport_normed
  · intro m w
    exact (φ m).nonneg_normed w
  · intro m
    exact (φ m).integrable_normed
  · intro m
    exact (φ m).integral_normed
  · intro g hg
    have hloc : LocallyIntegrable g (volume : Measure X) := hg.locallyIntegrable
    have hr : Tendsto (fun m : ℕ => (φ m).rOut) atTop (𝓝 0) := by
      simp only [φ]
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hratio : ∀ᶠ m : ℕ in atTop, (φ m).rOut ≤ (2 : ℝ) * (φ m).rIn := by
      filter_upwards with m
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [φ]
      field_simp [hm]
      norm_num
    have hconv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := φ) (l := atTop) (g := g) (μ := (volume : Measure X)) (K := 2)
      hr hratio hloc
    rw [MeasureTheory.ae_iff] at hconv
    refine ⟨{x : X | ¬ Tendsto (fun m : ℕ =>
        MeasureTheory.convolution ((φ m).normed (volume : Measure X)) g
          (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure X) x)
      atTop (𝓝 (g x))}, hconv, ?_⟩
    intro x hx
    have hx' : Tendsto (fun m : ℕ =>
        MeasureTheory.convolution ((φ m).normed (volume : Measure X)) g
          (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure X) x)
      atTop (𝓝 (g x)) := not_not.mp hx
    have h_eq : (fun m : ℕ =>
        MeasureTheory.convolution ((φ m).normed (volume : Measure X)) g
          (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure X) x)
      = fun m : ℕ => ∫ w : X, g (x - w) * ρ m w ∂(volume : Measure X) := by
      funext m
      rw [MeasureTheory.convolution_lsmul]
      simp only [ρ, smul_eq_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun w => mul_comm _ _))
    rw [← h_eq]
    exact hx'
  /- @proof-region region.target-node.session.e824dca0260fbc78 end -/

end Statlib.Imported

