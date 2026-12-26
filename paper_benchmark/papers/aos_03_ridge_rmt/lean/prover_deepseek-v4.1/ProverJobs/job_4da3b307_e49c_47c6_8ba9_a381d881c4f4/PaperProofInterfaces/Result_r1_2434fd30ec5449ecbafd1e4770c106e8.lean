import Lean
import ProverJobs.job_paper_5f632acfe3b645e0abdf9411e92427a0.Vocabulary
import ProverJobs.job_paper_5f632acfe3b645e0abdf9411e92427a0.ProvedNodes
import ProverJobs.job_paper_5f632acfe3b645e0abdf9411e92427a0.Base

namespace PaperProofTasks.job_paper_5f632acfe3b645e0abdf9411e92427a0

open Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_5f632acfe3b645e0abdf9411e92427a0
    (I : Set ℝ) (hI : Set.OrdConnected I)
    (f : ℕ → I → I) (limit : I → I)
    (h_equicont : Equicontinuous f)
    (h_pointwise : ∀ x : I,
      Tendsto (fun n : ℕ => f n x) atTop (𝓝 (limit x)))
    (h_continuous : Continuous limit)
    (y : ℕ → I) (y₀ : I)
    (h_y_tendsto : Tendsto y atTop (𝓝 y₀))
    (h_min : ∀ n : ℕ, ∀ x : I, f n (y n) ≤ f n x) :
    ∀ x : I, limit y₀ ≤ limit x
:= by
  /- @proof-region region.root.27d44bb5ce98 begin -/
  intro x
  have hle_n : ∀ n : ℕ, (f n (y n) : ℝ) ≤ (f n x : ℝ) := fun n => h_min n x
  have hlim_yn : Tendsto (fun n : ℕ => f n (y n)) atTop (𝓝 (limit y₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hEq := h_equicont y₀
    rw [Metric.equicontinuousAt_iff] at hEq
    obtain ⟨δ, hδ, hdist⟩ := hEq (ε / 2) hε2
    rw [Metric.tendsto_atTop] at h_y_tendsto
    obtain ⟨N₁, hN₁⟩ := h_y_tendsto δ hδ
    have hpt := h_pointwise y₀
    rw [Metric.tendsto_atTop] at hpt
    obtain ⟨N₂, hN₂⟩ := hpt (ε / 2) hε2
    refine ⟨max N₁ N₂, ?_⟩
    intro n hn
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hdy : dist (y n) y₀ < δ := hN₁ n hn₁
    have hf₁' : dist (f n y₀) (f n (y n)) < ε / 2 := hdist (y n) hdy n
    have hf₁ : dist (f n (y n)) (f n y₀) < ε / 2 := by
      simpa [dist_comm] using hf₁'
    have hf₂ : dist (f n y₀) (limit y₀) < ε / 2 := hN₂ n hn₂
    calc
      dist (f n (y n)) (limit y₀)
          ≤ dist (f n (y n)) (f n y₀) + dist (f n y₀) (limit y₀) :=
            dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hf₁ hf₂
      _ = ε := add_halves ε
  have hlim_yn_R : Tendsto (fun n : ℕ => (f n (y n) : ℝ)) atTop (𝓝 (limit y₀ : ℝ)) :=
    (continuous_subtype_val.tendsto (limit y₀)).comp hlim_yn
  have hlim_x_R : Tendsto (fun n : ℕ => (f n x : ℝ)) atTop (𝓝 (limit x : ℝ)) :=
    (continuous_subtype_val.tendsto (limit x)).comp (h_pointwise x)
  have hR : (limit y₀ : ℝ) ≤ (limit x : ℝ) :=
    le_of_tendsto_of_tendsto hlim_yn_R hlim_x_R (Filter.Eventually.of_forall hle_n)
  exact hR
  /- @proof-region region.root.27d44bb5ce98 end -/

end Statlib.Imported

