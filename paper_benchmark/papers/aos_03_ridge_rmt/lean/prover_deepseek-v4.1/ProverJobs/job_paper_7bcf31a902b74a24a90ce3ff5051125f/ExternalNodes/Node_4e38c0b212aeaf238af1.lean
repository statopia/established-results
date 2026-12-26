import Lean
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Base

namespace PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open Filter Topology in (∀ (D : Set ℂ) (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (f : ℕ → ℂ → ℂ) (h_analytic : ∀ n, AnalyticOnNhd ℂ (f n) D)
    (M : ℝ) (hM_pos : 0 < M) (h_bound : ∀ n z, z ∈ D → ‖f n z‖ ≤ M)
    (g : ℂ → ℂ) (hg_analytic : AnalyticOnNhd ℂ g D)
    (h_conv : ∀ z ∈ D, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (z : ℂ) (hz : z ∈ D),
    Tendsto (fun n => deriv (f n) z) atTop (𝓝 (deriv g z))))
axiom ext_vitali_theorem_for_bounded_sequences_of_analytic_4e38c0b2 : (open Filter Topology in (∀ (D : Set ℂ) (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (f : ℕ → ℂ → ℂ) (h_analytic : ∀ n, AnalyticOnNhd ℂ (f n) D)
    (M : ℝ) (hM_pos : 0 < M) (h_bound : ∀ n z, z ∈ D → ‖f n z‖ ≤ M)
    (g : ℂ → ℂ) (hg_analytic : AnalyticOnNhd ℂ g D)
    (h_conv : ∀ z ∈ D, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (z : ℂ) (hz : z ∈ D),
    Tendsto (fun n => deriv (f n) z) atTop (𝓝 (deriv g z))))

