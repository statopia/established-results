import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (∀ (n : ℕ) (hn : 1 ≤ n)
    (Q R : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian),
    let FQ : ℝ → ℝ := fun x : ℝ =>
      ((Finset.univ.filter (fun j : Fin n => hQ.eigenvalues j ≤ x)).card : ℝ) / (n : ℝ)
    let FR : ℝ → ℝ := fun x : ℝ =>
      ((Finset.univ.filter (fun j : Fin n => hR.eigenvalues j ≤ x)).card : ℝ) / (n : ℝ)
    (⨆ x : ℝ, |FQ x - FR x|) ≤
      (n : ℝ)⁻¹ * (Module.finrank ℂ (LinearMap.range (Q - R).mulVecLin) : ℝ))
axiom ext_empirical_spectral_distribution_rank_inequality_db4d645b : (∀ (n : ℕ) (hn : 1 ≤ n)
    (Q R : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian),
    let FQ : ℝ → ℝ := fun x : ℝ =>
      ((Finset.univ.filter (fun j : Fin n => hQ.eigenvalues j ≤ x)).card : ℝ) / (n : ℝ)
    let FR : ℝ → ℝ := fun x : ℝ =>
      ((Finset.univ.filter (fun j : Fin n => hR.eigenvalues j ≤ x)).card : ℝ) / (n : ℝ)
    (⨆ x : ℝ, |FQ x - FR x|) ≤
      (n : ℝ)⁻¹ * (Module.finrank ℂ (LinearMap.range (Q - R).mulVecLin) : ℝ))

