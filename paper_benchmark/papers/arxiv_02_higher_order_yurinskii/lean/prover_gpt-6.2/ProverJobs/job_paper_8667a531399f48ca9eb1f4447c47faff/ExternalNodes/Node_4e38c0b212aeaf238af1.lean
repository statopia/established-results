import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory in (open scoped BigOperators in (∀ (d : ℕ) (hd : 0 < d) (a b : Fin d → ℕ),
    let H : ℕ → ℝ → ℝ := fun j t =>
      (-1 : ℝ) ^ j * Real.exp (t ^ (2 : ℕ) / 2) *
        iteratedDeriv j (fun u : ℝ => Real.exp (-(u ^ (2 : ℕ)) / 2)) t
    let multiH : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun c z =>
      ∏ i : Fin d, H (c i) (z i)
    (∫ z, multiH a z * multiH b z ∂(Statlib.Imported.yurinskiiStdGaussian d)) =
      (Statlib.Imported.yurinskiiMultiFactorial a : ℝ) * (if a = b then 1 else 0))))
axiom ext_hermite_orthogonality_samworth_and_shah_2026_4e38c0b2 : (open MeasureTheory in (open scoped BigOperators in (∀ (d : ℕ) (hd : 0 < d) (a b : Fin d → ℕ),
    let H : ℕ → ℝ → ℝ := fun j t =>
      (-1 : ℝ) ^ j * Real.exp (t ^ (2 : ℕ) / 2) *
        iteratedDeriv j (fun u : ℝ => Real.exp (-(u ^ (2 : ℕ)) / 2)) t
    let multiH : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun c z =>
      ∏ i : Fin d, H (c i) (z i)
    (∫ z, multiH a z * multiH b z ∂(Statlib.Imported.yurinskiiStdGaussian d)) =
      (Statlib.Imported.yurinskiiMultiFactorial a : ℝ) * (if a = b then 1 else 0))))

