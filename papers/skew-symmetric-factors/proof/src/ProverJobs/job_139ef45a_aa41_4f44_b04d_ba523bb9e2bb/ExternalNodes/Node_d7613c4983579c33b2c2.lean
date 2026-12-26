import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

-- External DAG node: ext_model_6 (AXIOM)
example : Prop := (∀ (U : Set ℂ) (hU : IsOpen U)
    (n : ℕ) (coeff : Fin n → ℤ) (gamma : Fin n → ℝ → ℂ)
    (pieces : Fin n → ℕ) (cut : (i : Fin n) → Fin (pieces i + 2) → ℝ)
    (hCut : ∀ i : Fin n, StrictMono (cut i) ∧
      cut i 0 = 0 ∧ cut i (Fin.last (pieces i + 1)) = 1)
    (hClosed : ∀ i : Fin n, gamma i 0 = gamma i 1)
    (hSmooth : ∀ (i : Fin n) (j : Fin (pieces i + 1)),
      ContDiffOn ℝ 1 (gamma i) (Set.Icc (cut i j.castSucc) (cut i j.succ)))
    (trace : Set ℂ)
    (hTrace : trace = ⋃ i : Fin n, if coeff i = 0 then ∅ else
      gamma i '' Set.Icc (0 : ℝ) 1)
    (hCycle : trace ⊆ U)
    (wind : ℂ → ℂ)
    (hWind : ∀ z : ℂ, z ∉ trace → wind z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∑ i : Fin n, (coeff i : ℂ) *
          ∑ j : Fin (pieces i + 1),
            ∫ t in cut i j.castSucc..cut i j.succ, deriv (gamma i) t / (gamma i t - z))
    (hHomology : ∀ z : ℂ, z ∉ U → wind z = 0)
    (hIndex : ∀ z : ℂ, z ∉ trace → wind z = 0 ∨ wind z = 1)
    (f g : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hBoundary : ∀ z : ℂ, z ∈ trace → ‖f z - g z‖ < ‖f z‖),
    let V : Set ℂ := {z : ℂ | z ∈ U ∧ z ∉ trace ∧ wind z = 1}
    ∃ count : ℕ,
      Set.encard {p : ℂ × ℕ | p.1 ∈ V ∧ (p.2 : ℕ∞) < analyticOrderAt f p.1} =
        (count : ℕ∞) ∧
      Set.encard {p : ℂ × ℕ | p.1 ∈ V ∧ (p.2 : ℕ∞) < analyticOrderAt g p.1} =
        (count : ℕ∞))
axiom ext_rouche_s_theorem_d7613c49 : (∀ (U : Set ℂ) (hU : IsOpen U)
    (n : ℕ) (coeff : Fin n → ℤ) (gamma : Fin n → ℝ → ℂ)
    (pieces : Fin n → ℕ) (cut : (i : Fin n) → Fin (pieces i + 2) → ℝ)
    (hCut : ∀ i : Fin n, StrictMono (cut i) ∧
      cut i 0 = 0 ∧ cut i (Fin.last (pieces i + 1)) = 1)
    (hClosed : ∀ i : Fin n, gamma i 0 = gamma i 1)
    (hSmooth : ∀ (i : Fin n) (j : Fin (pieces i + 1)),
      ContDiffOn ℝ 1 (gamma i) (Set.Icc (cut i j.castSucc) (cut i j.succ)))
    (trace : Set ℂ)
    (hTrace : trace = ⋃ i : Fin n, if coeff i = 0 then ∅ else
      gamma i '' Set.Icc (0 : ℝ) 1)
    (hCycle : trace ⊆ U)
    (wind : ℂ → ℂ)
    (hWind : ∀ z : ℂ, z ∉ trace → wind z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∑ i : Fin n, (coeff i : ℂ) *
          ∑ j : Fin (pieces i + 1),
            ∫ t in cut i j.castSucc..cut i j.succ, deriv (gamma i) t / (gamma i t - z))
    (hHomology : ∀ z : ℂ, z ∉ U → wind z = 0)
    (hIndex : ∀ z : ℂ, z ∉ trace → wind z = 0 ∨ wind z = 1)
    (f g : ℂ → ℂ) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hBoundary : ∀ z : ℂ, z ∈ trace → ‖f z - g z‖ < ‖f z‖),
    let V : Set ℂ := {z : ℂ | z ∈ U ∧ z ∉ trace ∧ wind z = 1}
    ∃ count : ℕ,
      Set.encard {p : ℂ × ℕ | p.1 ∈ V ∧ (p.2 : ℕ∞) < analyticOrderAt f p.1} =
        (count : ℕ∞) ∧
      Set.encard {p : ℂ × ℕ | p.1 ∈ V ∧ (p.2 : ℕ∞) < analyticOrderAt g p.1} =
        (count : ℕ∞))

