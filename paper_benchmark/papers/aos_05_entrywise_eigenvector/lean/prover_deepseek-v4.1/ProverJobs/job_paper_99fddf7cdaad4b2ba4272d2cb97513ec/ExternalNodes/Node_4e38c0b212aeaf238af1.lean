import Lean
import ProverJobs.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Base

namespace PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian),
    let lam : Fin n → ℝ := Statlib.Imported.sortedEigenvalues A hA
    let lamStar : Fin n → ℝ := Statlib.Imported.sortedEigenvalues Astar hAstar
    let U : Matrix (Fin n) (Fin r) ℝ := Statlib.Imported.eigenBlock A hA hsr
    let Ustar : Matrix (Fin n) (Fin r) ℝ := Statlib.Imported.eigenBlock Astar hAstar hsr
    let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    
    
    
    
    
    
    
    let upperGap : EReal :=
      if s = 0 then ⊤ else (lam ⟨s - 1, by omega⟩ : EReal) - lamStar ⟨s, by omega⟩
    let lowerGap : EReal :=
      if h : s + r < n then
        (lamStar ⟨s + r - 1, by omega⟩ : EReal) - lam ⟨s + r, by omega⟩
      else ⊤
    let delta : EReal := min (max upperGap 0) (max lowerGap 0)
    
    
    let sigmin : ℝ := sInf (Set.range fun i : Fin (min r r) =>
      Statlib.HighDim.MatrixAnalysis.singularValues H i)
    
    let θ : ℝ := Real.arccos sigmin
    (0 < delta) →
    
    Real.cos θ = sigmin ∧ Real.sin θ = Real.sqrt (max (1 - sigmin ^ 2) 0) ∧
    (∀ (δ : ℝ), 0 < δ → delta = (δ : EReal) →
      Real.sin θ ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (Ustar * Ustar.transpose * E) / δ ∧
      Statlib.HighDim.MatrixAnalysis.opNorm (Ustar * Ustar.transpose * E) / δ ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) / δ) ∧
    (delta = ⊤ →
      
      
      Real.sin θ ≤ 0 ∧ (0 : ℝ) ≤ 0))
axiom ext_davis_kahan_sin_theorem_finite_dimensional_4e38c0b2 : (∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian),
    let lam : Fin n → ℝ := Statlib.Imported.sortedEigenvalues A hA
    let lamStar : Fin n → ℝ := Statlib.Imported.sortedEigenvalues Astar hAstar
    let U : Matrix (Fin n) (Fin r) ℝ := Statlib.Imported.eigenBlock A hA hsr
    let Ustar : Matrix (Fin n) (Fin r) ℝ := Statlib.Imported.eigenBlock Astar hAstar hsr
    let E : Matrix (Fin n) (Fin n) ℝ := A - Astar
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    
    
    
    
    
    
    
    let upperGap : EReal :=
      if s = 0 then ⊤ else (lam ⟨s - 1, by omega⟩ : EReal) - lamStar ⟨s, by omega⟩
    let lowerGap : EReal :=
      if h : s + r < n then
        (lamStar ⟨s + r - 1, by omega⟩ : EReal) - lam ⟨s + r, by omega⟩
      else ⊤
    let delta : EReal := min (max upperGap 0) (max lowerGap 0)
    
    
    let sigmin : ℝ := sInf (Set.range fun i : Fin (min r r) =>
      Statlib.HighDim.MatrixAnalysis.singularValues H i)
    
    let θ : ℝ := Real.arccos sigmin
    (0 < delta) →
    
    Real.cos θ = sigmin ∧ Real.sin θ = Real.sqrt (max (1 - sigmin ^ 2) 0) ∧
    (∀ (δ : ℝ), 0 < δ → delta = (δ : EReal) →
      Real.sin θ ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (Ustar * Ustar.transpose * E) / δ ∧
      Statlib.HighDim.MatrixAnalysis.opNorm (Ustar * Ustar.transpose * E) / δ ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (E * Ustar) / δ) ∧
    (delta = ⊤ →
      
      
      Real.sin θ ≤ 0 ∧ (0 : ℝ) ≤ 0))

