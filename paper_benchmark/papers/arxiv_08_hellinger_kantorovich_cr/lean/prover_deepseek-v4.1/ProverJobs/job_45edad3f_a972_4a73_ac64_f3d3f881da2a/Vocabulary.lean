import Lean
import Mathlib

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

noncomputable def hkTangentProd {n d : ℕ} (lam : ℝ)
    (μ : MeasureTheory.Measure (Fin n → Fin d → ℝ))
    (ξ : (Fin n → Fin d → ℝ) → ℝ)
    (v : (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ φ : (Fin n → Fin d → ℝ) → ℝ,
      ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧
      MeasureTheory.lintegral μ
        (fun x => ENNReal.ofReal
          (lam * (ξ x - φ x) ^ 2 +
           (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
             (v x i a -
              fderiv ℝ (fun y : Fin d → ℝ => φ (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ))) ^ 2))
        < ENNReal.ofReal ε

noncomputable def hkWeakSolutionProd {n d : ℕ} (lam : ℝ)
    (μ : ℝ → MeasureTheory.Measure (Fin n → Fin d → ℝ))
    (ξ : ℝ → (Fin n → Fin d → ℝ) → ℝ)
    (v : ℝ → (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)) : Prop :=
  ∀ f : (Fin n → Fin d → ℝ) → ℝ,
    ContDiff ℝ ⊤ f → HasCompactSupport f →
    AbsolutelyContinuousOnInterval
        (fun t : ℝ => MeasureTheory.integral (μ t) (fun x => f x)) 0 1 ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => MeasureTheory.integral (μ s) (fun x => f x))
          ((1 - lam) *
             (MeasureTheory.integral (μ t)
               (fun x => ∑ i : Fin n, ∑ a : Fin d,
                 fderiv ℝ (fun y : Fin d → ℝ => f (Function.update x i y))
                   (x i) (Pi.single a (1 : ℝ)) * v t x i a)) +
           lam *
             (MeasureTheory.integral (μ t)
               (fun x => f x * ξ t x))) t

noncomputable def hkDistSqProd {n d : ℕ} (lam : ℝ)
    (ν0 ν1 : MeasureTheory.Measure (Fin n → Fin d → ℝ)) : ENNReal :=
  sInf { A : ENNReal |
    ∃ (μ : ℝ → MeasureTheory.Measure (Fin n → Fin d → ℝ))
      (ξ : ℝ → (Fin n → Fin d → ℝ) → ℝ)
      (v : ℝ → (Fin n → Fin d → ℝ) → (Fin n → Fin d → ℝ)),
      μ 0 = ν0 ∧ μ 1 = ν1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, MeasureTheory.IsFiniteMeasure (μ t)) ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        hkTangentProd lam (μ t) (ξ t) (v t)) ∧
      hkWeakSolutionProd lam μ ξ v ∧
      A = MeasureTheory.lintegral
            (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
            (fun t => MeasureTheory.lintegral (μ t)
              (fun x => ENNReal.ofReal
                (lam * (ξ t x) ^ 2 +
                 (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                   (v t x i a) ^ 2))) }

noncomputable def hkDistProd {n d : ℕ} (lam : ℝ)
    (ν0 ν1 : MeasureTheory.Measure (Fin n → Fin d → ℝ)) : ℝ :=
  Real.sqrt (hkDistSqProd lam ν0 ν1).toReal

noncomputable def IsACHK2Prod {n d : ℕ} (lam : ℝ)
    (ν : ℝ → MeasureTheory.Measure (Fin n → Fin d → ℝ)) : Prop :=
  ∃ g : ℝ → ℝ,
    MeasureTheory.MemLp g (2 : ENNReal)
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
        hkDistSqProd lam (ν s) (ν t) < ⊤ ∧
        hkDistProd lam (ν s) (ν t) ≤ ∫ u in s..t, g u

end Statlib.Imported

