import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_166411495_77119014_85b92602
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2362287601_e45af45b_7a104dfd

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem local_minimax_reverse_duality_12439ba2 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma),
    R n M Sigma mu Omega ≤
      sSup { r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧
        r = ∫ p : Vec d × Vec d,
          ((supportFunction Omega (localMean n mu p.1) -
              supportFunction Omega mu -
              eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • p.1)) -
            (supportFunction Omega (localMean n mu
                ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
                  (fun q : Vec d × Vec d => q.1)) p)) -
              supportFunction Omega mu -
              eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ •
                ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
                  (fun q : Vec d × Vec d => q.1)) p))))
          ∂(jointMeasure Sigma τ) } := by
  /- @proof-region region.target-node.session.eb7d6f6250eff841 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas
    hwstar_argmax mu n hn M hM Sigma hSigma_symm
  let B : Measure (Vec d) → ℝ := fun τ =>
    sInf { r : ℝ | ∃ π : Policy d n Omega,
      r = ∫ t : Vec d,
        (∫ x : Fin n → Vec d,
          (supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          ∂(sampleMeasure n (localMean n mu t) Sigma))
        ∂τ }
  have hmin :
      R n M Sigma mu Omega ≤
        sSup { r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧ r = B τ } := by
    simpa [B] using
      local_minimax_convex_duality_77119014 d Omega hOmega_compact
        hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm
  have hnpos : 0 < n := by omega
  have hset :
      { r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧ r = B τ } =
      { r : ℝ | ∃ τ : Measure (Vec d), Prior M τ ∧
        r = ∫ p : Vec d × Vec d,
          ((supportFunction Omega (localMean n mu p.1) -
              supportFunction Omega mu -
              eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ • p.1)) -
            (supportFunction Omega (localMean n mu
                ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
                  (fun q : Vec d × Vec d => q.1)) p)) -
              supportFunction Omega mu -
              eucDot (wstar mu) ((Real.sqrt (n : ℝ))⁻¹ •
                ((condExp (posteriorSigma d) (jointMeasure Sigma τ)
                  (fun q : Vec d × Vec d => q.1)) p))))
          ∂(jointMeasure Sigma τ) } := by
    ext r
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, hτ, by
        simpa [B, localMean] using
          (prior_bayes_identity_local_minimax_e45af45b d Omega
            hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas
            hwstar_argmax mu n hnpos M hM Sigma hSigma_symm τ hτ).1⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, hτ, by
        simpa [B, localMean] using
          (prior_bayes_identity_local_minimax_e45af45b d Omega
            hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas
            hwstar_argmax mu n hnpos M hM Sigma hSigma_symm τ hτ).1.symm⟩
  rw [hset] at hmin
  exact hmin
  /- @proof-region region.target-node.session.eb7d6f6250eff841 end -/

end Statlib.Imported

