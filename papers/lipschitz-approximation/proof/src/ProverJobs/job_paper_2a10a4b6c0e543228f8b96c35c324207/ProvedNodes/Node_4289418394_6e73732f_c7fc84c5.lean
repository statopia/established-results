import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_4042412256_d3e1840e_38583725

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_4289418394_6e73732f : ∀ (d : ℕ) (A : Finset (Fin d))
    (lev : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hx : x ∈ unitCube d),
    |ULambda d A lev f x| ≤ dEnvelope d A lev f := by
  /- @proof-region region.target-node.session.be15165e21220e37 begin -/
  intro d A lev f x hx
  have hx01 : ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1 := fun k => ⟨hx.1 k, hx.2 k⟩
  have henv_nonneg : 0 ≤ dEnvelope d A lev f := by
    unfold dEnvelope
    have hfin : ({r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)), r = |mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)|} : Set ℝ).Finite := by
      have hr : ({r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)), r = |mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)|} : Set ℝ)
          = Set.range (fun p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin (2 ^ levEff d A lev k)) => |mixedCenterDiff d A lev f (epsVal p.1) (fun k => (p.2 k).val)|) := by
        ext r
        constructor
        · rintro ⟨eps, a, rfl⟩
          exact ⟨(eps, a), rfl⟩
        · rintro ⟨p, rfl⟩
          exact ⟨p.1, p.2, rfl⟩
      rw [hr]
      exact Set.finite_range _
    have hne : ({r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)), r = |mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)|} : Set ℝ).Nonempty := by
      exact ⟨_, fun _ => 0, fun _ => 0, rfl⟩
    have hm := hne.csSup_mem hfin
    obtain ⟨eps, a, hval⟩ := hm
    rw [hval]
    exact abs_nonneg _
  have hle_env : ∀ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)),
      |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)| ≤ dEnvelope d A lev f := by
    intro eps a
    unfold dEnvelope
    have hbd : BddAbove {r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)), r = |mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)|} := by
      have hr : ({r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)), r = |mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)|} : Set ℝ)
          = Set.range (fun p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin (2 ^ levEff d A lev k)) => |mixedCenterDiff d A lev f (epsVal p.1) (fun k => (p.2 k).val)|) := by
        ext r
        constructor
        · rintro ⟨eps, a, rfl⟩
          exact ⟨(eps, a), rfl⟩
        · rintro ⟨p, rfl⟩
          exact ⟨p.1, p.2, rfl⟩
      rw [hr]
      exact Finite.bddAbove_range _
    have hmem : |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)| ∈ {r : ℝ | ∃ (eps : (k : Fin d) → Fin 2) (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)), r = |mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)|} := ⟨eps, a, rfl⟩
    exact (Real.isLUB_sSup ⟨_, hmem⟩ hbd).1 hmem
  obtain ⟨N, c, ptE, ptA, hc, hrep⟩ :=
    statopia_math_node_4042412256_d3e1840e d A lev f x hx
  calc
    |ULambda d A lev f x|
        = |∑ i : Fin N, c i * mixedCenterDiff d A lev f (epsVal (ptE i)) (fun k => (ptA i k).val)| := by
            rw [hrep]
    _ ≤ ∑ i : Fin N, |c i * mixedCenterDiff d A lev f (epsVal (ptE i)) (fun k => (ptA i k).val)| := by
            exact Finset.abs_sum_le_sum_abs (s := Finset.univ)
              (f := fun i : Fin N => c i * mixedCenterDiff d A lev f (epsVal (ptE i)) (fun k => (ptA i k).val))
    _ = ∑ i : Fin N, |c i| * |mixedCenterDiff d A lev f (epsVal (ptE i)) (fun k => (ptA i k).val)| := by
            simp only [abs_mul]
    _ ≤ ∑ i : Fin N, |c i| * dEnvelope d A lev f := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (hle_env (ptE i) (ptA i)) (abs_nonneg (c i))
    _ = (∑ i : Fin N, |c i|) * dEnvelope d A lev f := by
            rw [Finset.sum_mul]
    _ ≤ 1 * dEnvelope d A lev f := by
            exact mul_le_mul_of_nonneg_right hc henv_nonneg
    _ = dEnvelope d A lev f := by
            rw [one_mul]
  /- @proof-region region.target-node.session.be15165e21220e37 end -/

end

end Statlib.Imported

