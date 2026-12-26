import Statlib.HighDim.SpectralPerturbation.Weyl
import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base

import Mathlib.Analysis.Matrix.Spectrum
import Statlib.HighDim.CovarianceMatrix.SampleCovariance

namespace PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21
open Theorem21

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21

set_option autoImplicit false in
theorem statopia_math_node_2441295383_987d8996 : ∀ (n : ℕ) (hn : 1 ≤ n) (B C : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsSymm) (hC : C.IsSymm) (j : Fin n),
    let jCard : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm j
    |(Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hB).eigenvalues₀ jCard -
      (Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hC).eigenvalues₀ jCard| ≤
      ‖B - C‖ := by
  /- @proof-region region.external.382ef62e66119eda5583ceda2370a8d6 begin -/
  classical
  intro n hn B C hB hC j
  dsimp only
  let b := Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hB
  let c := Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hC
  have hsorted (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (i : Fin n) :
      Statlib.HighDim.Vocabulary.sortedEigenvalues A hA i.rev =
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
    obtain ⟨σ, hσ⟩ := Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_perm A hA
    let f : Fin n → ℝ := fun k => Statlib.HighDim.Vocabulary.sortedEigenvalues A hA k.rev
    let d := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
    let g : Fin n → ℝ := fun k => hA.eigenvalues₀ (d k)
    have hf : Antitone f := by
      intro a b hab
      exact Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_mono A hA
        (Fin.rev_le_rev.mpr hab)
    have hg : Antitone g := by
      intro a b hab
      exact hA.eigenvalues₀_antitone (show d a ≤ d b from hab)
    let q : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    let e : Equiv.Perm (Fin n) := (Fin.revPerm.trans σ).trans (q.symm.trans d.symm)
    have he (k : Fin n) : f k = g (e k) := by
      change Statlib.HighDim.Vocabulary.sortedEigenvalues A hA k.rev =
        hA.eigenvalues₀ (d (d.symm (q.symm (σ k.rev))))
      rw [Equiv.apply_symm_apply, hσ]
      rfl
    have hperm : (List.ofFn f).Perm (List.ofFn g) := by
      have heq : f = g ∘ e := funext he
      rw [heq]
      exact e.ofFn_comp_perm g
    have hlist : List.ofFn f = List.ofFn g :=
      List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
        (List.sortedGE_iff_pairwise.mp (List.sortedGE_ofFn_iff.mpr hf))
        (List.sortedGE_iff_pairwise.mp (List.sortedGE_ofFn_iff.mpr hg)) hperm
    have hi := congrArg (fun l : List ℝ => l[i.val]?) hlist
    change f i = g i
    simpa using hi
  change |b.eigenvalues₀ _ - c.eigenvalues₀ _| ≤ _
  rw [← hsorted B b j, ← hsorted C c j]
  have hEq : C + (B - C) = B := by abel
  have hHerm : (C + (B - C)).IsHermitian := hEq.symm ▸ b
  have hw := Statlib.HighDim.SpectralPerturbation.weyl_sorted C (B - C) c hHerm j.rev
  convert hw using 2
  congr
  exact hEq.symm
  /- @proof-region region.external.382ef62e66119eda5583ceda2370a8d6 end -/

end Statlib.Imported

