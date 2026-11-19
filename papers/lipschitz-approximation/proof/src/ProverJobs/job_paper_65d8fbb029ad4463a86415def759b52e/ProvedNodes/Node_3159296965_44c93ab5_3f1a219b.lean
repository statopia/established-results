import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3159296965_44c93ab5 : ∀ (d : ℕ) (k : Fin d)
    (Phi : (Fin d → ℝ) → ℝ)
    (hPhi : ContDiffOn ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) Phi (Statlib.Imported.IntermediateMixed.unitCube d)),
    ∀ p : Fin d → ℝ, p ∈ Statlib.Imported.IntermediateMixed.unitCube d → 0 < p k → p k < 1 →
      HasDerivAt
        (fun τ : ℝ =>
          (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) (p + τ • (Pi.single k (1 : ℝ) : Fin d → ℝ)))
            (Pi.single k (1 : ℝ)))
        ((iteratedFDerivWithin ℝ 2 Phi (Statlib.Imported.IntermediateMixed.unitCube d) p)
          (fun _ : Fin 2 => (Pi.single k (1 : ℝ) : Fin d → ℝ)))
        0 := by
  /- @proof-region region.target-node.session.ac53b6d0d5327a78 begin -/
  intro d k Phi hPhi p hp hk0 hk1
  let E : Fin d → ℝ := Pi.single k (1 : ℝ)
  have hcube : Statlib.Imported.IntermediateMixed.unitCube d = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    ext x
    show x ∈ Set.Icc (0 : Fin d → ℝ) 1 ↔ x ∈ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
    simp only [Set.mem_univ_pi, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h => fun i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hUD : UniqueDiffOn ℝ (Statlib.Imported.IntermediateMixed.unitCube d) := by
    rw [hcube]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc zero_lt_one)
  have hpcoord : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    have hI : p ∈ Set.Icc (0 : Fin d → ℝ) 1 := hp
    intro i
    exact ⟨Pi.le_def.mp hI.1 i, Pi.le_def.mp hI.2 i⟩
  have hEself : E k = 1 := by
    show (Pi.single k (1 : ℝ) : Fin d → ℝ) k = 1
    simp [Pi.single_eq_same]
  have hEne : ∀ i : Fin d, i ≠ k → E i = 0 := by
    intro i hi
    show (Pi.single k (1 : ℝ) : Fin d → ℝ) i = 0
    simp [Pi.single_eq_of_ne, hi]
  have hline : ∀ᶠ τ : ℝ in nhds (0 : ℝ), p + τ • E ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    have hr : 0 < min (p k) (1 - p k) := lt_min hk0 (by linarith)
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with τ hτ
    show p + τ • E ∈ Set.Icc (0 : Fin d → ℝ) 1
    rw [Set.mem_Icc]
    refine ⟨Pi.le_def.mpr (fun i => ?_), Pi.le_def.mpr (fun i => ?_)⟩
    · by_cases h : i = k
      · rw [h]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hEself, smul_eq_mul, mul_one]
        linarith [hτ.1, min_le_left (p k) (1 - p k)]
      · have hz : E i = 0 := hEne i h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hz, smul_eq_mul, mul_zero, add_zero]
        exact (hpcoord i).1
    · by_cases h : i = k
      · rw [h]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, hEself, smul_eq_mul, mul_one]
        linarith [hτ.2, min_le_right (p k) (1 - p k)]
      · have hz : E i = 0 := hEne i h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, hz, smul_eq_mul, mul_zero, add_zero]
        exact (hpcoord i).2
  have hγ : HasDerivAt (fun τ : ℝ => p + τ • E) E 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => τ • E) E 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const E
    exact (hasDerivAt_const_add_iff p).2 h1
  have hcontF : ContDiffWithinAt ℝ (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) Phi (Statlib.Imported.IntermediateMixed.unitCube d) p :=
    hPhi.contDiffWithinAt hp
  have hcontG : ContDiffWithinAt ℝ (((1 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) p :=
    hcontF.fderivWithin_right hUD (by norm_num) hp
  have hderC : HasFDerivWithinAt (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d))
      (fderivWithin ℝ (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) p) (Statlib.Imported.IntermediateMixed.unitCube d) p :=
    (hcontG.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hderG : HasFDerivWithinAt (fun y => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) E)
      ((fderivWithin ℝ (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) p).flip E) (Statlib.Imported.IntermediateMixed.unitCube d) p := by
    have h := hderC.clm_apply (hasFDerivWithinAt_const E p (Statlib.Imported.IntermediateMixed.unitCube d))
    simpa using h
  have hderG0 : HasFDerivWithinAt (fun y => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) E)
      ((fderivWithin ℝ (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) p).flip E) (Statlib.Imported.IntermediateMixed.unitCube d)
      (p + (0 : ℝ) • E) := by
    have hp0 : p + (0 : ℝ) • E = p := by simp
    rw [hp0]
    exact hderG
  have hcomp : HasDerivAt (fun τ : ℝ => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) (p + τ • E)) E)
      (((fderivWithin ℝ (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) p).flip E) E) 0 := by
    have h := HasFDerivWithinAt.comp_hasDerivAt (f := fun τ : ℝ => p + τ • E) (f' := E)
      (l := fun y => (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d) y) E)
      (l' := (fderivWithin ℝ (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) p).flip E)
      (t := Statlib.Imported.IntermediateMixed.unitCube d) (x := (0 : ℝ)) hderG0 hγ hline
    simpa using h
  have hflip : ((fderivWithin ℝ (fderivWithin ℝ Phi (Statlib.Imported.IntermediateMixed.unitCube d)) (Statlib.Imported.IntermediateMixed.unitCube d) p).flip E) E
      = (iteratedFDerivWithin ℝ 2 Phi (Statlib.Imported.IntermediateMixed.unitCube d) p) (fun _ : Fin 2 => E) := by
    rw [iteratedFDerivWithin_two_apply Phi hUD hp]
    simp [ContinuousLinearMap.flip_apply]
  rw [hflip] at hcomp
  simpa [E] using hcomp
  /- @proof-region region.target-node.session.ac53b6d0d5327a78 end -/

end Statlib.Imported
end

