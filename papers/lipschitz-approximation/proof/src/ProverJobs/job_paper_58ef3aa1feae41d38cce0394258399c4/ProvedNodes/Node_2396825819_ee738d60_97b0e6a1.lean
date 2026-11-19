import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_2396825819_ee738d60 : ∀ (d : ℕ) (hd : 1 ≤ d) (f : (Fin d → ℝ) → ℝ) (ℓ : Fin d → ℕ)
    (a : (k : Fin d) → Fin (levK ℓ k)),
    (∀ (ν : Fin d → DiffSign),
        cellVertex ℓ a ν =
          (fun k => ((a k : ℝ) + 1 / 2) * mesh ℓ k +
            (match ν k with
              | DiffSign.neg => -(1 : ℝ)
              | DiffSign.zero => 0
              | DiffSign.pos => 1) * (mesh ℓ k / 2)))
    ∧ (∀ (ν : Fin d → DiffSign) (k : Fin d),
        cellVertex ℓ a ν k =
          ((a k : ℝ) + 1 / 2) * mesh ℓ k +
            (match ν k with
              | DiffSign.neg => -(1 : ℝ)
              | DiffSign.zero => 0
              | DiffSign.pos => 1) * (mesh ℓ k / 2))
    ∧ (∀ ν : Fin d → DiffSign, signWeight ν = ∏ k, DiffSign.weight (ν k))
    ∧ (dCoeff f ℓ a =
        ∑ ν : Fin d → DiffSign,
          (∏ k, DiffSign.weight (ν k)) *
            f (fun k => ((a k : ℝ) + 1 / 2) * mesh ℓ k +
              (match ν k with
                | DiffSign.neg => -(1 : ℝ)
                | DiffSign.zero => 0
                | DiffSign.pos => 1) * (mesh ℓ k / 2)))
    ∧ (∀ k : Fin d, 0 < mesh ℓ k ∧ mesh ℓ k ≤ 1)
    ∧ (∀ (k : Fin d) (ak : Fin (levK ℓ k)),
        mesh ℓ k / 2 ≤ ((ak : ℝ) + 1 / 2) * mesh ℓ k ∧
          ((ak : ℝ) + 1 / 2) * mesh ℓ k ≤ 1 - mesh ℓ k / 2)
    ∧ (∀ ν : Fin d → DiffSign, cellVertex ℓ a ν ∈ unitCube d) := by
  /- @proof-region region.target-node.session.ead717d5338b0439 begin -/
  intro d hd f ℓ a
  have hcoord : ∀ (ν : Fin d → DiffSign) (k : Fin d),
      cellVertex ℓ a ν k =
        ((a k : ℝ) + 1 / 2) * mesh ℓ k +
          (match ν k with
            | DiffSign.neg => -(1 : ℝ)
            | DiffSign.zero => 0
            | DiffSign.pos => 1) * (mesh ℓ k / 2) := by
    intro ν k
    cases hν : ν k <;>
      simp only [cellVertex, nodeCoord, hν] <;>
      ring
  have hmesh : ∀ k : Fin d, 0 < mesh ℓ k ∧ mesh ℓ k ≤ 1 := by
    intro k
    have hKpos : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by
      have h1 : 0 < levK ℓ k := by unfold levK; positivity
      exact_mod_cast h1
    have hK1 : (1 : ℝ) ≤ ((levK ℓ k : ℕ) : ℝ) := by
      have h1 : 1 ≤ levK ℓ k := Nat.succ_le_of_lt (by unfold levK; positivity)
      exact_mod_cast h1
    constructor
    · unfold mesh
      exact inv_pos.mpr hKpos
    · unfold mesh
      have h := (inv_le_inv₀ hKpos zero_lt_one).mpr hK1
      simpa using h
  have h6 : ∀ (k : Fin d) (ak : Fin (levK ℓ k)),
      mesh ℓ k / 2 ≤ ((ak : ℝ) + 1 / 2) * mesh ℓ k ∧
        ((ak : ℝ) + 1 / 2) * mesh ℓ k ≤ 1 - mesh ℓ k / 2 := by
    intro k ak
    have hKpos : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by
      have h1 : 0 < levK ℓ k := by unfold levK; positivity
      exact_mod_cast h1
    have hKne : ((levK ℓ k : ℕ) : ℝ) ≠ 0 := ne_of_gt hKpos
    have hhpos : 0 < mesh ℓ k := (hmesh k).1
    have hKmul : ((levK ℓ k : ℕ) : ℝ) * mesh ℓ k = 1 := by
      unfold mesh
      exact mul_inv_cancel₀ hKne
    have hak_le : (ak : ℝ) + 1 ≤ ((levK ℓ k : ℕ) : ℝ) := by
      have h1 : (ak : ℕ) + 1 ≤ levK ℓ k := Nat.succ_le_of_lt ak.isLt
      exact_mod_cast h1
    have hak_nonneg : (0 : ℝ) ≤ (ak : ℝ) := by positivity
    have hprod : ((ak : ℝ) + 1) * mesh ℓ k ≤ 1 := by
      calc ((ak : ℝ) + 1) * mesh ℓ k
          ≤ ((levK ℓ k : ℕ) : ℝ) * mesh ℓ k :=
            mul_le_mul_of_nonneg_right hak_le (le_of_lt hhpos)
        _ = 1 := hKmul
    constructor
    · nlinarith [mul_nonneg hak_nonneg (le_of_lt hhpos)]
    · nlinarith [hprod]
  have hcube : ∀ ν : Fin d → DiffSign, cellVertex ℓ a ν ∈ unitCube d := by
    intro ν
    simp only [unitCube, Set.mem_setOf_eq]
    intro k
    rw [Set.mem_Icc]
    rw [hcoord ν k]
    have hb := h6 k (a k)
    have hhpos : 0 < mesh ℓ k := (hmesh k).1
    cases hνk : ν k
    · simp only [hνk]
      constructor
      · nlinarith [hb.1, hhpos]
      · nlinarith [hb.2, hhpos]
    · simp only [hνk]
      constructor <;> nlinarith [hb.1, hb.2, hhpos]
    · simp only [hνk]
      constructor <;> nlinarith [hb.1, hb.2, hhpos]
  refine ⟨?_, hcoord, ?_, ?_, hmesh, h6, hcube⟩
  · intro ν
    funext k
    exact hcoord ν k
  · intro ν
    rfl
  · unfold dCoeff
    apply Finset.sum_congr rfl
    intro ν _
    have hs : signWeight ν = ∏ k, DiffSign.weight (ν k) := rfl
    have hcv : cellVertex ℓ a ν =
        (fun k => ((a k : ℝ) + 1 / 2) * mesh ℓ k +
          (match ν k with
            | DiffSign.neg => -(1 : ℝ)
            | DiffSign.zero => 0
            | DiffSign.pos => 1) * (mesh ℓ k / 2)) := by
      funext k
      exact hcoord ν k
    rw [hs, hcv]
  /- @proof-region region.target-node.session.ead717d5338b0439 end -/

end
end Statlib.Imported

