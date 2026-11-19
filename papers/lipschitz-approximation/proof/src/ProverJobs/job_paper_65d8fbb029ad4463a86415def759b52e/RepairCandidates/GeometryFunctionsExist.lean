import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle3

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
private theorem native_cross_statopia_math_node_223618666_151d41a5 : ∀ (d : ℕ) (hd : 2 ≤ d)
    (ℓ : Fin d → ℕ) (k : Fin d)
    (Y : Fin 2 → ℕ → ℝ → ℝ)
    (hY0 : ∀ (γ : Fin 2) (x : ℝ), Y γ 0 x = 0)
    (hYstep : ∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y γ (n : ℕ) x)
            (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
        else Y γ (n : ℕ) x),
    (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
          ∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
            if (b : ℕ) ≤ (n : ℕ) ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0) ∧
    (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      0 ≤ Y γ ((n : ℕ) + 1) x ∧
        Y γ ((n : ℕ) + 1) x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) ∧
    (∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      (a : ℕ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x →
        x < ((a : ℕ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) x =
            if (a : ℕ) % 2 = (γ : ℕ) then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x else 0) ∧
    (∀ (γ : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0) := native_cross_bundle_3.2.2.2.2.2.1


theorem source_geometry_functions_exist (d:ℕ) (hd:2 ≤ d) (ℓ:Fin d→ℕ) :
    ∃Y:Fin d→Fin 2→(Fin d→ℝ)→ℝ,
      (∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
      x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2) ∧
      (∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : Fin d → ℝ),
      (a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x k →
        x k < ((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
              Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (x k) ∧
            Y k ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0) ∧
      (∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k →
      ∀ x : Fin d → ℝ, x k = (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k → Y k gamma x = 0) := by
  let Yr : Fin d → Fin 2 → ℕ → ℝ → ℝ := fun k gamma m t =>
    Nat.rec (0 : ℝ)
      (fun n ih =>
        if hn : n < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k then
          (if n % 2 = (gamma : ℕ) then
            max ih ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k).rpow (1 / 2) *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (t - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨n, hn⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 -
                max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨n, hn⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - t) 0))
          else ih)
        else ih) m
  let Y : Fin d → Fin 2 → (Fin d → ℝ) → ℝ := fun k gamma x => Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k)
  have hYrec0 : ∀ (k : Fin d) (gamma : Fin 2) (t : ℝ), Yr k gamma 0 t = 0 := by
    intro k gamma t
    rfl
  have hYrecstep : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (gamma : Fin 2) (t : ℝ),
      Yr k gamma ((n : ℕ) + 1) t =
        if (n : ℕ) % 2 = (gamma : ℕ) then
          max (Yr k gamma (n : ℕ) t)
            ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k).rpow (1 / 2) *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (t - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 -
                max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - t) 0))
        else Yr k gamma (n : ℕ) t := by
    intro k n gamma t
    dsimp only [Yr]
    rw [dif_pos n.isLt]
  have hmeshpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
    intro k
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
    positivity
  have hrpow : ∀ k : Fin d,
      Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2 = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
    intro k
    have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    have h1 : Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2 + 1) = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      have h' := Real.rpow_add (hmeshpos k) (1 / 2) (1 : ℝ)
      simpa using h'
    rw [h32, h1]
  have hKpos : ∀ k : Fin d, 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
    intro k
    have h : 0 < 2 ^ ℓ k := Nat.pow_pos (by norm_num : (0 : ℕ) < 2)
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
    omega
  have hy1 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
      x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2 := by
    intro k hk gamma x hx
    have hchild := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
      (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
    obtain ⟨-, hbd, -, -⟩ := hchild
    have h2 : ((⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k - 1, by have := hKpos k; omega⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) : ℕ) + 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k - 1 + 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k
      exact Nat.sub_add_cancel (hKpos k)
    have h1 : 0 ≤ Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ∧
        Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
      have h := hbd (⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k - 1, by have := hKpos k; omega⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) gamma (x k)
      rwa [h2] at h
    change 0 ≤ Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ∧
      Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2
    exact ⟨h1.1, by rw [hrpow k]; exact h1.2⟩
  have hy2 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : Fin d → ℝ),
      (a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x k →
        x k < ((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
              Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (x k) ∧
            Y k ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0 := by
    intro k hk a x hlo hhi
    have hchild := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
      (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
    obtain ⟨-, -, hint, -⟩ := hchild
    constructor
    · have h := hint a ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ (x k) hlo hhi
      have hidx : (((⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ : Fin 2)) : ℕ)
          = (a : ℕ) % 2 := rfl
      rw [if_pos hidx] at h
      simpa only [Y] using h
    · have h := hint a ⟨1 - (a : ℕ) % 2,
          (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ (x k) hlo hhi
      have hidx : ¬ ((a : ℕ) % 2 = ((⟨1 - (a : ℕ) % 2,
          (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ : Fin 2) : ℕ)) := by
        show ¬ ((a : ℕ) % 2 = 1 - (a : ℕ) % 2)
        omega
      rw [if_neg hidx] at h
      simpa only [Y] using h
  have hy3 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k →
      ∀ x : Fin d → ℝ, x k = (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k → Y k gamma x = 0 := by
    intro k hk gamma b hb x hx
    have hchild := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
      (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
    obtain ⟨-, -, -, hzero⟩ := hchild
    have hz := hzero gamma b hb
    simpa only [Y, hx] using hz
  exact ⟨Y,hy1,hy2,hy3⟩
end
end Statlib.Imported
#print axioms Statlib.Imported.source_geometry_functions_exist

