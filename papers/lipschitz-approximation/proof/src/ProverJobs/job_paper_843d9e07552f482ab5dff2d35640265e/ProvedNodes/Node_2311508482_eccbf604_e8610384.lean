import Lean
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Vocabulary
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Base
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_2209811966_b8a0d1f5_c89429e9
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_3128805250_e76be779_f86099ec
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_3701650223_92a711f9_7cb9638a

namespace PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e


open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported.FNN

open scoped BigOperators
open Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
attribute [local instance] Classical.propDecidable

set_option autoImplicit false in
theorem statopia_math_node_2311508482_eccbf604 : ∀ (d : ℕ) (hd : 2 ≤ d) (c t h : ℝ)
    (M β : Idx d → ℝ),
  let Ms : ℝ := MStar c M
  let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
    if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
    else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
    else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
    else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
    else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
    else (if j.1 = i.1 - (d + 1) then -Ms else 0)
  let bV : Fin (2 * d + 2) → ℝ := fun i =>
    if i.1 = d + 1 then -Ms * t
    else if i.1 = d + 2 then Ms * t
    else if hlate : d + 2 < i.1 then
      (by
        have hlt : i.1 - (d + 1) < d + 1 := by omega
        have hge : 2 ≤ i.1 - (d + 1) := by omega
        exact Ms * β ⟨⟨i.1 - (d + 1), hlt⟩, hge⟩)
    else 0
  let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
    if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
    else if r.1 = 1 then
      ((if j.1 = d + 1 then -(c / Ms) else 0) + (if j.1 = d + 2 then -(c / Ms) else 0)
        + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0))
    else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
    else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
  let dM : Fin (d + 2) → ℝ := fun r => if r.1 = 1 then c * h / 2 else 0
  let sq2 : ℝ := Real.sqrt 2
  let P : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ := fun r j =>
    if r.1 = 0 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
    else if r.1 = 1 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
    else if r.1 = 2 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
    else if r.1 = 3 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
    else (if j.1 = r.1 - 2 then (1 : ℝ) else 0)
  let W2 : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ := fun i j =>
    if i.1 = 0 then
      ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
        + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0))
    else (if j.1 = i.1 + 3 then (1 : ℝ) else 0)
  let Φ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x i =>
    ∑ j : Fin (d + 4), W2 i j *
      relu ((∑ k : Fin (2 * d + 2), (P * A) j k *
        relu ((∑ l : Fin (d + 1), V k l * x l) + bV k)) + (P.mulVec dM) j)
  Φ ∈ FSSNN 2 (2 * d + 2) (d + 1) (d + 1) (Real.sqrt (1 + (MStar c M) ^ 2)) := by
  /- @proof-region region.target-node.session.8074021fe7e72d23 begin -/
  intro d hd c t h M β
  dsimp only
  let Ms : ℝ := MStar c M
  let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
    if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
    else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
    else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
    else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
    else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
    else (if j.1 = i.1 - (d + 1) then -Ms else 0)
  let bV : Fin (2 * d + 2) → ℝ := fun i =>
    if i.1 = d + 1 then -Ms * t
    else if i.1 = d + 2 then Ms * t
    else if hlate : d + 2 < i.1 then
      (by
        have hlt : i.1 - (d + 1) < d + 1 := by omega
        have hge : 2 ≤ i.1 - (d + 1) := by omega
        exact Ms * β ⟨⟨i.1 - (d + 1), hlt⟩, hge⟩)
    else 0
  let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
    if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
    else if r.1 = 1 then
      ((if j.1 = d + 1 then -(c / Ms) else 0) + (if j.1 = d + 2 then -(c / Ms) else 0)
        + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0))
    else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
    else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
  let dM : Fin (d + 2) → ℝ := fun r => if r.1 = 1 then c * h / 2 else 0
  let sq2 : ℝ := Real.sqrt 2
  let P : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ := fun r j =>
    if r.1 = 0 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
    else if r.1 = 1 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
    else if r.1 = 2 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
    else if r.1 = 3 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
    else (if j.1 = r.1 - 2 then (1 : ℝ) else 0)
  let W2 : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ := fun i j =>
    if i.1 = 0 then
      ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
        + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0))
    else (if j.1 = i.1 + 3 then (1 : ℝ) else 0)
  let Φ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x i =>
    ∑ j : Fin (d + 4), W2 i j *
      relu ((∑ k : Fin (2 * d + 2), (P * A) j k *
        relu ((∑ l : Fin (d + 1), V k l * x l) + bV k)) + (P.mulVec dM) j)
  change Φ ∈ FSSNN 2 (2 * d + 2) (d + 1) (d + 1) (Real.sqrt (1 + (MStar c M) ^ 2))
  let p : ℕ → ℕ := fun m =>
    if m = 0 then d + 1 else if m = 1 then 2 * d + 2 else if m = 2 then d + 4 else d + 1
  let net : FNN 2 p :=
    { W := fun m => match m with
        | ⟨0, _⟩ => V
        | ⟨1, _⟩ => P * A
        | ⟨2, _⟩ => W2
      b := fun m => match m with
        | ⟨0, _⟩ => bV
        | ⟨1, _⟩ => P.mulVec dM
        | ⟨2, _⟩ => fun _ => (0 : ℝ) }
  refine ⟨p, net, rfl, rfl, ?_, ?_, ?_⟩
  · intro m
    fin_cases m <;> simp [p] <;> omega
  · exact statopia_math_node_3128805250_e76be779 d hd c t h M β
  · intro x
    let W1f : Fin (2 * d + 2) → ℝ := fun i => relu ((∑ j : Fin (d + 1), V i j * x j) + bV i)
    let W2f : Fin (d + 4) → ℝ :=
      fun i => relu ((∑ j : Fin (2 * d + 2), (P * A) i j * W1f j) + (P.mulVec dM) i)
    let W3f : Fin (d + 1) → ℝ := fun i => (∑ j : Fin (d + 4), W2 i j * W2f j) + 0
    let Vt : (m : ℕ) → (Fin (p m) → ℝ) := fun m =>
      match m with
      | 0 => x
      | 1 => W1f
      | 2 => W2f
      | 3 => W3f
      | _ => fun _ => 0
    refine ⟨Vt, rfl, ?_, ?_⟩
    · intro m
      fin_cases m <;> funext i <;> rfl
    · funext j
      dsimp only [Vt, W3f, W2f, W1f, Φ]
      rw [add_zero]
      rfl
  /- @proof-region region.target-node.session.8074021fe7e72d23 end -/

end

end Statlib.Imported

