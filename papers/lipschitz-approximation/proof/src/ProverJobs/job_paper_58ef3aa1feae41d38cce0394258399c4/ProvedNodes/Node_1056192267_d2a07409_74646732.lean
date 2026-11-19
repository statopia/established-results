import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1654039515_890a311e_b97d8c4b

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
theorem statopia_math_node_1056192267_d2a07409 : ∀ (S W : ℕ) (hSW : S ≤ W) (Adm : (Fin S → ℝ) → Prop) (L : List SSNN)
    (hdepth : ∀ (Th : SSNN) (hTh : Th ∈ L), Th.depth = 2)
    (hin : ∀ (Th : SSNN) (hTh : Th ∈ L), Th.dim 0 = S)
    (hout : ∀ (Th : SSNN) (hTh : Th ∈ L), Th.dim (Th.depth + 1) = S)
    (hwidth : ∀ (Th : SSNN) (hTh : Th ∈ L), ∀ j : ℕ, j ≤ 3 → Th.dim j ≤ W)
    (hnonneg : ∀ (Th : SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
      0 ≤ Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))
    (hAdm : ∀ (Th : SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u →
      Adm (fun i : Fin S =>
        Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))),
    ∃ Th : SSNN, ∃ hdin : Th.dim 0 = S, ∃ hdout : Th.dim (Th.depth + 1) = S,
      Th.depth = 2 * L.length ∧
      (∀ j : ℕ, j ≤ Th.depth + 1 → Th.dim j ≤ W) ∧
      ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
        Th.eval (fun k => u (Fin.cast hdin k)) (Fin.cast hdout.symm i) =
          L.foldl
            (fun v (Th0 : SSNN) =>
              if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then
                (fun iF : Fin S =>
                  Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
              else v) u i := by
  /- @proof-region region.target-node.session.3f9b06f32b798bab begin -/
  intro S W hSW Adm L hdepth hin hout hwidth hnonneg hAdm
  revert hdepth hin hout hwidth hnonneg hAdm
  induction L with
  | nil =>
    intro hdepth hin hout hwidth hnonneg hAdm
    refine ⟨⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩, rfl, rfl, ?_, ?_, ?_⟩
    · simp
    · intro j hj
      simpa using hSW
    · intro u hu i
      have key : (⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩ : SSNN).eval = (fun x => x) := by
        funext x ii
        simp [eval, evalAux]
        show Matrix.mulVec (1 : Matrix (Fin S) (Fin S) ℝ) x ii = x ii
        rw [Matrix.one_mulVec]
      rw [key]
      simp
  | cons B L' ih =>
    intro hdepth hin hout hwidth hnonneg hAdm
    obtain ⟨Θ', hdin', hdout', hdep', hwid', hev'⟩ :=
      ih (fun Th hTh => hdepth Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hin Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hout Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hwidth Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hnonneg Th (List.mem_cons_of_mem B hTh))
         (fun Th hTh => hAdm Th (List.mem_cons_of_mem B hTh))
    have hBmem : B ∈ B :: L' := by simp
    have hBd : B.depth = 2 := hdepth B hBmem
    have hB0 : B.dim 0 = S := hin B hBmem
    have hBout : B.dim (B.depth + 1) = S := hout B hBmem
    have hBw : ∀ j, j ≤ 3 → B.dim j ≤ W := hwidth B hBmem
    have hBws : ∀ j, j ≤ B.depth + 1 → B.dim j ≤ W := by
      intro j hj
      exact hBw j (by omega)
    obtain ⟨Θ, hΘdep, hΘin, hΘout, hΘw, hΘev⟩ :=
      statopia_math_node_1654039515_890a311e W S S B Θ' B.depth rfl hB0 hBout hdin' hBws hwid'
    refine ⟨Θ, hΘin, hΘout.trans hdout', ?_, hΘw, ?_⟩
    · rw [hΘdep, hBd, hdep']
      simp only [List.length_cons]
      ring
    · intro u hu i
      set g : Fin S → ℝ := (fun iF => B.eval (fun k => u (Fin.cast hB0 k)) (Fin.cast hBout.symm iF)) with hgdef
      have hAdmg : Adm g := by
        rw [hgdef]
        exact hAdm B hBmem u hu
      have hfB : (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u B = g := by
        rw [hgdef]
        show (if h : B.dim 0 = S ∧ B.dim (B.depth + 1) = S then (fun iF : Fin S => B.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else u) = (fun iF => B.eval (fun k => u (Fin.cast hB0 k)) (Fin.cast hBout.symm iF))
        rw [dif_pos (show B.dim 0 = S ∧ B.dim (B.depth + 1) = S from ⟨hB0, hBout⟩)]
      have hfold : (B :: L').foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u = L'.foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) g := by
        rw [show (B :: L').foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u = L'.foldl (fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) ((fun v (Th0 : SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u B) from rfl]
        rw [hfB]
      have hcast1 : Fin.cast (hΘout.trans hdout').symm i = Fin.cast hΘout.symm (Fin.cast hdout'.symm i) := by
        apply Fin.ext
        rfl
      have hinner : (fun q : Fin (Θ'.dim 0) => B.eval (fun j => u (Fin.cast hB0 j)) (Fin.cast (hdin'.trans (((congrArg (fun t => B.dim (t + 1)) rfl).trans hBout).symm)) q)) = (fun k : Fin (Θ'.dim 0) => g (Fin.cast hdin' k)) := by
        funext q
        rw [hgdef]
        congr 1
      rw [hcast1, hΘev u (Fin.cast hdout'.symm i), hinner, hev' g hAdmg i, ← hfold]
  /- @proof-region region.target-node.session.3f9b06f32b798bab end -/

end
end Statlib.Imported

