import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_1668152196_d85343bd_d8420616
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1988092689_ad37e172 : ∀ (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (M : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep d L),
    ∃ N : LNN.FNNRep d L,
      (∀ x : Fin d → ℝ, x ∈ LNN.cube d →
        N.toFun x =
          PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.toFun M x) ∧
      (N.width ≤
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.width M) ∧
      (N.rho ≤
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rho M) ∧
      (∀ g : (Fin d → ℝ) → ℝ,
        LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - g x) =
          PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.supNormOn
            (PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.cube d)
            (fun x =>
              PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.toFun M x -
                g x)) ∧
      (∀ (W : ℕ) (G eps : ℝ) (g : (Fin d → ℝ) → ℝ),
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.width M ≤ W →
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rho M ≤ G →
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.supNormOn
            (PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.cube d)
            (fun x =>
              PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.toFun M x -
                g x) ≤ eps →
        N.width ≤ W ∧ N.rho ≤ G ∧
          LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - g x) ≤ eps) := by
  /- @proof-region region.target-node.session.7d55696e6e6f203c begin -/
  intro d L hd hL M
  let N : LNN.FNNRep d L :=
    { p := M.p, hp_pos := M.hp_pos, hp_zero := M.hp_zero, hp_last := M.hp_last,
      W := M.W, b := M.b }
  have hwidth : N.width = M.width := rfl
  have hreal : ∀ x : Fin d → ℝ, x ∈ LNN.cube d →
      N.toFun x =
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.toFun M x := by
    intro x hx
    let Ea : (k : ℕ) → (Fin (M.p 0) → ℝ) → (Fin (M.p k) → ℝ) := fun k v =>
      Nat.rec (motive := fun k => Fin (M.p k) → ℝ) v
        (fun k ih i => (M.W k).mulVec (fun j => max (ih j) 0) i + M.b k i) k
    let Fa : (k : ℕ) → (Fin (M.p 0) → ℝ) → (Fin (M.p k) → ℝ) := fun k v =>
      Nat.rec (motive := fun k => (Fin (M.p 0) → ℝ) → Fin (M.p k) → ℝ) (fun v => v)
        (fun k ih v i => max ((M.W k).mulVec (ih v) i + M.b k i) 0) k v
    have hE0 : ∀ v : Fin (M.p 0) → ℝ, Ea 0 v = v := fun v => rfl
    have hF0 : ∀ v : Fin (M.p 0) → ℝ, Fa 0 v = v := fun v => rfl
    have hE : ∀ (k : ℕ) (v : Fin (M.p 0) → ℝ),
        Ea (Nat.succ k) v =
          fun i => (M.W k).mulVec (fun j => max (Ea k v j) 0) i + M.b k i :=
      fun k v => rfl
    have hF : ∀ (k : ℕ) (v : Fin (M.p 0) → ℝ),
        Fa (Nat.succ k) v = fun i => max ((M.W k).mulVec (Fa k v) i + M.b k i) 0 :=
      fun k v => rfl
    have key : ∀ (k : ℕ) (v : Fin (M.p 0) → ℝ), (∀ j, 0 ≤ v j) → ∀ i,
        Fa (Nat.succ k) v i = max (Ea (Nat.succ k) v i) 0 := by
      intro k
      induction k with
      | zero =>
        intro v hv i
        have hv' : ∀ j, max (v j) 0 = v j :=
          fun j => le_antisymm (max_le le_rfl (hv j)) (le_max_left _ _)
        simp only [hF 0 v, hF0, hE 0 v, hE0, hv']
      | succ k ih =>
        intro v hv i
        have hIH : Fa (Nat.succ k) v = fun j => max (Ea (Nat.succ k) v j) 0 :=
          funext fun j => ih v hv j
        simp only [hF (Nat.succ k) v, hIH, hE (Nat.succ k) v]
    obtain ⟨kk, rfl⟩ : ∃ kk, L = Nat.succ kk := ⟨L - 1, by omega⟩
    have hxn : ∀ j : Fin (M.p 0), 0 ≤ x (Fin.cast M.hp_zero j) := by
      intro j
      have h1 : x ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := hx
      exact (Set.mem_univ_pi.mp h1 (Fin.cast M.hp_zero j)).1
    have hkey : Fa (Nat.succ kk) (fun i => x (Fin.cast M.hp_zero i))
        = fun i => max (Ea (Nat.succ kk) (fun i => x (Fin.cast M.hp_zero i)) i) 0 :=
      funext fun i => key kk (fun i => x (Fin.cast M.hp_zero i)) hxn i
    have hidx : (Fin.cast N.hp_last.symm (0 : Fin 1) : Fin (M.p (Nat.succ kk + 1)))
        = ⟨0, by have h2 : M.p (Nat.succ kk + 1) = 1 := M.hp_last; omega⟩ := Fin.ext rfl
    have hNfun : N.toFun x =
        Ea (Nat.succ (Nat.succ kk)) (fun i => x (Fin.cast M.hp_zero i))
          (Fin.cast N.hp_last.symm (0 : Fin 1)) := rfl
    have hMfun :
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.toFun M x =
          (fun i => (M.W (Nat.succ kk)).mulVec
            (Fa (Nat.succ kk) (fun i => x (Fin.cast M.hp_zero i))) i + M.b (Nat.succ kk) i)
            ⟨0, by have h2 : M.p (Nat.succ kk + 1) = 1 := M.hp_last; omega⟩ := rfl
    simp only [hNfun, hE (Nat.succ kk) (fun i => x (Fin.cast M.hp_zero i)), ← hkey, hMfun,
      hidx]
  have hrho :
      N.rho ≤ PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rho M :=
    statopia_math_node_1668152196_d85343bd d L hd hL M N rfl
  have hsup : ∀ g : (Fin d → ℝ) → ℝ,
      LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - g x) =
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.supNormOn
          (PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.cube d)
          (fun x =>
            PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.toFun M x -
              g x) := by
    intro g
    have hcube :
        PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.cube d = LNN.cube d := rfl
    have himg : (fun x => |N.toFun x - g x|) '' LNN.cube d =
        (fun x =>
          |PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.toFun M x -
            g x|) '' LNN.cube d := by
      ext y
      constructor
      · rintro ⟨x, hx, hxp⟩
        exact ⟨x, hx, by simpa only [hreal x hx] using hxp⟩
      · rintro ⟨x, hx, hxp⟩
        exact ⟨x, hx, by simpa only [hreal x hx] using hxp⟩
    simp only [LNN.supNormOn,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.supNormOn, hcube, himg]
  refine ⟨N, hreal, le_of_eq hwidth, hrho, hsup, ?_⟩
  · intro W G eps g hW hG heps
    exact ⟨le_trans (le_of_eq hwidth) hW, le_trans hrho hG, by rw [hsup g]; exact heps⟩
  /- @proof-region region.target-node.session.7d55696e6e6f203c end -/

end Statlib.Imported

