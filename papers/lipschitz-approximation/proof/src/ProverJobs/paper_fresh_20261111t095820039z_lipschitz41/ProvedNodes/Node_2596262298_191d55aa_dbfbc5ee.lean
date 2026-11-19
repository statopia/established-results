import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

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
theorem statopia_math_node_2596262298_191d55aa : ∀ (d u : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ ((u : ℕ∞) : WithTop ℕ∞) f (LNN.cube d))
    (alpha : Fin d → ℕ) (halpha : (∑ k, alpha k) ≤ u)
    (z : Fin d → ℝ)
    (hz : z ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))),
    LNN.multiDeriv alpha
        (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
        (fun w : Fin d → ℝ => f (w + fun _ => (1 / 2 : ℝ))) z =
      LNN.multiDeriv alpha (LNN.cube d) f (z + fun _ => (1 / 2 : ℝ)) := by
  /- @proof-region region.target-node.session.4a88eb03fb905a3a begin -/
  intro d u f hf alpha halpha z hz
  letI : VAdd (Fin d → ℝ) (Set (Fin d → ℝ)) := ⟨fun v s => (fun y => v + y) '' s⟩
  set c : Fin d → ℝ := fun _ => (1 / 2 : ℝ) with hc
  set Cdd : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) with hCdd
  have hcube : c +ᵥ Cdd = LNN.cube d := by
    show (fun y : Fin d → ℝ => c + y) '' Cdd = LNN.cube d
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy]
      intro i _
      have h1 : -(1 / 2 : ℝ) ≤ y i ∧ y i ≤ 1 / 2 := hy i (Set.mem_univ i)
      have h2 : c i = 1 / 2 := by rw [hc]
      show (0 : ℝ) ≤ c i + y i ∧ c i + y i ≤ 1
      rw [h2]
      constructor
      · nlinarith [h1.1]
      · nlinarith [h1.2]
    · intro hx
      refine ⟨fun i => x i - (1 / 2 : ℝ), ?_, ?_⟩
      · intro i _
        have h1 : (0 : ℝ) ≤ x i ∧ x i ≤ 1 := hx i (Set.mem_univ i)
        show -(1 / 2 : ℝ) ≤ x i - 1 / 2 ∧ x i - 1 / 2 ≤ 1 / 2
        constructor <;> linarith [h1.1, h1.2]
      · funext i
        have h2 : c i = 1 / 2 := by rw [hc]
        show c i + (x i - 1 / 2) = x i
        linarith
  have hstep : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      LNN.partialWithin k Cdd (fun w => g (w + c)) x
        = LNN.partialWithin k (c +ᵥ Cdd) g (x + c) := by
    intro k g x
    exact congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L (LNN.stdBasis k))
      (fderivWithin_comp_add_right (𝕜 := ℝ) (f := g) (x := x) (s := Cdd) c)
  have hiter : ∀ (n : ℕ) (k : Fin d) (G : (Fin d → ℝ) → ℝ),
      ((LNN.partialWithin k Cdd)^[n]) (fun w => G (w + c))
        = fun w => (((LNN.partialWithin k (c +ᵥ Cdd))^[n]) G) (w + c) := by
    intro n
    induction n with
    | zero =>
        intro k G
        rfl
    | succ n ih =>
        intro k G
        simp only [Function.iterate_succ_apply', ih k G]
        funext x
        exact hstep k (((LNN.partialWithin k (c +ᵥ Cdd))^[n]) G) x
  have hfold : ∀ (l : List (Fin d)) (G : (Fin d → ℝ) → ℝ),
      l.foldr (fun k g => ((LNN.partialWithin k Cdd)^[alpha k]) g) (fun w => G (w + c))
        = fun w =>
            (l.foldr (fun k g => ((LNN.partialWithin k (c +ᵥ Cdd))^[alpha k]) g) G) (w + c) := by
    intro l
    induction l with
    | nil =>
        intro G
        rfl
    | cons k l ih =>
        intro G
        simp only [List.foldr_cons, ih G]
        exact hiter (alpha k) k
          (l.foldr (fun k g => ((LNN.partialWithin k (c +ᵥ Cdd))^[alpha k]) g) G)
  have hmain := hfold (List.finRange d) f
  simp only [hcube] at hmain
  have hfin : LNN.multiDeriv alpha Cdd (fun w => f (w + c))
      = fun w => LNN.multiDeriv alpha (LNN.cube d) f (w + c) := hmain
  exact congrFun hfin z
  /- @proof-region region.target-node.session.4a88eb03fb905a3a end -/

end Statlib.Imported

