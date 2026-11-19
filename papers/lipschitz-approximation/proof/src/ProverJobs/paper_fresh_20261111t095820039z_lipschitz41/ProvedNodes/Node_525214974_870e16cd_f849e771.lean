import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_2543007454_06e3edf8_af655ece
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_4212480208_39076fc8_cb850cef
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7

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
open PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_525214974_870e16cd : ∀ (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (weight : Fin (L + 1) → Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ)
    (bias : Fin (L + 1) → (Fin (Wd d) → ℝ))
    (N : LNN.FNNRep d L)
    (hp_zero : N.p 0 = d)
    (hp_last : N.p (L + 1) = 1)
    (hp_mid : ∀ l : ℕ, 1 ≤ l → l ≤ L → N.p l = Wd d)
    (hW : ∀ (l : ℕ) (hl : l ≤ L)
        (i : Fin (N.p (l + 1))) (j : Fin (N.p l))
        (hi : (i : ℕ) < Wd d) (hj : (j : ℕ) < Wd d),
      N.W l i j = weight ⟨l, Nat.lt_succ_of_le hl⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩)
    (hb : ∀ (l : ℕ) (hl : l ≤ L)
        (i : Fin (N.p (l + 1))) (hi : (i : ℕ) < Wd d),
      N.b l i = bias ⟨l, Nat.lt_succ_of_le hl⟩ ⟨(i : ℕ), hi⟩),
    N.rho ≤ ReLUNet.rho d (⟨weight, bias⟩ : ReLUNet (Wd d) L) := by
  /- @proof-region region.target-node.session.d5429e52cd31e422 begin -/
  intro d L hd hL weight bias N hp_zero hp_last hp_mid hW hb
  classical
  dsimp only [ReLUNet.rho, ReLUNet.layers]
  have hofn0 : ∀ (α : Type) (f : Fin 1 → α), List.ofFn f = [f 0] := by
    intro α f
    rfl
  set Y : Fin (L + 1) → Set (Finset (Fin (Wd d))) :=
    Fin.cases ({Finset.univ.filter (fun i : Fin (Wd d) => (i : ℕ) < d)} : Set (Finset (Fin (Wd d))))
      (fun j : Fin L => admissibleSets (weight ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩)
        (bias ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩)) with hYdef
  have hY0 : Y 0 = ({Finset.univ.filter (fun i : Fin (Wd d) => (i : ℕ) < d)} :
      Set (Finset (Fin (Wd d)))) := by
    rw [hYdef]
    simp
  have hYs : ∀ (j : ℕ) (hj : j + 1 < L + 1),
      Y ⟨j + 1, hj⟩ = admissibleSets (weight ⟨j, Nat.lt_of_succ_lt hj⟩)
        (bias ⟨j, Nat.lt_of_succ_lt hj⟩) := by
    intro j hj
    rw [hYdef]
    simp
  have hlay := statopia_math_node_2543007454_06e3edf8 d L hd hL weight bias N hp_zero hp_last
    hp_mid hW hb Y hY0 hYs
  obtain ⟨hmid, hlast, hnonneg⟩ := hlay
  have hrho : N.rho = ∏ i : Fin (L + 1), N.ssnpLayer (i : ℕ) := by
    dsimp only [LNN.FNNRep.rho]
    exact (Fin.prod_univ_eq_prod_range (fun l => N.ssnpLayer l) (L + 1)).symm
  rw [hrho]
  have hofnS : ∀ (α : Type) (k : ℕ) (f : Fin (k + 1) → α),
      List.ofFn f = f 0 :: List.ofFn (fun i : Fin k => f i.succ) := by
    intro α k f
    simp [List.ofFn_eq_map]
  have key : ∀ (k : ℕ) (X : Set (Finset (Fin (Wd d))))
      (P : Fin (k + 1) → Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ × (Fin (Wd d) → ℝ))
      (Z : Fin (k + 1) → Set (Finset (Fin (Wd d)))) (A : Fin (k + 1) → ℝ),
      (∀ i, 0 ≤ A i) →
      (∀ (j : ℕ) (hj : j < k),
        A ⟨j, Nat.lt_succ_of_lt hj⟩ ≤
          layerNorm (P ⟨j, Nat.lt_succ_of_lt hj⟩).1 (Z ⟨j, Nat.lt_succ_of_lt hj⟩)
            (admissibleSets (P ⟨j, Nat.lt_succ_of_lt hj⟩).1
              (P ⟨j, Nat.lt_succ_of_lt hj⟩).2)) →
      (A ⟨k, Nat.lt_succ_self k⟩ ≤
          layerNorm (P ⟨k, Nat.lt_succ_self k⟩).1 (Z ⟨k, Nat.lt_succ_self k⟩)
            (outSet (Wd d))) →
      (∀ (j : ℕ) (hj : j + 1 < k + 1),
        Z ⟨j + 1, hj⟩ = admissibleSets (P ⟨j, Nat.lt_of_succ_lt hj⟩).1
          (P ⟨j, Nat.lt_of_succ_lt hj⟩).2) →
      Z 0 = X →
      ∏ i : Fin (k + 1), A i ≤ rhoList X (List.ofFn P) := by
    intro k
    induction k with
    | zero =>
      intro X P Z A hpos hmid' hlast' hZ hX
      have hnil : List.ofFn P = [P 0] := hofn0 _ P
      rw [hnil]
      rw [show rhoList X [P 0] = layerNorm (P 0).1 X (outSet (Wd d)) from rfl]
      have hp0 : ∏ i : Fin (0 + 1), A i = A 0 := by
        rw [Fin.prod_univ_succ]
        simp
      rw [hp0, ← hX]
      exact hlast'
    | succ k ih =>
      intro X P Z A hpos hmid' hlast' hZ hX
      rw [Fin.prod_univ_succ]
      have hstep' : rhoList X (List.ofFn P)
          = layerNorm (P 0).1 X (admissibleSets (P 0).1 (P 0).2) *
              rhoList (admissibleSets (P 0).1 (P 0).2)
                (List.ofFn (fun i : Fin (k + 1) => P i.succ)) := by
        have e1 := hofnS _ (k + 1) P
        have e2 := hofnS _ k (fun i : Fin (k + 1) => P i.succ)
        rw [e1, e2]
        rfl
      rw [hstep']
      have hA0 : A 0 ≤ layerNorm (P 0).1 X (admissibleSets (P 0).1 (P 0).2) := by
        rw [← hX]
        exact hmid' 0 (Nat.succ_pos k)
      have hIH := ih (admissibleSets (P 0).1 (P 0).2)
        (fun i : Fin (k + 1) => P i.succ) (fun i : Fin (k + 1) => Z i.succ)
        (fun i : Fin (k + 1) => A i.succ) (fun i => hpos i.succ)
        (fun j hj => hmid' (j + 1) (by omega)) hlast'
        (fun j hj => hZ (j + 1) (by omega)) (hZ 0 (by omega))
      exact mul_le_mul hA0 hIH (Finset.prod_nonneg (fun i _ => hpos i.succ))
        (le_trans (hpos 0) hA0)
  rw [← hY0]
  exact key L (Y 0) (fun ℓ => (weight ℓ, bias ℓ)) Y (fun i => N.ssnpLayer (i : ℕ))
    (fun i => hnonneg (i : ℕ) (by have h := i.isLt; omega))
    (fun j hj => hmid j hj) hlast (fun j hj => hYs j hj) rfl
  /- @proof-region region.target-node.session.d5429e52cd31e422 end -/

end Statlib.Imported

