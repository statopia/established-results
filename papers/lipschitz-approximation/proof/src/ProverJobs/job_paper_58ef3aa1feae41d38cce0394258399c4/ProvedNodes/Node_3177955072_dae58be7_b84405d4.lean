import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_533325278_4ec11a17_381ceaf7
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_789728597_dd5d54ff_71542928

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
theorem statopia_math_node_3177955072_dae58be7 : ∀ (d : ℕ) (n : ℕ)
    (f : (Fin d → ℝ) → ℝ) (v : Fin d → ℕ)
    (h1 : ∀ w : Fin d → ℕ, (∑ j : Fin d, w j) < n →
      DifferentiableOn ℝ (partialDeriv w f) (unitCube d))
    (h2 : (∑ j : Fin d, v j) < n)
    (k : Fin d) (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    coordDerivWithin k (partialDeriv v f) x =
      partialDeriv (v + fun j : Fin d => if j = k then (1 : ℕ) else 0) f x := by
  /- @proof-region region.target-node.session.1caa51ce9d12dab0 begin -/
  intro d n f v h1 h2 k x hx
  have hcl_gen : ∀ (g : (Fin d → ℝ) → ℝ), DifferentiableOn ℝ g (unitCube d) →
      (∀ m : Fin d, DifferentiableOn ℝ (coordDerivWithin m g) (unitCube d)) →
      ∀ (a b : Fin d), ∀ y ∈ unitCube d,
        coordDerivWithin a (coordDerivWithin b g) y =
          coordDerivWithin b (coordDerivWithin a g) y := by
    intro g hg hg' a b y hy
    exact statopia_math_node_789728597_dd5d54ff d
      (Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.isLt)) g hg hg' a b y hy
  have hdir0 : dirList (fun _ : Fin d => (0 : ℕ)) = [] :=
    (statopia_math_node_533325278_4ec11a17 d).1
  have hdiradd : ∀ (w : Fin d → ℕ) (a : Fin d), (∀ j : Fin d, j < a → w j = 0) →
      dirList (w + fun j : Fin d => if j = a then (1 : ℕ) else 0) = a :: dirList w :=
    (statopia_math_node_533325278_4ec11a17 d).2.1
  have hdirhead : ∀ (w : Fin d → ℕ), (∑ j : Fin d, w j) ≠ 0 →
      ∃ a : Fin d, w a ≠ 0 ∧ (∀ j : Fin d, j < a → w j = 0) ∧
        dirList w = a :: dirList (w - fun j : Fin d => if j = a then (1 : ℕ) else 0) :=
    (statopia_math_node_533325278_4ec11a17 d).2.2
  have key : ∀ N : ℕ, ∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = N → (∑ j : Fin d, w j) < n →
      ∀ (a : Fin d) (y : Fin d → ℝ), y ∈ unitCube d →
        coordDerivWithin a (partialDeriv w f) y =
          partialDeriv (w + fun j : Fin d => if j = a then (1 : ℕ) else 0) f y := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N IH =>
      intro w hw hlt a y hy
      by_cases hsum0 : (∑ j : Fin d, w j) = 0
      · have hw0 : ∀ j : Fin d, w j = 0 := by
          have h : (∑ i ∈ Finset.univ, w i) = 0 := by simpa using hsum0
          exact fun j => (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_univ j)
        have hwfun : w = fun _ : Fin d => (0 : ℕ) := funext hw0
        have hwdir : dirList w = [] := by rw [hwfun, hdir0]
        have hleft : partialDeriv w f = f := by
          simp only [partialDeriv, hwdir]
          rfl
        have hsingle : dirList (fun j : Fin d => if j = a then (1 : ℕ) else 0) = [a] := by
          have h := hdiradd (fun _ : Fin d => (0 : ℕ)) a (fun j _ => rfl)
          have h' : ((fun _ : Fin d => (0 : ℕ)) + fun j : Fin d => if j = a then (1 : ℕ) else 0)
              = fun j : Fin d => if j = a then (1 : ℕ) else 0 := by
            funext j
            simp
          rw [h', hdir0] at h
          simpa using h
        have hright : partialDeriv (w + fun j : Fin d => if j = a then (1 : ℕ) else 0) f
            = coordDerivWithin a f := by
          have hwadd : w + (fun j : Fin d => if j = a then (1 : ℕ) else 0)
              = fun j : Fin d => if j = a then (1 : ℕ) else 0 := by
            funext j
            simp [hw0 j]
          rw [hwadd]
          simp only [partialDeriv, hsingle]
          rfl
        rw [hleft, hright]
      · obtain ⟨a₀, ha₀ne, ha₀min, hsplit⟩ := hdirhead w hsum0
        set u : Fin d → ℕ := w - fun j : Fin d => if j = a₀ then (1 : ℕ) else 0 with hu_def
        have hpu : partialDeriv w f = coordDerivWithin a₀ (partialDeriv u f) := by
          simp only [partialDeriv, hsplit]
          rfl
        have hwfun : w = u + fun j : Fin d => if j = a₀ then (1 : ℕ) else 0 := by
          funext j
          by_cases hj : j = a₀
          · rw [hj]
            have hpos : 1 ≤ w a₀ := Nat.one_le_iff_ne_zero.mpr ha₀ne
            simp [hu_def, Pi.add_apply, Nat.sub_add_cancel hpos]
          · simp [hu_def, Pi.add_apply, hj]
        have hsum_succ : ∀ (w' : Fin d → ℕ) (m : Fin d),
            (∑ j : Fin d, (w' + fun j : Fin d => if j = m then (1 : ℕ) else 0) j)
              = (∑ j : Fin d, w' j) + 1 := by
          intro w' m
          have hpt : (fun j : Fin d => (w' + fun j : Fin d => if j = m then (1 : ℕ) else 0) j)
              = fun j : Fin d => w' j + (if j = m then (1 : ℕ) else 0) := rfl
          rw [hpt, Finset.sum_add_distrib]
          congr 1
          simp
        have hwsum : (∑ j : Fin d, w j) = (∑ j : Fin d, u j) + 1 := by
          rw [hwfun]
          exact hsum_succ u a₀
        have hNn : N < n := by rw [← hw]; exact hlt
        have huN : (∑ j : Fin d, u j) < N := by
          rw [← hw, hwsum]
          exact Nat.lt_succ_self _
        have hun : (∑ j : Fin d, u j) < n := lt_trans huN hNn
        have IHu : ∀ (b : Fin d) (z : Fin d → ℝ), z ∈ unitCube d →
            coordDerivWithin b (partialDeriv u f) z =
              partialDeriv (u + fun j : Fin d => if j = b then (1 : ℕ) else 0) f z :=
          fun b z hz => IH (∑ j : Fin d, u j) huN u rfl hun b z hz
        rw [hpu]
        rcases lt_trichotomy a a₀ with hlt' | heq | hgt'
        · have hmin : ∀ j : Fin d, j < a → w j = 0 := fun j hj => ha₀min j (lt_trans hj hlt')
          have hdirX : dirList (w + fun j : Fin d => if j = a then (1 : ℕ) else 0) = a :: dirList w :=
            hdiradd w a hmin
          simp only [partialDeriv, hdirX, hsplit]
          rfl
        · rw [heq]
          have hdirX : dirList (w + fun j : Fin d => if j = a₀ then (1 : ℕ) else 0) = a₀ :: dirList w :=
            hdiradd w a₀ ha₀min
          simp only [partialDeriv, hdirX, hsplit]
          rfl
        · have hjne : ∀ j : Fin d, j < a₀ →
              (u + fun j : Fin d => if j = a then (1 : ℕ) else 0) j = 0 := by
            intro j hj
            have hjw : w j = 0 := ha₀min j hj
            have hja₀ : j ≠ a₀ := ne_of_lt hj
            have hja : j ≠ a := ne_of_lt (lt_trans hj hgt')
            simp [hu_def, Pi.add_apply, hjw, hja₀, hja]
          have hwadd : w + (fun j : Fin d => if j = a then (1 : ℕ) else 0)
              = (u + fun j : Fin d => if j = a then (1 : ℕ) else 0)
                + fun j : Fin d => if j = a₀ then (1 : ℕ) else 0 := by
            funext j
            by_cases hj : j = a₀
            · rw [hj]
              have hpos : 1 ≤ w a₀ := Nat.one_le_iff_ne_zero.mpr ha₀ne
              have hne : ¬ (a₀ = a) := ne_of_lt hgt'
              simp [hu_def, Pi.add_apply, hne, Nat.sub_add_cancel hpos]
            · simp [hu_def, Pi.add_apply, hj]
          have hdirX : dirList (w + fun j : Fin d => if j = a then (1 : ℕ) else 0)
              = a₀ :: dirList (u + fun j : Fin d => if j = a then (1 : ℕ) else 0) := by
            rw [hwadd]
            exact hdiradd _ a₀ hjne
          have hR : partialDeriv (w + fun j : Fin d => if j = a then (1 : ℕ) else 0) f y
              = coordDerivWithin a₀
                (partialDeriv (u + fun j : Fin d => if j = a then (1 : ℕ) else 0) f) y := by
            simp only [partialDeriv, hdirX]
            rfl
          rw [hR]
          have hEqOn : Set.EqOn
              (partialDeriv (u + fun j : Fin d => if j = a then (1 : ℕ) else 0) f)
              (coordDerivWithin a (partialDeriv u f)) (unitCube d) :=
            fun z hz => (IHu a z hz).symm
          have hcongr : coordDerivWithin a₀
                (partialDeriv (u + fun j : Fin d => if j = a then (1 : ℕ) else 0) f) y
              = coordDerivWithin a₀ (coordDerivWithin a (partialDeriv u f)) y := by
            show fderivWithin ℝ
                (partialDeriv (u + fun j : Fin d => if j = a then (1 : ℕ) else 0) f)
                (unitCube d) y (Pi.single a₀ (1 : ℝ))
              = fderivWithin ℝ (coordDerivWithin a (partialDeriv u f))
                (unitCube d) y (Pi.single a₀ (1 : ℝ))
            rw [fderivWithin_congr hEqOn (hEqOn hy)]
          rw [hcongr]
          have hg : DifferentiableOn ℝ (partialDeriv u f) (unitCube d) := h1 u hun
          have hg' : ∀ m : Fin d,
              DifferentiableOn ℝ (coordDerivWithin m (partialDeriv u f)) (unitCube d) := by
            intro m z hz
            have hsum_m : (∑ j : Fin d, (u + fun j : Fin d => if j = m then (1 : ℕ) else 0) j) < n := by
              rw [hsum_succ]
              exact lt_of_le_of_lt (Nat.succ_le_of_lt huN) hNn
            exact (h1 _ hsum_m z hz).congr (fun z' hz' => IHu m z' hz') (IHu m z hz)
          exact hcl_gen (partialDeriv u f) hg hg' a a₀ y hy
  exact key (∑ j : Fin d, v j) v rfl h2 k x hx
  /- @proof-region region.target-node.session.1caa51ce9d12dab0 end -/

end
end Statlib.Imported

