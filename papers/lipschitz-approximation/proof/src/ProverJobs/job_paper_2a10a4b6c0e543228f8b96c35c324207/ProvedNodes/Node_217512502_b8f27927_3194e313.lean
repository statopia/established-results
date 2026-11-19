import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1576025645_805a1376_10c1dbe6
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_169257841_b02de7b6_6d5e8479
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported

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
theorem statopia_math_node_217512502_b8f27927 : ∀ (d : ℕ) (hd : 1 ≤ d),
    ∃ beta : ℝ, 1 ≤ beta ∧
      (∀ (D W : ℕ) (G : ℝ) (Phi : (Fin d → ℝ) → ℝ),
        1 ≤ D → 0 ≤ G →
        (∃ (p : ℕ → ℕ) (Theta : SSNP.Representation D p) (h0 : p 0 = d)
            (hout : p (D + 1) = 1),
          SSNP.width D p ≤ W ∧ SSNP.rho Theta ≤ G ∧
            ∀ x : Fin d → ℝ,
              Phi x =
                SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0)) →
        W ≤ W0 d →
          ∃ (D' : ℕ) (R : LNN.FNNRep d D'),
            R.width ≤ W0 d ∧ (D' : ℝ) ≤ beta * (1 + (D : ℝ)) ∧
              R.rho ≤ beta * max 1 G ∧
                ∀ x : Fin d → ℝ, x ∈ unitCube d → R.toFun x = Phi x) ∧
      (∀ (D : ℕ) (p : ℕ → ℕ) (G : ℝ) (Theta : SSNP.Representation D p)
        (h0 : p 0 = d) (hout : p (D + 1) = 1),
        0 ≤ G →
        SSNP.width D p ≤ W0 d → SSNP.rho Theta ≤ G →
          ∃ (D' : ℕ) (R : LNN.FNNRep d D'),
            R.width ≤ W0 d ∧ (D' : ℝ) ≤ beta * (1 + (D : ℝ)) ∧
              R.rho ≤ beta * max 1 G ∧
                ∀ x : Fin d → ℝ, x ∈ unitCube d →
                  R.toFun x =
                    SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0)) := by
  /- @proof-region region.target-node.session.45ddfa7c45c128f6 begin -/
  intro d hd
  have hwidth : ∀ (D : ℕ) (p : ℕ → ℕ), p 0 = d → p (D + 1) = 1 → SSNP.width D p ≤ W0 d →
      ∃ q : ℕ → ℕ, q 0 = d ∧ q (D + 1) = 1 ∧ (∀ n, n ≤ D + 1 → 0 < q n) ∧
        (∀ n, n ≤ D + 1 → q n ≤ W0 d) ∧ (∀ n, p n ≤ q n) := by
    intro D p h0 hout hw
    have hdW : d ≤ W0 d := by
      have h2 : 1 ≤ 12 * 2 ^ d :=
        Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) d))
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * (12 * 2 ^ d) := Nat.mul_le_mul_left d h2
        _ = 12 * d * 2 ^ d := by ring
        _ = W0 d := rfl
    have hW1 : 1 ≤ W0 d := Nat.succ_le_of_lt (by
      show 0 < 12 * d * 2 ^ d
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) hd) (pow_pos (by norm_num) d))
    have hp : ∀ n, n ≤ D + 1 → p n ≤ W0 d := by
      intro n hn
      have hmem : n ∈ Finset.range (D + 2) := Finset.mem_range.mpr (by omega)
      have h1 : p n ≤ (Finset.range (D + 2)).sup p := Finset.le_sup (f := p) hmem
      exact le_trans h1 hw
    have hq0 : max (p 0) 1 = d := by
      rw [h0]
      exact le_antisymm (max_le le_rfl hd) (le_max_left _ _)
    have hq1 : max (p (D + 1)) 1 = 1 := by
      rw [hout]
      exact le_antisymm (max_le le_rfl le_rfl) (le_max_left _ _)
    exact ⟨fun n => max (p n) 1, hq0, hq1,
      fun n _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
      fun n hn => max_le (hp n hn) hW1,
      fun n => le_max_left _ _⟩
  let mkR : ∀ (D : ℕ) (q : ℕ → ℕ), q 0 = d → q (D + 1) = 1 →
      (∀ n, n ≤ D + 1 → 0 < q n) → (∀ n, n ≤ D + 1 → q n ≤ W0 d) →
      ∀ (p : ℕ → ℕ), p 0 = d → p (D + 1) = 1 → SSNP.Representation D p → LNN.FNNRep d D :=
    fun D q hq0 hql hqpos hqle p h0 hout Theta =>
      { p := q
        hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
        hp_zero := hq0
        hp_last := hql
        W := fun n i j =>
          if hn : n < D + 1 then
            if hi : (i : ℕ) < p (n + 1) then
              if hj : (j : ℕ) < p n then Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0
            else 0
          else 0
        b := fun n i =>
          if hn : n < D + 1 then
            if hi : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ else 0
          else 0 }
  have hwidthR : ∀ (D : ℕ) (q : ℕ → ℕ) (hq0 : q 0 = d) (hql : q (D + 1) = 1)
      (hqpos : ∀ n, n ≤ D + 1 → 0 < q n) (hqle : ∀ n, n ≤ D + 1 → q n ≤ W0 d)
      (p : ℕ → ℕ) (h0 : p 0 = d) (hout : p (D + 1) = 1)
      (Theta : SSNP.Representation D p),
      (mkR D q hq0 hql hqpos hqle p h0 hout Theta).width ≤ W0 d := by
    intro D q hq0 hql hqpos hqle p h0 hout Theta
    show (Finset.range (D + 2)).sup (fun l => q l) ≤ W0 d
    exact Finset.sup_le (fun l hl => hqle l (by
      have h := Finset.mem_range.mp hl
      omega))
  obtain ⟨c, hc, hrhocore⟩ := statopia_math_node_1576025645_805a1376 d hd
  have hfuncrep : ∀ (D : ℕ) (q : ℕ → ℕ) (hq0 : q 0 = d) (hql : q (D + 1) = 1)
      (hqpos : ∀ n, n ≤ D + 1 → 0 < q n) (hqle : ∀ n, n ≤ D + 1 → q n ≤ W0 d)
      (p : ℕ → ℕ) (h0 : p 0 = d) (hout : p (D + 1) = 1)
      (hpq : ∀ n, p n ≤ q n)
      (Theta : SSNP.Representation D p) (x : Fin d → ℝ),
      (mkR D q hq0 hql hqpos hqle p h0 hout Theta).toFun x
        = SSNP.netFun Theta (fun i => x (Fin.cast h0 i)) (Fin.cast hout.symm 0) := by
    intro D q hq0 hql hqpos hqle p h0 hout hpq Theta x
    exact statopia_math_node_169257841_b02de7b6 d (W0 d) D p q h0 hout hq0 hql hqpos hqle
      (fun n _ => hpq n) Theta x
  have hdepth : ∀ D : ℕ, (D : ℝ) ≤ c * (1 + (D : ℝ)) := by
    intro D
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hmul : (D : ℝ) ≤ c * (D : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hc hD0
    nlinarith
  have hc0 : (0 : ℝ) ≤ c := le_trans (by norm_num : (0 : ℝ) ≤ 1) hc
  have hrhotrans : ∀ (D : ℕ) (q : ℕ → ℕ) (hq0 : q 0 = d) (hql : q (D + 1) = 1)
      (hqpos : ∀ n, n ≤ D + 1 → 0 < q n) (hqle : ∀ n, n ≤ D + 1 → q n ≤ W0 d)
      (p : ℕ → ℕ) (h0 : p 0 = d) (hout : p (D + 1) = 1)
      (hpq : ∀ n, p n ≤ q n)
      (Theta : SSNP.Representation D p) (G : ℝ), SSNP.rho Theta ≤ G →
      (mkR D q hq0 hql hqpos hqle p h0 hout Theta).rho ≤ c * max 1 G := by
    intro D q hq0 hql hqpos hqle p h0 hout hpq Theta G hG
    refine le_trans (hrhocore (W0 d) D q hq0 hql hqpos hqle p h0 hout (fun n _ => hpq n) Theta) ?_
    exact mul_le_mul_of_nonneg_left (le_trans hG (le_max_right _ _)) hc0
  refine ⟨c, hc, ?_, ?_⟩
  · rintro D W G Phi hD hG ⟨p, Theta, h0, hout, hw, hr, hfun⟩ hW
    obtain ⟨q, hq0, hql, hqpos, hqle, hpq⟩ := hwidth D p h0 hout (le_trans hw hW)
    exact ⟨D, mkR D q hq0 hql hqpos hqle p h0 hout Theta,
      hwidthR D q hq0 hql hqpos hqle p h0 hout Theta, hdepth D,
      hrhotrans D q hq0 hql hqpos hqle p h0 hout hpq Theta G hr,
      fun x hx => (hfuncrep D q hq0 hql hqpos hqle p h0 hout hpq Theta x).trans (hfun x).symm⟩
  · rintro D p G Theta h0 hout hG hw hr
    obtain ⟨q, hq0, hql, hqpos, hqle, hpq⟩ := hwidth D p h0 hout hw
    exact ⟨D, mkR D q hq0 hql hqpos hqle p h0 hout Theta,
      hwidthR D q hq0 hql hqpos hqle p h0 hout Theta, hdepth D,
      hrhotrans D q hq0 hql hqpos hqle p h0 hout hpq Theta G hr,
      fun x hx => hfuncrep D q hq0 hql hqpos hqle p h0 hout hpq Theta x⟩
  /- @proof-region region.target-node.session.45ddfa7c45c128f6 end -/

end

end Statlib.Imported

