import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1576025645_805a1376_10c1dbe6
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_169257841_b02de7b6_6d5e8479
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3137508331_a9a660a8_22f70cc9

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
theorem statopia_math_node_2740623781_60559a81 : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ G : ℝ, ∃ Ce : ℝ, ∃ Cdep : ℝ,
      (1 ≤ G) ∧ (0 < Ce) ∧ (0 < Cdep) ∧
      ∀ (M : ℕ), 1 ≤ M →
        ∃ D : ℕ, ∃ b : ℕ → ℝ,
          (D : ℝ) ≤ Cdep * ((M : ℝ) + 1) ∧
          (∀ l ∈ Finset.range (D + 1), 0 ≤ b l) ∧
          (∏ l ∈ Finset.range (D + 1), b l ≤ G) ∧
          ∃ T : LNN.FNNRep d D,
            T.width ≤ 10 * d ∧
            (∀ l ∈ Finset.range (D + 1), T.ssnpLayer l ≤ b l) ∧
            LNN.supNormOn (LNN.cube d) (fun x => T.toFun x - ∏ j : Fin d, x j) ≤
              Ce * Real.rpow 2 (-(2 * (M : ℝ))) := by
  /- @proof-region region.target-node.session.c7b2538df9fce34e begin -/
  classical
  intro d hd
  obtain ⟨beta, hbeta, hnorm⟩ := statopia_math_node_1576025645_805a1376 d (by omega)
  let C : ℝ := 3 * Real.sqrt (2 * Real.exp 1)
  have hC : 1 ≤ C := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hs : 1 ≤ Real.sqrt (2 * Real.exp 1) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      nlinarith
    dsimp [C]
    linarith
  let Ce : ℝ := 6 * ((2:ℝ)^d - 1)
  have hCe : 0 < Ce := by
    have hh : (1:ℝ) < 2^d := one_lt_pow₀ (by norm_num) (by omega : d ≠ 0)
    dsimp [Ce]
    linarith
  refine ⟨beta * C^d, Ce, (d:ℝ)+1, ?_, hCe, by positivity, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hbeta (one_le_pow₀ hC)
  intro M hM
  obtain ⟨D,p,Theta,hp0,hlast,hw,hD,hG,hrange,hzero,herr⟩ := statopia_math_node_3137508331_a9a660a8 d M hd hM
  let q : ℕ → ℕ := fun n => max (p n) 1
  have hq0 : q 0 = d := by simp [q, hp0, max_eq_left (show 1 ≤ d by omega)]
  have hql : q (D+1) = 1 := by simp [q, hlast]
  have hqpos : ∀ n, n ≤ D+1 → 0 < q n := fun n _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hqle : ∀ n, n ≤ D+1 → q n ≤ 10*d := by
    intro n hn
    have hp : p n ≤ 10*d := le_trans (Finset.le_sup (f:=p) (Finset.mem_range.mpr (by omega))) hw
    exact max_le hp (by omega)
  have hpq : ∀ n, n ≤ D+1 → p n ≤ q n := fun n _ => le_max_left _ _
  let R : LNN.FNNRep d D :=
    { p := q
      hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
      hp_zero := hq0
      hp_last := hql
      W := fun n i j =>
        if hn : n < D + 1 then
          if hi : (i : ℕ) < p (n + 1) then
            if hj : (j : ℕ) < p n then
              Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0
          else 0
        else 0
      b := fun n i =>
        if hn : n < D + 1 then
          if hi : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ else 0
        else 0 }
  have hval : ∀ x, R.toFun x = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta (fun i => x (Fin.cast hp0 i)) (Fin.cast hlast.symm 0) := by
    intro x
    exact statopia_math_node_169257841_b02de7b6 d (10*d) D p q hp0 hlast hq0 hql hqpos hqle hpq Theta x
  have hrho : R.rho ≤ beta*C^d := le_trans
    (hnorm (10*d) D q hq0 hql hqpos hqle p hp0 hlast hpq Theta)
    (mul_le_mul_of_nonneg_left hG (by linarith))
  have hnonneg : ∀ l, 0 ≤ R.ssnpLayer l := by
    intro l
    unfold LNN.FNNRep.ssnpLayer
    apply Real.sSup_nonneg
    rintro y ⟨I,_,J,_,rfl⟩
    unfold LNN.subOpNorm
    apply Real.sSup_nonneg
    rintro y ⟨x,_,rfl⟩
    exact Real.sqrt_nonneg _
  refine ⟨D,R.ssnpLayer,hD,fun l _ => hnonneg l,hrho,R,?_,fun l _ => le_rfl,?_⟩
  · exact Finset.sup_le (fun n hn => hqle n (by have h:=Finset.mem_range.mp hn; omega))
  · unfold LNN.supNormOn
    apply Real.sSup_le _ (mul_nonneg (le_of_lt hCe) (Real.rpow_nonneg (by norm_num) _))
    rintro y ⟨x,hx,rfl⟩
    change |R.toFun x - ∏ j, x j| ≤ _
    rw [hval]
    apply herr x
    have hh : ∀j, 0 ≤ x j ∧ x j ≤ 1 := by
      intro j
      exact hx j (Set.mem_univ j)
    exact ⟨fun j => (hh j).1,fun j => (hh j).2⟩


  /- @proof-region region.target-node.session.c7b2538df9fce34e end -/

end

end Statlib.Imported

