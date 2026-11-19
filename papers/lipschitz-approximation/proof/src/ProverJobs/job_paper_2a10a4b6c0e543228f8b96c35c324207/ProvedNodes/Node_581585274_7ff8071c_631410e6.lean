import Statlib.HighDim.Geometry.RIPConstruction
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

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
theorem statopia_math_node_581585274_7ff8071c : ∀ (d L : ℕ) (N : LNN.FNNRep d L) (a Q : ℕ → ℝ)
    (ha : ∀ k : ℕ, 0 < a k)
    (hQ : ∀ k : ℕ, Q k = ∏ j ∈ Finset.range (k + 1), a j)
    (hprod : ∏ k ∈ Finset.range (L + 1), a k = 1),
    let M : LNN.FNNRep d L :=
      { p := N.p
        hp_pos := N.hp_pos
        hp_zero := N.hp_zero
        hp_last := N.hp_last
        W := fun k => a k • N.W k
        b := fun k i => Q k * N.b k i }
    ∀ x : Fin d → ℝ, M.toFun x = N.toFun x := by
  /- @proof-region region.target-node.session.eed26c88308d95be begin -/
  intro d L N a Q ha hQ hprod
  dsimp only
  intro x
  let M : LNN.FNNRep d L :=
    { p := N.p
      hp_pos := N.hp_pos
      hp_zero := N.hp_zero
      hp_last := N.hp_last
      W := fun k => a k • N.W k
      b := fun k i => Q k * N.b k i }
  change M.toFun x = N.toFun x
  have hsmul : ∀ (m n : ℕ) (r : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ),
      (r • A).mulVec v = r • A.mulVec v := by
    intro m n r A v
    funext i
    simp only [Matrix.mulVec, Matrix.smul_apply, smul_eq_mul]
    show (∑ j, (r * A i j) * v j) = r * ∑ j, A i j * v j
    show (∑ j, (r * A i j) * v j) = r * ∑ j, A i j * v j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hW : ∀ k, M.W k = a k • N.W k := fun k => rfl
  have hb : ∀ (k : ℕ) (i : Fin (N.p (k + 1))), M.b k i = Q k * N.b k i := fun k i => rfl
  have hM0 : ∀ y : Fin (N.p 0) → ℝ, M.evalAux 0 y = y := fun y => rfl
  have hN0 : ∀ y : Fin (N.p 0) → ℝ, N.evalAux 0 y = y := fun y => rfl
  have hMs : ∀ (k : ℕ) (y : Fin (N.p 0) → ℝ),
      M.evalAux (k + 1) y = fun i => max ((M.W k).mulVec (M.evalAux k y) i + M.b k i) 0 :=
    fun k y => rfl
  have hNs : ∀ (k : ℕ) (y : Fin (N.p 0) → ℝ),
      N.evalAux (k + 1) y = fun i => max ((N.W k).mulVec (N.evalAux k y) i + N.b k i) 0 :=
    fun k y => rfl
  have hkey : ∀ (k : ℕ) (y : Fin (N.p 0) → ℝ),
      M.evalAux k y = (∏ j ∈ Finset.range k, a j) • N.evalAux k y := by
    intro k
    induction k with
    | zero =>
        intro y
        rw [hM0, hN0]
        simp
    | succ k ih =>
        intro y
        rw [hMs, hNs, hW k, ih]
        funext i
        rw [hb k i]
        simp only [Pi.smul_apply, smul_eq_mul]
        have hpre : (a k • N.W k).mulVec ((∏ j ∈ Finset.range k, a j) • N.evalAux k y) i
              + Q k * N.b k i
            = (∏ j ∈ Finset.range (k + 1), a j)
              * ((N.W k).mulVec (N.evalAux k y) i + N.b k i) := by
          rw [hsmul]
          rw [Statlib.HighDim.Geometry.mulVec_smul_vec (N.W k) (∏ j ∈ Finset.range k, a j)
            (N.evalAux k y)]
          rw [hQ k, Finset.prod_range_succ a k]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hpre]
        exact ((mul_max_of_nonneg (a := ∏ j ∈ Finset.range (k + 1), a j) _ 0
          (le_of_lt (Finset.prod_pos (fun j _ => ha j)))).trans (by rw [mul_zero])).symm
  have hprodL : (∏ j ∈ Finset.range L, a j) * a L = 1 := by
    rw [← Finset.prod_range_succ a L]
    exact hprod
  have h2 : a L * (∏ j ∈ Finset.range L, a j) = 1 := by
    rw [mul_comm]
    exact hprodL
  have hfun : ∀ (i : Fin (N.p (L + 1))),
      (M.W L).mulVec (M.evalAux L (fun j => x (Fin.cast N.hp_zero j))) i + M.b L i
        = (N.W L).mulVec (N.evalAux L (fun j => x (Fin.cast N.hp_zero j))) i + N.b L i := by
    intro i
    rw [hW L, hsmul, hb L i, hkey L,
      Statlib.HighDim.Geometry.mulVec_smul_vec (N.W L) (∏ j ∈ Finset.range L, a j)
        (N.evalAux L (fun j => x (Fin.cast N.hp_zero j))),
      smul_smul, h2, one_smul, hQ L, hprod, one_mul]
  exact hfun _
  /- @proof-region region.target-node.session.eed26c88308d95be end -/

end

end Statlib.Imported

