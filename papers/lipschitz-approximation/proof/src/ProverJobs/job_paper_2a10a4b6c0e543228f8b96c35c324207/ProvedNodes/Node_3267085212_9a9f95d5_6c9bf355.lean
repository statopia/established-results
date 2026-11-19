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
theorem statopia_math_node_3267085212_9a9f95d5 : ∀ (d L : ℕ) (N : LNN.FNNRep d L) (c : ℝ),
    ∃ M : LNN.FNNRep d L,
      M.width = N.width ∧
        (∀ x : Fin d → ℝ, M.toFun x = c * N.toFun x) ∧
        M.rho ≤ |c| * N.rho := by
  /- @proof-region region.target-node.session.403ddaedb7542655 begin -/
  intro d L N c
  classical
  letI instSmulSetR : SMul ℝ (Set ℝ) := ⟨fun a s => (fun y : ℝ => a * y) '' s⟩
  let W' : ∀ l : ℕ, Matrix (Fin (N.p (l + 1))) (Fin (N.p l)) ℝ :=
    fun l => if l = L then c • N.W l else N.W l
  let b' : ∀ l : ℕ, Fin (N.p (l + 1)) → ℝ :=
    fun l => if l = L then (fun j => c * N.b l j) else N.b l
  let M : LNN.FNNRep d L :=
    { p := N.p
      hp_pos := N.hp_pos
      hp_zero := N.hp_zero
      hp_last := N.hp_last
      W := W'
      b := b' }
  have hW : ∀ l : ℕ, M.W l = if l = L then c • N.W l else N.W l := fun l => rfl
  have hb : ∀ l : ℕ, M.b l = if l = L then (fun j => c * N.b l j) else N.b l := fun l => rfl
  have hWne : ∀ l : ℕ, l ≠ L → M.W l = N.W l := by
    intro l hl
    rw [hW l, if_neg hl]
  have hbne : ∀ l : ℕ, l ≠ L → M.b l = N.b l := by
    intro l hl
    rw [hb l, if_neg hl]
  have hWL : M.W L = c • N.W L := by
    rw [hW L]; exact if_pos rfl
  have hbL : M.b L = (fun j => c * N.b L j) := by
    rw [hb L]; exact if_pos rfl
  have hEval : ∀ k ≤ L, M.evalAux k = N.evalAux k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hkL : k < L := by omega
        have ihk : M.evalAux k = N.evalAux k := ih (by omega)
        funext x i
        show max (Matrix.mulVec (M.W k) (M.evalAux k x) i + M.b k i) 0
          = max (Matrix.mulVec (N.W k) (N.evalAux k x) i + N.b k i) 0
        rw [ihk, hWne k hkL.ne, hbne k hkL.ne]
  have htoFun : ∀ x : Fin d → ℝ, M.toFun x = c * N.toFun x := by
    intro x
    have hE : M.evalAux L (fun j => x (Fin.cast M.hp_zero j))
        = N.evalAux L (fun j => x (Fin.cast N.hp_zero j)) := by
      rw [hEval L le_rfl]
    have hMto : M.toFun x
        = Matrix.mulVec (M.W L) (M.evalAux L (fun j => x (Fin.cast M.hp_zero j)))
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (M.hp_pos (L + 1) le_rfl)⟩
          + M.b L ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (M.hp_pos (L + 1) le_rfl)⟩ := rfl
    have hNto : N.toFun x
        = Matrix.mulVec (N.W L) (N.evalAux L (fun j => x (Fin.cast N.hp_zero j)))
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (N.hp_pos (L + 1) le_rfl)⟩
          + N.b L ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (N.hp_pos (L + 1) le_rfl)⟩ := rfl
    rw [hMto, hNto, hE, hWL, hbL, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hrowFam : ∀ l ≤ L, M.rowFam l = N.rowFam l := by
    intro l hl
    by_cases h0 : l = 0
    · simp [LNN.FNNRep.rowFam, h0]
    · have hlm : l - 1 < L := by omega
      have h1 : M.rowFam l = (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0) : l - 1 + 1 = l) ▸
          (admissibleRows (M.W (l - 1)) (M.b (l - 1)) :
            Finset (Finset (Fin (N.p (l - 1 + 1))))) := by
        simp only [LNN.FNNRep.rowFam]
        exact dif_neg h0
      have h2 : N.rowFam l = (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0) : l - 1 + 1 = l) ▸
          (admissibleRows (N.W (l - 1)) (N.b (l - 1)) :
            Finset (Finset (Fin (N.p (l - 1 + 1))))) := by
        simp only [LNN.FNNRep.rowFam]
        exact dif_neg h0
      rw [h1, h2, hWne (l - 1) hlm.ne, hbne (l - 1) hlm.ne]
  have hrowAbove_lt : ∀ l, l < L → M.rowFamAbove l = N.rowFamAbove l := by
    intro l hl
    have h1 : M.rowFamAbove l = admissibleRows (M.W l) (M.b l) := by
      simp only [LNN.FNNRep.rowFamAbove]
      exact if_neg (by omega : ¬ (l + 1 = L + 1))
    have h2 : N.rowFamAbove l = admissibleRows (N.W l) (N.b l) := by
      simp only [LNN.FNNRep.rowFamAbove]
      exact if_neg (by omega : ¬ (l + 1 = L + 1))
    rw [h1, h2, hWne l hl.ne, hbne l hl.ne]
  have hsub : ∀ (W : Matrix (Fin (N.p (L + 1))) (Fin (N.p L)) ℝ)
      (I : Finset (Fin (N.p (L + 1)))) (J : Finset (Fin (N.p L))),
      subOpNorm (c • W) I J = |c| * subOpNorm W I J := by
    intro W I J
    have key : ∀ S : Set (Fin (N.p L) → ℝ),
        sSup ((fun x => Real.sqrt (∑ i ∈ I, (Matrix.mulVec (c • W) x i) ^ 2)) '' S)
          = |c| * sSup ((fun x => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) '' S) := by
      intro S
      have hstep : ∀ x : Fin (N.p L) → ℝ,
          Real.sqrt (∑ i ∈ I, (Matrix.mulVec (c • W) x i) ^ 2)
            = |c| * Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2) := by
        intro x
        have hmv : ∀ i, Matrix.mulVec (c • W) x i = c * Matrix.mulVec W x i := by
          intro i
          rw [Matrix.smul_mulVec]
          rfl
        have hsum : ∑ i ∈ I, (Matrix.mulVec (c • W) x i) ^ 2
            = c ^ 2 * ∑ i ∈ I, (Matrix.mulVec W x i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [hmv i, mul_pow]
        rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
      have himg : (fun x => Real.sqrt (∑ i ∈ I, (Matrix.mulVec (c • W) x i) ^ 2)) '' S
          = (fun y : ℝ => |c| * y) ''
              ((fun x => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) '' S) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨_, ⟨x, hx, rfl⟩, (hstep x).symm⟩
        · rintro ⟨z, ⟨x, hx, rfl⟩, hzy⟩
          exact ⟨x, hx, (hstep x).trans hzy⟩
      have hsm : (fun y : ℝ => |c| * y) ''
            ((fun x => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) '' S)
          = |c| • ((fun x => Real.sqrt (∑ i ∈ I, (Matrix.mulVec W x i) ^ 2)) '' S) := by
        ext y
        simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      rw [himg, hsm, Real.sSup_smul_of_nonneg (abs_nonneg c)]
      rfl
    unfold subOpNorm
    exact key _
  have hssnp_lt : ∀ l, l < L → M.ssnpLayer l = N.ssnpLayer l := by
    intro l hl
    have hA : M.rowFamAbove l = N.rowFamAbove l := hrowAbove_lt l hl
    have hJ : M.rowFam l = N.rowFam l := hrowFam l (le_of_lt hl)
    simp only [LNN.FNNRep.ssnpLayer, hA, hJ, hWne l hl.ne]
    rfl
  have hssnpL : M.ssnpLayer L = |c| * N.ssnpLayer L := by
    have hA : M.rowFamAbove L = N.rowFamAbove L := by
      simp [LNN.FNNRep.rowFamAbove]
    have hrowJ : M.rowFam L = N.rowFam L := hrowFam L le_rfl
    have hset : {y : ℝ | ∃ I ∈ M.rowFamAbove L, ∃ J ∈ M.rowFam L, y = subOpNorm (M.W L) I J}
        = |c| • {y : ℝ | ∃ I ∈ N.rowFamAbove L, ∃ J ∈ N.rowFam L, y = subOpNorm (N.W L) I J} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨I, hI, J, hJ, rfl⟩
        rw [hA] at hI
        rw [hrowJ] at hJ
        exact ⟨subOpNorm (N.W L) I J, ⟨I, hI, J, hJ, rfl⟩, by
          rw [hWL, hsub (N.W L) I J]⟩
      · rintro ⟨z, ⟨I, hI, J, hJ, rfl⟩, hzy⟩
        refine ⟨I, ?_, J, ?_, ?_⟩
        · rw [hA]; exact hI
        · rw [hrowJ]; exact hJ
        · rw [hWL, hsub (N.W L) I J]
          exact hzy.symm
    rw [show M.ssnpLayer L = sSup {y : ℝ | ∃ I ∈ M.rowFamAbove L, ∃ J ∈ M.rowFam L, y = subOpNorm (M.W L) I J} from rfl,
      show N.ssnpLayer L = sSup {y : ℝ | ∃ I ∈ N.rowFamAbove L, ∃ J ∈ N.rowFam L, y = subOpNorm (N.W L) I J} from rfl,
      hset, Real.sSup_smul_of_nonneg (abs_nonneg c)]
    rfl
  have hprod : (∏ l ∈ Finset.range L, M.ssnpLayer l) = ∏ l ∈ Finset.range L, N.ssnpLayer l := by
    refine Finset.prod_congr rfl ?_
    intro l hl
    exact hssnp_lt l (Finset.mem_range.mp hl)
  have hrho : M.rho = |c| * N.rho := by
    have h1 : M.rho = (∏ l ∈ Finset.range L, M.ssnpLayer l) * M.ssnpLayer L := by
      change (∏ l ∈ Finset.range (L + 1), M.ssnpLayer l)
        = (∏ l ∈ Finset.range L, M.ssnpLayer l) * M.ssnpLayer L
      rw [Finset.prod_range_succ]
    have h2 : N.rho = (∏ l ∈ Finset.range L, N.ssnpLayer l) * N.ssnpLayer L := by
      change (∏ l ∈ Finset.range (L + 1), N.ssnpLayer l)
        = (∏ l ∈ Finset.range L, N.ssnpLayer l) * N.ssnpLayer L
      rw [Finset.prod_range_succ]
    rw [h1, h2, hprod, hssnpL]
    ring
  exact ⟨M, rfl, htoFun, by rw [hrho]⟩
  /- @proof-region region.target-node.session.403ddaedb7542655 end -/

end

end Statlib.Imported

