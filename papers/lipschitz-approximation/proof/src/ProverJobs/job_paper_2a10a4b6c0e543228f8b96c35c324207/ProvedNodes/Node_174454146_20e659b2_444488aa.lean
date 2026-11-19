import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_543738240_9144b642_cb19f47e
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_581585274_7ff8071c_631410e6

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
theorem statopia_math_node_174454146_20e659b2 : ∀ (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (N : LNN.FNNRep d L) (hrho : 0 < N.rho) (c : ℝ) (hc : 0 < c),
    ∃ Ntilde : LNN.FNNRep d L,
      Ntilde.p = N.p ∧
        (∀ x ∈ LNN.cube d, Ntilde.toFun x = N.toFun x) ∧
          Ntilde.ssnpLayer 0 = c ∧
            Ntilde.ssnpLayer L = N.rho / c ∧ Ntilde.rho = N.rho ∧
              (∀ l : ℕ, 0 < l → l < L → Ntilde.ssnpLayer l = 1) := by
  /- @proof-region region.target-node.session.bea3c0b76393d946 begin -/
  intro d L hd hL N hrho c hc
  classical
  have hssnp_nonneg : ∀ k, 0 ≤ N.ssnpLayer k := by
    intro k
    apply Real.sSup_nonneg
    rintro c ⟨I, hI, J, hJ, rfl⟩
    apply Real.sSup_nonneg
    rintro y ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hssnp_ne : ∀ k ∈ Finset.range (L + 1), N.ssnpLayer k ≠ 0 := by
    intro k hk hzero
    have hrho0 : N.rho = 0 := Finset.prod_eq_zero hk hzero
    rw [hrho0] at hrho
    exact absurd hrho (lt_irrefl 0)
  have hssnp_pos : ∀ k ∈ Finset.range (L + 1), 0 < N.ssnpLayer k := by
    intro k hk
    exact lt_of_le_of_ne (hssnp_nonneg k) (Ne.symm (hssnp_ne k hk))
  have hrhoE : N.rho = ∏ k ∈ Finset.range (L + 1), N.ssnpLayer k := rfl
  let a : ℕ → ℝ := fun k =>
    if k = 0 then c / N.ssnpLayer 0
    else if k = L then N.rho / (c * N.ssnpLayer L)
    else if k < L then 1 / N.ssnpLayer k
    else 1
  let Q : ℕ → ℝ := fun k => ∏ j ∈ Finset.range (k + 1), a j
  let Nt : LNN.FNNRep d L :=
    { p := N.p
      hp_pos := N.hp_pos
      hp_zero := N.hp_zero
      hp_last := N.hp_last
      W := fun k => a k • N.W k
      b := fun k => fun i => Q k * N.b k i }
  have ha0 : a 0 = c / N.ssnpLayer 0 := by simp [a]
  have haL : a L = N.rho / (c * N.ssnpLayer L) := by
    have hLne : ¬ (L = 0) := by omega
    simp [a, hLne]
  have ha : ∀ k, 0 < a k := by
    intro k
    by_cases h0 : k = 0
    · rw [h0]
      rw [ha0]
      exact div_pos hc (hssnp_pos 0 (Finset.mem_range.mpr (by omega)))
    · by_cases hLk : k = L
      · rw [hLk]
        rw [haL]
        exact div_pos hrho (mul_pos hc (hssnp_pos L (Finset.mem_range.mpr (by omega))))
      · by_cases hkL : k < L
        · simp only [a, if_neg h0, if_neg hLk, if_pos hkL]
          exact one_div_pos.mpr (hssnp_pos k (Finset.mem_range.mpr (by omega)))
        · simp only [a, if_neg h0, if_neg hLk, if_neg hkL]
          exact one_pos
  have hQpos : ∀ k, 0 < Q k := by
    intro k
    simp only [Q]
    exact Finset.prod_pos (fun j _ => ha j)
  have hA : ∀ k, Nt.ssnpLayer k = a k * N.ssnpLayer k := by
    intro k
    exact statopia_math_node_543738240_9144b642 d L N a Q ha hQpos k
  have hprod_a : ∏ k ∈ Finset.range (L + 1), a k = 1 := by
    set Pa : ℝ := ∏ x ∈ Finset.range (L - 1), a (1 + x) with hPa
    set S : ℝ := ∏ x ∈ Finset.range (L - 1), N.ssnpLayer (1 + x) with hS
    have hLa : (∏ x ∈ Finset.range L, a x) = a 0 * Pa := by
      rw [show L = 1 + (L - 1) by omega, Finset.prod_range_add a 1 (L - 1), ← hPa,
        show (∏ x ∈ Finset.range 1, a x) = a 0 from by simp]
    have hAsplit : (∏ k ∈ Finset.range (L + 1), a k) = a 0 * Pa * a L := by
      rw [Finset.prod_range_add a L 1, hLa,
        show (∏ x ∈ Finset.range 1, a (L + x)) = a L from by simp]
    have hsLa : (∏ x ∈ Finset.range L, N.ssnpLayer x) = N.ssnpLayer 0 * S := by
      rw [show Finset.range L = Finset.range (1 + (L - 1)) from by congr 1; omega]
      rw [Finset.prod_range_add N.ssnpLayer 1 (L - 1), ← hS,
        show (∏ x ∈ Finset.range 1, N.ssnpLayer x) = N.ssnpLayer 0 from by simp]
    have hSsplit : N.rho = N.ssnpLayer 0 * S * N.ssnpLayer L := by
      rw [hrhoE, Finset.prod_range_add N.ssnpLayer L 1, hsLa,
        show (∏ x ∈ Finset.range 1, N.ssnpLayer (L + x)) = N.ssnpLayer L from by simp]
    have hfactor : ∀ x ∈ Finset.range (L - 1), a (1 + x) * N.ssnpLayer (1 + x) = 1 := by
      intro x hx
      rw [Finset.mem_range] at hx
      have hne0 : ¬ (1 + x = 0) := by omega
      have hneL : ¬ (1 + x = L) := by omega
      have hlt : 1 + x < L := by omega
      rw [show a (1 + x) = 1 / N.ssnpLayer (1 + x) from by
        simp only [a, if_neg hne0, if_neg hneL, if_pos hlt]]
      have hsne : N.ssnpLayer (1 + x) ≠ 0 := by
        apply hssnp_ne
        rw [Finset.mem_range]
        omega
      rw [one_div]
      exact inv_mul_cancel₀ hsne
    have hPaS : Pa * S = 1 := by
      rw [hPa, hS, ← Finset.prod_mul_distrib]
      rw [show (∏ x ∈ Finset.range (L - 1), (a (1 + x) * N.ssnpLayer (1 + x)))
          = ∏ _x ∈ Finset.range (L - 1), (1 : ℝ) from
        Finset.prod_congr rfl (fun x hx => hfactor x hx)]
      simp
    have ha0aL : a 0 * a L = S := by
      have hs0 : N.ssnpLayer 0 ≠ 0 := hssnp_ne 0 (by rw [Finset.mem_range]; omega)
      have hsL : N.ssnpLayer L ≠ 0 := hssnp_ne L (by rw [Finset.mem_range]; omega)
      have hcne : c ≠ 0 := ne_of_gt hc
      rw [ha0, haL, hSsplit]
      field_simp
    rw [hAsplit, show a 0 * Pa * a L = (a 0 * a L) * Pa by ring, ha0aL,
      mul_comm S Pa, hPaS]
  have hB : ∀ x ∈ LNN.cube d, Nt.toFun x = N.toFun x := by
    intro x _
    exact statopia_math_node_581585274_7ff8071c d L N a Q ha (fun k => rfl) hprod_a x
  refine ⟨Nt, rfl, hB, ?_, ?_, ?_, ?_⟩
  · rw [hA 0, ha0]
    have hs0 : N.ssnpLayer 0 ≠ 0 := hssnp_ne 0 (Finset.mem_range.mpr (by omega))
    field_simp
  · rw [hA L, haL]
    have hsL : N.ssnpLayer L ≠ 0 := hssnp_ne L (Finset.mem_range.mpr (by omega))
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp
  · show (∏ k ∈ Finset.range (L + 1), Nt.ssnpLayer k) = N.rho
    have h1 : (∏ k ∈ Finset.range (L + 1), Nt.ssnpLayer k)
        = (∏ k ∈ Finset.range (L + 1), (a k * N.ssnpLayer k)) := by simp only [hA]
    rw [h1, Finset.prod_mul_distrib, hprod_a, one_mul, hrhoE]
  · intro l hl0 hlL
    rw [hA l]
    have hlne : l ≠ 0 := Nat.ne_of_gt hl0
    have hlneL : l ≠ L := Nat.ne_of_lt hlL
    have hsn : N.ssnpLayer l ≠ 0 := hssnp_ne l (Finset.mem_range.mpr (by omega))
    simp only [a, if_neg hlne, if_neg hlneL, if_pos hlL, one_div]
    exact inv_mul_cancel₀ hsn
  /- @proof-region region.target-node.session.bea3c0b76393d946 end -/

end

end Statlib.Imported

