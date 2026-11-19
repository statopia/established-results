import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

theorem paper_5a2a9ed20cb24557815b594d27203e7e :
    ∀ D : ℕ, 1 ≤ D → ∃ Θ : FNN,
      Θ.H = D ∧
      Θ.p 0 = 1 ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ D → Θ.p i = 3) ∧
      Θ.p (D + 1) = 1 ∧
      (∀ ℓ : ℕ, ℓ ≤ D + 1 → Θ.p ℓ ≤ 3) ∧
      Θ.RealizesOn (dyadicInterp D) ∧
      Θ.rho = G D ∧
      Θ.rho ≤ Real.sqrt (2 * Real.exp 1) ∧
      G D ≤ Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) +
        (2 : ℝ) ^ (-(2 * D + 1 : ℤ))) ∧
      Real.sqrt 2 * Real.exp ((1 : ℝ) / 2 - (2 : ℝ) ^ (-(D : ℤ)) +
        (2 : ℝ) ^ (-(2 * D + 1 : ℤ))) < Real.sqrt (2 * Real.exp 1) ∧
      FNNMem D 3 (dyadicInterp D) ∧
      SSNNMem D 3 (Real.sqrt (2 * Real.exp 1)) (dyadicInterp D) ∧
      supNorm (fun x => dyadicInterp D x - x ^ 2) = (2 : ℝ) ^ (-(2 * (D + 1) : ℤ)) ∧
      supNorm (fun x => dyadicInterp D x - x ^ 2) ≤ (2 : ℝ) ^ (-(2 * D : ℤ))
:= by
  /- @proof-region region.root.9423ba61696f begin -/
  intro D hD
  obtain ⟨Θ, hH, hp0, hp, hpD, hpl, hW0, hb0, hW, hb, hWD, hbD, hple, hn0, hni, hnD, hnD'⟩ :=
    statopia_math_node_1368459006_ddfa493a D hD
  have hreal : Θ.RealizesOn (dyadicInterp D) :=
    statopia_math_node_4189423890_111f42e6 D hD Θ hH hp0 hp hpD hpl hW0 hb0 hW hb hWD hbD hple
  have hG := statopia_math_node_2712064903_b888e35e D hD
  have hsup := statopia_math_node_1962571272_ff3f16fa D hD
  have hsq : ∀ i : ℕ, ((2 : ℝ) ^ (-(i : ℤ))) ^ 2 = (2 : ℝ) ^ (-(2 * i : ℤ)) := by
    intro i
    rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : (-(i : ℤ)) + (-(i : ℤ)) = -(2 * i : ℤ) := by push_cast; ring
    rw [hexp]
  have hS2 : ∀ n : ℕ,
      (∏ i ∈ Finset.Icc 1 n, Θ.ssnpNorm i) = (∏ k ∈ Finset.range n, Θ.ssnpNorm (k + 1)) := by
    intro n
    induction n with
    | zero =>
        rw [Finset.range_zero, Finset.prod_empty]
        have h0 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
          ext x
          rw [Finset.mem_Icc]
          simp; omega
        rw [h0, Finset.prod_empty]
    | succ m ih =>
        rw [Finset.prod_Icc_succ_top (show 1 ≤ m + 1 by omega) (fun k => Θ.ssnpNorm k)]
        rw [Finset.prod_range_succ]
        rw [ih]
  have hsplit : (∏ i ∈ Finset.range (D + 1), Θ.ssnpNorm i)
      = Θ.ssnpNorm 0 * (∏ i ∈ Finset.Icc 1 (D - 1), Θ.ssnpNorm i) * Θ.ssnpNorm D := by
    have step1 : (∏ i ∈ Finset.range (D + 1), Θ.ssnpNorm i)
        = (∏ i ∈ Finset.range D, Θ.ssnpNorm i) * Θ.ssnpNorm D :=
      Finset.prod_range_succ (fun i => Θ.ssnpNorm i) D
    have step2 : (∏ i ∈ Finset.range D, Θ.ssnpNorm i)
        = (∏ k ∈ Finset.range (D - 1), Θ.ssnpNorm (k + 1)) * Θ.ssnpNorm 0 := by
      conv_lhs => rw [show D = D - 1 + 1 from by omega]
      exact Finset.prod_range_succ' (fun k => Θ.ssnpNorm k) (D - 1)
    have step3 : (∏ k ∈ Finset.range (D - 1), Θ.ssnpNorm (k + 1))
        = ∏ i ∈ Finset.Icc 1 (D - 1), Θ.ssnpNorm i := (hS2 (D - 1)).symm
    rw [step1, step2, step3]
    ring
  have hmid : (∏ i ∈ Finset.Icc 1 (D - 1), Θ.ssnpNorm i)
      = (∏ i ∈ Finset.Icc 1 (D - 1),
          (Real.sqrt (4 + (2 : ℝ) ^ (-(2 * i : ℤ))) + (2 : ℝ) ^ (-(i : ℤ))) / 2) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [hni i hi.1 hi.2, hsq i]
  have hdef : Θ.rho = ∏ i ∈ Finset.range (D + 1), Θ.ssnpNorm i := by
    rw [show Θ.rho = ∏ i ∈ Finset.range (Θ.H + 1), Θ.ssnpNorm i from rfl]
    rw [hH]
  have hrho : Θ.rho = G D := by
    rw [hdef]
    unfold G
    rw [hsplit, hn0, hnD', hmid]
  have hrho_le : Θ.rho ≤ Real.sqrt (2 * Real.exp 1) := by
    rw [hrho]
    exact le_of_lt hG.2.2
  have hlast : (2 : ℝ) ^ (-(2 * (D + 1) : ℤ)) ≤ (2 : ℝ) ^ (-(2 * D : ℤ)) := by
    have e1 : (2 : ℝ) ^ (-(2 * (D + 1) : ℤ)) = ((2 : ℝ) ^ (2 * (D + 1)))⁻¹ := by
      have h1 : (-(2 * (D + 1) : ℤ)) = -(↑(2 * (D + 1)) : ℤ) := by push_cast; ring
      rw [h1, zpow_neg, zpow_natCast]
    have e2 : (2 : ℝ) ^ (-(2 * D : ℤ)) = ((2 : ℝ) ^ (2 * D))⁻¹ := by
      have h2 : (-(2 * D : ℤ)) = -(↑(2 * D) : ℤ) := by push_cast; ring
      rw [h2, zpow_neg, zpow_natCast]
    rw [e1, e2]
    exact inv_pow_le_inv_pow_of_le (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * D ≤ 2 * (D + 1))
  have hsup_le : supNorm (fun x => dyadicInterp D x - x ^ 2) ≤ (2 : ℝ) ^ (-(2 * D : ℤ)) := by
    rw [hsup]
    exact hlast
  exact ⟨Θ, hH, hp0, hp, hpD, hple, hreal, hrho, hrho_le, hG.1, hG.2.1,
    ⟨Θ, hH, hple, hp0, hpD, hreal⟩,
    ⟨Θ, hH, hple, hp0, hpD, hrho_le, hreal⟩,
    hsup, hsup_le⟩
  /- @proof-region region.root.9423ba61696f end -/

end Statlib.Imported

