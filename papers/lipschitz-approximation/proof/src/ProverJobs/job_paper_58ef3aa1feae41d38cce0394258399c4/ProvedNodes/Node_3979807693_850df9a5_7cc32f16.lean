import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3138200936_2e5f59b2_e6f39a01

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
theorem statopia_math_node_3979807693_850df9a5 : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (ℓ : Fin d → ℕ),
    (∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k)) *
      (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
        Real.sqrt (1 + 4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ (⟨0, by omega⟩ : Fin d)) ^ 2 +
          ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2)) *
      (1 + ∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2) ^
        (∏ k ∈ coordTail d, levK ℓ k)
    ≤ Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) := by
  /- @proof-region region.target-node.session.8e4ee298f5b478eb begin -/
  intro d hd s hs f hf ℓ
  have hdep := statopia_math_node_3138200936_2e5f59b2 d hd s hs f hf ℓ
  simp only [] at hdep
  obtain ⟨-, -, hiii, hiv, hv⟩ := hdep
  have hKpos : ∀ k : Fin d, 0 < levK ℓ k := by
    intro k
    unfold levK
    positivity
  have hmeshpos : ∀ k : Fin d, 0 < mesh ℓ k := by
    intro k
    have h : (0:ℝ) < ((levK ℓ k : ℕ) : ℝ) := by
      have hk := hKpos k
      exact_mod_cast hk
    simp only [mesh]
    exact inv_pos.mpr h
  have hKmesh : ∀ k : Fin d, ((levK ℓ k : ℕ) : ℝ) * mesh ℓ k = 1 := by
    intro k
    have h : (0:ℝ) < ((levK ℓ k : ℕ) : ℝ) := by
      have hk := hKpos k
      exact_mod_cast hk
    simp only [mesh]
    exact mul_inv_cancel₀ (ne_of_gt h)
  have hcard1 : (coordTail d).card + 1 = d := by
    have hEq : coordTail d = (Finset.univ : Finset (Fin d)).erase (⟨0, by omega⟩ : Fin d) := by
      ext k
      simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true]
      constructor
      · rintro hk heq
        rw [heq] at hk
        simp at hk
      · intro hne
        rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
        · exfalso
          apply hne
          refine Fin.ext ?_
          show (k : ℕ) = ((⟨0, by omega⟩ : Fin d) : ℕ)
          simpa using h0
        · exact h0
    rw [hEq, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcardR : ((coordTail d).card : ℝ) = (d:ℝ) - 1 := by
    have h : ((coordTail d).card : ℝ) + 1 = (d:ℝ) := by
      exact_mod_cast hcard1
    linarith
  have hF1 : (∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k)) ≤
      Real.exp (((d:ℝ) - 1) / 2) := by
    have hstep : ∀ k : Fin d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k) ≤ Real.exp (1/2) := by
      intro k
      have hk := hmeshpos k
      have hsqrt : Real.sqrt (1 + mesh ℓ k) ≤ 1 + mesh ℓ k / 2 := by
        have h1 : (1 + mesh ℓ k) ≤ (1 + mesh ℓ k / 2) ^ 2 := by nlinarith
        have h2 : Real.sqrt (1 + mesh ℓ k) ≤ Real.sqrt ((1 + mesh ℓ k / 2) ^ 2) :=
          Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by linarith)] at h2
      have hexp : Real.sqrt (1 + mesh ℓ k) ≤ Real.exp (mesh ℓ k / 2) := by
        have h := Real.add_one_le_exp (mesh ℓ k / 2)
        linarith
      have hb : (0:ℝ) ≤ Real.sqrt (1 + mesh ℓ k) := Real.sqrt_nonneg _
      calc (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k)
          ≤ (Real.exp (mesh ℓ k / 2)) ^ (levK ℓ k) := pow_le_pow_left₀ hb hexp _
        _ = Real.exp (((levK ℓ k : ℕ) : ℝ) * (mesh ℓ k / 2)) := by
            rw [Real.exp_nat_mul]
        _ = Real.exp (1/2) := by
            have h3 : ((levK ℓ k : ℕ) : ℝ) * (mesh ℓ k / 2) = 1/2 := by
              rw [← hKmesh k]
              ring
            rw [h3]
    calc (∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k))
        ≤ ∏ k ∈ coordTail d, Real.exp (1/2) := by
          apply Finset.prod_le_prod <;>
            first
              | exact fun k _ => hstep k
              | exact fun k _ => by positivity
      _ = Real.exp (1/2) ^ (coordTail d).card := by simp
      _ = Real.exp (((coordTail d).card : ℝ) * (1/2)) := by rw [Real.exp_nat_mul]
      _ = Real.exp (((d:ℝ) - 1) / 2) := by
          rw [hcardR, show ((d:ℝ) - 1) * (1/2) = ((d:ℝ) - 1)/2 by ring]
  have hF2 : ∀ r₀ : Fin d,
      (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
        Real.sqrt (1 + 4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
          ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2))
      ≤ Real.exp (((d:ℝ) + 3) / 2 * ((2:ℝ)^d)^2) := by
    intro r₀
    have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        Real.sqrt ((1 + x) + y) ≤ Real.exp ((x + y) / 2) := by
      intro x y hx hy
      have h1 : (1 + x) + y ≤ Real.exp (x + y) := by
        have h := Real.add_one_le_exp (x + y)
        linarith
      calc Real.sqrt ((1 + x) + y) ≤ Real.sqrt (Real.exp (x + y)) := Real.sqrt_le_sqrt h1
        _ = Real.exp ((x + y) / 2) := (Real.exp_half (x + y)).symm
    have hstep1 : (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
          4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2)
        = 4 * (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
          (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hSsum : (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
          (4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
            ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2))
        ≤ ((d:ℝ) + 3) * ((2:ℝ)^d)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, hstep1]
      have hA1 := (hiii r₀).1
      have hA2 := (hiii r₀).2
      have hB : (∑ k ∈ coordTail d, ∑ a : ((k : Fin d) → Fin (levK ℓ k)),
            (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2) ≤ ((d:ℝ) - 1) * ((2:ℝ)^d)^2 := by
        have hst : ∀ k ∈ coordTail d, (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
            (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2) ≤ ((2:ℝ)^d)^2 := by
          intro k _
          exact le_trans (hiii k).1 (hiii k).2
        calc (∑ k ∈ coordTail d, ∑ a : ((k : Fin d) → Fin (levK ℓ k)),
              (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2)
            ≤ ∑ k ∈ coordTail d, ((2:ℝ)^d)^2 := Finset.sum_le_sum hst
          _ = ((coordTail d).card : ℝ) * ((2:ℝ)^d)^2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d:ℝ) - 1) * ((2:ℝ)^d)^2 := by rw [hcardR]
      nlinarith [hA1, hA2, hB]
    have hprod : (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
        Real.sqrt (1 + 4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
          ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2))
        ≤ Real.exp (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
          (4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
            ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2) / 2) := by
      calc (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
          Real.sqrt (1 + 4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
            ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2))
          ≤ ∏ a : ((k : Fin d) → Fin (levK ℓ k)),
              Real.exp ((4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
                ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2) / 2) := by
            apply Finset.prod_le_prod
            · intro a _
              positivity
            · intro a _
              exact key (4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2)
                (∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2)
                (by positivity) (by positivity)
        _ = Real.exp (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
              (4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
                ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2) / 2) := by
            rw [Real.exp_sum]
    refine le_trans hprod ?_
    apply Real.exp_le_exp.mpr
    have hsd : (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
          (4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
            ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2) / 2)
        = (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
            (4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ r₀) ^ 2 +
              ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2)) / 2 := by
      rw [Finset.sum_div]
    rw [hsd]
    linarith [hSsum]
  have hNpos : 0 < (∏ k ∈ coordTail d, levK ℓ k) := by
    apply Finset.prod_pos
    intro k _
    exact hKpos k
  have hNcast : ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ)
      = ∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ) := by
    push_cast
    rfl
  have hF3 : (1 + ∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2) ^
        (∏ k ∈ coordTail d, levK ℓ k) ≤ Real.exp (((d:ℝ) - 1) * ((2:ℝ)^d)^2) := by
    have hNrpos : (0:ℝ) < ∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ) := by
      have h := hNpos
      exact_mod_cast h
    have hdiv : (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) *
        (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ))) = ((2:ℝ)^d)^2 := by
      have hNe : (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) ≠ 0 := ne_of_gt hNrpos
      field_simp
    have hterm : ∀ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2
        ≤ ((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) := by
      intro k hk
      have hkpos : 0 < (k : ℕ) := (Finset.mem_filter.1 hk).2
      have h1 := (hv k hkpos).1
      have h1' := (hv k hkpos).2
      have h3 : (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) * (dStar f ℓ) ^ 2 /
          (mesh ℓ k) ^ 2 ≤ ((2:ℝ)^d)^2 := le_trans h1 h1'
      have h2 : (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) *
          ((dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2) =
          (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) * (dStar f ℓ) ^ 2 /
            (mesh ℓ k) ^ 2 := by
        ring
      rw [← h2] at h3
      refine (le_div_iff₀ hNrpos).2 ?_
      rw [mul_comm]
      exact h3
    have hsum : (∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2)
        ≤ ((d:ℝ) - 1) * (((2:ℝ)^d)^2 /
            (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ))) := by
      calc (∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2)
          ≤ ∑ k ∈ coordTail d,
              ((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((coordTail d).card : ℝ) *
              (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((d:ℝ) - 1) *
              (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ))) := by
            rw [hcardR]
    have hbase : 1 + (∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2)
        ≤ Real.exp (((d:ℝ) - 1) *
            (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)))) := by
      have h1 : 1 + (∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2)
          ≤ Real.exp (∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2) := by
        have h := Real.add_one_le_exp (∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2)
        linarith
      exact le_trans h1 (Real.exp_le_exp.mpr hsum)
    have hpow : (1 + (∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2)) ^
          (∏ k ∈ coordTail d, levK ℓ k)
        ≤ Real.exp (((d:ℝ) - 1) *
            (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)))) ^
            (∏ k ∈ coordTail d, levK ℓ k) := by
      apply pow_le_pow_left₀
      · positivity
      · exact hbase
    have hcalc : (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) * (((d:ℝ) - 1) *
        (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ))))
        = ((d:ℝ) - 1) * ((2:ℝ)^d)^2 := by
      calc (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) * (((d:ℝ) - 1) *
            (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ))))
          = ((d:ℝ) - 1) * ((∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)) *
              (((2:ℝ)^d)^2 / (∏ k ∈ coordTail d, ((levK ℓ k : ℕ) : ℝ)))) := by ring
        _ = ((d:ℝ) - 1) * ((2:ℝ)^d)^2 := by rw [hdiv]
    refine le_trans hpow ?_
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hNcast, hcalc]
  have hmain : (∏ k ∈ coordTail d, (Real.sqrt (1 + mesh ℓ k)) ^ (levK ℓ k)) *
      (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
        Real.sqrt (1 + 4 * (dCoeff f ℓ a) ^ 2 / (mesh ℓ (⟨0, by omega⟩ : Fin d)) ^ 2 +
          ∑ k ∈ coordTail d, (dCoeff f ℓ a) ^ 2 / (mesh ℓ k) ^ 2)) *
      (1 + ∑ k ∈ coordTail d, (dStar f ℓ) ^ 2 / (mesh ℓ k) ^ 2) ^
        (∏ k ∈ coordTail d, levK ℓ k)
      ≤ Real.exp (((d:ℝ) - 1) / 2) * Real.exp (((d:ℝ) + 3) / 2 * ((2:ℝ)^d)^2) *
        Real.exp (((d:ℝ) - 1) * ((2:ℝ)^d)^2) := by
    have h12 := mul_le_mul hF1 (hF2 (⟨0, by omega⟩ : Fin d)) (by positivity) (by positivity)
    exact mul_le_mul h12 hF3 (by positivity) (by positivity)
  refine le_trans hmain (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
  /- @proof-region region.target-node.session.8e4ee298f5b478eb end -/

end
end Statlib.Imported

