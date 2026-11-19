import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_3487984768_eb278869 : ∀ (d : ℕ) (hd : 2 ≤ d)
    (K : Fin d → ℕ) (h : Fin d → ℝ)
    (hKpos : ∀ k, 0 < K k) (hmeshpos : ∀ k, 0 < h k)
    (hKmesh : ∀ k, (K k : ℝ) * h k = 1)
    (c : ((k : Fin d) → Fin (K k)) → ℝ) (A C : ℝ),
    let T := (Finset.univ : Finset (Fin d)).filter (fun k => 0 < k.val)
    ∀ (hInsert : ∀ q : Fin d, (∑ a, (c a)^2 / (h q)^2) ≤ C^2)
      (hReset : ∀ q : Fin d, 0 < q.val → (∏ k ∈ T, (K k : ℝ)) * A^2 / (h q)^2 ≤ C^2),
    (∏ k ∈ T, (Real.sqrt (1 + h k)) ^ (K k)) *
      (∏ a : ((k : Fin d) → Fin (K k)),
        Real.sqrt (1 + 4 * (c a) ^ 2 / (h (⟨0, by omega⟩ : Fin d)) ^ 2 +
          ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2)) *
      (1 + ∑ k ∈ T, (A) ^ 2 / (h k) ^ 2) ^
        (∏ k ∈ T, K k)
    ≤ Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2) := by
  /- @proof-region region.target-node.session.1432c8b7ffc50deb begin -/
  have zero_generic_scanner_norm : ∀ (d : ℕ) (hd : 2 ≤ d)
    (K : Fin d → ℕ) (h : Fin d → ℝ)
    (hKpos : ∀ k, 0 < K k) (hmeshpos : ∀ k, 0 < h k)
    (hKmesh : ∀ k, (K k : ℝ) * h k = 1)
    (c : ((k : Fin d) → Fin (K k)) → ℝ) (A C : ℝ),
    let T := (Finset.univ : Finset (Fin d)).filter (fun k => 0 < k.val)
    ∀ (hInsert : ∀ q : Fin d, (∑ a, (c a)^2 / (h q)^2) ≤ C^2)
      (hReset : ∀ q : Fin d, 0 < q.val → (∏ k ∈ T, (K k : ℝ)) * A^2 / (h q)^2 ≤ C^2),
    (∏ k ∈ T, (Real.sqrt (1 + h k)) ^ (K k)) *
      (∏ a : ((k : Fin d) → Fin (K k)),
        Real.sqrt (1 + 4 * (c a) ^ 2 / (h (⟨0, by omega⟩ : Fin d)) ^ 2 +
          ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2)) *
      (1 + ∑ k ∈ T, (A) ^ 2 / (h k) ^ 2) ^
        (∏ k ∈ T, K k)
    ≤ Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2) := by
    intro d hd K h hKpos hmeshpos hKmesh c A C T hInsert hReset
    have hiii : ∀ q : Fin d, (∑ a, (c a)^2 / (h q)^2) ≤ C^2 ∧ C^2 ≤ C^2 :=
      fun q => ⟨hInsert q,le_rfl⟩
    have hv : ∀ q : Fin d, 0 < q.val →
        (∏ k ∈ T, (K k : ℝ)) * A^2 / (h q)^2 ≤ C^2 ∧ C^2 ≤ C^2 :=
      fun q hq => ⟨hReset q hq,le_rfl⟩
    have hcard1 : (T).card + 1 = d := by
      have hEq : T = (Finset.univ : Finset (Fin d)).erase (⟨0, by omega⟩ : Fin d) := by
        ext k
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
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
    have hcardR : ((T).card : ℝ) = (d:ℝ) - 1 := by
      have h : ((T).card : ℝ) + 1 = (d:ℝ) := by
        exact_mod_cast hcard1
      linarith
    have hF1 : (∏ k ∈ T, (Real.sqrt (1 + h k)) ^ (K k)) ≤
        Real.exp (((d:ℝ) - 1) / 2) := by
      have hstep : ∀ k : Fin d, (Real.sqrt (1 + h k)) ^ (K k) ≤ Real.exp (1/2) := by
        intro k
        have hk := hmeshpos k
        have hsqrt : Real.sqrt (1 + h k) ≤ 1 + h k / 2 := by
          have h1 : (1 + h k) ≤ (1 + h k / 2) ^ 2 := by nlinarith
          have h2 : Real.sqrt (1 + h k) ≤ Real.sqrt ((1 + h k / 2) ^ 2) :=
            Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by linarith)] at h2
        have hexp : Real.sqrt (1 + h k) ≤ Real.exp (h k / 2) := by
          have h := Real.add_one_le_exp (h k / 2)
          linarith
        have hb : (0:ℝ) ≤ Real.sqrt (1 + h k) := Real.sqrt_nonneg _
        calc (Real.sqrt (1 + h k)) ^ (K k)
            ≤ (Real.exp (h k / 2)) ^ (K k) := pow_le_pow_left₀ hb hexp _
          _ = Real.exp (((K k : ℕ) : ℝ) * (h k / 2)) := by
              rw [Real.exp_nat_mul]
          _ = Real.exp (1/2) := by
              have h3 : ((K k : ℕ) : ℝ) * (h k / 2) = 1/2 := by
                rw [← hKmesh k]
                ring
              rw [h3]
      calc (∏ k ∈ T, (Real.sqrt (1 + h k)) ^ (K k))
          ≤ ∏ k ∈ T, Real.exp (1/2) := by
            apply Finset.prod_le_prod <;>
              first
                | exact fun k _ => hstep k
                | exact fun k _ => by positivity
        _ = Real.exp (1/2) ^ (T).card := by simp
        _ = Real.exp (((T).card : ℝ) * (1/2)) := by rw [Real.exp_nat_mul]
        _ = Real.exp (((d:ℝ) - 1) / 2) := by
            rw [hcardR, show ((d:ℝ) - 1) * (1/2) = ((d:ℝ) - 1)/2 by ring]
    have hF2 : ∀ r₀ : Fin d,
        (∏ a : ((k : Fin d) → Fin (K k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (h r₀) ^ 2 +
            ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2))
        ≤ Real.exp (((d:ℝ) + 3) / 2 * C^2) := by
      intro r₀
      have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
          Real.sqrt ((1 + x) + y) ≤ Real.exp ((x + y) / 2) := by
        intro x y hx hy
        have h1 : (1 + x) + y ≤ Real.exp (x + y) := by
          have h := Real.add_one_le_exp (x + y)
          linarith
        calc Real.sqrt ((1 + x) + y) ≤ Real.sqrt (Real.exp (x + y)) := Real.sqrt_le_sqrt h1
          _ = Real.exp ((x + y) / 2) := (Real.exp_half (x + y)).symm
      have hstep1 : (∑ a : ((k : Fin d) → Fin (K k)),
            4 * (c a) ^ 2 / (h r₀) ^ 2)
          = 4 * (∑ a : ((k : Fin d) → Fin (K k)),
            (c a) ^ 2 / (h r₀) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      have hSsum : (∑ a : ((k : Fin d) → Fin (K k)),
            (4 * (c a) ^ 2 / (h r₀) ^ 2 +
              ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2))
          ≤ ((d:ℝ) + 3) * C^2 := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, hstep1]
        have hA1 := (hiii r₀).1
        have hA2 := (hiii r₀).2
        have hB : (∑ k ∈ T, ∑ a : ((k : Fin d) → Fin (K k)),
              (c a) ^ 2 / (h k) ^ 2) ≤ ((d:ℝ) - 1) * C^2 := by
          have hst : ∀ k ∈ T, (∑ a : ((k : Fin d) → Fin (K k)),
              (c a) ^ 2 / (h k) ^ 2) ≤ C^2 := by
            intro k _
            exact le_trans (hiii k).1 (hiii k).2
          calc (∑ k ∈ T, ∑ a : ((k : Fin d) → Fin (K k)),
                (c a) ^ 2 / (h k) ^ 2)
              ≤ ∑ k ∈ T, C^2 := Finset.sum_le_sum hst
            _ = ((T).card : ℝ) * C^2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((d:ℝ) - 1) * C^2 := by rw [hcardR]
        nlinarith [hA1, hA2, hB]
      have hprod : (∏ a : ((k : Fin d) → Fin (K k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (h r₀) ^ 2 +
            ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2))
          ≤ Real.exp (∑ a : ((k : Fin d) → Fin (K k)),
            (4 * (c a) ^ 2 / (h r₀) ^ 2 +
              ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2) / 2) := by
        calc (∏ a : ((k : Fin d) → Fin (K k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (h r₀) ^ 2 +
              ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2))
            ≤ ∏ a : ((k : Fin d) → Fin (K k)),
                Real.exp ((4 * (c a) ^ 2 / (h r₀) ^ 2 +
                  ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2) / 2) := by
              apply Finset.prod_le_prod
              · intro a _
                positivity
              · intro a _
                exact key (4 * (c a) ^ 2 / (h r₀) ^ 2)
                  (∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2)
                  (by positivity) (by positivity)
          _ = Real.exp (∑ a : ((k : Fin d) → Fin (K k)),
                (4 * (c a) ^ 2 / (h r₀) ^ 2 +
                  ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2) / 2) := by
              rw [Real.exp_sum]
      refine le_trans hprod ?_
      apply Real.exp_le_exp.mpr
      have hsd : (∑ a : ((k : Fin d) → Fin (K k)),
            (4 * (c a) ^ 2 / (h r₀) ^ 2 +
              ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2) / 2)
          = (∑ a : ((k : Fin d) → Fin (K k)),
              (4 * (c a) ^ 2 / (h r₀) ^ 2 +
                ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2)) / 2 := by
        rw [Finset.sum_div]
      rw [hsd]
      linarith [hSsum]
    have hNpos : 0 < (∏ k ∈ T, K k) := by
      apply Finset.prod_pos
      intro k _
      exact hKpos k
    have hNcast : ((∏ k ∈ T, K k : ℕ) : ℝ)
        = ∏ k ∈ T, ((K k : ℕ) : ℝ) := by
      push_cast
      rfl
    have hF3 : (1 + ∑ k ∈ T, (A) ^ 2 / (h k) ^ 2) ^
          (∏ k ∈ T, K k) ≤ Real.exp (((d:ℝ) - 1) * C^2) := by
      have hNrpos : (0:ℝ) < ∏ k ∈ T, ((K k : ℕ) : ℝ) := by
        have h := hNpos
        exact_mod_cast h
      have hdiv : (∏ k ∈ T, ((K k : ℕ) : ℝ)) *
          (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ))) = C^2 := by
        have hNe : (∏ k ∈ T, ((K k : ℕ) : ℝ)) ≠ 0 := ne_of_gt hNrpos
        field_simp
      have hterm : ∀ k ∈ T, (A) ^ 2 / (h k) ^ 2
          ≤ C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ)) := by
        intro k hk
        have hkpos : 0 < (k : ℕ) := (Finset.mem_filter.1 hk).2
        have h1 := (hv k hkpos).1
        have h1' := (hv k hkpos).2
        have h3 : (∏ k ∈ T, ((K k : ℕ) : ℝ)) * (A) ^ 2 /
            (h k) ^ 2 ≤ C^2 := le_trans h1 h1'
        have h2 : (∏ k ∈ T, ((K k : ℕ) : ℝ)) *
            ((A) ^ 2 / (h k) ^ 2) =
            (∏ k ∈ T, ((K k : ℕ) : ℝ)) * (A) ^ 2 /
              (h k) ^ 2 := by
          ring
        rw [← h2] at h3
        refine (le_div_iff₀ hNrpos).2 ?_
        rw [mul_comm]
        exact h3
      have hsum : (∑ k ∈ T, (A) ^ 2 / (h k) ^ 2)
          ≤ ((d:ℝ) - 1) * (C^2 /
              (∏ k ∈ T, ((K k : ℕ) : ℝ))) := by
        calc (∑ k ∈ T, (A) ^ 2 / (h k) ^ 2)
            ≤ ∑ k ∈ T,
                C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = ((T).card : ℝ) *
                (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((d:ℝ) - 1) *
                (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ))) := by
              rw [hcardR]
      have hbase : 1 + (∑ k ∈ T, (A) ^ 2 / (h k) ^ 2)
          ≤ Real.exp (((d:ℝ) - 1) *
              (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ)))) := by
        have h1 : 1 + (∑ k ∈ T, (A) ^ 2 / (h k) ^ 2)
            ≤ Real.exp (∑ k ∈ T, (A) ^ 2 / (h k) ^ 2) := by
          have h := Real.add_one_le_exp (∑ k ∈ T, (A) ^ 2 / (h k) ^ 2)
          linarith
        exact le_trans h1 (Real.exp_le_exp.mpr hsum)
      have hpow : (1 + (∑ k ∈ T, (A) ^ 2 / (h k) ^ 2)) ^
            (∏ k ∈ T, K k)
          ≤ Real.exp (((d:ℝ) - 1) *
              (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ)))) ^
              (∏ k ∈ T, K k) := by
        apply pow_le_pow_left₀
        · positivity
        · exact hbase
      have hcalc : (∏ k ∈ T, ((K k : ℕ) : ℝ)) * (((d:ℝ) - 1) *
          (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ))))
          = ((d:ℝ) - 1) * C^2 := by
        calc (∏ k ∈ T, ((K k : ℕ) : ℝ)) * (((d:ℝ) - 1) *
              (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ))))
            = ((d:ℝ) - 1) * ((∏ k ∈ T, ((K k : ℕ) : ℝ)) *
                (C^2 / (∏ k ∈ T, ((K k : ℕ) : ℝ)))) := by ring
          _ = ((d:ℝ) - 1) * C^2 := by rw [hdiv]
      refine le_trans hpow ?_
      rw [← Real.exp_nat_mul]
      congr 1
      rw [hNcast, hcalc]
    have hmain : (∏ k ∈ T, (Real.sqrt (1 + h k)) ^ (K k)) *
        (∏ a : ((k : Fin d) → Fin (K k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (h (⟨0, by omega⟩ : Fin d)) ^ 2 +
            ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2)) *
        (1 + ∑ k ∈ T, (A) ^ 2 / (h k) ^ 2) ^
          (∏ k ∈ T, K k)
        ≤ Real.exp (((d:ℝ) - 1) / 2) * Real.exp (((d:ℝ) + 3) / 2 * C^2) *
          Real.exp (((d:ℝ) - 1) * C^2) := by
      have h12 := mul_le_mul hF1 (hF2 (⟨0, by omega⟩ : Fin d)) (by positivity) (by positivity)
      exact mul_le_mul h12 hF3 (by positivity) (by positivity)
    refine le_trans hmain (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact zero_generic_scanner_norm
  /- @proof-region region.target-node.session.1432c8b7ffc50deb end -/

end

end Statlib.Imported

