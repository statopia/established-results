import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_1187949033_bb5a0d22_5772f729
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_2805302891_2fe5ea77_d3e29684
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_4190273297_4b44147c_33bd9d9b
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_d7613c4983579c33b2c2
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1


open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem permutation_edge_intersection_moment_bound_cef11da1 : ∀ (m k d : ℕ) (hk_pos : 0 < k) (hk_le : k ≤ m) (hd : 1 ≤ d),
    ((∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ) ^ d)) /
      ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2))
      ≤ (2 : ℝ) ^ d *
        ((d : ℝ) /
          Real.log (1 + 2 * (d : ℝ) * ((m : ℝ) / (k : ℝ) ^ 2))) ^ (2 * d) := by
  /- @proof-region region.target-node.session.50bc9d0058c1a94a begin -/
  intro m k d hk_pos hk_le hd
  set q : ℝ := (m : ℝ) / (k : ℝ) ^ 2 with hq
  have hcomb := permutation_clique_intersection_hypergeometric_4b44147c m k d hk_pos hk_le
  let psi : ℝ → ℝ := fun z => if z ≤ 1 then (0 : ℝ) else (z * (z - 1) / 2) ^ d
  have hpsi := convex_extension_choose_two_power_bb5a0d22 d hd
  have hm1 : 1 ≤ m := le_trans hk_pos hk_le
  have horder := ext_convex_ordering_of_the_hypergeometric_f9016d08 m k k hm1 hk_le hk_le psi hpsi.1
  have hpsi_int : ∀ j : ℕ, psi (j : ℝ) = (Nat.choose j 2 : ℝ) ^ d := hpsi.2
  let f : ℕ → ℝ := fun j =>
    ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
        (Nat.choose m k : ℝ)) * psi (j : ℝ)
  have hleft_eq :
      (∑ j ∈ Finset.Icc (max 0 (k - (m - k))) (min k k), f j)
        = ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
              (Nat.choose m k : ℝ)) * (Nat.choose j 2 : ℝ) ^ d := by
    have hrange : Finset.range (k + 1) = Finset.Icc 0 k := by
      ext x
      simp [Finset.mem_Icc, Nat.lt_succ_iff]
    rw [hrange]
    simp only [min_self]
    calc
      (∑ j ∈ Finset.Icc (max 0 (k - (m - k))) k, f j)
          = ∑ j ∈ Finset.Icc (k - (m - k)) k, f j := by
            simp [max_eq_right]
      _ = ∑ j ∈ Finset.Icc 0 k, f j := by
            refine Finset.sum_subset ?_ ?_
            · intro x hx
              simp only [Finset.mem_Icc] at hx ⊢
              exact ⟨Nat.zero_le x, hx.2⟩
            · intro x hx hxnot
              simp only [Finset.mem_Icc] at hx hxnot
              have hxlt : x < k - (m - k) := by
                by_contra h
                exact hxnot ⟨Nat.le_of_not_gt h, hx.2⟩
              have hchoose : (m - k) < k - x := by omega
              simp [f, Nat.choose_eq_zero_of_lt hchoose]
      _ = ∑ j ∈ Finset.Icc 0 k,
            ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
                (Nat.choose m k : ℝ)) * (Nat.choose j 2 : ℝ) ^ d := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [f, hpsi_int j]
  have hright_eq :
      (∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
          (1 - (k : ℝ) / (m : ℝ)) ^ (k - j) * psi (j : ℝ))
        = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
            (1 - (k : ℝ) / (m : ℝ)) ^ (k - j) * (Nat.choose j 2 : ℝ) ^ d := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hpsi_int j]
  let norm : ℝ :=
    (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
      (((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d)) /
      ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)
  let hyper : ℝ :=
    ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
          (Nat.choose m k : ℝ)) * (Nat.choose j 2 : ℝ) ^ d
  let bchoose : ℝ :=
    ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
        (1 - (k : ℝ) / (m : ℝ)) ^ (k - j) * (Nat.choose j 2 : ℝ) ^ d
  have hnorm_hyper : norm = hyper := hcomb
  have horder' :
      (∑ j ∈ Finset.Icc (max 0 (k - (m - k))) (min k k), f j) ≤
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
            (1 - (k : ℝ) / (m : ℝ)) ^ (k - j) * psi (j : ℝ) := by
    simpa [f] using horder
  have hhyper_bchoose : hyper ≤ bchoose := by
    calc
      hyper = ∑ j ∈ Finset.Icc (max 0 (k - (m - k))) (min k k), f j := hleft_eq.symm
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
              (1 - (k : ℝ) / (m : ℝ)) ^ (k - j) * psi (j : ℝ) := horder'
      _ = bchoose := hright_eq
  have hnorm_bchoose : norm ≤ bchoose := by
    rwa [hnorm_hyper]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk_pos
  have hmR : 0 < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le hk_pos hk_le
  have hp_nonneg : 0 ≤ (k : ℝ) / (m : ℝ) := div_nonneg hkR.le hmR.le
  have hp_le_one : (k : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmR]
    exact_mod_cast hk_le
  have hq_nonneg : 0 ≤ 1 - (k : ℝ) / (m : ℝ) := sub_nonneg.mpr hp_le_one
  let w : ℕ → ℝ := fun j =>
    (Nat.choose k j : ℝ) * ((k : ℝ) / (m : ℝ)) ^ j *
      (1 - (k : ℝ) / (m : ℝ)) ^ (k - j)
  have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := by
    intro j
    dsimp [w]
    positivity
  have hterm : ∀ j : ℕ,
      (2 : ℝ) ^ d * (Nat.choose j 2 : ℝ) ^ d ≤ (j : ℝ) ^ (2 * d) := by
    intro j
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hchoose_le : (Nat.choose j 2 : ℝ) ≤ (j : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two ℝ j]
      nlinarith
    have hchoose_nonneg : 0 ≤ (Nat.choose j 2 : ℝ) := Nat.cast_nonneg _
    calc
      (2 : ℝ) ^ d * (Nat.choose j 2 : ℝ) ^ d
          = (2 * (Nat.choose j 2 : ℝ)) ^ d := by rw [mul_pow]
      _ ≤ ((j : ℝ) ^ 2) ^ d := by
            apply pow_le_pow_left₀
            · positivity
            · nlinarith
      _ = (j : ℝ) ^ (2 * d) := by rw [pow_mul]
  let bmoment : ℝ :=
    ∑ j ∈ Finset.range (k + 1), w j * (j : ℝ) ^ (2 * d)
  have hscale : (2 : ℝ) ^ d * bchoose ≤ bmoment := by
    change (2 : ℝ) ^ d *
        (∑ j ∈ Finset.range (k + 1), w j * (Nat.choose j 2 : ℝ) ^ d) ≤
      ∑ j ∈ Finset.range (k + 1), w j * (j : ℝ) ^ (2 * d)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j hj
    calc
      (2 : ℝ) ^ d * (w j * (Nat.choose j 2 : ℝ) ^ d)
          = w j * ((2 : ℝ) ^ d * (Nat.choose j 2 : ℝ) ^ d) := by ring
      _ ≤ w j * (j : ℝ) ^ (2 * d) :=
            mul_le_mul_of_nonneg_left (hterm j) (hw_nonneg j)
  have hscaled : (2 : ℝ) ^ d * norm ≤ bmoment := by
    exact le_trans (mul_le_mul_of_nonneg_left hnorm_bchoose (by positivity)) hscale
  have hchild := binomial_twod_moment_bound_2fe5ea77 m k d hk_pos hk_le hd
  have hbmoment_bound : bmoment ≤
      ((2 * (d : ℝ)) /
        Real.log (1 + 2 * (d : ℝ) / ((k : ℝ) ^ 2 / (m : ℝ)))) ^ (2 * d) := by
    simpa [bmoment, w] using hchild
  have hL_eq :
      Real.log (1 + 2 * (d : ℝ) / ((k : ℝ) ^ 2 / (m : ℝ))) =
        Real.log (1 + 2 * (d : ℝ) * ((m : ℝ) / (k : ℝ) ^ 2)) := by
    congr 1
    have hk2 : ((k : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hkR.ne'
    field_simp [hk2, hmR.ne']
  let L : ℝ := Real.log (1 + 2 * (d : ℝ) * ((m : ℝ) / (k : ℝ) ^ 2))
  have hbmoment_bound' : bmoment ≤ ((2 * (d : ℝ)) / L) ^ (2 * d) := by
    simpa [L, hL_eq] using hbmoment_bound
  have hbound : (2 : ℝ) ^ d * norm ≤ ((2 * (d : ℝ)) / L) ^ (2 * d) :=
    le_trans hscaled hbmoment_bound'
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hnorm_bound : norm ≤ ((2 * (d : ℝ)) / L) ^ (2 * d) / (2 : ℝ) ^ d := by
    rw [le_div_iff₀ htwo_pos]
    simpa [mul_comm] using hbound
  have hpow_eq : ((2 * (d : ℝ)) / L) ^ (2 * d) =
      (2 : ℝ) ^ (2 * d) * ((d : ℝ) / L) ^ (2 * d) := by
    have hsplit : (2 * (d : ℝ)) / L = 2 * ((d : ℝ) / L) := by ring
    rw [hsplit, mul_pow]
  have hquot_eq :
      ((2 * (d : ℝ)) / L) ^ (2 * d) / (2 : ℝ) ^ d =
        (2 : ℝ) ^ d * ((d : ℝ) / L) ^ (2 * d) := by
    rw [hpow_eq, two_mul, pow_add]
    field_simp [ne_of_gt htwo_pos]
  calc
    norm ≤ ((2 * (d : ℝ)) / L) ^ (2 * d) / (2 : ℝ) ^ d := hnorm_bound
    _ = (2 : ℝ) ^ d * ((d : ℝ) / L) ^ (2 * d) := hquot_eq
    _ = (2 : ℝ) ^ d *
        ((d : ℝ) /
          Real.log (1 + 2 * (d : ℝ) * ((m : ℝ) / (k : ℝ) ^ 2))) ^ (2 * d) := by
          simp [L, q, hq]
  /- @proof-region region.target-node.session.50bc9d0058c1a94a end -/

end Statlib.Imported

