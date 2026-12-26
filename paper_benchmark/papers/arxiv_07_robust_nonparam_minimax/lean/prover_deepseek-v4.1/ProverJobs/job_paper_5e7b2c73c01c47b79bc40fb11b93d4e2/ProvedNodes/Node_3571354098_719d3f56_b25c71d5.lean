import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem second_half_trimmed_sum_comparison_719d3f56 : ∀ (N : ℕ) (hN : 1 ≤ N)
    (z zhat : Fin N → ℝ)
    (alpha beta v ell eta : ℝ)
    (heta : 0 ≤ eta)
    (hneg : -ell ≤ v)
    (hlo : -ell ≤ alpha)
    (hmid : alpha ≤ beta)
    (hhi : v ≤ beta)
    (hk : ((Finset.univ.filter (fun i : Fin N => z i ≠ zhat i)).card : ℝ)
        ≤ 2 * (N : ℝ) * eta),
    (1 / (N : ℝ)) * (∑ i : Fin N, truncateAB alpha beta (zhat i))
      ≥ (1 / (N : ℝ)) * (∑ i : Fin N, truncateAB (-ell) v (z i))
        - (((Finset.univ.filter (fun i : Fin N => z i ≠ zhat i)).card : ℝ) / (N : ℝ))
            * (max v 0 + ell) := by
  /- @proof-region region.target-node.session.75503f8b90af7eaf begin -/
  intro N hN z zhat alpha beta v ell eta heta hneg hlo hmid hhi hk
  have htr_upper : ∀ (a b x : ℝ), a ≤ b → truncateAB a b x ≤ b := by
    intro a b x hab
    unfold truncateAB
    split_ifs <;> linarith
  have htr_lower : ∀ (a b x : ℝ), a ≤ b → a ≤ truncateAB a b x := by
    intro a b x hab
    unfold truncateAB
    split_ifs <;> linarith
  have hcomp : ∀ x : ℝ, truncateAB (-ell) v x ≤ truncateAB alpha beta x := by
    intro x
    unfold truncateAB
    split_ifs <;> linarith
  have hcorr : ∀ i : Fin N,
      truncateAB alpha beta (zhat i) - truncateAB (-ell) v (z i)
        ≥ -(max v 0 + ell) := by
    intro i
    have h1 : alpha ≤ truncateAB alpha beta (zhat i) :=
      htr_lower alpha beta (zhat i) hmid
    have h2 : truncateAB (-ell) v (z i) ≤ v :=
      htr_upper (-ell) v (z i) hneg
    have h3 : v ≤ max v 0 := le_max_left v 0
    linarith
  have hpoint : ∀ i : Fin N,
      truncateAB alpha beta (zhat i) - truncateAB (-ell) v (z i)
        ≥ -(if z i = zhat i then (0 : ℝ) else max v 0 + ell) := by
    intro i
    by_cases heq : z i = zhat i
    · rw [if_pos heq, heq]
      have hle : truncateAB (-ell) v (z i) ≤ truncateAB alpha beta (z i) :=
        hcomp (z i)
      rw [heq] at hle
      linarith
    · rw [if_neg heq]
      exact hcorr i
  have hR :
      (∑ i : Fin N, -(if z i = zhat i then (0 : ℝ) else max v 0 + ell))
        = - ((Finset.univ.filter (fun i : Fin N => z i ≠ zhat i)).card : ℝ)
            * (max v 0 + ell) := by
    have hstep1 :
        (∑ i : Fin N, -(if z i = zhat i then (0 : ℝ) else max v 0 + ell))
          = - ∑ i : Fin N,
              (if z i ≠ zhat i then (max v 0 + ell) else (0 : ℝ)) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases h : z i = zhat i
      · simp [h]
      · simp [h]
    rw [hstep1]
    have hstep2 :
        (∑ i : Fin N,
              (if z i ≠ zhat i then (max v 0 + ell) else (0 : ℝ)))
          = ∑ i ∈ (Finset.univ.filter (fun i : Fin N => z i ≠ zhat i)),
              (max v 0 + ell) := by
      exact (Finset.sum_filter (s := Finset.univ)
        (p := fun i : Fin N => z i ≠ zhat i)
        (f := fun _ : Fin N => (max v 0 + ell))).symm
    rw [hstep2, Finset.sum_const, nsmul_eq_mul]
    ring
  have hD :
      - ((Finset.univ.filter (fun i : Fin N => z i ≠ zhat i)).card : ℝ)
          * (max v 0 + ell)
        ≤ (∑ i : Fin N, truncateAB alpha beta (zhat i))
            - (∑ i : Fin N, truncateAB (-ell) v (z i)) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => hpoint i)
    rw [hR, Finset.sum_sub_distrib] at hsum
    exact hsum
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hinv_nonneg : 0 ≤ 1 / (N : ℝ) := le_of_lt (one_div_pos.mpr hNpos)
  have hmul := mul_le_mul_of_nonneg_left hD hinv_nonneg
  have hleft :
      (1 / (N : ℝ)) *
          (- ((Finset.univ.filter (fun i : Fin N => z i ≠ zhat i)).card : ℝ)
            * (max v 0 + ell))
        = - (((Finset.univ.filter (fun i : Fin N => z i ≠ zhat i)).card : ℝ) /
              (N : ℝ)) * (max v 0 + ell) := by
    ring
  have hright :
      (1 / (N : ℝ)) *
          ((∑ i : Fin N, truncateAB alpha beta (zhat i))
            - (∑ i : Fin N, truncateAB (-ell) v (z i)))
        = (1 / (N : ℝ)) * (∑ i : Fin N, truncateAB alpha beta (zhat i))
          - (1 / (N : ℝ)) * (∑ i : Fin N, truncateAB (-ell) v (z i)) := by
    ring
  rw [hleft, hright] at hmul
  linarith
  /- @proof-region region.target-node.session.75503f8b90af7eaf end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

