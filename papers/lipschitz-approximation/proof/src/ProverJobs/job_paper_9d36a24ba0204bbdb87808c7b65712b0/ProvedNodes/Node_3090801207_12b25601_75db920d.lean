import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3090801207_12b25601 : ∀ (d : ℕ) (hd : 0 < d) (K : ℕ) (hK : 0 < K)
    (x : Fin d → ℝ) (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1),
    (∀ τ ∈ vertIdx K d, 0 ≤ Psi K τ x ∧ Psi K τ x ≤ 1) ∧
    (∑ τ ∈ vertIdx K d, Psi K τ x = 1) ∧
    ((vertIdx K d).filter (fun τ => 0 < Psi K τ x)).card ≤ 2 ^ d ∧
    (∀ (R : Finset (Fin d → ℕ)), R ⊆ vertIdx K d →
      ∀ (α : Fin d → ℕ), 1 ≤ miSum α →
        ∀ (a : (Fin d → ℕ) → ℝ), (∀ τ ∈ R, |a τ| ≤ 1) →
          |(∑ τ ∈ R, a τ * Psi K τ x * miPow (x - xGrid K τ) α)| ≤
            ((1 : ℝ) / (K : ℝ)) ^ (miSum α)) := by
  /- @proof-region region.target-node.session.6279008e715c0692 begin -/
  intro d hd K hK x hx
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
  have hx0' : ∀ j : Fin d, 0 ≤ x j := fun j => hx0 j
  have hx1' : ∀ j : Fin d, x j ≤ 1 := fun j => hx1 j
  have hpsi_nonneg : ∀ t : ℝ, 0 ≤ psi t := fun t => le_max_right _ _
  have hpsi_le_one : ∀ t : ℝ, psi t ≤ 1 := by
    intro t
    have h : (0 : ℝ) ≤ |t| := abs_nonneg t
    exact max_le (by linarith) zero_le_one
  have hpsi_eq_zero : ∀ t : ℝ, 1 ≤ |t| → psi t = 0 := by
    intro t ht
    exact max_eq_right (by linarith)
  have hpsi_pos_le : ∀ t : ℝ, 0 < psi t → |t| < 1 := by
    intro t ht
    by_contra h
    push_neg at h
    have h0 : psi t = 0 := hpsi_eq_zero t h
    linarith
  have sum_psi : ∀ (M : ℕ) (y : ℝ), 0 ≤ y → y ≤ (M : ℝ) →
      ∑ k ∈ Finset.range (M + 1), psi (y - (k : ℝ)) = 1 := by
    intro M
    induction M with
    | zero =>
      intro y hy0 hyM
      have hy : y = 0 := le_antisymm (by simpa using hyM) hy0
      subst hy
      simp [psi]
    | succ M ih =>
      intro y hy0 hyM
      have hyM' : y ≤ (M : ℝ) + 1 := by
        have h := hyM
        push_cast at h
        linarith
      by_cases hyc : y ≤ (M : ℝ)
      · rw [Finset.sum_range_succ, ih y hy0 hyc]
        have hz : psi (y - ((M + 1 : ℕ) : ℝ)) = 0 := by
          apply hpsi_eq_zero
          have h1 : y - ((M + 1 : ℕ) : ℝ) ≤ 0 := by
            push_cast
            linarith
          rw [abs_of_nonpos h1]
          push_cast
          linarith
        rw [hz, add_zero]
      · push_neg at hyc
        show ∑ k ∈ Finset.range (M + 2), psi (y - (k : ℝ)) = 1
        have hm1 : M ∈ Finset.range (M + 2) := by simp
        have hm2 : M + 1 ∈ (Finset.range (M + 2)).erase M := by
          rw [Finset.mem_erase]
          exact ⟨by omega, by simp⟩
        have hzero : ∀ k ∈ Finset.range (M + 2), k ≠ M → k ≠ M + 1 →
            psi (y - (k : ℝ)) = 0 := by
          intro k hk hkM hkM1
          apply hpsi_eq_zero
          rcases lt_or_gt_of_ne hkM with hlt | hgt
          · have hk1 : (k : ℝ) + 1 ≤ (M : ℝ) := by
              have hkk : k + 1 ≤ M := Nat.succ_le_of_lt hlt
              exact_mod_cast hkk
            rw [abs_of_pos (by linarith)]
            linarith
          · have hk2 : M + 2 ≤ k := by omega
            have hk2' : (M : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk2
            have hneg : y - (k : ℝ) ≤ 0 := by linarith
            rw [abs_of_nonpos hneg]
            linarith
        have e3 : ∑ k ∈ ((Finset.range (M + 2)).erase M).erase (M + 1),
            psi (y - (k : ℝ)) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          apply hzero k
          · rw [Finset.mem_erase, Finset.mem_erase] at hk
            exact hk.2.2
          · rw [Finset.mem_erase, Finset.mem_erase] at hk
            exact hk.2.1
          · rw [Finset.mem_erase] at hk
            exact hk.1
        have e1 : ∑ k ∈ Finset.range (M + 2), psi (y - (k : ℝ))
            = psi (y - (M : ℝ)) +
              ∑ k ∈ (Finset.range (M + 2)).erase M, psi (y - (k : ℝ)) :=
          (Finset.add_sum_erase _ _ hm1).symm
        have e2 : ∑ k ∈ (Finset.range (M + 2)).erase M, psi (y - (k : ℝ))
            = psi (y - ((M + 1 : ℕ) : ℝ)) +
              ∑ k ∈ ((Finset.range (M + 2)).erase M).erase (M + 1),
                psi (y - (k : ℝ)) :=
          (Finset.add_sum_erase _ _ hm2).symm
        rw [e1, e2, e3, add_zero]
        have hv1 : psi (y - (M : ℝ)) = 1 - (y - (M : ℝ)) := by
          have habs : |y - (M : ℝ)| = y - (M : ℝ) := abs_of_pos (by linarith)
          simp only [psi, habs]
          exact max_eq_left (by linarith)
        have hv2 : psi (y - ((M + 1 : ℕ) : ℝ)) = y - (M : ℝ) := by
          have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by
            push_cast
            ring
          rw [hcast]
          have habs : |y - ((M : ℝ) + 1)| = 1 - (y - (M : ℝ)) := by
            rw [abs_of_nonpos (by linarith)]
            ring
          have hsimp : 1 - (1 - (y - (M : ℝ))) = y - (M : ℝ) := by ring
          simp only [psi, habs, hsimp]
          exact max_eq_left (by linarith)
        rw [hv1, hv2]
        ring
  have hPsi_nonneg : ∀ τ : Fin d → ℕ, 0 ≤ Psi K τ x := by
    intro τ
    exact Finset.prod_nonneg (fun j _ => hpsi_nonneg _)
  have hPsi_le_one : ∀ τ : Fin d → ℕ, Psi K τ x ≤ 1 := by
    intro τ
    exact Finset.prod_le_one (fun j _ => hpsi_nonneg _) (fun j _ => hpsi_le_one _)
  have hPsi_sum : ∑ τ ∈ vertIdx K d, Psi K τ x = 1 := by
    have hone : ∀ j : Fin d,
        ∑ k ∈ Finset.range (K + 1), psi ((K : ℝ) * x j - (k : ℝ)) = 1 := by
      intro j
      exact sum_psi K ((K : ℝ) * x j) (mul_nonneg hKpos.le (hx0' j))
        (by nlinarith [hx1' j, hKpos])
    have hgoal : ∑ τ ∈ vertIdx K d, Psi K τ x
        = ∏ j : Fin d, ∑ k ∈ Finset.range (K + 1), psi ((K : ℝ) * x j - (k : ℝ)) := by
      rw [show ∑ τ ∈ vertIdx K d, Psi K τ x
            = ∑ t ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)),
                ∏ j : Fin d, psi ((K : ℝ) * x j - (t j : ℝ)) from rfl]
      exact Finset.sum_prod_piFinset (Finset.range (K + 1))
        (fun (j : Fin d) (k : ℕ) => psi ((K : ℝ) * x j - (k : ℝ)))
    rw [hgoal]
    exact Finset.prod_eq_one (fun j _ => hone j)
  refine ⟨fun τ _ => ⟨hPsi_nonneg τ, hPsi_le_one τ⟩, hPsi_sum, ?_, ?_⟩
  · set S : Fin d → Finset ℕ := fun j =>
      (Finset.range (K + 1)).filter (fun k => 0 < psi ((K : ℝ) * x j - (k : ℝ))) with hS
    have hcardS : ∀ j : Fin d, (S j).card ≤ 2 := by
      intro j
      obtain ⟨n, hnlo, hnhi⟩ : ∃ n : ℕ,
          ((n : ℕ) : ℝ) ≤ (K : ℝ) * x j ∧ (K : ℝ) * x j < ((n : ℕ) : ℝ) + 1 :=
        ⟨Nat.floor ((K : ℝ) * x j), Nat.floor_le (mul_nonneg hKpos.le (hx0' j)),
          Nat.lt_floor_add_one ((K : ℝ) * x j)⟩
      have hsub2 : S j ⊆ ({n, n + 1} : Finset ℕ) := by
        intro k hk
        have hk' : k ∈ (Finset.range (K + 1)).filter
            (fun k' : ℕ => 0 < psi ((K : ℝ) * x j - (k' : ℝ))) := hk
        have hkpos : 0 < psi ((K : ℝ) * x j - (k : ℝ)) := (Finset.mem_filter.mp hk').2
        have hkabs : |(K : ℝ) * x j - (k : ℝ)| < 1 := hpsi_pos_le _ hkpos
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hkabs
        have h1 : ((n : ℕ) : ℝ) < (k : ℝ) + 1 := by linarith
        have h2 : n ≤ k := by
          have h2' : n < k + 1 := by exact_mod_cast h1
          omega
        have h3 : (k : ℝ) < ((n : ℕ) : ℝ) + 2 := by linarith
        have h4 : k ≤ n + 1 := by
          have h4' : k < n + 2 := by exact_mod_cast h3
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      calc (S j).card ≤ ({n, n + 1} : Finset ℕ).card := Finset.card_le_card hsub2
        _ ≤ 2 := by
            have h := Finset.card_insert_le n ({n + 1} : Finset ℕ)
            rw [Finset.card_singleton] at h
            exact h
    have hsub : (vertIdx K d).filter (fun τ => 0 < Psi K τ x) ⊆ Fintype.piFinset S := by
      intro τ hτ
      obtain ⟨hτv, hτpos⟩ := Finset.mem_filter.mp hτ
      have hτv' : τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)) := hτv
      have hτall : ∀ a : Fin d, τ a ∈ Finset.range (K + 1) :=
        fun a => Fintype.mem_piFinset.mp hτv' a
      refine Fintype.mem_piFinset.mpr ?_
      intro j
      simp only [hS]
      rw [Finset.mem_filter]
      refine ⟨hτall j, ?_⟩
      have hp : 0 < ∏ i : Fin d, psi ((K : ℝ) * x i - (τ i : ℝ)) := hτpos
      by_contra hcon
      push_neg at hcon
      have hz : psi ((K : ℝ) * x j - (τ j : ℝ)) = 0 := le_antisymm hcon (hpsi_nonneg _)
      have h0 : ∏ i : Fin d, psi ((K : ℝ) * x i - (τ i : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      rw [h0] at hp
      exact lt_irrefl 0 hp
    have key : ∀ t : Finset (Fin d), ∏ j ∈ t, (S j).card ≤ 2 ^ t.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
        calc (S a).card * ∏ j ∈ t, (S j).card ≤ 2 * 2 ^ t.card :=
              Nat.mul_le_mul (hcardS a) ih
          _ = 2 ^ t.card * 2 := by ring
    calc ((vertIdx K d).filter (fun τ => 0 < Psi K τ x)).card
        ≤ (Fintype.piFinset S).card := Finset.card_le_card hsub
      _ = ∏ j : Fin d, (S j).card := Fintype.card_piFinset S
      _ ≤ 2 ^ d := by
          have h := key Finset.univ
          simpa using h
  · intro R hR α hα a ha
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
    have hh : (0 : ℝ) ≤ 1 / (K : ℝ) := div_nonneg zero_le_one hKpos.le
    have hfac : ∀ τ : Fin d → ℕ, 0 < Psi K τ x → ∀ j : Fin d,
        0 < psi ((K : ℝ) * x j - (τ j : ℝ)) := by
      intro τ hτ j
      by_contra hcon
      push_neg at hcon
      have hz : psi ((K : ℝ) * x j - (τ j : ℝ)) = 0 := le_antisymm hcon (hpsi_nonneg _)
      have hp : 0 < ∏ i : Fin d, psi ((K : ℝ) * x i - (τ i : ℝ)) := hτ
      have h0 : ∏ i : Fin d, psi ((K : ℝ) * x i - (τ i : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hz
      rw [h0] at hp
      exact lt_irrefl 0 hp
    have hcoord : ∀ τ : Fin d → ℕ, 0 < Psi K τ x → ∀ j : Fin d,
        |x j - xGrid K τ j| ≤ 1 / (K : ℝ) := by
      intro τ hτ j
      have hf : |(K : ℝ) * x j - (τ j : ℝ)| < 1 := hpsi_pos_le _ (hfac τ hτ j)
      have heq : x j - xGrid K τ j = (1 / (K : ℝ)) * ((K : ℝ) * x j - (τ j : ℝ)) := by
        simp only [xGrid]
        field_simp
      rw [heq, abs_mul, abs_of_nonneg hh]
      calc (1 / (K : ℝ)) * |(K : ℝ) * x j - (τ j : ℝ)| ≤ (1 / (K : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hf.le hh
        _ = 1 / (K : ℝ) := mul_one _
    have hpow : ∀ τ : Fin d → ℕ, 0 < Psi K τ x →
        |miPow (x - xGrid K τ) α| ≤ (1 / (K : ℝ)) ^ (miSum α) := by
      intro τ hτ
      have hmi : miPow (x - xGrid K τ) α = ∏ j : Fin d, (x j - xGrid K τ j) ^ (α j) := by
        simp only [miPow, Pi.sub_apply]
      have hstep : ∀ j : Fin d, |(x j - xGrid K τ j) ^ (α j)| ≤ (1 / (K : ℝ)) ^ (α j) := by
        intro j
        rw [abs_pow]
        have hA : (0 : ℝ) ≤ |x j - xGrid K τ j| := abs_nonneg _
        have hAB : |x j - xGrid K τ j| ≤ 1 / (K : ℝ) := hcoord τ hτ j
        have hpown : ∀ n : ℕ, |x j - xGrid K τ j| ^ n ≤ (1 / (K : ℝ)) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, pow_succ]
            exact mul_le_mul ih hAB hA (pow_nonneg hh k)
        exact hpown (α j)
      have hprod : ∀ t : Finset (Fin d),
          ∏ j ∈ t, |(x j - xGrid K τ j) ^ (α j)| ≤ ∏ j ∈ t, (1 / (K : ℝ)) ^ (α j) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert c t hc ih =>
          rw [Finset.prod_insert hc, Finset.prod_insert hc]
          exact mul_le_mul (hstep c) ih (Finset.prod_nonneg (fun j _ => abs_nonneg _))
            (pow_nonneg hh _)
      have hpowprod : ∀ t : Finset (Fin d),
          ∏ j ∈ t, (1 / (K : ℝ)) ^ (α j) = (1 / (K : ℝ)) ^ (∑ j ∈ t, α j) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert c t hc ih =>
          rw [Finset.prod_insert hc, Finset.sum_insert hc, ih, pow_add]
      rw [hmi, Finset.abs_prod]
      calc ∏ j : Fin d, |(x j - xGrid K τ j) ^ (α j)|
          ≤ ∏ j : Fin d, (1 / (K : ℝ)) ^ (α j) := hprod Finset.univ
        _ = (1 / (K : ℝ)) ^ (miSum α) := hpowprod Finset.univ
    have hterm : ∀ τ ∈ R, |a τ * Psi K τ x * miPow (x - xGrid K τ) α| ≤
        (1 / (K : ℝ)) ^ (miSum α) * Psi K τ x := by
      intro τ hτ
      by_cases hP : Psi K τ x = 0
      · simp [hP]
      · have hPpos : 0 < Psi K τ x := lt_of_le_of_ne (hPsi_nonneg τ) (Ne.symm hP)
        have h2 : |a τ| ≤ 1 := ha τ hτ
        have h3 : |miPow (x - xGrid K τ) α| ≤ (1 / (K : ℝ)) ^ (miSum α) := hpow τ hPpos
        have h4 : 0 ≤ Psi K τ x := hPsi_nonneg τ
        have s1 : |a τ| * Psi K τ x ≤ 1 * Psi K τ x := mul_le_mul_of_nonneg_right h2 h4
        have s2 : |a τ| * Psi K τ x * |miPow (x - xGrid K τ) α|
            ≤ (1 * Psi K τ x) * ((1 / (K : ℝ)) ^ (miSum α)) :=
          mul_le_mul s1 h3 (abs_nonneg _) (by linarith)
        calc |a τ * Psi K τ x * miPow (x - xGrid K τ) α|
            = |a τ| * Psi K τ x * |miPow (x - xGrid K τ) α| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h4]
          _ ≤ (1 * Psi K τ x) * ((1 / (K : ℝ)) ^ (miSum α)) := s2
          _ = (1 / (K : ℝ)) ^ (miSum α) * Psi K τ x := by ring
    calc |∑ τ ∈ R, a τ * Psi K τ x * miPow (x - xGrid K τ) α|
        ≤ ∑ τ ∈ R, |a τ * Psi K τ x * miPow (x - xGrid K τ) α| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ τ ∈ R, (1 / (K : ℝ)) ^ (miSum α) * Psi K τ x := Finset.sum_le_sum hterm
      _ = (1 / (K : ℝ)) ^ (miSum α) * ∑ τ ∈ R, Psi K τ x := by rw [Finset.mul_sum]
      _ ≤ (1 / (K : ℝ)) ^ (miSum α) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh _)
          calc ∑ τ ∈ R, Psi K τ x ≤ ∑ τ ∈ vertIdx K d, Psi K τ x :=
                Finset.sum_le_sum_of_subset_of_nonneg hR (fun i _ _ => hPsi_nonneg i)
            _ = 1 := hPsi_sum
      _ = (1 / (K : ℝ)) ^ (miSum α) := mul_one _
  /- @proof-region region.target-node.session.6279008e715c0692 end -/

end Statlib.Imported

