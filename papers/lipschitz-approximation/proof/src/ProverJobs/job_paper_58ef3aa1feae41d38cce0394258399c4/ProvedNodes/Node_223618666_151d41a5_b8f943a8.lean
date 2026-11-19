import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4105825865_994503f7_73ea95b6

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
theorem statopia_math_node_223618666_151d41a5 : ∀ (d : ℕ) (hd : 2 ≤ d)
    (ℓ : Fin d → ℕ) (k : Fin d)
    (Y : Fin 2 → ℕ → ℝ → ℝ)
    (hY0 : ∀ (γ : Fin 2) (x : ℝ), Y γ 0 x = 0)
    (hYstep : ∀ (n : Fin (levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y γ (n : ℕ) x)
            (Real.rpow (mesh ℓ k) (1 / 2) *
              (mesh ℓ k / 2 - max (x - nodeCoord ℓ k n DiffSign.zero) 0
                - max (nodeCoord ℓ k n DiffSign.zero - x) 0))
        else Y γ (n : ℕ) x),
    (∀ (n : Fin (levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        Real.rpow (mesh ℓ k) (1 / 2) *
          ∑ b : Fin (levK ℓ k),
            if (b : ℕ) ≤ (n : ℕ) ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0) ∧
    (∀ (n : Fin (levK ℓ k)) (γ : Fin 2) (x : ℝ),
      0 ≤ Y γ ((n : ℕ) + 1) x ∧
        Y γ ((n : ℕ) + 1) x ≤ Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k / 2) ∧
    (∀ (a : Fin (levK ℓ k)) (γ : Fin 2) (x : ℝ),
      (a : ℕ) * mesh ℓ k < x →
        x < ((a : ℕ) + 1) * mesh ℓ k →
          Y γ (levK ℓ k) x =
            if (a : ℕ) % 2 = (γ : ℕ) then Real.rpow (mesh ℓ k) (1 / 2) * tent ℓ k a x else 0) ∧
    (∀ (γ : Fin 2) (b : ℕ), b ≤ levK ℓ k → Y γ (levK ℓ k) ((b : ℝ) * mesh ℓ k) = 0) := by
  /- @proof-region region.target-node.session.9f8885d0def8666c begin -/
  intro d hd ℓ k Y hY0 hYstep
  have hd1 : 1 ≤ d := by omega
  have H := fun (a : Fin (levK ℓ k)) => statopia_math_node_4105825865_994503f7 d hd1 ℓ k a
  have hK1 : 1 ≤ levK ℓ k := by
    simp only [levK]
    exact Nat.one_le_two_pow
  have hKpos : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by
    have h : (0 : ℕ) < levK ℓ k := by omega
    exact_mod_cast h
  have hhpos : 0 < mesh ℓ k := by
    rw [mesh]
    exact inv_pos.mpr hKpos
  have hwpos : 0 < Real.rpow (mesh ℓ k) (1 / 2) := Real.rpow_pos_of_pos hhpos _
  have htent_eq : ∀ (a : Fin (levK ℓ k)) (x : ℝ),
      tent ℓ k a x = max 0 (mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero|) := by
    intro a x
    obtain ⟨_, h2, _, _, _, _, _, _, _, _, _⟩ := H a
    exact h2 x
  have htau_eq : ∀ (a : Fin (levK ℓ k)) (x : ℝ),
      mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
        - max (nodeCoord ℓ k a DiffSign.zero - x) 0
        = mesh ℓ k / 2 - |x - nodeCoord ℓ k a DiffSign.zero| := by
    intro a x
    obtain ⟨h1, _, _, _, _, _, _, _, _, _, _⟩ := H a
    exact h1 x
  have htent_nonneg : ∀ (a : Fin (levK ℓ k)) (x : ℝ), 0 ≤ tent ℓ k a x := by
    intro a x
    obtain ⟨_, _, _, _, _, h6, _, _, _, _, _⟩ := H a
    exact h6 x
  have htent_le : ∀ (a : Fin (levK ℓ k)) (x : ℝ), tent ℓ k a x ≤ mesh ℓ k / 2 := by
    intro a x
    rw [htent_eq a x]
    refine max_le (div_nonneg (le_of_lt hhpos) (by norm_num)) ?_
    linarith [abs_nonneg (x - nodeCoord ℓ k a DiffSign.zero)]
  have htent_pos : ∀ (a : Fin (levK ℓ k)) (x : ℝ),
      0 < tent ℓ k a x ↔
        x ∈ Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) := by
    intro a x
    obtain ⟨_, _, _, _, _, _, _, h8, _, _, _⟩ := H a
    rw [← h8]
    simp
  have huniq : ∀ (x : ℝ) (b b' : Fin (levK ℓ k)),
      tent ℓ k b x > 0 → tent ℓ k b' x > 0 → b = b' := by
    intro x b b' hb hb'
    obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := H b
    exact h10 x b b' hb hb'
  have htau_le_tent : ∀ (a : Fin (levK ℓ k)) (x : ℝ),
      mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
        - max (nodeCoord ℓ k a DiffSign.zero - x) 0 ≤ tent ℓ k a x := by
    intro a x
    rw [htau_eq a x, htent_eq a x]
    exact le_max_right 0 _
  have htau_off : ∀ (a : Fin (levK ℓ k)) (x : ℝ),
      x ∉ Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) →
      mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
        - max (nodeCoord ℓ k a DiffSign.zero - x) 0 ≤ 0 := by
    intro a x hx
    obtain ⟨_, _, _, _, h5, _, _, _, _, _, _⟩ := H a
    exact h5 x hx
  have htau_eq_of_pos : ∀ (a : Fin (levK ℓ k)) (x : ℝ), 0 < tent ℓ k a x →
      mesh ℓ k / 2 - max (x - nodeCoord ℓ k a DiffSign.zero) 0
        - max (nodeCoord ℓ k a DiffSign.zero - x) 0 = tent ℓ k a x := by
    intro a x hpos
    obtain ⟨_, _, h3, _, _, _, _, _, _, _, _⟩ := H a
    have hx := (htent_pos a x).mp hpos
    exact (h3 x (le_of_lt hx.1) (le_of_lt hx.2)).symm
  have hsum_le : ∀ (f : Fin (levK ℓ k) → ℝ), (∀ b, 0 ≤ f b) →
      (∀ b, f b ≤ mesh ℓ k / 2) → (∀ b b', 0 < f b → 0 < f b' → b = b') →
      (∑ b, f b) ≤ mesh ℓ k / 2 := by
    intro f hf0 hfM hfu
    by_cases hex : ∃ b, 0 < f b
    · obtain ⟨b0, hb0⟩ := hex
      have hsingle : (∑ b, f b) = f b0 := by
        apply Finset.sum_eq_single b0
        · intro b _ hb
          refine le_antisymm ?_ (hf0 b)
          by_contra hcon
          push_neg at hcon
          exact hb (hfu b b0 hcon hb0)
        · intro hmem
          exact absurd (Finset.mem_univ b0) hmem
      rw [hsingle]
      exact hfM b0
    · push_neg at hex
      have hzero : ∀ b, f b = 0 := fun b => le_antisymm (hex b) (hf0 b)
      rw [Finset.sum_eq_zero (fun b _ => hzero b)]
      exact div_nonneg (le_of_lt hhpos) (by norm_num)
  have main : ∀ (m : ℕ), m ≤ levK ℓ k → ∀ (γ : Fin 2) (x : ℝ),
      Y γ m x = Real.rpow (mesh ℓ k) (1 / 2) *
        ∑ b : Fin (levK ℓ k),
          (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0) := by
    intro m
    induction m with
    | zero =>
      intro _ γ x
      rw [hY0 γ x]
      simp
    | succ m ih =>
      intro hm γ x
      have hmK : m < levK ℓ k := by omega
      have hgoal : Y γ (m + 1) x = Real.rpow (mesh ℓ k) (1 / 2) *
          ∑ b : Fin (levK ℓ k),
            (if (b : ℕ) < m + 1 ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0) := by
        have hstep : Y γ (m + 1) x = if m % 2 = (γ : ℕ) then
            max (Y γ m x) (Real.rpow (mesh ℓ k) (1 / 2) *
              (mesh ℓ k / 2 - max (x - nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero) 0
                - max (nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero - x) 0))
          else Y γ m x := hYstep ⟨m, hmK⟩ γ x
        have hsingle : (∑ b : Fin (levK ℓ k), (if b = (⟨m, hmK⟩ : Fin (levK ℓ k)) then
            (if m % 2 = (γ : ℕ) then tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x else 0) else 0))
            = (if m % 2 = (γ : ℕ) then tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x else 0) := by
          simp
        have hSsplit : (∑ b : Fin (levK ℓ k),
              (if (b : ℕ) < m + 1 ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0))
            = (∑ b : Fin (levK ℓ k),
                (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0))
              + (if m % 2 = (γ : ℕ) then tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x else 0) := by
          rw [← hsingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro b _
          by_cases hbm : b = (⟨m, hmK⟩ : Fin (levK ℓ k))
          · subst hbm
            simp
          · have hne : (b : ℕ) ≠ m := fun h => hbm (Fin.ext h)
            have hlt : ((b : ℕ) < m + 1) ↔ ((b : ℕ) < m) := by omega
            rw [if_neg hbm]
            simp only [add_zero, hlt]
        by_cases hpar : m % 2 = (γ : ℕ)
        · have hsp : (if m % 2 = (γ : ℕ) then tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x else 0)
              = tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x := by
            rw [if_pos hpar]
          have hstepP : Y γ (m + 1) x = max (Y γ m x)
              (Real.rpow (mesh ℓ k) (1 / 2) *
                (mesh ℓ k / 2 - max (x - nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero) 0
                  - max (nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero - x) 0)) := by
            rw [hstep, if_pos hpar]
          rw [hstepP, hSsplit, hsp]
          rw [ih (by omega) γ x]
          by_cases hpos : 0 < tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x
          · have hSe : (∑ b : Fin (levK ℓ k),
                (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro b _
              by_cases hc : (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ)
              · rw [if_pos hc]
                have hle : tent ℓ k b x ≤ 0 := by
                  by_contra hcon
                  push_neg at hcon
                  have hbeq : b = (⟨m, hmK⟩ : Fin (levK ℓ k)) :=
                    huniq x b (⟨m, hmK⟩ : Fin (levK ℓ k)) hcon hpos
                  have hval : (b : ℕ) = m := by rw [hbeq]
                  omega
                exact le_antisymm hle (htent_nonneg b x)
              · rw [if_neg hc]
            have hTe : (mesh ℓ k / 2 -
                  max (x - nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero) 0
                - max (nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero - x) 0)
                = tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x :=
              htau_eq_of_pos (⟨m, hmK⟩ : Fin (levK ℓ k)) x hpos
            rw [hSe, hTe]
            simp only [mul_zero, zero_add]
            exact le_antisymm (max_le (mul_nonneg (le_of_lt hwpos) (le_of_lt hpos)) le_rfl)
              (le_max_right _ _)
          · have hte0 : tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x = 0 :=
              le_antisymm (not_lt.mp hpos) (htent_nonneg _ x)
            have hSnn : 0 ≤ (∑ b : Fin (levK ℓ k),
                (if (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0)) := by
              apply Finset.sum_nonneg
              intro b _
              by_cases hc : (b : ℕ) < m ∧ (b : ℕ) % 2 = (γ : ℕ)
              · rw [if_pos hc]; exact htent_nonneg b x
              · rw [if_neg hc]
            have hTle : (mesh ℓ k / 2 -
                  max (x - nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero) 0
                - max (nodeCoord ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) DiffSign.zero - x) 0) ≤ 0 := by
              have hh := htau_le_tent (⟨m, hmK⟩ : Fin (levK ℓ k)) x
              rwa [hte0] at hh
            rw [hte0, add_zero]
            exact le_antisymm
              (max_le le_rfl (mul_le_mul_of_nonneg_left (le_trans hTle hSnn) (le_of_lt hwpos)))
              (le_max_left _ _)
        · have hsn : (if m % 2 = (γ : ℕ) then tent ℓ k (⟨m, hmK⟩ : Fin (levK ℓ k)) x else 0) = 0 := by
            rw [if_neg hpar]
          have hstepN : Y γ (m + 1) x = Y γ m x := by
            rw [hstep, if_neg hpar]
          rw [hstepN, hSsplit, hsn, ih (by omega) γ x, add_zero]
      exact hgoal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n γ x
    have hn : ((n : ℕ) + 1) ≤ levK ℓ k := by
      have := n.isLt
      omega
    rw [main ((n : ℕ) + 1) hn γ x]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro b _
    have hbl : ((b : ℕ) < (n : ℕ) + 1) ↔ ((b : ℕ) ≤ (n : ℕ)) := by omega
    simp only [hbl]
  · intro n γ x
    have hn : ((n : ℕ) + 1) ≤ levK ℓ k := by
      have := n.isLt
      omega
    have hY := main ((n : ℕ) + 1) hn γ x
    constructor
    · rw [hY]
      refine mul_nonneg (le_of_lt hwpos) (Finset.sum_nonneg ?_)
      intro b _
      by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
      · rw [if_pos hc]; exact htent_nonneg b x
      · rw [if_neg hc]
    · rw [hY, show Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k / 2
          = Real.rpow (mesh ℓ k) (1 / 2) * (mesh ℓ k / 2) by ring]
      refine mul_le_mul_of_nonneg_left (hsum_le _ ?_ ?_ ?_) (le_of_lt hwpos)
      · intro b
        by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
        · rw [if_pos hc]; exact htent_nonneg b x
        · rw [if_neg hc]
      · intro b
        by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
        · rw [if_pos hc]; exact htent_le b x
        · rw [if_neg hc]; exact div_nonneg (le_of_lt hhpos) (by norm_num)
      · intro b b' hb hb'
        by_cases hc : (b : ℕ) < (n : ℕ) + 1 ∧ (b : ℕ) % 2 = (γ : ℕ)
        · by_cases hc' : (b' : ℕ) < (n : ℕ) + 1 ∧ (b' : ℕ) % 2 = (γ : ℕ)
          · rw [if_pos hc] at hb
            rw [if_pos hc'] at hb'
            exact huniq x b b' hb hb'
          · rw [if_neg hc'] at hb'
            exact absurd hb' (lt_irrefl 0)
        · rw [if_neg hc] at hb
          exact absurd hb (lt_irrefl 0)
  · intro a γ x hx1 hx2
    have hmain := main (levK ℓ k) (le_refl _) γ x
    have hxIoo : x ∈ Set.Ioo (nodeCoord ℓ k a DiffSign.neg) (nodeCoord ℓ k a DiffSign.pos) := by
      constructor
      · simpa [nodeCoord] using hx1
      · simpa [nodeCoord] using hx2
    have hpos : 0 < tent ℓ k a x := (htent_pos a x).mpr hxIoo
    have hsumval : (∑ b : Fin (levK ℓ k),
          (if (b : ℕ) < levK ℓ k ∧ (b : ℕ) % 2 = (γ : ℕ) then tent ℓ k b x else 0))
        = (if (a : ℕ) % 2 = (γ : ℕ) then tent ℓ k a x else 0) := by
      have hsingle : (∑ b : Fin (levK ℓ k),
            (if b = a then (if (a : ℕ) % 2 = (γ : ℕ) then tent ℓ k a x else 0) else 0))
          = (if (a : ℕ) % 2 = (γ : ℕ) then tent ℓ k a x else 0) := by simp
      rw [← hsingle]
      refine Finset.sum_congr rfl ?_
      intro b _
      by_cases hbm : b = a
      · subst hbm
        have hlt4 : (b : ℕ) < levK ℓ k := b.isLt
        simp [hlt4]
      · have hb0 : tent ℓ k b x = 0 := by
          refine le_antisymm ?_ (htent_nonneg b x)
          by_contra hcon
          push_neg at hcon
          exact hbm (huniq x b a hcon hpos)
        rw [if_neg hbm]
        by_cases hc : (b : ℕ) < levK ℓ k ∧ (b : ℕ) % 2 = (γ : ℕ)
        · rw [if_pos hc, hb0]
        · rw [if_neg hc]
    rw [hmain, hsumval]
    by_cases hγ : (a : ℕ) % 2 = (γ : ℕ)
    · simp [hγ]
    · simp [hγ]
  · intro γ b hb
    have hmain := main (levK ℓ k) (le_refl _) γ ((b : ℝ) * mesh ℓ k)
    have hzero : ∀ c : Fin (levK ℓ k), tent ℓ k c ((b : ℝ) * mesh ℓ k) = 0 := by
      intro c
      have hnot : ((b : ℝ) * mesh ℓ k) ∉
          Set.Ioo (nodeCoord ℓ k c DiffSign.neg) (nodeCoord ℓ k c DiffSign.pos) := by
        by_cases hbc : b ≤ (c : ℕ)
        · have h1 : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
          have h2 : (b : ℝ) * mesh ℓ k ≤ (c : ℝ) * mesh ℓ k :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hhpos)
          intro hmem
          have h3 : (c : ℝ) * mesh ℓ k < (b : ℝ) * mesh ℓ k := by
            simpa [nodeCoord] using hmem.1
          linarith
        · push_neg at hbc
          have h1 : ((c : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by
            have hlt : (c : ℕ) + 1 ≤ b := by omega
            exact_mod_cast hlt
          have h2 : (((c : ℕ) : ℝ) + 1) * mesh ℓ k ≤ (b : ℝ) * mesh ℓ k :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hhpos)
          intro hmem
          have h3 : (b : ℝ) * mesh ℓ k < (((c : ℕ) : ℝ) + 1) * mesh ℓ k := by
            simpa [nodeCoord] using hmem.2
          linarith
      have hT0 : mesh ℓ k / 2 - |((b : ℝ) * mesh ℓ k) - nodeCoord ℓ k c DiffSign.zero| ≤ 0 := by
        have hh := htau_off c ((b : ℝ) * mesh ℓ k) hnot
        rwa [htau_eq c ((b : ℝ) * mesh ℓ k)] at hh
      rw [htent_eq c ((b : ℝ) * mesh ℓ k)]
      exact le_antisymm (max_le le_rfl hT0) (le_max_left _ _)
    have hsum0 : (∑ c : Fin (levK ℓ k),
          (if (c : ℕ) < levK ℓ k ∧ (c : ℕ) % 2 = (γ : ℕ) then
            tent ℓ k c ((b : ℝ) * mesh ℓ k) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : (c : ℕ) < levK ℓ k ∧ (c : ℕ) % 2 = (γ : ℕ)
      · rw [if_pos hc, hzero c]
      · rw [if_neg hc]
    rw [hmain, hsum0, mul_zero]
  /- @proof-region region.target-node.session.9f8885d0def8666c end -/

end
end Statlib.Imported

