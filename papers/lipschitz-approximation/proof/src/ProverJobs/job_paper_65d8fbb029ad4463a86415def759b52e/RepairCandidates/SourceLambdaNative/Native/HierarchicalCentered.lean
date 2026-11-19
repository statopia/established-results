import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem native_source_lambda_hierarchical_centered_decomposition : (∀ (L : ℕ) (f : ℝ→ℝ),
      (∀ (c : ℕ), c < 2 ^ L → ∀ y : ℝ,
        (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ ≤ y →
        y ≤ ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ →
        f y = f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) +
          (y - (c : ℝ) * ((2 : ℝ) ^ L)⁻¹) * (2 : ℝ) ^ L *
            (f (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) - f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹))) →
      ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
        f y = f 0 * rhoEnd 0 y + f 1 * rhoEnd 1 y +
          ∑ ℓ ∈ Finset.range L, ∑ p ∈ Finset.range (2 ^ ℓ),
            hierarchicalCoefficient f ℓ p * vTentLvl ℓ p y) := by
  /- @proof-region region.native.SourceLambda.HierarchicalCentered begin -/
  classical
  classical
  have htent_le : ∀ (h : ℝ) (p : ℕ) (y : ℝ), 0 < h → y ≤ (p : ℝ) * h → vTent h p y = 0 := by
    intro h p y hh hy
    have habs : |y - ((p : ℝ) + 1 / 2) * h| = ((p : ℝ) + 1 / 2) * h - y := by
      rw [abs_of_nonpos (by linarith), neg_sub]
    unfold vTent
    rw [habs, max_eq_right (by linarith)]
  have htent_left : ∀ (h : ℝ) (p : ℕ) (y : ℝ), 0 < h → (p : ℝ) * h ≤ y →
      y ≤ ((p : ℝ) + 1 / 2) * h → vTent h p y = y - (p : ℝ) * h := by
    intro h p y hh h1 h2
    have habs : |y - ((p : ℝ) + 1 / 2) * h| = ((p : ℝ) + 1 / 2) * h - y := by
      rw [abs_of_nonpos (by linarith), neg_sub]
    unfold vTent
    rw [habs, max_eq_left (by linarith)]
    ring
  have htent_right_half : ∀ (h : ℝ) (p : ℕ) (y : ℝ), 0 < h → ((p : ℝ) + 1 / 2) * h ≤ y →
      y ≤ ((p : ℝ) + 1) * h → vTent h p y = ((p : ℝ) + 1) * h - y := by
    intro h p y hh h1 h2
    have habs : |y - ((p : ℝ) + 1 / 2) * h| = y - ((p : ℝ) + 1 / 2) * h := by
      rw [abs_of_nonneg (by linarith)]
    unfold vTent
    rw [habs, max_eq_left (by linarith)]
    ring
  have htent_ge : ∀ (h : ℝ) (p : ℕ) (y : ℝ), 0 < h → ((p : ℝ) + 1) * h ≤ y → vTent h p y = 0 := by
    intro h p y hh hy
    have habs : |y - ((p : ℝ) + 1 / 2) * h| = y - ((p : ℝ) + 1 / 2) * h := by
      rw [abs_of_nonneg (by linarith)]
    unfold vTent
    rw [habs, max_eq_right (by linarith)]
  have hlevpos : ∀ L : ℕ, (0 : ℝ) < (2 : ℝ) ^ (-(L : ℤ)) := by
    intro L
    have h1 : (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ L)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [h1]
    exact inv_pos.mpr (pow_pos (by norm_num) L)
  have hlevmul : ∀ L : ℕ, (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ L = 1 := by
    intro L
    have h1 : (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ L)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [h1]
    exact inv_mul_cancel₀ (by positivity)
  have hlev : ∀ L : ℕ, (2 : ℝ) ^ (-(L : ℤ)) = ((2 : ℝ) ^ L)⁻¹ := by
    intro L
    rw [zpow_neg, zpow_natCast]
  have hnode : ∀ (L : ℕ) (f : ℝ→ℝ),
      (∀ (c : ℕ), c < 2 ^ L → ∀ y : ℝ,
        (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ ≤ y →
        y ≤ ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ →
        f y = f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) +
          (y - (c : ℝ) * ((2 : ℝ) ^ L)⁻¹) * (2 : ℝ) ^ L *
            (f (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) - f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹))) →
      ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
        f y = f 0 * rhoEnd 0 y + f 1 * rhoEnd 1 y +
          ∑ ℓ ∈ Finset.range L, ∑ p ∈ Finset.range (2 ^ ℓ),
            hierarchicalCoefficient f ℓ p * vTentLvl ℓ p y := by
    intro L
    induction L with
    | zero =>
      intro f hf
      intro y hy0 hy1
      have hfy : f y = f 0 + y * (f 1 - f 0) := by
        have h := hf 0 (by norm_num) y (by simpa using hy0) (by simpa using hy1)
        simpa using h
      have hr0 : rhoEnd 0 y = 1 - y := by
        unfold rhoEnd
        rw [if_pos (show ((0 : Fin 2) : ℕ) = 0 from rfl)]
        rw [max_eq_left (show (0 : ℝ) ≤ 1 - y by linarith),
          max_eq_right (show (-y) ≤ (0 : ℝ) by linarith)]
        ring
      have hr1 : rhoEnd 1 y = y := by
        unfold rhoEnd
        rw [if_neg (by decide : ¬ (((1 : Fin 2) : ℕ) = 0))]
        rw [max_eq_left (show (0 : ℝ) ≤ y by linarith),
          max_eq_right (show y - 1 ≤ (0 : ℝ) by linarith)]
        ring
      rw [hr0, hr1, hfy]
      simp
      ring
    | succ L ih =>
      intro f hf
      have hLpos : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ := by positivity
      have hdouble : 2 * ((2 : ℝ) ^ (L + 1))⁻¹ = ((2 : ℝ) ^ L)⁻¹ := by
        have h2 : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by rw [pow_succ]; ring
        rw [h2]
        field_simp
      set lam : ℕ → ℝ := fun c =>
        f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2) -
          (f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) + f (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹)) / 2
        with hlam
      set corr : ℝ → ℝ := fun y =>
        ∑ c ∈ Finset.range (2 ^ L), lam c * ((2 : ℝ) ^ (L + 1) * vTentLvl L c y) with hcorr
      set g : ℝ → ℝ := fun y => f y - corr y with hg
      have hcorr_apply : ∀ y : ℝ, corr y =
          ∑ c ∈ Finset.range (2 ^ L), lam c * ((2 : ℝ) ^ (L + 1) * vTentLvl L c y) := by
        intro y
        rw [hcorr]
      have hg_apply : ∀ y : ℝ, g y = f y - corr y := by
        intro y
        rw [hg]
      have hnode_zero : ∀ c : ℕ, c < 2 ^ L → vTentLvl L c 0 = 0 := by
        intro c hc
        rw [vTentLvl, hlev]
        exact htent_le _ c 0 (by positivity) (by positivity)
      have hnode_one : ∀ c : ℕ, c < 2 ^ L → vTentLvl L c 1 = 0 := by
        intro c hc
        have hcle : ((c : ℝ) + 1) ≤ ((2 : ℝ) ^ L) := by
          have h1 : c + 1 ≤ 2 ^ L := Nat.succ_le_of_lt hc
          calc ((c : ℝ) + 1) = ((c + 1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h1
            _ = ((2 : ℝ) ^ L) := by push_cast; ring
        have hmul : ((2 : ℝ) ^ L) * ((2 : ℝ) ^ L)⁻¹ = 1 :=
          mul_inv_cancel₀ (by positivity)
        rw [vTentLvl, hlev]
        refine htent_ge _ c 1 (by positivity) ?_
        calc ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ ≤ ((2 : ℝ) ^ L) * ((2 : ℝ) ^ L)⁻¹ :=
              mul_le_mul_of_nonneg_right hcle (by positivity)
          _ = 1 := hmul
      have hg0 : g 0 = f 0 := by
        rw [hg_apply]
        have hc0 : corr 0 = 0 := by
          rw [hcorr_apply]
          refine Finset.sum_eq_zero ?_
          intro c hc
          rw [hnode_zero c (Finset.mem_range.mp hc), mul_zero, mul_zero]
        rw [hc0, sub_zero]
      have hg1 : g 1 = f 1 := by
        rw [hg_apply]
        have hc1 : corr 1 = 0 := by
          rw [hcorr_apply]
          refine Finset.sum_eq_zero ?_
          intro c hc
          rw [hnode_one c (Finset.mem_range.mp hc), mul_zero, mul_zero]
        rw [hc1, sub_zero]
      have hgc : ∀ (c : ℕ), c < 2 ^ L → ∀ y : ℝ,
          (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ ≤ y →
          y ≤ ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ →
          g y = g ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) +
            (y - (c : ℝ) * ((2 : ℝ) ^ L)⁻¹) * (2 : ℝ) ^ L *
              (g (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) - g ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹)) := by
        intro c hc y h1 h2
        have hnode_pt : ∀ (p : ℕ), p ≤ 2 ^ L → ∀ c' : ℕ, c' < 2 ^ L →
            vTentLvl L c' ((p : ℝ) * ((2 : ℝ) ^ L)⁻¹) = 0 := by
          intro p hp c' hc'
          rw [vTentLvl, hlev]
          rcases lt_or_ge c' p with hlt | hge
          · have hcast : ((c' + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Nat.succ_le_of_lt hlt)
            have hcle : ((c' : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ ≤ (p : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by
              calc ((c' : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹
                  = ((c' + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by push_cast; ring
                _ ≤ (p : ℝ) * ((2 : ℝ) ^ L)⁻¹ := mul_le_mul_of_nonneg_right hcast (by positivity)
            exact htent_ge _ c' _ (by positivity) hcle
          · have hcast : (p : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hge
            have hcle : (p : ℝ) * ((2 : ℝ) ^ L)⁻¹ ≤ (c' : ℝ) * ((2 : ℝ) ^ L)⁻¹ :=
              mul_le_mul_of_nonneg_right hcast (by positivity)
            exact htent_le _ c' _ (by positivity) hcle
        have hcorr_node : ∀ (p : ℕ), p ≤ 2 ^ L → corr ((p : ℝ) * ((2 : ℝ) ^ L)⁻¹) = 0 := by
          intro p hp
          rw [hcorr_apply]
          refine Finset.sum_eq_zero ?_
          intro c' hc'
          rw [hnode_pt p hp c' (Finset.mem_range.mp hc')]
          simp
        have hcorr_cell : corr y = lam c * ((2 : ℝ) ^ (L + 1) * vTentLvl L c y) := by
          rw [hcorr_apply]
          refine Finset.sum_eq_single c ?_ ?_
          · intro c' hc' hne
            have hlt : c' < 2 ^ L := Finset.mem_range.mp hc'
            have hv : vTentLvl L c' y = 0 := by
              rw [vTentLvl, hlev]
              rcases lt_or_gt_of_ne hne with hlt2 | hgt2
              · have hcast : ((c' + 1 : ℕ) : ℝ) ≤ (c : ℝ) := by
                  exact_mod_cast (Nat.succ_le_of_lt hlt2)
                have hcle : ((c' : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ ≤ (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by
                  calc ((c' : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹
                      = ((c' + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by push_cast; ring
                    _ ≤ (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ := mul_le_mul_of_nonneg_right hcast (by positivity)
                exact htent_ge _ c' y (by positivity) (le_trans hcle h1)
              · have hcast : ((c + 1 : ℕ) : ℝ) ≤ (c' : ℝ) := by
                  exact_mod_cast (Nat.succ_le_of_lt hgt2)
                have hcle : ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ ≤ (c' : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by
                  calc ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹
                      = ((c + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by push_cast; ring
                    _ ≤ (c' : ℝ) * ((2 : ℝ) ^ L)⁻¹ := mul_le_mul_of_nonneg_right hcast (by positivity)
                exact htent_le _ c' y (by positivity) (le_trans h2 hcle)
            simp [hv]
          · intro hmem
            exact absurd (Finset.mem_range.mpr hc) hmem
        have h2c : 2 * c < 2 ^ (L + 1) := by
          rw [pow_succ]
          have h1' : c + 1 ≤ 2 ^ L := Nat.succ_le_of_lt hc
          have hm : 2 * (c + 1) ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 h1'
          omega
        have h2c1 : 2 * c + 1 < 2 ^ (L + 1) := by
          rw [pow_succ]
          have h1' : c + 1 ≤ 2 ^ L := Nat.succ_le_of_lt hc
          have hm : 2 * (c + 1) ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 h1'
          omega
        have hS_eq : ((2 : ℝ) ^ (L + 1))⁻¹ = ((2 : ℝ) ^ L)⁻¹ / 2 := by linarith
        have hfcell0 : ∀ y' : ℝ, (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ ≤ y' →
            y' ≤ (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 →
            f y' = f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) +
              (y' - (c : ℝ) * ((2 : ℝ) ^ L)⁻¹) * (2 : ℝ) ^ (L + 1) *
                (f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2) -
                  f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹)) := by
          intro y' hy1 hy2
          have e1 : ((2 * c : ℕ) : ℝ) * ((2 : ℝ) ^ (L + 1))⁻¹ = (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by
            have hcast : ((2 * c : ℕ) : ℝ) = 2 * (c : ℝ) := by push_cast; ring
            rw [hcast]
            calc 2 * (c : ℝ) * ((2 : ℝ) ^ (L + 1))⁻¹
                = (c : ℝ) * (2 * ((2 : ℝ) ^ (L + 1))⁻¹) := by ring
              _ = (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by rw [hdouble]
          have e2 : (((2 * c : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (L + 1))⁻¹
              = (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 := by
            have hcast : (((2 * c : ℕ) : ℝ) + 1) = 2 * (c : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            calc (2 * (c : ℝ) + 1) * ((2 : ℝ) ^ (L + 1))⁻¹
                = (c : ℝ) * (2 * ((2 : ℝ) ^ (L + 1))⁻¹) + ((2 : ℝ) ^ (L + 1))⁻¹ := by ring
              _ = (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 := by rw [hdouble, hS_eq]
          have h1' : ((2 * c : ℕ) : ℝ) * ((2 : ℝ) ^ (L + 1))⁻¹ ≤ y' := by rw [e1]; exact hy1
          have h2' : y' ≤ (((2 * c : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (L + 1))⁻¹ := by rw [e2]; exact hy2
          have hfine := hf (2 * c) h2c y' h1' h2'
          rwa [e1, e2] at hfine
        have hfcell1 : ∀ y' : ℝ, (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 ≤ y' →
            y' ≤ ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ →
            f y' = f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2) +
              (y' - ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2)) * (2 : ℝ) ^ (L + 1) *
                (f (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) -
                  f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2)) := by
          intro y' hy1 hy2
          have e1 : (((2 * c + 1 : ℕ)) : ℝ) * ((2 : ℝ) ^ (L + 1))⁻¹
              = (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 := by
            have hcast : (((2 * c + 1 : ℕ)) : ℝ) = 2 * (c : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            calc (2 * (c : ℝ) + 1) * ((2 : ℝ) ^ (L + 1))⁻¹
                = (c : ℝ) * (2 * ((2 : ℝ) ^ (L + 1))⁻¹) + ((2 : ℝ) ^ (L + 1))⁻¹ := by ring
              _ = (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 := by rw [hdouble, hS_eq]
          have e2 : ((((2 * c + 1 : ℕ)) : ℝ) + 1) * ((2 : ℝ) ^ (L + 1))⁻¹
              = ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ := by
            have hcast : ((((2 * c + 1 : ℕ)) : ℝ) + 1) = 2 * ((c : ℝ) + 1) := by push_cast; ring
            rw [hcast]
            calc 2 * ((c : ℝ) + 1) * ((2 : ℝ) ^ (L + 1))⁻¹
                = ((c : ℝ) + 1) * (2 * ((2 : ℝ) ^ (L + 1))⁻¹) := by ring
              _ = ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ := by rw [hdouble]
          have h1' : (((2 * c + 1 : ℕ)) : ℝ) * ((2 : ℝ) ^ (L + 1))⁻¹ ≤ y' := by rw [e1]; exact hy1
          have h2' : y' ≤ ((((2 * c + 1 : ℕ)) : ℝ) + 1) * ((2 : ℝ) ^ (L + 1))⁻¹ := by rw [e2]; exact hy2
          have hfine := hf (2 * c + 1) h2c1 y' h1' h2'
          rwa [e1, e2] at hfine
        have hlam_eq : lam c = f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2) -
            (f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) + f (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹)) / 2 := by
          rw [hlam]
        have hgc0 : g ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) = f ((c : ℝ) * ((2 : ℝ) ^ L)⁻¹) := by
          rw [hg_apply, hcorr_node c (le_of_lt hc), sub_zero]
        have hgc1 : g (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) = f (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) := by
          rw [hg_apply]
          have hz : corr (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹) = 0 := by
            have hzz := hcorr_node (c + 1) (Nat.succ_le_of_lt hc)
            simpa [Nat.cast_add, Nat.cast_one] using hzz
          rw [hz, sub_zero]
        have hp2 : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by rw [pow_succ]; ring
        by_cases hmid : y ≤ (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2
        · have hv : vTentLvl L c y = y - (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ := by
            rw [vTentLvl, hlev]
            refine htent_left _ c y (by positivity) h1 ?_
            calc y ≤ (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 := hmid
              _ = ((c : ℝ) + 1 / 2) * ((2 : ℝ) ^ L)⁻¹ := by ring
          have hfy := hfcell0 y h1 hmid
          have hgy : g y = f y - lam c *
              ((2 : ℝ) ^ (L + 1) * (y - (c : ℝ) * ((2 : ℝ) ^ L)⁻¹)) := by
            rw [hg_apply, hcorr_cell, hv]
          rw [hgy, hfy, hgc0, hgc1, hlam_eq, hp2]
          ring
        · push_neg at hmid
          have hv : vTentLvl L c y = ((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ - y := by
            rw [vTentLvl, hlev]
            refine htent_right_half _ c y (by positivity) ?_ h2
            calc ((c : ℝ) + 1 / 2) * ((2 : ℝ) ^ L)⁻¹
                = (c : ℝ) * ((2 : ℝ) ^ L)⁻¹ + ((2 : ℝ) ^ L)⁻¹ / 2 := by ring
              _ ≤ y := le_of_lt hmid
          have hfy := hfcell1 y (le_of_lt hmid) h2
          have hgy : g y = f y - lam c *
              ((2 : ℝ) ^ (L + 1) * (((c : ℝ) + 1) * ((2 : ℝ) ^ L)⁻¹ - y)) := by
            rw [hg_apply, hcorr_cell, hv]
          rw [hgy, hfy, hgc0, hgc1, hlam_eq, hp2]
          field_simp
          ring
      intro y hy0 hy1
      have hcorr_grid : ∀ (t n : ℕ), t≤L → corr ((n:ℝ)*((2:ℝ)^t)⁻¹)=0 := by
        intro t n ht
        have hrepr : (n:ℝ)*((2:ℝ)^t)⁻¹ = ((n*2^(L-t):ℕ):ℝ)*((2:ℝ)^L)⁻¹ := by
          have hp : (2:ℝ)^L=(2:ℝ)^t*(2:ℝ)^(L-t) := by
            rw [←pow_add,Nat.add_sub_of_le ht]
          push_cast
          rw [hp]
          field_simp
        rw [hrepr,hcorr_apply]
        apply Finset.sum_eq_zero
        intro c hc
        have hv : vTentLvl L c (((n*2^(L-t):ℕ):ℝ)*((2:ℝ)^L)⁻¹)=0 := by
          rw [vTentLvl,hlev]
          by_cases hnc : n*2^(L-t)≤c
          · exact htent_le _ _ _ (by positivity)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hnc) (by positivity))
          · have hcn : c+1≤n*2^(L-t) := by omega
            apply htent_ge _ _ _ (by positivity)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcn) (by positivity)
        rw [hv]
        ring
      have hg_grid : ∀ (t n : ℕ), t≤L → g ((n:ℝ)*((2:ℝ)^t)⁻¹)=f ((n:ℝ)*((2:ℝ)^t)⁻¹) := by
        intro t n ht
        rw [hg_apply,hcorr_grid t n ht,sub_zero]
      have hcoeff : ∀ l<L, ∀p:ℕ,
          hierarchicalCoefficient g l p=hierarchicalCoefficient f l p := by
        intro l hl p
        have hmid : (p:ℝ)*((2:ℝ)^l)⁻¹+((2:ℝ)^l)⁻¹/2 =
            ((2*p+1:ℕ):ℝ)*((2:ℝ)^(l+1))⁻¹ := by
          rw [pow_succ]
          push_cast
          field_simp
          <;> ring
        unfold hierarchicalCoefficient
        rw [hmid,hg_grid (l+1) (2*p+1) (by omega),hg_grid l p (by omega)]
        have hend : g (((p:ℝ)+1)*((2:ℝ)^l)⁻¹)=f (((p:ℝ)+1)*((2:ℝ)^l)⁻¹) := by
          simpa only [Nat.cast_add,Nat.cast_one] using hg_grid l (p+1) (by omega)
        rw [hend]
      have hgy := ih g hgc y hy0 hy1
      rw [hg0,hg1] at hgy
      have hlow : (∑ l∈Finset.range L,∑p∈Finset.range (2^l),hierarchicalCoefficient g l p*vTentLvl l p y)=
          ∑ l∈Finset.range L,∑p∈Finset.range (2^l),hierarchicalCoefficient f l p*vTentLvl l p y := by
        apply Finset.sum_congr rfl
        intro l hl
        apply Finset.sum_congr rfl
        intro p hp
        rw [hcoeff l (Finset.mem_range.mp hl) p]
      rw [hlow] at hgy
      have htop : (∑p∈Finset.range (2^L),hierarchicalCoefficient f L p*vTentLvl L p y)=corr y := by
        rw [hcorr_apply]
        apply Finset.sum_congr rfl
        intro p hp
        dsimp [hierarchicalCoefficient,lam]
        ring
      rw [Finset.sum_range_succ,htop]
      rw [hg_apply] at hgy
      linarith
  exact hnode
  /- @proof-region region.native.SourceLambda.HierarchicalCentered end -/
end
end Statlib.Imported

