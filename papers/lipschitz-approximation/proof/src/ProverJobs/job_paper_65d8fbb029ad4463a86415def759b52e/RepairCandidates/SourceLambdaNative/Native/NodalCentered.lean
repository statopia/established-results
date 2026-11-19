import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.HierarchicalCentered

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
theorem native_source_lambda_nodal_hierarchical_centered : (∀ (J b : ℕ),
    let F : ℝ→ℝ := fun y=>psi (((2:ℝ)^J)*max 0 (min 1 y)-(b:ℝ))
    ∀y:ℝ,psi (((2:ℝ)^J)*max 0 (min 1 y)-(b:ℝ)) =
      F 0*rhoEnd 0 y+F 1*rhoEnd 1 y+
      ∑l∈Finset.range J,∑p∈Finset.range (2^l),hierarchicalCoefficient F l p*vTentLvl l p y) := by
  /- @proof-region region.native.SourceLambda.NodalCentered begin -/
  classical
  intro J b
  classical
  dsimp only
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

  have hpsi_zero_right : ∀ t : ℝ, 1 ≤ t → psi t = 0 := by
    intro t ht
    unfold psi relu
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have hpsi_zero_left : ∀ t : ℝ, t ≤ -1 → psi t = 0 := by
    intro t ht
    unfold psi relu
    rw [abs_of_nonpos (by linarith), sub_neg_eq_add, max_eq_right (by linarith)]
  have hpsi_unit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → psi t = 1 - t := by
    intro t h0 h1
    unfold psi relu
    rw [abs_of_nonneg h0, max_eq_left (by linarith)]
  have hpsi_neg_unit : ∀ t : ℝ, -1 ≤ t → t ≤ 0 → psi t = 1 + t := by
    intro t h0 h1
    unfold psi relu
    rw [abs_of_nonpos h1, sub_neg_eq_add, max_eq_left (by linarith)]
  have hpsi_affine : ∀ (n b0 : ℕ) (t : ℝ), ((n : ℝ) - (b0 : ℝ)) ≤ t →
      t ≤ ((n : ℝ) - (b0 : ℝ)) + 1 →
      psi t = psi ((n : ℝ) - (b0 : ℝ)) +
        (t - ((n : ℝ) - (b0 : ℝ))) *
          (psi (((n : ℝ) - (b0 : ℝ)) + 1) - psi ((n : ℝ) - (b0 : ℝ))) := by
    intro n b0 t h1 h2
    rcases lt_trichotomy b0 n with hlt | heq | hgt
    · have hge : (1 : ℝ) ≤ (n : ℝ) - (b0 : ℝ) := by
        have hbn : b0 + 1 ≤ n := hlt
        have hcast : ((b0 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
        push_cast at hcast
        linarith
      rw [hpsi_zero_right t (le_trans hge h1),
        hpsi_zero_right ((n : ℝ) - (b0 : ℝ)) hge,
        hpsi_zero_right (((n : ℝ) - (b0 : ℝ)) + 1) (by linarith)]
      ring
    · have hz : (n : ℝ) - (b0 : ℝ) = 0 := by rw [heq]; ring
      have h1' : (0 : ℝ) ≤ t := by rw [hz] at h1; exact h1
      have h2' : t ≤ 1 := by rw [hz] at h2; linarith
      have hp0 : psi (0 : ℝ) = 1 := by
        rw [hpsi_unit 0 le_rfl zero_le_one]; norm_num
      have hp1 : psi ((0 : ℝ) + 1) = 0 := by
        rw [zero_add, hpsi_unit 1 zero_le_one le_rfl]; norm_num
      rw [hz, hpsi_unit t h1' h2', hp0, hp1]
      ring
    · have hbn : n + 1 ≤ b0 := hgt
      rcases eq_or_lt_of_le hbn with heq1 | hlt1
      · have hb : (b0 : ℝ) = (n : ℝ) + 1 := by
          have hcast : ((n + 1 : ℕ) : ℝ) = (b0 : ℝ) := by rw [heq1]
          push_cast at hcast
          linarith
        have hz : (n : ℝ) - (b0 : ℝ) = -1 := by rw [hb]; ring
        have h1' : (-1 : ℝ) ≤ t := by rw [hz] at h1; exact h1
        have h2' : t ≤ 0 := by rw [hz] at h2; linarith
        have hpm : psi (-1 : ℝ) = 0 := by
          rw [hpsi_neg_unit (-1) (by norm_num) (by norm_num)]; norm_num
        have hp0 : psi ((-1 : ℝ) + 1) = 1 := by
          rw [show (-1 : ℝ) + 1 = 0 by norm_num,
            hpsi_unit 0 le_rfl zero_le_one]; norm_num
        rw [hz, hpsi_neg_unit t h1' h2', hpm, hp0]
        ring
      · have hle : (n : ℝ) - (b0 : ℝ) ≤ -2 := by
          have h2n : n + 2 ≤ b0 := hlt1
          have hcast : ((n + 2 : ℕ) : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast h2n
          push_cast at hcast
          linarith
        rw [hpsi_zero_left t (by linarith),
          hpsi_zero_left ((n : ℝ) - (b0 : ℝ)) (by linarith),
          hpsi_zero_left (((n : ℝ) - (b0 : ℝ)) + 1) (by linarith)]
        ring
  set F : ℝ → ℝ := fun y => psi (((2 : ℝ) ^ J) * max 0 (min 1 y) - (b : ℝ)) with hF
  have hFapply : ∀ y : ℝ, F y = psi (((2 : ℝ) ^ J) * max 0 (min 1 y) - (b : ℝ)) := by
    intro y
    rw [hF]
  have hKh : (2 : ℝ) ^ J * ((2 : ℝ) ^ J)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hclamp : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → max 0 (min 1 y) = y := by
    intro y h0 h1
    rw [min_eq_right h1, max_eq_right h0]
  have hcell : ∀ (c : ℕ), c < 2 ^ J → ∀ y : ℝ,
      (c : ℝ) * ((2 : ℝ) ^ J)⁻¹ ≤ y → y ≤ ((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹ →
      F y = F ((c : ℝ) * ((2 : ℝ) ^ J)⁻¹) +
        (y - (c : ℝ) * ((2 : ℝ) ^ J)⁻¹) * (2 : ℝ) ^ J *
          (F (((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹) - F ((c : ℝ) * ((2 : ℝ) ^ J)⁻¹)) := by
    intro c hc y hy1 hy2
    have hy0 : (0 : ℝ) ≤ y := le_trans (by positivity) hy1
    have hc1 : ((c : ℝ) + 1) ≤ (2 : ℝ) ^ J := by
      have hcast : ((c + 1 : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hc
      push_cast at hcast ⊢
      linarith
    have hy1' : y ≤ 1 := by
      calc y ≤ ((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹ := hy2
        _ ≤ (2 : ℝ) ^ J * ((2 : ℝ) ^ J)⁻¹ :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = 1 := hKh
    have hcellPt0 : (0 : ℝ) ≤ (c : ℝ) * ((2 : ℝ) ^ J)⁻¹ := by positivity
    have hcellPt1 : ((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹ ≤ 1 := by
      calc ((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹
          ≤ (2 : ℝ) ^ J * ((2 : ℝ) ^ J)⁻¹ :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = 1 := hKh
    have hKch : (2 : ℝ) ^ J * ((c : ℝ) * ((2 : ℝ) ^ J)⁻¹) = (c : ℝ) := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ J) ((c : ℝ)), mul_assoc, hKh, mul_one]
    have hKc1h : (2 : ℝ) ^ J * (((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹) = ((c : ℝ) + 1) := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ J) ((c : ℝ) + 1), mul_assoc, hKh, mul_one]
    have hFy : F y = psi (((2 : ℝ) ^ J) * y - (b : ℝ)) := by
      rw [hFapply, hclamp y hy0 hy1']
    have hF0 : F ((c : ℝ) * ((2 : ℝ) ^ J)⁻¹) = psi ((c : ℝ) - (b : ℝ)) := by
      rw [hFapply,
        hclamp _ hcellPt0 (le_trans (le_trans (by linarith) hcellPt1) le_rfl)]
      rw [hKch]
    have hF1 : F (((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹) = psi (((c : ℝ) + 1) - (b : ℝ)) := by
      rw [hFapply, hclamp _ (by positivity) hcellPt1]
      rw [hKc1h]
    have hcond1 : (c : ℝ) - (b : ℝ) ≤ (2 : ℝ) ^ J * y - (b : ℝ) := by
      have hm : (2 : ℝ) ^ J * ((c : ℝ) * ((2 : ℝ) ^ J)⁻¹) ≤ (2 : ℝ) ^ J * y :=
        mul_le_mul_of_nonneg_left hy1 (by positivity)
      rw [hKch] at hm
      linarith
    have hcond2 : (2 : ℝ) ^ J * y - (b : ℝ) ≤ ((c : ℝ) - (b : ℝ)) + 1 := by
      have hm : (2 : ℝ) ^ J * y ≤ (2 : ℝ) ^ J * (((c : ℝ) + 1) * ((2 : ℝ) ^ J)⁻¹) :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      rw [hKc1h] at hm
      linarith
    have hkey : (y - (c : ℝ) * ((2 : ℝ) ^ J)⁻¹) * (2 : ℝ) ^ J
        = (2 : ℝ) ^ J * y - (c : ℝ) := by
      have h1 : (c : ℝ) * ((2 : ℝ) ^ J)⁻¹ * (2 : ℝ) ^ J = (c : ℝ) := by
        rw [mul_assoc, mul_comm ((2 : ℝ) ^ J)⁻¹ ((2 : ℝ) ^ J), hKh, mul_one]
      rw [sub_mul, h1, mul_comm y ((2 : ℝ) ^ J)]
    rw [hFy, hF0, hF1, hkey]
    rw [hpsi_affine c b ((2 : ℝ) ^ J * y - (b : ℝ)) hcond1 hcond2]
    rw [show ((c : ℝ) - (b : ℝ)) + 1 = ((c : ℝ) + 1) - (b : ℝ) by ring]
    ring
  have hrho0_le : ∀ y : ℝ, y ≤ 0 → rhoEnd 0 y = 1 := by
    intro y hy
    unfold rhoEnd
    rw [if_pos (show ((0 : Fin 2) : ℕ) = 0 from rfl)]
    rw [max_eq_left (show (0 : ℝ) ≤ 1 - y by linarith),
      max_eq_left (show (0 : ℝ) ≤ -y by linarith)]
    ring
  have hrho1_le : ∀ y : ℝ, y ≤ 0 → rhoEnd 1 y = 0 := by
    intro y hy
    unfold rhoEnd
    rw [if_neg (by decide : ¬ (((1 : Fin 2) : ℕ) = 0))]
    rw [max_eq_right (show y ≤ (0 : ℝ) by linarith),
      max_eq_right (show y - 1 ≤ (0 : ℝ) by linarith)]
    ring
  have hrho0_ge : ∀ y : ℝ, 1 ≤ y → rhoEnd 0 y = 0 := by
    intro y hy
    unfold rhoEnd
    rw [if_pos (show ((0 : Fin 2) : ℕ) = 0 from rfl)]
    rw [max_eq_right (show 1 - y ≤ (0 : ℝ) by linarith),
      max_eq_right (show -y ≤ (0 : ℝ) by linarith)]
    ring
  have hrho1_ge : ∀ y : ℝ, 1 ≤ y → rhoEnd 1 y = 1 := by
    intro y hy
    unfold rhoEnd
    rw [if_neg (by decide : ¬ (((1 : Fin 2) : ℕ) = 0))]
    rw [max_eq_left (show (0 : ℝ) ≤ y by linarith),
      max_eq_left (show (0 : ℝ) ≤ y - 1 by linarith)]
    ring
  have hhat_le : ∀ (ℓ p : ℕ) (y : ℝ), y ≤ 0 → vTentLvl ℓ p y = 0 := by
    intro ℓ p y hy
    rw [vTentLvl, hlev]
    have hnn : (0 : ℝ) ≤ (p : ℝ) * ((2 : ℝ) ^ ℓ)⁻¹ := by positivity
    exact htent_le _ p y (by positivity) (by linarith)
  have hhat_ge : ∀ (ℓ p : ℕ) (y : ℝ), p < 2 ^ ℓ → 1 ≤ y → vTentLvl ℓ p y = 0 := by
    intro ℓ p y hp hy
    rw [vTentLvl, hlev]
    refine htent_ge _ p y (by positivity) ?_
    have hcle : ((p : ℝ) + 1) ≤ ((2 : ℝ) ^ ℓ) := by
      have h1 : p + 1 ≤ 2 ^ ℓ := Nat.succ_le_of_lt hp
      calc ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast h1
        _ = ((2 : ℝ) ^ ℓ) := by push_cast; ring
    calc ((p : ℝ) + 1) * ((2 : ℝ) ^ ℓ)⁻¹
        ≤ ((2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_right hcle (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
      _ ≤ y := hy
  have hsum_le : ∀ (y : ℝ), y ≤ 0 → ∀ (coef : ℕ → ℕ → ℝ),
      ∑ ℓ ∈ Finset.range J, ∑ p ∈ Finset.range (2 ^ ℓ), coef ℓ p * vTentLvl ℓ p y
        = 0 := by
    intro y hy coef
    refine Finset.sum_eq_zero ?_
    intro ℓ hℓ
    refine Finset.sum_eq_zero ?_
    intro p hp
    rw [hhat_le ℓ p y hy, mul_zero]
  have hsum_ge : ∀ (y : ℝ), 1 ≤ y → ∀ (coef : ℕ → ℕ → ℝ),
      ∑ ℓ ∈ Finset.range J, ∑ p ∈ Finset.range (2 ^ ℓ), coef ℓ p * vTentLvl ℓ p y
        = 0 := by
    intro y hy coef
    refine Finset.sum_eq_zero ?_
    intro ℓ hℓ
    refine Finset.sum_eq_zero ?_
    intro p hp
    rw [hhat_ge ℓ p y (Finset.mem_range.mp hp) hy, mul_zero]
  let γ : ℕ→ℕ→ℝ := hierarchicalCoefficient F
  have hγ := native_source_lambda_hierarchical_centered_decomposition J F hcell
  intro y
  rcases lt_or_ge y 0 with hy0 | hy0
  · have hy0' : y ≤ 0 := le_of_lt hy0
    have hcl : max 0 (min 1 y) = 0 := by
      rw [min_eq_right (by linarith : y ≤ 1), max_eq_left hy0']
    have hF0val : F 0 = psi (((2 : ℝ) ^ J) * 0 - (b : ℝ)) := by
      rw [hFapply, hclamp 0 le_rfl zero_le_one]
    have hL : psi (((2 : ℝ) ^ J) * max 0 (min 1 y) - (b : ℝ)) = F 0 := by
      rw [hcl, ← hF0val]
    rw [hL, hrho0_le y hy0', hrho1_le y hy0',
      hsum_le y hy0' γ]
    ring
  · rcases lt_or_ge y 1 with hy1 | hy1
    · have hy1' : y ≤ 1 := le_of_lt hy1
      have hFyval : F y = psi (((2 : ℝ) ^ J) * y - (b : ℝ)) := by
        rw [hFapply, hclamp y hy0 hy1']
      rw [hclamp y hy0 hy1', ← hFyval, hγ y hy0 hy1']
    · have hcl : max 0 (min 1 y) = 1 := by
        rw [min_eq_left hy1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      have hF1val : F 1 = psi (((2 : ℝ) ^ J) * 1 - (b : ℝ)) := by
        rw [hFapply, hclamp 1 zero_le_one le_rfl]
      have hL : psi (((2 : ℝ) ^ J) * max 0 (min 1 y) - (b : ℝ)) = F 1 := by
        rw [hcl, ← hF1val]
      rw [hL, hrho0_ge y hy1, hrho1_ge y hy1,
        hsum_ge y hy1 γ]
      ring
  /- @proof-region region.native.SourceLambda.NodalCentered end -/
end
end Statlib.Imported

