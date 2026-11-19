import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2602917055_3f0227ea : ∀ (D : ℕ) (hD : 1 ≤ D) (f : ℝ → ℝ)
    (hf_zero : f 0 = 0)
    (hf_conv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f (t * u + (1 - t) * v) ≤ t * f u + (1 - t) * f v)
    (hf_interp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t - t ^ 2 = ((2 : ℝ) ^ (-(D : ℤ))) ^ 2 *
        (t / ((2 : ℝ) ^ (-(D : ℤ))) - ⌊t / ((2 : ℝ) ^ (-(D : ℤ)))⌋) *
        (1 - (t / ((2 : ℝ) ^ (-(D : ℤ))) - ⌊t / ((2 : ℝ) ^ (-(D : ℤ)))⌋))),
    (let phi : ℝ → ℝ → ℝ := fun x y => 2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2);
      (∀ y ∈ Set.Icc (0 : ℝ) 1, phi 0 y = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, phi x 0 = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ phi x y) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ x * y - phi x y ∧ x * y - phi x y ≤ ((2 : ℝ) ^ (-(D : ℤ))) ^ 2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ phi x y ∧ phi x y ≤ 1)) := by
  /- @proof-region region.target-node.session.c04d287383b7486f begin -/
  intro D hD f hf_zero hf_conv hf_interp
  classical
  dsimp only
  set d : ℝ := (2 : ℝ) ^ (-(D : ℤ)) with hd
  have hd_pos : 0 < d := by
    rw [hd]
    exact zpow_pos (by norm_num : (0 : ℝ) < 2) _
  have hsub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → f a + f b ≤ f (a + b) := by
    intro a b ha hb hab1
    have hab0 : 0 ≤ a + b := add_nonneg ha hb
    rcases eq_or_lt_of_le hab0 with hab | hab
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0]
      simp [hf_zero]
    · have hne : a + b ≠ 0 := ne_of_gt hab
      have hmem_ab : a + b ∈ Set.Icc (0 : ℝ) 1 := ⟨hab0, hab1⟩
      have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
      have ht_mem : a / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ha hab0, (div_le_one hab).mpr (by linarith)⟩
      have hsa : f a ≤ a / (a + b) * f (a + b) := by
        have hc := hf_conv (a + b) hmem_ab 0 hmem0 (a / (a + b)) ht_mem
        have he : a / (a + b) * (a + b) + (1 - a / (a + b)) * 0 = a := by
          rw [mul_zero, add_zero]
          field_simp
        rw [he, hf_zero, mul_zero, add_zero] at hc
        exact hc
      have hsb : f b ≤ b / (a + b) * f (a + b) := by
        have ht2 : b / (a + b) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hb hab0, (div_le_one hab).mpr (by linarith)⟩
        have hc := hf_conv (a + b) hmem_ab 0 hmem0 (b / (a + b)) ht2
        have he : b / (a + b) * (a + b) + (1 - b / (a + b)) * 0 = b := by
          rw [mul_zero, add_zero]
          field_simp
        rw [he, hf_zero, mul_zero, add_zero] at hc
        exact hc
      have hsum : a / (a + b) * f (a + b) + b / (a + b) * f (a + b) = f (a + b) := by
        have h1' : a / (a + b) + b / (a + b) = 1 := by field_simp
        calc a / (a + b) * f (a + b) + b / (a + b) * f (a + b)
            = (a / (a + b) + b / (a + b)) * f (a + b) := by ring
          _ = 1 * f (a + b) := by rw [h1']
          _ = f (a + b) := one_mul _
      linarith
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2) := by
    intro x hx y hy
    have h := hsub (x / 2) (y / 2) (by linarith [hx.1]) (by linarith [hy.1])
      (by linarith [hx.2, hy.2])
    have he : (x + y) / 2 = x / 2 + y / 2 := by ring
    rw [he]
    linarith
  have alg : ∀ v w rho : ℝ, 0 ≤ v → v < 1 → 0 ≤ w → w < 1 → 0 ≤ rho → rho < 1 →
      (∃ K : ℤ, (K : ℝ) = v + w - rho) →
      0 ≤ v * (1 - v) + w * (1 - w) - rho * (1 - rho) ∧
        v * (1 - v) + w * (1 - w) - rho * (1 - rho) ≤ 1 / 2 := by
    intro v w rho hv0 hv1 hw0 hw1 hrho0 hrho1 hex
    obtain ⟨K, hKrel⟩ := hex
    have hKle : (K : ℝ) ≤ v + w := by linarith
    have hKgt : v + w - 1 < (K : ℝ) := by linarith
    have hKlt : K < 2 := by
      have h2 : (K : ℝ) < 2 := by linarith
      exact_mod_cast h2
    have hKgt' : (-1 : ℤ) < K := by
      have h2 : (-1 : ℝ) < (K : ℝ) := by linarith
      exact_mod_cast h2
    have hcases : K = 0 ∨ K = 1 := by omega
    rcases hcases with h0 | h1
    · have hr : rho = v + w := by
        rw [h0] at hKrel
        push_cast at hKrel
        linarith
      have hvw1 : v + w < 1 := by linarith
      have hkey : v * (1 - v) + w * (1 - w) - rho * (1 - rho) = 2 * (v * w) := by
        rw [hr]; ring
      constructor
      · rw [hkey]
        exact mul_nonneg (by norm_num) (mul_nonneg hv0 hw0)
      · rw [hkey]
        nlinarith [sq_nonneg (v - w), sq_nonneg (v + w), hvw1]
    · have hr : rho = v + w - 1 := by
        rw [h1] at hKrel
        push_cast at hKrel
        linarith
      have hvw1 : 1 ≤ v + w := by linarith
      have hp : (0 : ℝ) ≤ 1 - v := by linarith
      have hq : (0 : ℝ) ≤ 1 - w := by linarith
      have hkey : v * (1 - v) + w * (1 - w) - rho * (1 - rho) = 2 * ((1 - v) * (1 - w)) := by
        rw [hr]; ring
      constructor
      · rw [hkey]
        exact mul_nonneg (by norm_num) (mul_nonneg hp hq)
      · rw [hkey]
        nlinarith [sq_nonneg ((1 - v) - (1 - w)), sq_nonneg ((1 - v) + (1 - w)), hp, hq, hvw1]
  have key : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2)) ∧
      x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2)) ≤ d ^ 2 := by
    intro x hx y hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    have hfrac_nn : ∀ t : ℝ, 0 ≤ t / d - ⌊t / d⌋ := by
      intro t
      have h := Int.floor_le (t / d)
      linarith
    have hfrac_lt : ∀ t : ℝ, t / d - ⌊t / d⌋ < 1 := by
      intro t
      have h := Int.lt_floor_add_one (t / d)
      linarith
    have ha_mem : x / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hb_mem : y / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc_mem : (x + y) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hA := hf_interp (x / 2) ha_mem
    have hB := hf_interp (y / 2) hb_mem
    have hC := hf_interp ((x + y) / 2) hc_mem
    set v : ℝ := (x / 2) / d - ⌊(x / 2) / d⌋ with hv
    set w : ℝ := (y / 2) / d - ⌊(y / 2) / d⌋ with hw
    set rho : ℝ := ((x + y) / 2) / d - ⌊((x + y) / 2) / d⌋ with hrho
    have hv0 : 0 ≤ v := by rw [hv]; exact hfrac_nn (x / 2)
    have hv1 : v < 1 := by rw [hv]; exact hfrac_lt (x / 2)
    have hw0 : 0 ≤ w := by rw [hw]; exact hfrac_nn (y / 2)
    have hw1 : w < 1 := by rw [hw]; exact hfrac_lt (y / 2)
    have hrho0 : 0 ≤ rho := by rw [hrho]; exact hfrac_nn ((x + y) / 2)
    have hrho1 : rho < 1 := by rw [hrho]; exact hfrac_lt ((x + y) / 2)
    have hcalc : x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2))
        = 2 * (d ^ 2 * v * (1 - v) + d ^ 2 * w * (1 - w) - d ^ 2 * rho * (1 - rho)) := by
      have h1 : x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2))
          = 2 * ((f (x / 2) - (x / 2) ^ 2) + (f (y / 2) - (y / 2) ^ 2) -
              (f ((x + y) / 2) - ((x + y) / 2) ^ 2)) := by ring
      rw [h1, hA, hB, hC]
    set K : ℤ := ⌊((x + y) / 2) / d⌋ - ⌊(x / 2) / d⌋ - ⌊(y / 2) / d⌋ with hK
    have hKrel : (K : ℝ) = v + w - rho := by
      have hc : ((x + y) / 2) / d = (x / 2) / d + (y / 2) / d := by ring
      rw [hK]
      push_cast
      rw [hv, hw, hrho, hc]
      ring
    have hbr : 0 ≤ v * (1 - v) + w * (1 - w) - rho * (1 - rho) ∧
        v * (1 - v) + w * (1 - w) - rho * (1 - rho) ≤ 1 / 2 :=
      alg v w rho hv0 hv1 hw0 hw1 hrho0 hrho1 ⟨K, hKrel⟩
    have hfinal : x * y - (2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2))
        = 2 * d ^ 2 * (v * (1 - v) + w * (1 - w) - rho * (1 - rho)) := by
      rw [hcalc]
      ring
    have hd2 : (0 : ℝ) ≤ d ^ 2 := sq_nonneg d
    have h2d : (0 : ℝ) ≤ 2 * d ^ 2 := mul_nonneg (by norm_num) hd2
    constructor
    · rw [hfinal]
      exact mul_nonneg h2d hbr.1
    · rw [hfinal]
      have hstep : 2 * d ^ 2 * (v * (1 - v) + w * (1 - w) - rho * (1 - rho)) ≤
          2 * d ^ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hbr.2 h2d
      have heq : 2 * d ^ 2 * (1 / 2) = d ^ 2 := by ring
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simp [hf_zero]
  · intro x hx
    simp [hf_zero]
  · exact hnonneg
  · exact key
  · intro x hx y hy
    refine ⟨hnonneg x hx y hy, ?_⟩
    have hk := (key x hx y hy).1
    have hxy : x * y ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    linarith
  /- @proof-region region.target-node.session.c04d287383b7486f end -/

end Statlib.Imported

