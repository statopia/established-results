import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3141509997_088e460d : ∀ (d : ℕ) (G : (Fin d → ℝ) → ℝ)
    (j k : Fin d) (y : Fin d → ℝ) (hy : y ∈ unitCube d)
    (hG : ∀ x ∈ unitCube d, DifferentiableWithinAt ℝ G (unitCube d) x)
    (hj : ∀ x ∈ unitCube d, DifferentiableWithinAt ℝ (dirDeriv j G) (unitCube d) x)
    (hk : ∀ x ∈ unitCube d, DifferentiableWithinAt ℝ (dirDeriv k G) (unitCube d) x),
    dirDeriv k (dirDeriv j G) y = dirDeriv j (dirDeriv k G) y := by
  /- @proof-region region.target-node.session.268f35df690bc3ec begin -/
  intro d G j k y hy hG hj hk
  classical
  by_cases hjk : j = k
  · subst hjk
    rfl
  have hy0 : ∀ i, 0 ≤ y i := fun i => hy.1 i
  have hy1 : ∀ i, y i ≤ 1 := fun i => hy.2 i
  set σj : ℝ := if y j ≤ 1 / 2 then 1 else -1 with hσj
  set σk : ℝ := if y k ≤ 1 / 2 then 1 else -1 with hσk
  have hσj' : (σj = 1 ∧ y j ≤ 1 / 2) ∨ (σj = -1 ∧ 1 / 2 ≤ y j) := by
    by_cases h : y j ≤ 1 / 2
    · exact Or.inl ⟨by rw [hσj, if_pos h], h⟩
    · exact Or.inr ⟨by rw [hσj, if_neg h], le_of_lt (lt_of_not_ge h)⟩
  have hσk' : (σk = 1 ∧ y k ≤ 1 / 2) ∨ (σk = -1 ∧ 1 / 2 ≤ y k) := by
    by_cases h : y k ≤ 1 / 2
    · exact Or.inl ⟨by rw [hσk, if_pos h], h⟩
    · exact Or.inr ⟨by rw [hσk, if_neg h], le_of_lt (lt_of_not_ge h)⟩
  have hσj_ne : σj ≠ 0 := by
    rcases hσj' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hσk_ne : σk ≠ 0 := by
    rcases hσk' with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have shift : ∀ (a σ s : ℝ), 0 ≤ a → a ≤ 1 →
      ((σ = 1 ∧ a ≤ 1 / 2) ∨ (σ = -1 ∧ 1 / 2 ≤ a)) →
      0 ≤ s → s ≤ 1 / 2 → 0 ≤ a + s * σ ∧ a + s * σ ≤ 1 := by
    intro a σ s ha0 ha1 hσ hs0 hs1
    rcases hσ with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hcoord : ∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ t ∈ Set.Icc (0:ℝ) (1/2), ∀ i : Fin d,
      0 ≤ (y + s • (σj • dirVec j) + t • (σk • dirVec k)) i ∧
        (y + s • (σj • dirVec j) + t • (σk • dirVec k)) i ≤ 1 := by
    intro s hs t ht i
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    have hZi : (y + s • (σj • dirVec j) + t • (σk • dirVec k)) i
        = y i + s * (σj * dirVec j i) + t * (σk * dirVec k i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rcases eq_or_ne i j with rfl | hij
    · have h1 : dirVec i i = 1 := by
        show (if i = i then (1:ℝ) else 0) = 1
        rw [if_pos rfl]
      have h2 : dirVec k i = 0 := by
        show (if i = k then (1:ℝ) else 0) = 0
        rw [if_neg hjk]
      rw [hZi, h1, h2]
      simp only [mul_one, mul_zero, add_zero]
      exact shift (y i) σj s (hy0 i) (hy1 i) hσj' hs0 hs1
    · rcases eq_or_ne i k with rfl | hik
      · have h2 : dirVec j i = 0 := by
          show (if i = j then (1:ℝ) else 0) = 0
          rw [if_neg hij]
        have h1 : dirVec i i = 1 := by
          show (if i = i then (1:ℝ) else 0) = 1
          rw [if_pos rfl]
        rw [hZi, h1, h2]
        simp only [mul_one, mul_zero, add_zero]
        exact shift (y i) σk t (hy0 i) (hy1 i) hσk' ht0 ht1
      · have h1 : dirVec j i = 0 := by
          show (if i = j then (1:ℝ) else 0) = 0
          rw [if_neg hij]
        have h2 : dirVec k i = 0 := by
          show (if i = k then (1:ℝ) else 0) = 0
          rw [if_neg hik]
        rw [hZi, h1, h2]
        simp only [mul_zero, add_zero]
        exact ⟨hy0 i, hy1 i⟩
  have hmem : ∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ t ∈ Set.Icc (0:ℝ) (1/2),
      y + s • (σj • dirVec j) + t • (σk • dirVec k) ∈ unitCube d := by
    intro s hs t ht
    rw [unitCube, Set.mem_Icc]
    exact ⟨fun i => (hcoord s hs t ht i).1, fun i => (hcoord s hs t ht i).2⟩
  have hrelj : ∀ x ∈ unitCube d,
      fderivWithin ℝ G (unitCube d) x (σj • dirVec j) = σj * dirDeriv j G x := by
    intro x hx
    show fderivWithin ℝ G (unitCube d) x (σj • dirVec j)
        = σj * fderivWithin ℝ G (unitCube d) x (dirVec j)
    rw [map_smul, smul_eq_mul]
  have hrelk : ∀ x ∈ unitCube d,
      fderivWithin ℝ G (unitCube d) x (σk • dirVec k) = σk * dirDeriv k G x := by
    intro x hx
    show fderivWithin ℝ G (unitCube d) x (σk • dirVec k)
        = σk * fderivWithin ℝ G (unitCube d) x (dirVec k)
    rw [map_smul, smul_eq_mul]
  have hσj_or : σj = 1 ∨ σj = -1 := by
    rcases hσj' with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hσk_or : σk = 1 ∨ σk = -1 := by
    rcases hσk' with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have key : ∀ (F : (Fin d → ℝ) → ℝ) (ug vg : Fin d → ℝ) (σu : ℝ),
      (σu = 1 ∨ σu = -1) →
      (∀ x ∈ unitCube d, fderivWithin ℝ G (unitCube d) x ug = σu * F x) →
      (∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ t ∈ Set.Icc (0:ℝ) (1/2),
        y + s • ug + t • vg ∈ unitCube d) →
      DifferentiableWithinAt ℝ F (unitCube d) y →
      Filter.Tendsto (fun t : ℝ =>
        (t * t)⁻¹ * (G (y + t • ug + t • vg) - G (y + t • ug) - G (y + t • vg) + G y))
        (nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ))) (nhds (σu * fderivWithin ℝ F (unitCube d) y vg)) := by
    intro F ug vg σu hσu hrel hmem hF
    have hσunorm : ‖σu‖ = 1 := by
      rcases hσu with h | h <;> rw [h] <;> norm_num
    have affin : ∀ (w : Fin d → ℝ) (r : ℝ) (S : Set ℝ),
        HasDerivWithinAt (fun s : ℝ => y + s • ug + w) ug S r := by
      intro w r S
      have h1 : HasDerivAt (fun s : ℝ => s • ug) ug r := by
        simpa only [one_smul] using (hasDerivAt_id r).smul_const ug
      have h2 : HasDerivAt (fun s : ℝ => y + w + s • ug) ug r := h1.const_add (y + w)
      have h3 : (fun s : ℝ => y + s • ug + w) = fun s : ℝ => y + w + s • ug := by
        funext s
        show y + s • ug + w = y + w + s • ug
        abel
      rw [h3]
      exact h2.hasDerivWithinAt
    have affin0 : ∀ (r : ℝ) (S : Set ℝ),
        HasDerivWithinAt (fun s : ℝ => y + s • ug) ug S r := by
      intro r S
      simpa using affin 0 r S
    have hexp : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x₁ ∈ unitCube d, ∀ x₂ ∈ unitCube d,
        ‖x₁ - y‖ < δ → ‖x₂ - y‖ < δ →
        ‖F x₁ - F x₂ - fderivWithin ℝ F (unitCube d) y (x₁ - x₂)‖ ≤
          η * (‖x₁ - y‖ + ‖x₂ - y‖) := by
      intro η hη
      have hle : ∀ᶠ x in nhdsWithin y (unitCube d),
          ‖F x - F y - fderivWithin ℝ F (unitCube d) y (x - y)‖ ≤ η * ‖x - y‖ := by
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
        have hnp : (0:ℝ) < (n : ℝ) := by
          have h0 : (0:ℝ) < 1 / η := by positivity
          linarith
        have hninv : (n : ℝ)⁻¹ ≤ η := by
          have hne : η ≠ 0 := ne_of_gt hη
          have hone : (1 / η) * η = 1 := by field_simp
          have hmul : (1 / η) * η < (n : ℝ) * η := mul_lt_mul_of_pos_right hn hη
          rw [hone] at hmul
          have h3 : (n : ℝ)⁻¹ * 1 < (n : ℝ)⁻¹ * ((n : ℝ) * η) :=
            mul_lt_mul_of_pos_left hmul (by positivity)
          have h4 : (n : ℝ)⁻¹ * ((n : ℝ) * η) = η := by
            rw [← mul_assoc, mul_comm (n : ℝ)⁻¹ (n : ℝ),
              mul_inv_cancel₀ (ne_of_gt hnp), one_mul]
          linarith [h3, h4]
        have hb := (Asymptotics.isLittleO_iff_nat_mul_le.mp hF.hasFDerivWithinAt.isLittleO) n
        filter_upwards [hb] with x hx
        have hEq : ‖F x - F y - fderivWithin ℝ F (unitCube d) y (x - y)‖
            = (n : ℝ)⁻¹ * ((n : ℝ) * ‖F x - F y - fderivWithin ℝ F (unitCube d) y (x - y)‖) := by
          rw [← mul_assoc, mul_comm (n : ℝ)⁻¹ (n : ℝ),
            mul_inv_cancel₀ (ne_of_gt hnp), one_mul]
        rw [hEq]
        exact mul_le_mul hninv hx (by positivity) (le_of_lt hη)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hle
      refine ⟨δ, hδ, ?_⟩
      intro x₁ hx₁ x₂ hx₂ h1 h2
      have e1 : ‖F x₁ - F y - fderivWithin ℝ F (unitCube d) y (x₁ - y)‖ ≤ η * ‖x₁ - y‖ :=
        hδ' ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact h1, hx₁⟩
      have e2 : ‖F x₂ - F y - fderivWithin ℝ F (unitCube d) y (x₂ - y)‖ ≤ η * ‖x₂ - y‖ :=
        hδ' ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact h2, hx₂⟩
      have hmap : fderivWithin ℝ F (unitCube d) y (x₁ - y)
            - fderivWithin ℝ F (unitCube d) y (x₂ - y)
          = fderivWithin ℝ F (unitCube d) y (x₁ - x₂) := by
        rw [← map_sub]
        congr 1
        abel
      have hsplit : ‖F x₁ - F x₂ - fderivWithin ℝ F (unitCube d) y (x₁ - x₂)‖
          = ‖(F x₁ - F y - fderivWithin ℝ F (unitCube d) y (x₁ - y))
              - (F x₂ - F y - fderivWithin ℝ F (unitCube d) y (x₂ - y))‖ := by
        rw [← hmap]
        ring_nf
      rw [hsplit]
      calc ‖(F x₁ - F y - fderivWithin ℝ F (unitCube d) y (x₁ - y))
              - (F x₂ - F y - fderivWithin ℝ F (unitCube d) y (x₂ - y))‖
          ≤ ‖F x₁ - F y - fderivWithin ℝ F (unitCube d) y (x₁ - y)‖
            + ‖F x₂ - F y - fderivWithin ℝ F (unitCube d) y (x₂ - y)‖ := norm_sub_le _ _
        _ ≤ η * ‖x₁ - y‖ + η * ‖x₂ - y‖ := add_le_add e1 e2
        _ = η * (‖x₁ - y‖ + ‖x₂ - y‖) := by ring
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = η / (2 * (‖ug‖ + ‖vg‖ + 1)) := ⟨_, rfl⟩
    have hη'pos : (0:ℝ) < η' := by
      rw [hη'def]
      positivity
    obtain ⟨δ, hδpos, hδbound⟩ := hexp η' hη'pos
    have hMpos : 0 < ‖ug‖ + ‖vg‖ + 1 := by positivity
    have hpos : ∀ᶠ t : ℝ in nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ)), 0 < t := self_mem_nhdsWithin
    have hlt : ∀ᶠ t : ℝ in nhdsWithin (0:ℝ) (Set.Ioi (0:ℝ)), t < min (δ / (‖ug‖ + ‖vg‖ + 1)) (1 / 2) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (lt_min (div_pos hδpos hMpos) (by norm_num)))
    filter_upwards [hpos, hlt] with t ht0 ht1
    have htδ' : t < δ / (‖ug‖ + ‖vg‖ + 1) := lt_of_lt_of_le ht1 (min_le_left _ _)
    have ht2 : t < 1 / 2 := lt_of_lt_of_le ht1 (min_le_right _ _)
    have htδ : t * (‖ug‖ + ‖vg‖ + 1) < δ := by
      have h1 : t * (‖ug‖ + ‖vg‖ + 1)
          < (δ / (‖ug‖ + ‖vg‖ + 1)) * (‖ug‖ + ‖vg‖ + 1) :=
        mul_lt_mul_of_pos_right htδ' hMpos
      have h2 : (δ / (‖ug‖ + ‖vg‖ + 1)) * (‖ug‖ + ‖vg‖ + 1) = δ := by
        have hne : ‖ug‖ + ‖vg‖ + 1 ≠ 0 := ne_of_gt hMpos
        field_simp
      rw [h2] at h1
      exact h1
    have hseg1 : ∀ s ∈ Set.Icc (0:ℝ) t, y + s • ug + t • vg ∈ unitCube d := by
      intro s hs
      exact hmem s ⟨hs.1, le_trans hs.2 ht2.le⟩ t ⟨ht0.le, ht2.le⟩
    have hseg0 : ∀ s ∈ Set.Icc (0:ℝ) t, y + s • ug ∈ unitCube d := by
      intro s hs
      have h := hmem s ⟨hs.1, le_trans hs.2 ht2.le⟩ 0 ⟨le_refl 0, by norm_num⟩
      simpa using h
    have hd1 : ∀ s ∈ Set.Icc (0:ℝ) t,
        HasDerivWithinAt (fun s : ℝ => G (y + s • ug + t • vg))
          (fderivWithin ℝ G (unitCube d) (y + s • ug + t • vg) ug) (Set.Icc (0:ℝ) t) s := by
      intro s hs
      exact (hG _ (hseg1 s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
        (affin (t • vg) s (Set.Icc (0:ℝ) t)) (fun s' hs' => hseg1 s' hs')
    have hd0 : ∀ s ∈ Set.Icc (0:ℝ) t,
        HasDerivWithinAt (fun s : ℝ => G (y + s • ug))
          (fderivWithin ℝ G (unitCube d) (y + s • ug) ug) (Set.Icc (0:ℝ) t) s := by
      intro s hs
      exact (hG _ (hseg0 s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
        (affin0 s (Set.Icc (0:ℝ) t)) (fun s' hs' => hseg0 s' hs')
    have hφcont1 : ContinuousOn (fun s : ℝ => G (y + s • ug + t • vg)) (Set.Icc (0:ℝ) t) :=
      fun s hs => (hd1 s hs).continuousWithinAt
    have hφcont0 : ContinuousOn (fun s : ℝ => G (y + s • ug)) (Set.Icc (0:ℝ) t) :=
      fun s hs => (hd0 s hs).continuousWithinAt
    have hφcont : ContinuousOn (fun s : ℝ => G (y + s • ug + t • vg) - G (y + s • ug))
        (Set.Icc (0:ℝ) t) :=
      hφcont1.sub hφcont0
    have hφdiff : ∀ s ∈ Set.Ioo (0:ℝ) t,
        HasDerivAt (fun s : ℝ => G (y + s • ug + t • vg) - G (y + s • ug))
          (σu * (F (y + s • ug + t • vg) - F (y + s • ug))) s := by
      intro s hs
      have hs1 : y + s • ug + t • vg ∈ unitCube d := hseg1 s ⟨hs.1.le, hs.2.le⟩
      have hs0 : y + s • ug ∈ unitCube d := hseg0 s ⟨hs.1.le, hs.2.le⟩
      have hsub1 : Set.Ioo (0:ℝ) t ⊆ Set.Icc (0:ℝ) t := fun x hx => ⟨hx.1.le, hx.2.le⟩
      have h1 : HasDerivAt (fun s : ℝ => G (y + s • ug + t • vg))
          (fderivWithin ℝ G (unitCube d) (y + s • ug + t • vg) ug) s :=
        (hd1 s ⟨hs.1.le, hs.2.le⟩).mono hsub1 |>.hasDerivAt (isOpen_Ioo.mem_nhds ⟨hs.1, hs.2⟩)
      have h2 : HasDerivAt (fun s : ℝ => G (y + s • ug))
          (fderivWithin ℝ G (unitCube d) (y + s • ug) ug) s :=
        (hd0 s ⟨hs.1.le, hs.2.le⟩).mono hsub1 |>.hasDerivAt (isOpen_Ioo.mem_nhds ⟨hs.1, hs.2⟩)
      have h := h1.sub h2
      rw [hrel (y + s • ug + t • vg) hs1, hrel (y + s • ug) hs0] at h
      convert h using 1
      ring
    have hφ0 : G (y + 0 • ug + t • vg) - G (y + 0 • ug) = G (y + t • vg) - G y := by simp
    obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope
      (fun s : ℝ => G (y + s • ug + t • vg) - G (y + s • ug))
      (fun s : ℝ => σu * (F (y + s • ug + t • vg) - F (y + s • ug)))
      ht0 hφcont hφdiff
    have hΔt : G (y + t • ug + t • vg) - G (y + t • ug) - G (y + t • vg) + G y
        = t * (σu * (F (y + c • ug + t • vg) - F (y + c • ug))) := by
      have h1 : t * (σu * (F (y + c • ug + t • vg) - F (y + c • ug)))
          = G (y + t • ug + t • vg) - G (y + t • ug)
            - (G (y + (0:ℝ) • ug + t • vg) - G (y + (0:ℝ) • ug)) := by
        have hh := hcv
        rw [sub_zero] at hh
        field_simp at hh
        rw [mul_comm t (σu * (F (y + c • ug + t • vg) - F (y + c • ug)))]
        exact hh
      rw [h1]
      simp only [zero_smul, add_zero]
      ring
    have hn1 : ‖(y + c • ug + t • vg) - y‖ ≤ t * (‖ug‖ + ‖vg‖) := by
      have hEq : (y + c • ug + t • vg) - y = c • ug + t • vg := by abel
      rw [hEq]
      have h1 : ‖c • ug‖ = c * ‖ug‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
      have h2 : ‖t • vg‖ = t * ‖vg‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0.le]
      calc ‖c • ug + t • vg‖ ≤ ‖c • ug‖ + ‖t • vg‖ := norm_add_le _ _
        _ = c * ‖ug‖ + t * ‖vg‖ := by rw [h1, h2]
        _ ≤ t * ‖ug‖ + t * ‖vg‖ := by
            have hle := hc.2.le
            nlinarith [norm_nonneg ug, norm_nonneg vg]
        _ = t * (‖ug‖ + ‖vg‖) := by ring
    have hn2 : ‖(y + c • ug) - y‖ ≤ t * (‖ug‖ + ‖vg‖) := by
      have hEq : (y + c • ug) - y = c • ug := by abel
      rw [hEq]
      have h1 : ‖c • ug‖ = c * ‖ug‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
      rw [h1]
      have hle := hc.2.le
      nlinarith [norm_nonneg ug, norm_nonneg vg, ht0.le]
    have hltM : t * (‖ug‖ + ‖vg‖) < δ := by nlinarith [htδ, hMpos]
    have hab1 : ‖(y + c • ug + t • vg) - y‖ < δ := lt_of_le_of_lt hn1 hltM
    have hab2 : ‖(y + c • ug) - y‖ < δ := lt_of_le_of_lt hn2 hltM
    have hsub2 : (y + c • ug + t • vg) - (y + c • ug) = t • vg := by abel
    have hexp' := hδbound (y + c • ug + t • vg) (hseg1 c ⟨hc.1.le, hc.2.le⟩)
      (y + c • ug) (hseg0 c ⟨hc.1.le, hc.2.le⟩) hab1 hab2
    rw [hsub2] at hexp'
    have hDvg : fderivWithin ℝ F (unitCube d) y (t • vg)
        = t * fderivWithin ℝ F (unitCube d) y vg := by
      rw [map_smul, smul_eq_mul]
    rw [hDvg] at hexp'
    have hgoal : (t * t)⁻¹ * (G (y + t • ug + t • vg) - G (y + t • ug) - G (y + t • vg) + G y)
        = σu * ((F (y + c • ug + t • vg) - F (y + c • ug)) / t) := by
      rw [hΔt]
      have htne : t ≠ 0 := ne_of_gt ht0
      field_simp
    have hdiff2 : σu * ((F (y + c • ug + t • vg) - F (y + c • ug)) / t)
          - σu * fderivWithin ℝ F (unitCube d) y vg
        = σu * ((F (y + c • ug + t • vg) - F (y + c • ug)
            - t * fderivWithin ℝ F (unitCube d) y vg) / t) := by
      have htne : t ≠ 0 := ne_of_gt ht0
      field_simp
    rw [dist_eq_norm, hgoal, hdiff2, norm_mul, hσunorm, one_mul]
    have hnorm : ‖(F (y + c • ug + t • vg) - F (y + c • ug)
          - t * fderivWithin ℝ F (unitCube d) y vg) / t‖
        = ‖F (y + c • ug + t • vg) - F (y + c • ug)
          - t * fderivWithin ℝ F (unitCube d) y vg‖ / t := by
      rw [norm_div]
      have ht_norm : ‖t‖ = t := by
        rw [Real.norm_eq_abs, abs_of_pos ht0]
      rw [ht_norm]
    rw [hnorm, div_eq_mul_inv]
    have htne : t ≠ 0 := ne_of_gt ht0
    have hexp'' : ‖F (y + c • ug + t • vg) - F (y + c • ug)
          - t * fderivWithin ℝ F (unitCube d) y vg‖
        ≤ η' * (2 * (t * (‖ug‖ + ‖vg‖))) := by
      have h0 : 0 ≤ η' := le_of_lt hη'pos
      have hsum : ‖(y + c • ug + t • vg) - y‖ + ‖(y + c • ug) - y‖
          ≤ 2 * (t * (‖ug‖ + ‖vg‖)) := by linarith
      exact le_trans hexp' (mul_le_mul_of_nonneg_left hsum h0)
    have hkey : η' * (2 * (t * (‖ug‖ + ‖vg‖))) < η * t := by
      have hS : ‖ug‖ + ‖vg‖ < ‖ug‖ + ‖vg‖ + 1 := by linarith
      have hX1 : t * (‖ug‖ + ‖vg‖) < t * (‖ug‖ + ‖vg‖ + 1) :=
        mul_lt_mul_of_pos_left hS ht0
      have hX : 2 * (t * (‖ug‖ + ‖vg‖)) < 2 * (t * (‖ug‖ + ‖vg‖ + 1)) :=
        mul_lt_mul_of_pos_left hX1 (by norm_num)
      have step1 : η' * (2 * (t * (‖ug‖ + ‖vg‖)))
          < η' * (2 * (t * (‖ug‖ + ‖vg‖ + 1))) :=
        mul_lt_mul_of_pos_left hX hη'pos
      have hQpos : (0:ℝ) < 2 * (‖ug‖ + ‖vg‖ + 1) := by positivity
      have hQne : (2 * (‖ug‖ + ‖vg‖ + 1)) ≠ 0 := ne_of_gt hQpos
      have hη'mul : η' * (2 * (‖ug‖ + ‖vg‖ + 1)) = η := by
        rw [hη'def]
        field_simp
      have step2 : η' * (2 * (t * (‖ug‖ + ‖vg‖ + 1))) = η * t := by
        calc η' * (2 * (t * (‖ug‖ + ‖vg‖ + 1)))
            = (η' * (2 * (‖ug‖ + ‖vg‖ + 1))) * t := by ring
          _ = η * t := by rw [hη'mul]
      rw [step2] at step1
      exact step1
    calc ‖F (y + c • ug + t • vg) - F (y + c • ug)
          - t * fderivWithin ℝ F (unitCube d) y vg‖ * t⁻¹
        ≤ (η' * (2 * (t * (‖ug‖ + ‖vg‖)))) * t⁻¹ :=
          mul_le_mul_of_nonneg_right hexp'' (by positivity)
      _ < (η * t) * t⁻¹ := mul_lt_mul_of_pos_right hkey (by positivity)
      _ = η := by rw [mul_assoc, mul_inv_cancel₀ htne, mul_one]
  have hmem2 : ∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ t ∈ Set.Icc (0:ℝ) (1/2),
      y + s • (σk • dirVec k) + t • (σj • dirVec j) ∈ unitCube d := by
    intro s hs t ht
    have h := hmem t ht s hs
    have heq : y + s • (σk • dirVec k) + t • (σj • dirVec j)
        = y + t • (σj • dirVec j) + s • (σk • dirVec k) := by abel
    rw [heq]
    exact h
  have hT1 := key (dirDeriv j G) (σj • dirVec j) (σk • dirVec k) σj hσj_or hrelj hmem (hj y hy)
  have hT2 := key (dirDeriv k G) (σk • dirVec k) (σj • dirVec j) σk hσk_or hrelk hmem2 (hk y hy)
  have heqf : (fun t : ℝ => (t * t)⁻¹ *
        (G (y + t • (σk • dirVec k) + t • (σj • dirVec j)) - G (y + t • (σk • dirVec k))
          - G (y + t • (σj • dirVec j)) + G y))
      = (fun t : ℝ => (t * t)⁻¹ *
        (G (y + t • (σj • dirVec j) + t • (σk • dirVec k)) - G (y + t • (σj • dirVec j))
          - G (y + t • (σk • dirVec k)) + G y)) := by
    funext t
    have h : y + t • (σk • dirVec k) + t • (σj • dirVec j)
        = y + t • (σj • dirVec j) + t • (σk • dirVec k) := by abel
    rw [h]
    ring
  rw [heqf] at hT2
  have hlim := tendsto_nhds_unique hT1 hT2
  have hsm1 : fderivWithin ℝ (dirDeriv j G) (unitCube d) y (σk • dirVec k)
      = σk * fderivWithin ℝ (dirDeriv j G) (unitCube d) y (dirVec k) := by
    rw [map_smul, smul_eq_mul]
  have hsm2 : fderivWithin ℝ (dirDeriv k G) (unitCube d) y (σj • dirVec j)
      = σj * fderivWithin ℝ (dirDeriv k G) (unitCube d) y (dirVec j) := by
    rw [map_smul, smul_eq_mul]
  rw [hsm1, hsm2] at hlim
  show fderivWithin ℝ (dirDeriv j G) (unitCube d) y (dirVec k)
      = fderivWithin ℝ (dirDeriv k G) (unitCube d) y (dirVec j)
  exact mul_left_cancel₀ (mul_ne_zero hσj_ne hσk_ne) (by
    calc σj * σk * fderivWithin ℝ (dirDeriv j G) (unitCube d) y (dirVec k)
        = σj * (σk * fderivWithin ℝ (dirDeriv j G) (unitCube d) y (dirVec k)) := by ring
      _ = σk * (σj * fderivWithin ℝ (dirDeriv k G) (unitCube d) y (dirVec j)) := hlim
      _ = σj * σk * fderivWithin ℝ (dirDeriv k G) (unitCube d) y (dirVec j) := by ring)
  /- @proof-region region.target-node.session.268f35df690bc3ec end -/

end Statlib.Imported
end

