import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1517503582_c9f86add_0f61a6f2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2153002768_edcfb764_fa033f4c
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2802703682_072e53e2_538cffb9
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3353083403_2932e544_476602db

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e




open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_2191325594_81b244b5 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → ℝ) (hf : Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f)
    (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k ∧ h k ≤ 1)
    (x0 : Fin d → ℝ) (hx0 : ∀ k : Fin d, h k / 2 ≤ x0 k ∧ x0 k ≤ 1 - h k / 2)
    (w : Fin d → ℕ) (ell : Fin d) (q : ℝ)
    (hq_pos : 0 < q) (hq_gt : 1 < q) (hq_lt : q < 2)
    (hws : (∑ k : Fin d, (w k : ℝ)) + q < s)
    (y : Fin d → ℝ) (hy : ∀ k : Fin d, |y k - x0 k| ≤ h k / 2)
    (hy_ell : h ell / 2 ≤ y ell ∧ y ell ≤ 1 - h ell / 2),
    |Statlib.Imported.IntermediateMixed.holderDelta h ell (fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z) y| ≤ B * Real.rpow (h ell) q := by
  /- @proof-region region.target-node.session.7b9c67dace0a4a67 begin -/
  intro d hd s hs B hB f hf h hh x0 hx0 w ell q hq_pos hq_gt hq_lt hws y hy hy_ell
  obtain ⟨hcd, hbdd, hhold⟩ := hf
  have h3 := statopia_math_node_3353083403_2932e544 d hd s hs B hB f h hh x0 hx0 (fun _ : Fin d => 0)
  unfold Statlib.Imported.IntermediateMixed.holderDelta
  set t : ℝ := h ell / 2 with ht_def
  set e : Fin d → ℝ := Pi.single ell (1 : ℝ) with he_def
  have hH_pos : 0 < h ell := (hh ell).1
  have hH_le : h ell ≤ 1 := (hh ell).2
  have ht_pos : 0 < t := by rw [ht_def]; linarith
  have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
  have h2t : 2 * t = h ell := by rw [ht_def]; ring
  have hW1_lt_s : (∑ k : Fin d, (w k : ℝ)) + 1 < s := by linarith
  have hsle : s ≤ ((Statlib.Imported.IntermediateMixed.smoothOrder s : ℕ) : ℝ) + 1 := h3.1.2.2
  have hcastW : (((∑ k : Fin d, w k) : ℕ) : ℝ) = ∑ k : Fin d, (w k : ℝ) := by push_cast; rfl
  have hW_lt : (∑ k : Fin d, w k) < Statlib.Imported.IntermediateMixed.smoothOrder s := by
    have h1 : (((∑ k : Fin d, w k) : ℕ) : ℝ) < ((Statlib.Imported.IntermediateMixed.smoothOrder s : ℕ) : ℝ) := by
      rw [hcastW]; linarith
    exact_mod_cast h1
  have hW1_le : (∑ k : Fin d, w k) + 1 ≤ Statlib.Imported.IntermediateMixed.smoothOrder s := by omega
  have hcdo : ContDiffOn ℝ ((((∑ k : Fin d, w k) + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d) :=
    ContDiffOn.of_le hcd (by exact_mod_cast hW1_le)
  have hpt : ∀ (z : Fin d → ℝ) (τ : ℝ) (k : Fin d),
      (z + τ • e) k = z k + (if k = ell then τ else 0) := by
    intro z τ k
    have hek : e k = (if k = ell then (1 : ℝ) else 0) := by
      simp only [he_def, Pi.single_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hek]
    by_cases hk : k = ell
    · rw [if_pos hk, if_pos hk]; ring
    · rw [if_neg hk, if_neg hk]; ring
  have hcube_pt : ∀ σ : ℝ, |σ| ≤ t → ∀ k : Fin d, 0 ≤ (y + σ • e) k ∧ (y + σ • e) k ≤ 1 := by
    intro σ hσ k
    have hσ' : |σ| ≤ h ell / 2 := by rw [← ht_def]; exact hσ
    rw [hpt y σ k]
    by_cases hk : k = ell
    · rw [if_pos hk, hk]
      exact ⟨by linarith [(abs_le.1 hσ').1, hy_ell.1], by linarith [(abs_le.1 hσ').2, hy_ell.2]⟩
    · rw [if_neg hk, add_zero]
      exact ⟨by linarith [(abs_le.1 (hy k)).1, (hx0 k).1],
        by linarith [(abs_le.1 (hy k)).2, (hx0 k).2]⟩
  have hcube : ∀ σ : ℝ, |σ| ≤ t → y + σ • e ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro σ hσ
    exact Set.mem_Icc.2 ⟨fun k => (hcube_pt σ hσ k).1, fun k => (hcube_pt σ hσ k).2⟩
  have hcont : ∀ σ : ℝ, |σ| ≤ t →
      ContDiffWithinAt ℝ ((((∑ k : Fin d, w k) + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d)
        (y + σ • e) :=
    fun σ hσ => hcdo.contDiffWithinAt (hcube σ hσ)
  set w' : Fin d → ℕ := w + Pi.single ell (1 : ℕ) with hw'_def
  have hw'cast : (∑ k : Fin d, ((w' k : ℕ) : ℝ)) = (∑ k : Fin d, (w k : ℝ)) + 1 := by
    rw [hw'_def]
    simp only [Pi.add_apply]
    push_cast
    rw [Finset.sum_add_distrib]
    congr 1
    have hone : (∑ k : Fin d, ((Pi.single ell (1 : ℕ) : Fin d → ℕ) k : ℝ)) = 1 := by
      have hstep : ∀ k : Fin d, ((Pi.single ell (1 : ℕ) : Fin d → ℕ) k : ℝ)
          = if k = ell then (1 : ℝ) else 0 := by
        intro k
        simp only [Pi.single_apply]
        by_cases hk : k = ell
        · rw [if_pos hk, if_pos hk]; norm_num
        · rw [if_neg hk, if_neg hk]; norm_num
      rw [Finset.sum_congr rfl (fun k _ => hstep k)]
      simp
    exact hone
  have hws' : (∑ k : Fin d, ((w' k : ℕ) : ℝ)) + (q - 1) < s := by
    rw [hw'cast]; linarith
  have htmin : min (0:ℝ) t = 0 := min_eq_left ht_nonneg
  have htmax : max (0:ℝ) t = t := max_eq_right ht_nonneg
  have hderiv0 : ∀ σ ∈ Set.Icc (0:ℝ) t,
      HasDerivWithinAt (fun τ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + τ • e))
        (Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + σ • e)) (Set.Icc (0:ℝ) t) σ := by
    intro σ hσ
    have hseg : ∀ u ∈ Set.Icc (min (0:ℝ) t) (max (0:ℝ) t), y + u • e ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
      intro u hu
      rw [htmin, htmax] at hu
      exact hcube u (by rw [abs_le]; exact ⟨by linarith [hu.1], hu.2⟩)
    have hmain := statopia_math_node_2153002768_edcfb764 d ((∑ k : Fin d, w k) + 1) f w ell y t
      hcdo le_rfl hseg σ (by rw [htmin, htmax]; exact hσ)
    rwa [htmin, htmax] at hmain
  have hderivneg : ∀ σ ∈ Set.Icc (-t) 0,
      HasDerivWithinAt (fun τ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + τ • e))
        (Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + σ • e)) (Set.Icc (-t) 0) σ := by
    intro σ hσ
    have hmin : min (0:ℝ) (-t) = -t := min_eq_right (by linarith)
    have hmax : max (0:ℝ) (-t) = 0 := max_eq_left (by linarith)
    have hseg : ∀ u ∈ Set.Icc (min (0:ℝ) (-t)) (max (0:ℝ) (-t)), y + u • e ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
      intro u hu
      rw [hmin, hmax] at hu
      exact hcube u (by rw [abs_le]; exact ⟨hu.1, by linarith [hu.2]⟩)
    have hmain := statopia_math_node_2153002768_edcfb764 d ((∑ k : Fin d, w k) + 1) f w ell y (-t)
      hcdo le_rfl hseg σ (by rw [hmin, hmax]; exact hσ)
    rwa [hmin, hmax] at hmain
  set Θ : ℝ → ℝ := fun σ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + σ • e)
    + Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + (-σ) • e) with hΘ_def
  have hTheta_deriv : ∀ σ ∈ Set.Icc (0:ℝ) t,
      HasDerivWithinAt Θ
        (Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + σ • e) - Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + (-σ) • e))
        (Set.Icc (0:ℝ) t) σ := by
    intro σ hσ
    have h1 := hderiv0 σ hσ
    have hσneg : -σ ∈ Set.Icc (-t) 0 := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have h2 := hderivneg (-σ) hσneg
    have hneg : HasDerivWithinAt (fun σ : ℝ => -σ) (-1) (Set.Icc (0:ℝ) t) σ := by
      simpa using (hasDerivAt_id σ).neg.hasDerivWithinAt
    have hmaps : Set.MapsTo (fun σ : ℝ => -σ) (Set.Icc (0:ℝ) t) (Set.Icc (-t) 0) := by
      intro x hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hcomp : HasDerivWithinAt (fun σ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + (-σ) • e))
        (Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + (-σ) • e) * (-1)) (Set.Icc (0:ℝ) t) σ := by
      have hc := HasDerivWithinAt.comp σ h2 hneg hmaps
      simpa only [Function.comp_apply] using hc
    have hsum := h1.add hcomp
    simpa [hΘ_def, sub_eq_add_neg, mul_neg] using hsum
  have hbound : ∀ σ ∈ Set.Icc (0:ℝ) t,
      |Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + σ • e) - Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + (-σ) • e)|
        ≤ B * Real.rpow (2*t) (q-1) := by
    intro σ hσ
    have h2σ0 : (0:ℝ) ≤ 2*σ := by linarith [hσ.1]
    have h2σ1 : 2*σ ≤ 2*t := by linarith [hσ.2]
    have hσabs : |2*σ| ≤ 1 := by
      rw [abs_of_nonneg h2σ0]
      calc 2*σ ≤ 2*t := h2σ1
        _ = h ell := h2t
        _ ≤ 1 := hH_le
    have hm1 : y + σ • e ∈ Statlib.Imported.IntermediateMixed.unitCube d :=
      hcube σ (by rw [abs_le]; exact ⟨by linarith [hσ.1], hσ.2⟩)
    have hm2 : y + (-σ) • e ∈ Statlib.Imported.IntermediateMixed.unitCube d :=
      hcube (-σ) (by rw [abs_neg, abs_le]; exact ⟨by linarith [hσ.1], hσ.2⟩)
    have hshift : y + σ • e = (y + (-σ) • e) + (2*σ) • e := by
      ext k
      rw [hpt (y + (-σ) • e) (2*σ) k, hpt y (-σ) k, hpt y σ k]
      by_cases hk : k = ell <;> simp [hk] <;> ring
    have hinc := statopia_math_node_2802703682_072e53e2 d hd s hs B hB f ⟨hcd, hbdd, hhold⟩ w' ell
      (q-1) (by linarith) (by linarith) hws' (y + (-σ) • e) (y + σ • e) hm2 hm1 (2*σ) hσabs hshift
    have hmono : Real.rpow |2*σ| (q-1) ≤ Real.rpow (2*t) (q-1) := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith : (0:ℝ) ≤ q-1)
      rw [abs_of_nonneg h2σ0]
      linarith
    calc |Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + σ • e) - Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + (-σ) • e)|
        ≤ B * Real.rpow |2*σ| (q-1) := hinc
      _ ≤ B * Real.rpow (2*t) (q-1) := mul_le_mul_of_nonneg_left hmono hB
  have hMVT : |Θ t - Θ 0| ≤ B * Real.rpow (2*t) (q-1) * t := by
    have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Θ)
      (f' := fun σ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + σ • e)
        - Statlib.Imported.IntermediateMixed.mixedPartialWithin d w' f (y + (-σ) • e))
      hTheta_deriv (fun σ hσ => by rw [Real.norm_eq_abs]; exact hbound σ hσ)
      (convex_Icc (0:ℝ) t) ⟨le_rfl, ht_nonneg⟩ ⟨ht_nonneg, le_rfl⟩
    have hnorm : ‖t - 0‖ = t := by
      have h1 : ‖t - 0‖ = |t - 0| := Real.norm_eq_abs _
      rw [h1, sub_zero, abs_of_nonneg ht_nonneg]
    rw [hnorm] at hmain
    rwa [Real.norm_eq_abs] at hmain
  have hΘ0 : Θ 0 = 2 * Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y := by
    simp only [hΘ_def, zero_smul, add_zero, neg_zero]
    ring
  have hΘt : Θ t - Θ 0 = -(2 * (Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y
      - (1/2) * Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y - t • e)
      - (1/2) * Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + t • e))) := by
    rw [hΘ0]
    simp only [hΘ_def, neg_smul, sub_eq_add_neg]
    ring
  have hDeltaAbs : |Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y - (1/2) * Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y - t • e)
      - (1/2) * Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + t • e)| = |Θ t - Θ 0| / 2 := by
    rw [hΘt, abs_neg, abs_mul]
    have h2 : |(2:ℝ)| = 2 := by norm_num
    rw [h2]
    ring
  have hrpow_id : (h ell) ^ q = (2*t) ^ (q-1) * t * 2 := by
    have h0 : (2*t) ^ ((q-1)+1) = (2*t) ^ (q-1) * (2*t) ^ (1:ℝ) :=
      Real.rpow_add (by linarith : (0:ℝ) < 2*t) (q-1) 1
    rw [Real.rpow_one] at h0
    rw [show (q-1) + 1 = q from by ring] at h0
    rw [← h2t, h0]
    ring
  have hstep : (B * Real.rpow (2*t) (q-1) * t) / 2 ≤ B * Real.rpow (h ell) q := by
    have hstep' : (B * (2*t) ^ (q-1) * t) / 2 ≤ B * (h ell) ^ q := by
      rw [hrpow_id]
      have hX : 0 < (2*t) ^ (q-1) := Real.rpow_pos_of_pos (by linarith) (q-1)
      have hXY : 0 ≤ B * (2*t) ^ (q-1) * t :=
        mul_nonneg (mul_nonneg hB (le_of_lt hX)) (le_of_lt ht_pos)
      linarith [hXY]
    exact hstep'
  calc |Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y - (1/2) * Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y - t • e)
        - (1/2) * Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + t • e)|
      = |Θ t - Θ 0| / 2 := hDeltaAbs
    _ ≤ (B * Real.rpow (2*t) (q-1) * t) / 2 := by linarith [hMVT]
    _ ≤ B * Real.rpow (h ell) q := hstep
  /- @proof-region region.target-node.session.7b9c67dace0a4a67 end -/

end Statlib.Imported
end

