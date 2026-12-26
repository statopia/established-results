import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem cube_frechet_from_coordinate_slopes_1aeff1e4 : ∀ (d : ℕ) (g : (Fin d → ℝ) → ℝ) (p : Fin d → (Fin d → ℝ) → ℝ)
    (hcontinuous : ∀ j : Fin d,
      ContinuousOn (p j) {x : Fin d → ℝ | ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1})
    (hslice : ∀ (x : Fin d → ℝ),
      x ∈ {z : Fin d → ℝ | ∀ k : Fin d, z k ∈ Set.Icc (0 : ℝ) 1} →
      ∀ j : Fin d,
        HasDerivWithinAt (fun t : ℝ => g (Function.update x j t))
          (p j x) (Set.Icc (0 : ℝ) 1) (x j)),
    let Q : Set (Fin d → ℝ) := {z | ∀ k : Fin d, z k ∈ Set.Icc (0 : ℝ) 1}
    ∀ (x : Fin d → ℝ), x ∈ Q →
      let L : (Fin d → ℝ) →L[ℝ] ℝ :=
        ∑ j : Fin d, p j x • (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)
      HasFDerivWithinAt g L Q x ∧ ∀ j : Fin d, L (Pi.single j (1 : ℝ)) = p j x := by
  /- @proof-region region.target-node.session.13079dc0ecfa1557 begin -/
  intro d g p hcontinuous hslice
  dsimp only
  intro x hx
  let Q : Set (Fin d → ℝ) := {z | ∀ k, z k ∈ Set.Icc (0 : ℝ) 1}
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin d, p j x • (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)
  change HasFDerivWithinAt g L Q x ∧ ∀ j : Fin d, L (Pi.single j (1 : ℝ)) = p j x
  have hL (v : Fin d → ℝ) : L v = ∑ j : Fin d, p j x * v j := by
    simp [L]
  constructor
  · classical
    apply hasFDerivAtFilter_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    let c : ℝ := ε / ((d : ℝ) + 1)
    have hc : 0 < c := by dsimp [c]; positivity
    have hosc : ∀ᶠ y in nhdsWithin x Q, ∀ j : Fin d, ∀ w ∈ Q,
        ‖w - x‖ ≤ ‖y - x‖ → ‖p j w - p j x‖ ≤ c := by
      apply Filter.eventually_all.mpr
      intro j
      obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp (hcontinuous j x hx) c hc
      have hball : ∀ᶠ y in nhdsWithin x Q, y ∈ Metric.ball x δ :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)
      filter_upwards [hball] with y hy w hw hwy
      have hy' : ‖y - x‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      have hw' : dist w x < δ := by rw [dist_eq_norm]; exact lt_of_le_of_lt hwy hy'
      exact le_of_lt (by simpa only [dist_eq_norm] using hnear hw hw')
    have hmem : ∀ᶠ y in nhdsWithin x Q, y ∈ Q := self_mem_nhdsWithin
    filter_upwards [hmem, hosc] with y hy hosc
    let z (s : Finset (Fin d)) (k : Fin d) : ℝ := if k ∈ s then y k else x k
    have hcoord (k : Fin d) : ‖y k - x k‖ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) k
    have hstep (s : Finset (Fin d)) (j : Fin d) (hj : j ∉ s) :
        ‖g (z (insert j s)) - g (z s) - p j x * (y j - x j)‖ ≤ c * ‖y - x‖ := by
      let I := Set.Icc (min (x j) (y j)) (max (x j) (y j))
      have hI : I ⊆ Set.Icc (0 : ℝ) 1 := by
        apply Set.Icc_subset_Icc
        · exact le_min (hx j).1 (hy j).1
        · exact max_le (hx j).2 (hy j).2
      have hxI : x j ∈ I := ⟨min_le_left _ _, le_max_left _ _⟩
      have hyI : y j ∈ I := ⟨min_le_right _ _, le_max_right _ _⟩
      let w (t : ℝ) := Function.update (z s) j t
      have hwQ (t : ℝ) (ht : t ∈ I) : w t ∈ Q := by
        intro k
        by_cases hk : k = j
        · subst k
          simpa [w] using hI ht
        · rw [show w t k = z s k from Function.update_of_ne hk t (z s)]
          by_cases hks : k ∈ s
          · simpa [z, hks] using hy k
          · simpa [z, hks] using hx k
      have hwle (t : ℝ) (ht : t ∈ I) : ‖w t - x‖ ≤ ‖y - x‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro k
        change ‖w t k - x k‖ ≤ ‖y - x‖
        by_cases hk : k = j
        · subst k
          simp only [w, Function.update_self]
          apply le_trans _ (hcoord j)
          simp only [Real.norm_eq_abs]
          change min (x j) (y j) ≤ t ∧ t ≤ max (x j) (y j) at ht
          rcases le_total (x j) (y j) with h | h
          · rw [min_eq_left h, max_eq_right h] at ht
            rw [abs_of_nonneg (sub_nonneg.mpr h)]
            exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          · rw [min_eq_right h, max_eq_left h] at ht
            rw [abs_of_nonpos (sub_nonpos.mpr h)]
            exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · rw [show w t k = z s k from Function.update_of_ne hk t (z s)]
          by_cases hks : k ∈ s
          · simpa [z, hks] using hcoord k
          · simp [z, hks]
      let f (t : ℝ) := g (w t) - p j x * t
      have hf (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt f (p j (w t) - p j x) I t := by
        have hg : HasDerivWithinAt (fun u => g (w u)) (p j (w t)) (Set.Icc 0 1) t := by
          simpa only [w, Function.update_self, Function.update_idem] using hslice (w t) (hwQ t ht) j
        have hp := (hasDerivWithinAt_id t I).const_mul (p j x)
        simpa [f] using (hg.mono hI).sub hp
      have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
        (fun t ht => hosc j (w t) (hwQ t ht) (hwle t ht))
        (convex_Icc _ _) hxI hyI
      have hwx : w (x j) = z s := by
        funext k
        by_cases hk : k = j
        · subst k; simp [w, z, hj]
        · exact Function.update_of_ne hk _ _
      have hwy : w (y j) = z (insert j s) := by
        funext k
        by_cases hk : k = j
        · subst k; simp [w, z]
        · rw [show w (y j) k = z s k from Function.update_of_ne hk _ _]
          simp [z, hk]
      calc
        _ = ‖f (y j) - f (x j)‖ := by dsimp [f]; rw [hwx, hwy]; congr 1; ring
        _ ≤ c * ‖y j - x j‖ := hbound
        _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_left (hcoord j) hc.le
    have htel (s : Finset (Fin d)) :
        ‖g (z s) - g x - ∑ j ∈ s, p j x * (y j - x j)‖ ≤
          (s.card : ℝ) * (c * ‖y - x‖) := by
      induction s using Finset.induction_on with
      | empty =>
          have hz : z ∅ = x := by funext k; simp [z]
          simp [hz]
      | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          let A := g (z (insert j s)) - g (z s) - p j x * (y j - x j)
          let B := g (z s) - g x - ∑ k ∈ s, p k x * (y k - x k)
          calc
            _ = ‖A + B‖ := by congr 1; dsimp [A, B]; ring
            _ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
            _ ≤ c * ‖y - x‖ + (s.card : ℝ) * (c * ‖y - x‖) :=
              add_le_add (hstep s j hj) ih
            _ = _ := by rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hzu : z Finset.univ = y := by funext k; simp [z]
    rw [hL]
    change ‖g y - g x - ∑ j : Fin d, p j x * (y j - x j)‖ ≤ ε * ‖y - x‖
    have hlast := htel Finset.univ
    rw [hzu] at hlast
    calc
      _ ≤ (d : ℝ) * (c * ‖y - x‖) := by simpa using hlast
      _ = ((d : ℝ) * c) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have heq : c * ((d : ℝ) + 1) = ε := by dsimp [c]; field_simp
        linarith
  · intro j
    rw [hL]
    classical
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_apply, hkj, Ne.symm hkj]
    · simp
  /- @proof-region region.target-node.session.13079dc0ecfa1557 end -/

end Statlib.Imported
