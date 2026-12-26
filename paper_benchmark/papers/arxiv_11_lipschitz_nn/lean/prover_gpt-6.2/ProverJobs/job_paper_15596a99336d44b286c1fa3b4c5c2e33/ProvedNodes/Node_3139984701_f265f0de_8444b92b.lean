import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem closed_square_partial_swap_f265f0de : ∀ (F A B C : ℝ × ℝ → ℝ)
    (hF_first : ∀ (x y : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun t : ℝ => F (t, y)) (A (x, y)) (Set.Icc (0 : ℝ) 1) x)
    (hF_second : ∀ (x y : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun t : ℝ => F (x, t)) (B (x, y)) (Set.Icc (0 : ℝ) 1) y)
    (hB_first : ∀ (x y : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun t : ℝ => B (t, y)) (C (x, y)) (Set.Icc (0 : ℝ) 1) x)
    (hC : ContinuousOn C (Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))),
    ∀ (x y : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun t : ℝ => A (x, t)) (C (x, y)) (Set.Icc (0 : ℝ) 1) y := by
  /- @proof-region region.target-node.session.798218a74468693c begin -/
  intro F A B C hF_first hF_second hB_first hC x y hx hy
  let I := Set.Icc (0 : ℝ) 1
  have mvt (f g : ℝ → ℝ) (hd : ∀ t ∈ I, HasDerivWithinAt f (g t) I t)
      (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
      ∃ c ∈ Set.Icc (min a b) (max a b), g c = slope f a b := by
    have ordered (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
        ∃ c ∈ Set.Ioo u v, g c = slope f u v := by
      have hsub : Set.Icc u v ⊆ I := by
        intro t ht
        exact ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
      have hc : ContinuousOn f (Set.Icc u v) := by
        intro t ht
        exact (hd t (hsub ht)).continuousWithinAt.mono hsub
      have hder : ∀ t ∈ Set.Ioo u v, HasDerivAt f (g t) t := by
        intro t ht
        have hmem : I ∈ nhds t := Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
          (fun _ hz => hsub (Set.Ioo_subset_Icc_self hz))
        exact (hd t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivAt hmem
      simpa only [slope_def_field] using exists_hasDerivAt_eq_slope f g huv hc hder
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨c, hc, he⟩ := ordered a b ha hb h
      exact ⟨c, by simpa only [min_eq_left h.le, max_eq_right h.le] using
        Set.Ioo_subset_Icc_self hc, he⟩
    · obtain ⟨c, hc, he⟩ := ordered b a hb ha h
      exact ⟨c, by simpa only [min_eq_right h.le, max_eq_left h.le] using
        Set.Ioo_subset_Icc_self hc, he.trans (slope_comm f b a)⟩
  have between (a b c : ℝ) (ha : a ∈ I) (hb : b ∈ I)
      (hc : c ∈ Set.Icc (min a b) (max a b)) : c ∈ I ∧ dist c a ≤ dist b a := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h] at hc
      refine ⟨⟨ha.1.trans hc.1, hc.2.trans hb.2⟩, ?_⟩
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1),
        abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hc.2]
    · rw [min_eq_right h, max_eq_left h] at hc
      refine ⟨⟨hb.1.trans hc.1, hc.2.trans ha.2⟩, ?_⟩
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hc.2),
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hc.1]
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousWithinAt_iff.mp (hC (x, y) ⟨hx, hy⟩))
    (ε / 2) (by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro v hv hvdist
  have hvI : v ∈ I := hv.1
  have hvne : v ≠ y := by simpa using hv.2
  have hbound : ∀ u ∈ I \ {x}, dist u x < δ →
      dist ((slope (fun t => F (t, v)) x u - slope (fun t => F (t, y)) x u) /
        (v - y)) (C (x, y)) < ε / 2 := by
    intro u hu hudist
    have huI : u ∈ I := hu.1
    have hune : u ≠ x := by simpa using hu.2
    obtain ⟨s, hs, hse⟩ := mvt (fun t => F (u, t) - F (x, t))
      (fun t => B (u, t) - B (x, t))
      (fun t ht => (hF_second u t huI ht).sub (hF_second x t hx ht)) y v hy hvI hvne.symm
    have hs' := between y v s hy hvI hs
    obtain ⟨r, hr, hre⟩ := mvt (fun t => B (t, s)) (fun t => C (t, s))
      (fun t ht => hB_first t s ht hs'.1) x u hx huI hune.symm
    have hr' := between x u r hx huI hr
    have hdist : dist (r, s) (x, y) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (hr'.2.trans_lt hudist) (hs'.2.trans_lt hvdist)
    have heq : (slope (fun t => F (t, v)) x u - slope (fun t => F (t, y)) x u) /
        (v - y) = C (r, s) := by
      rw [hre]
      simp only [slope_def_field] at hse ⊢
      rw [hse]
      ring
    rw [heq]
    exact hclose ⟨hr'.1, hs'.1⟩ hdist
  have hlim : Filter.Tendsto
      (fun u => (slope (fun t => F (t, v)) x u - slope (fun t => F (t, y)) x u) / (v - y))
      (nhdsWithin x (I \ {x})) (nhds (slope (fun t => A (x, t)) y v)) := by
    have hvlim := hasDerivWithinAt_iff_tendsto_slope.mp (hF_first x v hx hvI)
    have hylim := hasDerivWithinAt_iff_tendsto_slope.mp (hF_first x y hx hy)
    simpa only [slope_def_field (fun t => A (x, t))] using (hvlim.sub hylim).div_const (v - y)
  have hle : dist (slope (fun t => A (x, t)) y v) (C (x, y)) ≤ ε / 2 := by
    letI : (nhdsWithin x (I \ {x})).NeBot := accPt_principal_iff_nhdsWithin.mp
      ((uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) x hx).accPt)
    have hin : ∀ᶠ u in nhdsWithin x (I \ {x}), u ∈ I \ {x} := self_mem_nhdsWithin
    have hnear : ∀ᶠ u in nhdsWithin x (I \ {x}), u ∈ Metric.ball x δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)
    apply le_of_tendsto (hlim.dist (tendsto_const_nhds (x := C (x, y))))
    filter_upwards [hin, hnear] with u hu hnear_u
    exact (hbound u hu (Metric.mem_ball.mp hnear_u)).le
  linarith
  /- @proof-region region.target-node.session.798218a74468693c end -/

end

end Statlib.Imported
