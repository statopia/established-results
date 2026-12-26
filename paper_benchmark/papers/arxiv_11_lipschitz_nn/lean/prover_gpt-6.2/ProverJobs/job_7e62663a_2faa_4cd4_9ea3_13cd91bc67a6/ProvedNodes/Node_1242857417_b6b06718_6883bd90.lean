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
theorem interval_rectangle_derivative_transfer_b6b06718 : ∀ (A U V W : ℝ × ℝ → ℝ)
    (hA_first : ∀ (a b : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun x : ℝ => A (x, b)) (U (a, b)) (Set.Icc (0 : ℝ) 1) a)
    (hA_second : ∀ (a b : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun y : ℝ => A (a, y)) (V (a, b)) (Set.Icc (0 : ℝ) 1) b)
    (hV_first : ∀ (a b : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun x : ℝ => V (x, b)) (W (a, b)) (Set.Icc (0 : ℝ) 1) a)
    (hW : ContinuousOn W (Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))),
    ∀ (a b : ℝ), a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun y : ℝ => U (a, y)) (W (a, b)) (Set.Icc (0 : ℝ) 1) b := by
  /- @proof-region region.target-node.session.f698ea8dad34376b begin -/
  intro A U V W hA_first hA_second hV_first hW a b ha hb
  let I : Set ℝ := Set.Icc 0 1
  have hmvt (f g : ℝ → ℝ) (h : ∀ x ∈ I, HasDerivWithinAt f (g x) I x)
      (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) (hne : t ≠ s) :
      ∃ c ∈ I, |c - s| ≤ |t - s| ∧ g c = (f t - f s) / (t - s) := by
    have hord (p q : ℝ) (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q) :
        ∃ c ∈ Set.Ioo p q, g c = (f q - f p) / (q - p) := by
      apply exists_hasDerivAt_eq_slope f g hpq
      · intro x hx
        exact (h x ⟨hp.1.trans hx.1, hx.2.trans hq.2⟩).continuousWithinAt.mono
          (fun y hy => ⟨hp.1.trans hy.1, hy.2.trans hq.2⟩)
      · intro x hx
        exact (h x ⟨hp.1.trans hx.1.le, hx.2.le.trans hq.2⟩).hasDerivAt
          (Icc_mem_nhds (hp.1.trans_lt hx.1) (hx.2.trans_le hq.2))
    rcases lt_or_gt_of_ne hne with hts | hst
    · obtain ⟨c, hc, heq⟩ := hord t s ht hs hts
      refine ⟨c, ⟨ht.1.trans hc.1.le, hc.2.le.trans hs.2⟩, ?_, ?_⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hc.2.le), abs_of_nonpos (sub_nonpos.mpr hts.le)]
        linarith [hc.1]
      · rw [heq]
        have hst_ne : s - t ≠ 0 := by linarith
        have hts_ne : t - s ≠ 0 := by linarith
        field_simp [hst_ne, hts_ne] <;> ring
    · obtain ⟨c, hc, heq⟩ := hord s t hs ht hst
      refine ⟨c, ⟨hs.1.trans hc.1.le, hc.2.le.trans ht.2⟩, ?_, heq⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_nonneg (sub_nonneg.mpr hst.le)]
      linarith [hc.2]
  let R (r t : ℝ) : ℝ :=
    (slope (fun x => A (x, t)) a r - slope (fun x => A (x, b)) a r) / (t - b)
  have hrect (r t : ℝ) (hr : r ∈ I) (ht : t ∈ I) (hra : r ≠ a) (htb : t ≠ b) :
      ∃ q ∈ I, ∃ c ∈ I, |q - a| ≤ |r - a| ∧ |c - b| ≤ |t - b| ∧ R r t = W (q, c) := by
    obtain ⟨c, hc, hcb, hv⟩ := hmvt (fun y => A (r, y) - A (a, y))
      (fun y => V (r, y) - V (a, y))
      (fun y hy => (hA_second r y hr hy).sub (hA_second a y ha hy)) b t hb ht htb
    obtain ⟨q, hq, hqa, hw⟩ := hmvt (fun x => V (x, c)) (fun x => W (x, c))
      (fun x hx => hV_first x c hx hc) a r ha hr hra
    refine ⟨q, hq, c, hc, hqa, hcb, ?_⟩
    rw [hw, hv]
    simp only [R, slope_def_field, div_eq_mul_inv]
    ring
  have hneBot : (nhdsWithin a (I \ {a})).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    by_cases hzero : a = 0
    · have hcl : a ∈ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact ha
      apply closure_mono _ hcl
      intro x hx
      exact ⟨⟨hx.1.le, hx.2.le⟩, fun he => (ne_of_gt hx.1) (he.trans hzero)⟩
    · have hpos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hzero)
      have hcl : a ∈ closure (Set.Ioo 0 a) := by
        rw [closure_Ioo hpos.ne]
        exact ⟨ha.1, le_rfl⟩
      apply closure_mono _ hcl
      intro x hx
      exact ⟨⟨hx.1.le, hx.2.le.trans ha.2⟩, ne_of_lt hx.2⟩
  change HasDerivWithinAt (fun y => U (a, y)) (W (a, b)) I b
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδW⟩ := Metric.continuousWithinAt_iff.mp (hW (a, b) ⟨ha, hb⟩)
    (ε / 2) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro t ht htδ
  have hlim : Filter.Tendsto (fun r => R r t) (nhdsWithin a (I \ {a}))
      (nhds (slope (fun y => U (a, y)) b t)) := by
    rw [slope_def_field]
    exact ((hasDerivWithinAt_iff_tendsto_slope.mp (hA_first a t ha ht.1)).sub
      (hasDerivWithinAt_iff_tendsto_slope.mp (hA_first a b ha hb))).div_const (t - b)
  have hrI : ∀ᶠ r in nhdsWithin a (I \ {a}), r ∈ I \ {a} := self_mem_nhdsWithin
  have hrδ : ∀ᶠ r in nhdsWithin a (I \ {a}), r ∈ Metric.ball a δ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)
  have hbound : ∀ᶠ r in nhdsWithin a (I \ {a}), |R r t - W (a, b)| ≤ ε / 2 := by
    filter_upwards [hrI, hrδ] with r hr hrδ'
    obtain ⟨q, hq, c, hc, hqa, hcb, hR⟩ := hrect r t hr.1 ht.1 hr.2 ht.2
    have hdist : dist (q, c) (a, b) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      change dist q a < δ ∧ dist c b < δ
      change dist r a < δ at hrδ'
      rw [Real.dist_eq] at hrδ' htδ ⊢
      exact ⟨hqa.trans_lt hrδ', hcb.trans_lt htδ⟩
    have hw' := hδW (x := (q, c)) ⟨hq, hc⟩ hdist
    rw [Real.dist_eq] at hw'
    rw [hR]
    exact hw'.le
  rw [Real.dist_eq]
  exact (le_of_tendsto (hlim.sub_const (W (a, b))).abs hbound).trans_lt (by linarith)
  /- @proof-region region.target-node.session.f698ea8dad34376b end -/

end Statlib.Imported
