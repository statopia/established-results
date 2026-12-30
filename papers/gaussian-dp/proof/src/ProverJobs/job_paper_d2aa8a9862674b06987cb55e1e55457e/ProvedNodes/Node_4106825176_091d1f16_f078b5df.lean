import Lean
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Vocabulary
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Base

namespace PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e

open MeasureTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e.Statlib.Imported

open MeasureTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem convex_right_derivative_integral_091d1f16 : ∀ (f : ℝ → ℝ)
    (hf_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hf_continuous : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_antitone : AntitoneOn f (Set.Icc (0 : ℝ) 1)),
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt f (derivWithin f (Set.Ioi u) u) (Set.Ioi u) u) ∧
    Measurable (fun u : Set.Ioo (0 : ℝ) 1 =>
      derivWithin f (Set.Ioi (u : ℝ)) (u : ℝ)) ∧
    MonotoneOn (fun u : ℝ => derivWithin f (Set.Ioi u) u)
      (Set.Ioo (0 : ℝ) 1) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      derivWithin f (Set.Ioi u) u ≤ 0) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Integrable (fun u : ℝ => derivWithin f (Set.Ioi u) u)
        ((volume : Measure ℝ).restrict (Set.Ioo a b)) ∧
      f b - f a =
        ∫ u, derivWithin f (Set.Ioi u) u
          ∂((volume : Measure ℝ).restrict (Set.Ioo a b))) := by
  /- @proof-region region.target-node.session.445d7fce909df6a2 begin -/
  intro f hf_convex hf_continuous hf_antitone
  have hIoo_subset_interior : Set.Ioo (0 : ℝ) 1 ⊆ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]
  have hmonoOn :
      MonotoneOn (fun u : ℝ => derivWithin f (Set.Ioi u) u) (Set.Ioo (0 : ℝ) 1) := by
    simpa [interior_Icc] using hf_convex.monotoneOn_rightDeriv
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt f (derivWithin f (Set.Ioi u) u) (Set.Ioi u) u := by
    intro u hu
    exact hf_convex.hasDerivWithinAt_rightDeriv_of_mem_interior (hIoo_subset_interior hu)
  refine ⟨hderiv, ?_, hmonoOn, ?_, ?_⟩
  · have hmonoSub :
        Monotone (fun u : Set.Ioo (0 : ℝ) 1 =>
          derivWithin f (Set.Ioi (u : ℝ)) (u : ℝ)) := by
      intro u v huv
      exact hmonoOn u.2 v.2 huv
    exact hmonoSub.measurable
  · intro u hu
    have huS : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have h1S : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hleSlope := hf_convex.le_slope_of_hasDerivWithinAt_Ioi huS h1S hu.2
      (hderiv u hu)
    have hfu : f 1 ≤ f u := hf_antitone huS h1S (le_of_lt hu.2)
    have hnum : f 1 - f u ≤ 0 := sub_nonpos.mpr hfu
    have hden : 0 ≤ (1 : ℝ) - u := by linarith [hu.2]
    have hslope : slope f u 1 ≤ 0 := by
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg hnum hden
    exact le_trans hleSlope hslope
  · intro a b ha hab hb
    let r : ℝ → ℝ := fun u => derivWithin f (Set.Ioi u) u
    have hcompact : ∀ c d : ℝ, 0 < c → c < d → d < 1 →
        IntegrableOn r (Set.Ioo c d) volume ∧
        f d - f c = ∫ u, r u ∂((volume : Measure ℝ).restrict (Set.Ioo c d)) := by
      intro c d hc hcd hd
      have hcont_cd : ContinuousOn f (Set.Icc c d) := by
        refine hf_continuous.mono ?_
        intro x hx
        exact ⟨le_trans (le_of_lt hc) hx.1, le_trans hx.2 (le_of_lt hd)⟩
      have hmono_cd : MonotoneOn r (Set.uIcc c d) := by
        intro x hx y hy hxy
        rw [Set.uIcc_of_le (le_of_lt hcd)] at hx hy
        exact hmonoOn
          ⟨lt_of_lt_of_le hc hx.1, lt_of_le_of_lt hx.2 hd⟩
          ⟨lt_of_lt_of_le hc hy.1, lt_of_le_of_lt hy.2 hd⟩ hxy
      have hint : IntervalIntegrable r volume c d :=
        hmono_cd.intervalIntegrable (μ := volume)
      have hIntIoo : IntegrableOn r (Set.Ioo c d) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hcd)).mp hint
      have hderiv_cd : ∀ x ∈ Set.Ioo c d,
          HasDerivWithinAt f (r x) (Set.Ioi x) x := by
        intro x hx
        exact hderiv x ⟨lt_trans hc hx.1, lt_trans hx.2 hd⟩
      have hFTC : ∫ u in c..d, r u = f d - f c :=
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
          (le_of_lt hcd) hcont_cd hderiv_cd hint
      refine ⟨hIntIoo, ?_⟩
      calc
        f d - f c = ∫ u in c..d, r u := hFTC.symm
        _ = ∫ u in Set.Ioc c d, r u :=
          intervalIntegral.integral_of_le (le_of_lt hcd)
        _ = ∫ u in Set.Ioo c d, r u :=
          MeasureTheory.integral_Ioc_eq_integral_Ioo
    let c : ℕ → ℝ := fun n => a + (b - a) / ((n : ℝ) + 3)
    let d : ℕ → ℝ := fun n => b - (b - a) / ((n : ℝ) + 3)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hden_pos : ∀ n : ℕ, 0 < (n : ℝ) + 3 := by
      intro n
      positivity
    have ht_pos : ∀ n : ℕ, 0 < (b - a) / ((n : ℝ) + 3) := by
      intro n
      exact div_pos hba_pos (hden_pos n)
    have hc_gt_a : ∀ n : ℕ, a < c n := by
      intro n
      dsimp [c]
      linarith [ht_pos n]
    have hc_pos : ∀ n : ℕ, 0 < c n := fun n => lt_of_le_of_lt ha (hc_gt_a n)
    have hd_lt_b : ∀ n : ℕ, d n < b := by
      intro n
      dsimp [d]
      linarith [ht_pos n]
    have hc_lt_d : ∀ n : ℕ, c n < d n := by
      intro n
      have htn : (b - a) / ((n : ℝ) + 3) ≤ (b - a) / 3 := by
        gcongr
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      dsimp [c, d]
      nlinarith [htn, hba_pos]
    have hd_lt_one : ∀ n : ℕ, d n < 1 := fun n => lt_of_lt_of_le (hd_lt_b n) hb
    have hfrac_rev : ∀ {n m : ℕ}, n ≤ m →
        (b - a) / ((m : ℝ) + 3) ≤ (b - a) / ((n : ℝ) + 3) := by
      intro n m hnm
      gcongr
    have hc_anti : Antitone c := by
      intro n m hnm
      dsimp [c]
      linarith [hfrac_rev hnm]
    have hd_mono : Monotone d := by
      intro n m hnm
      dsimp [d]
      linarith [hfrac_rev hnm]
    have hs_mono : Monotone (fun n : ℕ => Set.Ioo (c n) (d n)) := by
      intro n m hnm x hx
      exact ⟨lt_of_le_of_lt (hc_anti hnm) hx.1,
        lt_of_lt_of_le hx.2 (hd_mono hnm)⟩
    have hUnion : (⋃ n : ℕ, Set.Ioo (c n) (d n)) = Set.Ioo a b := by
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
        exact ⟨lt_trans (hc_gt_a n) hn.1, lt_trans hn.2 (hd_lt_b n)⟩
      · intro hx
        have hxa : 0 < x - a := sub_pos.mpr hx.1
        have hbx : 0 < b - x := sub_pos.mpr hx.2
        let q := min (x - a) (b - x)
        have hq : 0 < q := lt_min hxa hbx
        obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / q)
        have hden : 0 < (n : ℝ) + 3 := hden_pos n
        have htq : (b - a) / ((n : ℝ) + 3) < q := by
          rw [div_lt_iff₀ hden]
          have h1 : b - a < (n : ℝ) * q :=
            (div_lt_iff₀ hq).mp hn
          nlinarith
        have hleft : (b - a) / ((n : ℝ) + 3) < x - a :=
          lt_of_lt_of_le htq (min_le_left _ _)
        have hright : (b - a) / ((n : ℝ) + 3) < b - x :=
          lt_of_lt_of_le htq (min_le_right _ _)
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        dsimp [c, d]
        constructor <;> linarith
    have hr_le_zero : ∀ u ∈ Set.Ioo (0 : ℝ) 1, r u ≤ 0 := by
      intro u hu
      have huS : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_of_lt hu.2⟩
      have h1S : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      have hleSlope := hf_convex.le_slope_of_hasDerivWithinAt_Ioi huS h1S hu.2
        (hderiv u hu)
      have hfu : f 1 ≤ f u := hf_antitone huS h1S (le_of_lt hu.2)
      have hnum : f 1 - f u ≤ 0 := sub_nonpos.mpr hfu
      have hden : 0 ≤ (1 : ℝ) - u := by linarith [hu.2]
      have hslope : slope f u 1 ≤ 0 := by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg hnum hden
      exact le_trans hleSlope hslope
    let g : ℝ → ENNReal := fun u => ENNReal.ofReal (-r u)
    have hlin_compact : ∀ n : ℕ,
        ∫⁻ u, g u ∂((volume : Measure ℝ).restrict (Set.Ioo (c n) (d n))) =
          ENNReal.ofReal (f (c n) - f (d n)) := by
      intro n
      have hIntIoo : IntegrableOn r (Set.Ioo (c n) (d n)) volume :=
        (hcompact (c n) (d n) (hc_pos n) (hc_lt_d n) (hd_lt_one n)).1
      have hIntNeg : IntegrableOn (fun u => -r u) (Set.Ioo (c n) (d n)) volume :=
        MeasureTheory.Integrable.neg hIntIoo
      have hnonneg :
          0 ≤ᶠ[ae ((volume : Measure ℝ).restrict (Set.Ioo (c n) (d n)))]
            (fun u => -r u) := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        exact neg_nonneg.mpr
          (hr_le_zero u ⟨lt_trans (hc_pos n) hu.1, lt_trans hu.2 (hd_lt_one n)⟩)
      have hEq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntNeg hnonneg
      rw [← hEq]
      congr 1
      rw [MeasureTheory.integral_neg,
        ← (hcompact (c n) (d n) (hc_pos n) (hc_lt_d n) (hd_lt_one n)).2]
      ring
    have hbound : ∀ n : ℕ,
        ∫⁻ u, g u ∂((volume : Measure ℝ).restrict (Set.Ioo (c n) (d n))) ≤
          ENNReal.ofReal (f a - f b) := by
      intro n
      rw [hlin_compact n]
      apply ENNReal.ofReal_le_ofReal
      have haS : a ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ha, le_trans (le_of_lt hab) hb⟩
      have hbS : b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans ha (le_of_lt hab), hb⟩
      have hcnS : c n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (hc_pos n),
          le_of_lt (lt_trans (hc_lt_d n) (hd_lt_one n))⟩
      have hdnS : d n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (lt_trans (hc_pos n) (hc_lt_d n)), le_of_lt (hd_lt_one n)⟩
      have h1 : f (c n) ≤ f a :=
        hf_antitone haS hcnS (le_of_lt (hc_gt_a n))
      have h2 : f b ≤ f (d n) :=
        hf_antitone hdnS hbS (le_of_lt (hd_lt_b n))
      linarith
    let s : Set ℝ := Set.Ioo a b
    let μ0 : Measure ℝ := (volume : Measure ℝ).restrict s
    have hmeasSet : MeasurableSet s := measurableSet_Ioo
    have hmono_sub : Monotone (fun u : s => r (u : ℝ)) := by
      intro x y hxy
      exact hmonoOn
        ⟨by linarith [ha, x.2.1], by linarith [x.2.2, hb]⟩
        ⟨by linarith [ha, y.2.1], by linarith [y.2.2, hb]⟩ hxy
    have hmeas_sub : Measurable (fun u : s => r (u : ℝ)) := hmono_sub.measurable
    have hAEr : AEMeasurable r μ0 :=
      aemeasurable_restrict_of_measurable_subtype hmeasSet hmeas_sub
    have hAEneg : AEMeasurable (fun u => -r u) μ0 := hAEr.neg
    have hAEg : AEMeasurable g μ0 := by
      simpa [g] using ENNReal.measurable_ofReal.comp_aemeasurable hAEneg
    let F : ℕ → ℝ → ENNReal :=
      fun n => (Set.Ioo (c n) (d n)).indicator g
    have hAE_F : ∀ n : ℕ, AEMeasurable (F n) μ0 := by
      intro n
      exact hAEg.indicator (s := Set.Ioo (c n) (d n)) measurableSet_Ioo
    have hmonoF_ae : ∀ᵐ x ∂μ0, Monotone (fun n : ℕ => F n x) := by
      refine Filter.Eventually.of_forall ?_
      intro x n m hnm
      by_cases hx : x ∈ Set.Ioo (c n) (d n)
      · have hx' : x ∈ Set.Ioo (c m) (d m) := hs_mono hnm hx
        simp [F, Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · simp [F, Set.indicator_of_notMem hx]
    have hMCT := MeasureTheory.lintegral_iSup' (μ := μ0) (f := F) hAE_F hmonoF_ae
    have hiSupF : (fun x : ℝ => ⨆ n : ℕ, F n x) = s.indicator g := by
      funext x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        have hxU : x ∈ ⋃ n : ℕ, Set.Ioo (c n) (d n) := by
          rwa [hUnion]
        rcases Set.mem_iUnion.mp hxU with ⟨n, hn⟩
        apply le_antisymm
        · apply iSup_le
          intro k
          by_cases hk : x ∈ Set.Ioo (c k) (d k)
          · simp [F, Set.indicator_of_mem hk]
          · simp [F, Set.indicator_of_notMem hk]
        · have hval : F n x = g x := by simp [F, Set.indicator_of_mem hn]
          rw [← hval]
          exact le_iSup (fun k : ℕ => F k x) n
      · rw [Set.indicator_of_notMem hx]
        have hzero : ∀ n : ℕ, F n x = 0 := by
          intro n
          have hxn : x ∉ Set.Ioo (c n) (d n) := by
            intro h
            exact hx (by
              dsimp [s]
              rw [← hUnion]
              exact Set.mem_iUnion.mpr ⟨n, h⟩)
          simp [F, Set.indicator_of_notMem hxn]
        simp [hzero]
    have hindicator_s : ∫⁻ x, s.indicator g x ∂μ0 = ∫⁻ x, g x ∂μ0 := by
      have h1 := MeasureTheory.lintegral_indicator (μ := μ0) hmeasSet g
      have hrest : μ0.restrict s = μ0 := by
        dsimp [μ0]
        rw [Measure.restrict_restrict hmeasSet, Set.inter_self]
      rw [hrest] at h1
      exact h1
    have hsub : ∀ n : ℕ, Set.Ioo (c n) (d n) ⊆ s := by
      intro n x hx
      exact ⟨lt_trans (hc_gt_a n) hx.1, lt_trans hx.2 (hd_lt_b n)⟩
    have hF_lin : ∀ n : ℕ,
        ∫⁻ x, F n x ∂μ0 =
          ∫⁻ x, g x ∂((volume : Measure ℝ).restrict (Set.Ioo (c n) (d n))) := by
      intro n
      have h1 := MeasureTheory.lintegral_indicator (μ := μ0)
        (s := Set.Ioo (c n) (d n)) measurableSet_Ioo g
      have hrest : μ0.restrict (Set.Ioo (c n) (d n)) =
          (volume : Measure ℝ).restrict (Set.Ioo (c n) (d n)) := by
        dsimp [μ0]
        rw [Measure.restrict_restrict measurableSet_Ioo]
        rw [Set.inter_comm, Set.inter_eq_right.mpr (hsub n)]
      rw [← hrest]
      dsimp [F]
      exact h1
    have hLin_eq : ∫⁻ x, g x ∂μ0 =
        ⨆ n : ℕ,
          ∫⁻ x, g x ∂((volume : Measure ℝ).restrict (Set.Ioo (c n) (d n))) := by
      calc
        ∫⁻ x, g x ∂μ0 = ∫⁻ x, s.indicator g x ∂μ0 := hindicator_s.symm
        _ = ∫⁻ x, (fun x : ℝ => ⨆ n : ℕ, F n x) x ∂μ0 := by rw [hiSupF]
        _ = ⨆ n : ℕ, ∫⁻ x, F n x ∂μ0 := hMCT
        _ = ⨆ n : ℕ,
              ∫⁻ x, g x ∂((volume : Measure ℝ).restrict (Set.Ioo (c n) (d n))) := by
            congr 1 with n
            exact hF_lin n
    have hLin_lt_top : ∫⁻ x, g x ∂μ0 < ⊤ := by
      rw [hLin_eq]
      exact lt_of_le_of_lt (iSup_le hbound) ENNReal.ofReal_lt_top
    have hAEstNeg : AEStronglyMeasurable (fun u => -r u) μ0 :=
      aestronglyMeasurable_iff_aemeasurable.mpr hAEneg
    have hnonneg_ae : 0 ≤ᶠ[ae μ0] (fun u => -r u) := by
      filter_upwards [MeasureTheory.ae_restrict_mem hmeasSet] with u hu
      dsimp [s] at hu
      exact neg_nonneg.mpr
        (hr_le_zero u ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩)
    have hLin_ne_top : ∫⁻ u, ENNReal.ofReal (-r u) ∂μ0 ≠ ⊤ := by
      simpa [g] using ne_of_lt hLin_lt_top
    have hIntNeg : Integrable (fun u => -r u) μ0 :=
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
        hAEstNeg hnonneg_ae).mp hLin_ne_top
    have hIntR : Integrable r μ0 := by
      convert MeasureTheory.Integrable.neg hIntNeg using 1
      funext u
      simp
    have hIntR_Ioo : IntegrableOn r (Set.Ioo a b) volume := by
      simpa [μ0, s] using hIntR
    have hInterval : IntervalIntegrable r volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hab)).mpr hIntR_Ioo
    have hcont_ab : ContinuousOn f (Set.Icc a b) := by
      refine hf_continuous.mono ?_
      intro x hx
      exact ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
    have hderiv_ab : ∀ x ∈ Set.Ioo a b,
        HasDerivWithinAt f (r x) (Set.Ioi x) x := by
      intro x hx
      exact hderiv x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
    have hFTC_ab : ∫ u in a..b, r u = f b - f a :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
        (le_of_lt hab) hcont_ab hderiv_ab hInterval
    have hEq : f b - f a =
        ∫ u, r u ∂((volume : Measure ℝ).restrict (Set.Ioo a b)) := by
      calc
        f b - f a = ∫ u in a..b, r u := hFTC_ab.symm
        _ = ∫ u in Set.Ioc a b, r u :=
          intervalIntegral.integral_of_le (le_of_lt hab)
        _ = ∫ u in Set.Ioo a b, r u :=
          MeasureTheory.integral_Ioc_eq_integral_Ioo
    exact ⟨hIntR, hEq⟩
  /- @proof-region region.target-node.session.445d7fce909df6a2 end -/

end Statlib.Imported

