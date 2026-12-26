import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem absolutely_continuous_eq_const_of_ae_deriv_zero_8ca744cd : ∀ (a b : ℝ) (hab : a ≤ b) (H : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval H a b)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), deriv H t = 0),
    ∀ y ∈ Set.Icc a b, H y = H a := by
  /- @proof-region region.target-node.session.a82ecdbb8f043634 begin -/
  intro a b hab H hAC hderiv y hy
  have hcont : ContinuousOn H (Set.Icc a b) := by
    simpa [Set.uIcc_of_le hab] using hAC.continuousOn
  have hIoo_subset : Set.Ioo a b ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hIntDeriv : ∀ z ∈ Set.Icc a b, IntervalIntegrable (deriv H) volume a z := by
    intro z hz
    have hsub : Set.uIcc a z ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hz.1, Set.uIcc_of_le hab]
      intro t ht
      exact ⟨ht.1, le_trans ht.2 hz.2⟩
    exact (hAC.mono hsub).intervalIntegrable_deriv
  rcases eq_or_lt_of_le hy.1 with h | hay
  · rw [h]
  ·
    have hIoo_sub : Set.Ioo a y ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩
    have hACy : AbsolutelyContinuousOnInterval H a y := by
      have hsub : Set.uIcc a y ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le (le_of_lt hay), Set.uIcc_of_le hab]
        intro t ht
        exact ⟨ht.1, le_trans ht.2 hy.2⟩
      exact hAC.mono hsub
    have hderiv_glob : ∀ᵐ t ∂volume, t ∈ Set.Ioo a b → deriv H t = 0 :=
      (ae_restrict_iff' measurableSet_Ioo).mp hderiv
    have hderiv_y : ∀ᵐ t ∂(volume.restrict (Set.Ioo a y)), deriv H t = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact hderiv_glob.mono (fun t ht hty => ht (hIoo_sub hty))
    have hdiff_y : ∀ᵐ t ∂(volume.restrict (Set.Ioo a y)), DifferentiableAt ℝ H t := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hACy.ae_differentiableAt] with t ht hty
      exact ht (by
        rw [Set.uIcc_of_le (le_of_lt hay)]
        exact Set.Ioo_subset_Icc_self hty)
    let μ : Measure ℝ := volume.restrict (Set.Ioo a y)
    let G : Set ℝ := {t | t ∈ Set.Ioo a y ∧ DifferentiableAt ℝ H t ∧ deriv H t = 0}
    have hG_ae : ∀ᵐ t ∂μ, t ∈ G := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hdiff_y, hderiv_y] with t ht hd hz
      exact ⟨ht, hd, hz⟩
    have hG_compl : μ Gᶜ = 0 := by
      change μ {t : ℝ | t ∉ G} = 0
      rw [← ae_iff]
      simpa using hG_ae
    have hbound : ∀ ε > 0, |H y - H a| ≤ ε * (y - a + 1) := by
      intro ε hε
      classical
      let f : ℝ → Set ℝ := fun x =>
        {r | 0 < r ∧ Metric.closedBall x r ⊆ Set.Ioo a y ∧
          ∀ z ∈ Metric.closedBall x r, |H z - H x| ≤ (ε / 2) * |z - x|}
      have hf : ∀ x ∈ G, ∀ δ > 0, (f x ∩ Set.Ioo 0 δ).Nonempty := by
        intro x hxG δ hδ
        rcases hxG with ⟨hxI, hdx, hderivx⟩
        have hha : HasDerivAt H 0 x := by
          simpa [hderivx] using hdx.hasDerivAt
        have hlittle : (fun z : ℝ => H z - H x) =o[nhds x] (fun z : ℝ => z - x) := by
          have hl := hasDerivAt_iff_isLittleO.mp hha
          simpa using hl
        have hev : ∀ᶠ z in nhds x, |H z - H x| ≤ (ε / 2) * |z - x| := by
          have hl := Asymptotics.IsLittleO.bound hlittle (c := ε / 2) (by positivity)
          simpa [Real.norm_eq_abs] using hl
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨η, hη, hηprop⟩
        have hxa : 0 < x - a := sub_pos.mpr hxI.1
        have hyx : 0 < y - x := sub_pos.mpr hxI.2
        let r : ℝ := min (min (η / 2) (δ / 2)) (min ((x - a) / 2) ((y - x) / 2))
        have hA : r ≤ min (η / 2) (δ / 2) := min_le_left _ _
        have hB : r ≤ min ((x - a) / 2) ((y - x) / 2) := min_le_right _ _
        have hr_eta : r ≤ η / 2 := le_trans hA (min_le_left _ _)
        have hr_delta : r ≤ δ / 2 := le_trans hA (min_le_right _ _)
        have hr_xa : r ≤ (x - a) / 2 := le_trans hB (min_le_left _ _)
        have hr_yx : r ≤ (y - x) / 2 := le_trans hB (min_le_right _ _)
        have hrpos : 0 < r := by
          dsimp [r]
          exact lt_min (lt_min (half_pos hη) (half_pos hδ))
            (lt_min (half_pos hxa) (half_pos hyx))
        refine ⟨r, ⟨⟨hrpos, ?_, ?_⟩, ⟨hrpos, by linarith⟩⟩⟩
        · intro z hz
          rw [Metric.mem_closedBall] at hz
          have hzabs : |z - x| ≤ r := by
            simpa [Real.dist_eq] using hz
          have hlt_xa : |z - x| < x - a := lt_of_le_of_lt hzabs (by linarith)
          have hlt_yx : |z - x| < y - x := lt_of_le_of_lt hzabs (by linarith)
          exact ⟨by linarith [(abs_lt.mp hlt_xa).1], by linarith [(abs_lt.mp hlt_yx).2]⟩
        · intro z hz
          have hz' : dist z x ≤ r := by
            simpa [Metric.mem_closedBall] using hz
          have hdist : dist z x < η := lt_of_le_of_lt hz' (by linarith)
          exact hηprop hdist
      obtain ⟨t, r, ht_count, ht_sub, hr_mem, hcover, hdisj⟩ :=
        Besicovitch.exists_disjoint_closedBall_covering_ae μ f G hf
          (fun _ : ℝ => 1) (fun _ _ => by norm_num)
      rcases (absolutelyContinuousOnInterval_iff H a y).mp hACy ε hε with
        ⟨δ, hδpos, hACδ⟩
      have hIoo_diff_union :
          μ (Set.Ioo a y \ ⋃ x ∈ t, Metric.closedBall x (r x)) = 0 := by
        have hsubset :
            Set.Ioo a y \ ⋃ x ∈ t, Metric.closedBall x (r x) ⊆
              Gᶜ ∪ (G \ ⋃ x ∈ t, Metric.closedBall x (r x)) := by
          intro z hz
          by_cases hzG : z ∈ G
          · exact Or.inr ⟨hzG, hz.2⟩
          · exact Or.inl hzG
        exact measure_mono_null hsubset (measure_union_null hG_compl hcover)
      obtain ⟨seq, hseq⟩ := Set.countable_iff_exists_subset_range.mp ht_count
      let FN : ℕ → Finset ℝ := fun N =>
        ((Finset.range N).filter (fun n => seq n ∈ t)).image seq
      let sN : ℕ → Set ℝ := fun N =>
        ⋃ x ∈ FN N, Metric.closedBall x (r x)
      have hsN_mono : Monotone sN := by
        intro N M hNM
        intro z hz
        simp only [sN, Set.mem_iUnion, exists_prop] at hz ⊢
        rcases hz with ⟨x, hx, hz⟩
        refine ⟨x, ?_, hz⟩
        have hx' := hx
        simp only [FN, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx' ⊢
        rcases hx' with ⟨n, ⟨hnN, hnT⟩, rfl⟩
        exact ⟨n, ⟨lt_of_lt_of_le hnN hNM, hnT⟩, rfl⟩
      have hsN_union : (⋃ N, sN N) = ⋃ x ∈ t, Metric.closedBall x (r x) := by
        ext z
        constructor
        · intro hz
          simp only [Set.mem_iUnion] at hz
          rcases hz with ⟨N, hz⟩
          simp only [sN, Set.mem_iUnion, exists_prop] at hz
          rcases hz with ⟨x, hx, hz⟩
          have hx' := hx
          simp only [FN, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx'
          rcases hx' with ⟨n, ⟨-, hnT⟩, rfl⟩
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨seq n, hnT, hz⟩
        · intro hz
          simp only [Set.mem_iUnion, exists_prop] at hz ⊢
          rcases hz with ⟨x, hxT, hz⟩
          rcases hseq hxT with ⟨n, hn⟩
          refine ⟨n + 1, ?_⟩
          simp only [sN, Set.mem_iUnion, exists_prop]
          refine ⟨x, ?_, hz⟩
          simp only [FN, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          exact ⟨n, ⟨Nat.lt_succ_self n, by simpa [hn] using hxT⟩, hn⟩
      let CN : ℕ → Set ℝ := fun N => Set.Ioo a y \ sN N
      have hCN_anti : Antitone CN := by
        intro N M hNM z hz
        exact ⟨hz.1, fun hzs => hz.2 (hsN_mono hNM hzs)⟩
      have hCN_inter : (⋂ N, CN N) = Set.Ioo a y \ ⋃ N, sN N := by
        ext z
        simp only [Set.mem_iInter, CN, Set.mem_diff, Set.mem_iUnion]
        constructor
        · intro hz
          exact ⟨(hz 0).1, fun h => h.elim fun N hN => (hz N).2 hN⟩
        · intro hz N
          exact ⟨hz.1, fun hzs => hz.2 ⟨N, hzs⟩⟩
      have hlimit0 : Filter.Tendsto (fun N => μ (CN N)) Filter.atTop (nhds 0) := by
        have hμinter : μ (⋂ N, CN N) = 0 := by
          rw [hCN_inter, hsN_union]
          exact hIoo_diff_union
        have hmeasN : ∀ N, NullMeasurableSet (CN N) μ := by
          intro N
          have hs_meas : MeasurableSet (sN N) := by
            simp only [sN, FN]
            measurability
          exact (measurableSet_Ioo.diff hs_meas).nullMeasurableSet
        have hfinite : ∃ N, μ (CN N) ≠ ⊤ := by
          refine ⟨0, ?_⟩
          have hle : μ (CN 0) ≤ μ (Set.Ioo a y) := MeasureTheory.measure_mono (Set.diff_subset)
          have htop : μ (Set.Ioo a y) < ⊤ := by
            simp [μ]
          exact ne_of_lt (lt_of_le_of_lt hle htop)
        have htend := MeasureTheory.tendsto_measure_iInter_atTop
          (s := CN) hmeasN hCN_anti hfinite
        simpa [hμinter] using htend
      have hmemIio : Set.Iio (ENNReal.ofReal δ) ∈ nhds (0 : ENNReal) := by
        refine Iio_mem_nhds ?_
        simpa [ENNReal.ofReal_pos] using hδpos
      have hevN : ∀ᶠ N in Filter.atTop, μ (CN N) < ENNReal.ofReal δ :=
        hlimit0.eventually hmemIio
      rcases Filter.eventually_atTop.mp hevN with ⟨N, hN⟩
      have hCN_bound : μ (CN N) < ENNReal.ofReal δ := hN N le_rfl
      have hy1 : 0 < y - a + 1 := by linarith
      let xs : List ℝ := (FN N).sort (fun x z : ℝ => x ≤ z)
      have hxs_mem : ∀ x ∈ xs, x ∈ t := by
        intro x hx
        have hxFN : x ∈ FN N := by
          rw [Finset.mem_sort] at hx
          exact hx
        simp only [FN, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hxFN
        rcases hxFN with ⟨n, ⟨ -, hnT⟩, rfl⟩
        exact hnT
      have hxs_pair : List.Pairwise (fun u v : ℝ => u ≤ v) xs := by
        simpa [xs] using Finset.sort_sorted (FN N) (fun u v : ℝ => u ≤ v)
      have hxs_nodup : xs.Nodup := by
        simpa [xs] using Finset.sort_nodup (FN N) (fun u v : ℝ => u ≤ v)
      have hrad_pos : ∀ x ∈ t, 0 < r x := by
        intro x hx
        exact (hr_mem x hx).1.1
      have hball_subset : ∀ x ∈ t, Metric.closedBall x (r x) ⊆ Set.Ioo a y := by
        intro x hx
        exact (hr_mem x hx).1.2.1
      have hball_bound : ∀ x ∈ t, ∀ z ∈ Metric.closedBall x (r x),
          |H z - H x| ≤ (ε / 2) * |z - x| := by
        intro x hx
        exact (hr_mem x hx).1.2.2
      have hendpoints_mem : ∀ x ∈ t,
          x - r x ∈ Set.Ioo a y ∧ x + r x ∈ Set.Ioo a y := by
        intro x hx
        have hxr : 0 < r x := hrad_pos x hx
        have hL : x - r x ∈ Metric.closedBall x (r x) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          have : |x - r x - x| = r x := by
            rw [show x - r x - x = -r x by ring, abs_neg, abs_of_pos hxr]
          rw [this]
        have hU : x + r x ∈ Metric.closedBall x (r x) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          have : |x + r x - x| = r x := by
            rw [show x + r x - x = r x by ring, abs_of_pos hxr]
          rw [this]
        exact ⟨hball_subset x hx hL, hball_subset x hx hU⟩
      have h_ordered : ∀ {x z : ℝ}, x ∈ t → z ∈ t → x < z →
          x + r x < z - r z := by
        intro x z hxT hzT hxz
        by_contra hnot
        have hle : z - r z ≤ x + r x := le_of_not_gt hnot
        have hxr := hrad_pos x hxT
        have hzr := hrad_pos z hzT
        let w : ℝ := max (x - r x) (z - r z)
        have hw_x : w ∈ Metric.closedBall x (r x) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          apply abs_le.mpr
          constructor
          · have : x - r x ≤ w := le_max_left _ _
            linarith
          · have h1 : x - r x ≤ x + r x := by linarith
            have h2 : z - r z ≤ x + r x := hle
            have : w ≤ x + r x := max_le h1 h2
            linarith
        have hw_z : w ∈ Metric.closedBall z (r z) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          apply abs_le.mpr
          constructor
          · have : z - r z ≤ w := le_max_right _ _
            linarith
          · have h1 : x - r x ≤ z + r z := by linarith
            have h2 : z - r z ≤ z + r z := by linarith
            have : w ≤ z + r z := max_le h1 h2
            linarith
        have hD : Disjoint (Metric.closedBall x (r x)) (Metric.closedBall z (r z)) :=
          hdisj hxT hzT (ne_of_lt hxz)
        exact (Set.disjoint_left.mp hD hw_x) hw_z
      have hIoo_to_Icc : Set.Ioo a y ⊆ Set.Icc a y := by
        intro z hz
        exact ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      let gapsOf (p : ℝ) (ys : List ℝ) : List (ℝ × ℝ) :=
        (p :: ys.map (fun z => z + r z)).zip (ys.map (fun z => z - r z) ++ [y])
      have hgaps_good : ∀ (ys : List ℝ) (p : ℝ),
          p ∈ Set.Icc a y →
          (∀ z ∈ ys, z ∈ t) →
          List.Pairwise (fun u v : ℝ => u ≤ v) ys →
          ys.Nodup →
          (∀ z ∈ ys, p ≤ z - r z) →
          (∀ q ∈ gapsOf p ys,
              q.1 ∈ Set.Icc a y ∧ q.2 ∈ Set.Icc a y ∧ q.1 ≤ q.2) ∧
          (∀ q ∈ gapsOf p ys, p ≤ q.1) ∧
          List.Pairwise (fun q₁ q₂ : ℝ × ℝ => q₁.2 ≤ q₂.1) (gapsOf p ys) ∧
          ((gapsOf p ys).map (fun q : ℝ × ℝ => q.2 - q.1)).sum =
            y - p - (ys.map (fun z => 2 * r z)).sum := by
        intro ys
        induction ys with
        | nil =>
          intro p hpIcc hmem hpair hnodup hple
          have hyIcc : y ∈ Set.Icc a y := ⟨le_of_lt hay, le_rfl⟩
          have hnil : gapsOf p [] = [(p, y)] := by simp [gapsOf]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro q hq
            rw [hnil] at hq
            simp only [List.mem_singleton] at hq
            rcases hq with rfl
            exact ⟨hpIcc, hyIcc, hpIcc.2⟩
          · intro q hq
            rw [hnil] at hq
            simp only [List.mem_singleton] at hq
            rcases hq with rfl
            exact le_rfl
          · rw [hnil]
            simp
          · rw [hnil]
            simp
        | cons x rest ih =>
          intro p hpIcc hmem hpair hnodup hple
          have hmemx : x ∈ t := hmem x (by simp)
          have hple_head : p ≤ x - r x := hple x (by simp)
          have htail_mem : ∀ z ∈ rest, z ∈ t := by
            intro z hz
            exact hmem z (by simp [hz])
          have hpair' := List.pairwise_cons.mp hpair
          rcases hpair' with ⟨hx_rest_le, hrest_pair⟩
          have hnodup' := List.nodup_cons.mp hnodup
          rcases hnodup' with ⟨hx_notin, hrest_nodup⟩
          have hp'Icc : x + r x ∈ Set.Icc a y :=
            hIoo_to_Icc (hendpoints_mem x hmemx).2
          have htail_ple : ∀ z ∈ rest, x + r x ≤ z - r z := by
            intro z hz
            have hxz : x < z := lt_of_le_of_ne (hx_rest_le z hz)
              (fun h => hx_notin (by simpa [h] using hz))
            exact le_of_lt (h_ordered hmemx (htail_mem z hz) hxz)
          have ih' := ih (x + r x) hp'Icc htail_mem hrest_pair hrest_nodup htail_ple
          have hcons : gapsOf p (x :: rest) =
              (p, x - r x) :: gapsOf (x + r x) rest := by simp [gapsOf]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro q hq
            rw [hcons] at hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hqtail
            · exact ⟨hpIcc, hIoo_to_Icc (hendpoints_mem x hmemx).1, hple_head⟩
            · exact ih'.1 q hqtail
          · intro q hq
            rw [hcons] at hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hqtail
            · exact le_rfl
            · have hpq := ih'.2.1 q hqtail
              have hxr := hrad_pos x hmemx
              linarith [hple_head]
          · rw [hcons]
            apply List.pairwise_cons.mpr
            refine ⟨?_, ih'.2.2.1⟩
            intro q hqtail
            have hpq := ih'.2.1 q hqtail
            have hxr := hrad_pos x hmemx
            linarith
          · rw [hcons]
            simp only [List.map_cons, List.sum_cons]
            have hsumtail := ih'.2.2.2
            rw [hsumtail]
            ring
      have hple_xs : ∀ z ∈ xs, a ≤ z - r z := by
        intro z hz
        exact le_of_lt (hendpoints_mem z (hxs_mem z hz)).1.1
      have hgaps := hgaps_good xs a ⟨le_rfl, le_of_lt hay⟩ hxs_mem hxs_pair hxs_nodup hple_xs
      let gaps : List (ℝ × ℝ) := gapsOf a xs
      let m : ℕ := gaps.length
      let I : ℕ → ℝ × ℝ := fun i => gaps.getD i (a, a)
      have hsum_range_gaps : ∀ (l : List (ℝ × ℝ)) (g : (ℝ × ℝ) → ℝ),
          (∑ i ∈ Finset.range l.length, g (l.getD i (a, a))) = (l.map g).sum := by
        intro l
        induction l with
        | nil =>
          intro g
          simp
        | cons q qs ih =>
          intro g
          rw [List.length_cons, Finset.sum_range_succ']
          simp
          change (∑ x ∈ Finset.range qs.length, g (qs.getD x (a, a))) + g q =
            g q + (List.map g qs).sum
          rw [ih g]
          ring
      have hE : (m, I) ∈ AbsolutelyContinuousOnInterval.disjWithin a y := by
        simp only [AbsolutelyContinuousOnInterval.disjWithin]
        constructor
        · intro i hi
          have hi' : i < gaps.length := by simpa [m] using Finset.mem_range.mp hi
          have hI : I i = gaps[i] := by
            dsimp [I]
            exact List.getD_eq_getElem gaps (a, a) hi'
          have hq : gaps[i] ∈ gaps := List.getElem_mem hi'
          have hgood := hgaps.1 (gaps[i]) hq
          rw [Set.uIcc_of_le (le_of_lt hay)]
          change (I i).1 ∈ Set.Icc a y ∧ (I i).2 ∈ Set.Icc a y
          rw [hI]
          exact ⟨hgood.1, hgood.2.1⟩
        · intro i hi j hj hij
          have hi' : i < gaps.length := by simpa [m] using Finset.mem_range.mp hi
          have hj' : j < gaps.length := by simpa [m] using Finset.mem_range.mp hj
          let fi : Fin gaps.length := ⟨i, hi'⟩
          let fj : Fin gaps.length := ⟨j, hj'⟩
          have hIi : I i = gaps.get fi := by
            dsimp [I, fi]
            exact List.getD_eq_get gaps (a, a) ⟨i, hi'⟩
          have hIj : I j = gaps.get fj := by
            dsimp [I, fj]
            exact List.getD_eq_get gaps (a, a) ⟨j, hj'⟩
          have hgi : gaps.get fi ∈ gaps := by
            change gaps[i] ∈ gaps
            exact List.getElem_mem hi'
          have hgj : gaps.get fj ∈ gaps := by
            change gaps[j] ∈ gaps
            exact List.getElem_mem hj'
          have hsep := (List.pairwise_iff_get.mp hgaps.2.2.1)
          have hgi_le := (hgaps.1 (gaps.get fi) hgi).2.2
          have hgj_le := (hgaps.1 (gaps.get fj) hgj).2.2
          rcases lt_or_gt_of_ne hij with hijlt | hjilt
          · have hle : (gaps.get fi).2 ≤ (gaps.get fj).1 := hsep fi fj hijlt
            dsimp only [Function.onFun]
            change Disjoint (Set.uIoc (I i).1 (I i).2) (Set.uIoc (I j).1 (I j).2)
            rw [hIi, hIj, Set.uIoc_of_le hgi_le, Set.uIoc_of_le hgj_le]
            rw [Set.disjoint_left]
            intro x hx₁ hx₂
            linarith [hx₁.2, hx₂.1]
          · have hle : (gaps.get fj).2 ≤ (gaps.get fi).1 := hsep fj fi hjilt
            dsimp only [Function.onFun]
            change Disjoint (Set.uIoc (I i).1 (I i).2) (Set.uIoc (I j).1 (I j).2)
            rw [hIi, hIj, Set.uIoc_of_le hgi_le, Set.uIoc_of_le hgj_le]
            rw [Set.disjoint_left]
            intro x hx₁ hx₂
            linarith [hx₂.2, hx₁.1]
      let selLen : ℝ := (xs.map (fun x => 2 * r x)).sum
      have hFN_sub_t : ∀ x ∈ FN N, x ∈ t := by
        intro x hx
        simp only [FN, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
        rcases hx with ⟨n, ⟨-, hnT⟩, rfl⟩
        exact hnT
      have hxs_perm : xs.Perm (FN N).toList := by
        simpa [xs] using Finset.sort_perm_toList (FN N) (fun u v : ℝ => u ≤ v)
      have hsel_fin : (∑ x ∈ FN N, 2 * r x) = selLen := by
        dsimp [selLen]
        have hperm_sum := hxs_perm.map (fun x : ℝ => 2 * r x)
        have hsum_eq := List.Perm.sum_eq hperm_sum
        rw [Finset.sum_eq_multiset_sum]
        simpa using hsum_eq.symm
      have hμ_sN : μ (sN N) = ENNReal.ofReal selLen := by
        have hdisjFN : (↑(FN N) : Set ℝ).PairwiseDisjoint
            (fun x => Metric.closedBall x (r x)) := by
          intro x hx z hz hxz
          exact hdisj (hFN_sub_t x hx) (hFN_sub_t z hz) hxz
        have hmeasFN : ∀ x ∈ FN N, MeasurableSet (Metric.closedBall x (r x)) := by
          intro x hx
          exact Metric.isClosed_closedBall.measurableSet
        calc μ (sN N) = ∑ x ∈ FN N, μ (Metric.closedBall x (r x)) := by
              change μ (⋃ x ∈ FN N, Metric.closedBall x (r x)) = _
              rw [MeasureTheory.measure_biUnion_finset hdisjFN hmeasFN]
          _ = ∑ x ∈ FN N, ENNReal.ofReal (2 * r x) := by
              apply Finset.sum_congr rfl
              intro x hx
              have hxT := hFN_sub_t x hx
              have hsub := hball_subset x hxT
              have hinter : Metric.closedBall x (r x) ∩ Set.Ioo a y =
                  Metric.closedBall x (r x) := by
                ext z
                constructor
                · intro hz; exact hz.1
                · intro hz; exact ⟨hz, hsub hz⟩
              calc μ (Metric.closedBall x (r x))
                  = volume (Metric.closedBall x (r x) ∩ Set.Ioo a y) := by
                    dsimp only [μ]
                    rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
                _ = volume (Metric.closedBall x (r x)) := by rw [hinter]
                _ = ENNReal.ofReal (2 * r x) := Real.volume_closedBall x (r x)
          _ = ENNReal.ofReal (∑ x ∈ FN N, 2 * r x) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro x hx
              have hxr := hrad_pos x (hFN_sub_t x hx)
              linarith
          _ = ENNReal.ofReal selLen := by rw [hsel_fin]
      have hμ_Ioo : μ (Set.Ioo a y) = ENNReal.ofReal (y - a) := by
        simp [μ, Real.volume_Ioo]
      have hsN_sub_Ioo : sN N ⊆ Set.Ioo a y := by
        intro z hz
        simp only [sN, Set.mem_iUnion, exists_prop] at hz
        rcases hz with ⟨x, hx, hzball⟩
        exact hball_subset x (hFN_sub_t x hx) hzball
      have hsN_meas : MeasurableSet (sN N) := by
        change MeasurableSet (⋃ x ∈ FN N, Metric.closedBall x (r x))
        exact Finset.measurableSet_biUnion (FN N)
          (fun x _ => Metric.isClosed_closedBall.measurableSet)
      have hCN_meas : MeasurableSet (CN N) :=
        measurableSet_Ioo.diff hsN_meas
      have hIoo_eq_union : sN N ∪ CN N = Set.Ioo a y := by
        ext z
        constructor
        · intro hz
          rcases hz with hzs | hzc
          · exact hsN_sub_Ioo hzs
          · exact hzc.1
        · intro hz
          by_cases hzs : z ∈ sN N
          · exact Or.inl hzs
          · exact Or.inr ⟨hz, hzs⟩
      have hdisj_sN_CN : Disjoint (sN N) (CN N) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        exact hz2.2 hz1
      have hmeasure_add : μ (Set.Ioo a y) = μ (sN N) + μ (CN N) := by
        rw [← hIoo_eq_union]
        exact MeasureTheory.measure_union hdisj_sN_CN hCN_meas
      have hreal_eq : y - a = selLen + (μ (CN N)).toReal := by
        have h := congrArg ENNReal.toReal hmeasure_add
        rw [hμ_Ioo, hμ_sN] at h
        have hsel_nonneg : 0 ≤ selLen := by
          apply List.sum_nonneg
          intro x hx
          rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          have hxr := hrad_pos z (hxs_mem z hz)
          linarith
        have hya_nonneg : 0 ≤ y - a := le_of_lt (sub_pos.mpr hay)
        have hsel_ne_top : ENNReal.ofReal selLen ≠ ⊤ := ENNReal.ofReal_ne_top
        have hCN_ne_top : μ (CN N) ≠ ⊤ := by
          exact ne_of_lt (lt_of_lt_of_le hCN_bound (le_top : ENNReal.ofReal δ ≤ ⊤))
        rw [ENNReal.toReal_ofReal hya_nonneg, ENNReal.toReal_add hsel_ne_top hCN_ne_top,
          ENNReal.toReal_ofReal hsel_nonneg] at h
        exact h
      have hcomp_toReal_lt : (μ (CN N)).toReal < δ := by
        have hCN_ne_top : μ (CN N) ≠ ⊤ :=
          ne_of_lt (lt_of_lt_of_le hCN_bound (le_top : ENNReal.ofReal δ ≤ ⊤))
        have hδ_ne_top : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
        have := (ENNReal.toReal_lt_toReal hCN_ne_top hδ_ne_top).mpr hCN_bound
        simpa [ENNReal.toReal_ofReal (le_of_lt hδpos)] using this
      have hgap_len_lt :
          ((gaps.map (fun q : ℝ × ℝ => q.2 - q.1)).sum) < δ := by
        have hsum := hgaps.2.2.2
        have hy_eq : y - a - selLen = (μ (CN N)).toReal := by linarith
        linarith
      have hgap_dist_sum :
          (∑ i ∈ Finset.range m, dist (I i).1 (I i).2) =
            (gaps.map (fun q : ℝ × ℝ => q.2 - q.1)).sum := by
        have hdistlist : ∀ l : List (ℝ × ℝ),
            (∀ q ∈ l, q.1 ≤ q.2) →
            (l.map (fun q : ℝ × ℝ => dist q.1 q.2)).sum =
              (l.map (fun q : ℝ × ℝ => q.2 - q.1)).sum := by
          intro l
          induction l with
          | nil =>
            intro hle
            simp
          | cons q qs ih =>
            intro hle
            have hqle := hle q (by simp)
            have hqsle : ∀ z ∈ qs, z.1 ≤ z.2 := by
              intro z hz
              exact hle z (by simp [hz])
            simp only [List.map_cons, List.sum_cons]
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hqle)]
            have hneg : -(q.1 - q.2) = q.2 - q.1 := by ring
            rw [hneg, ih hqsle]
        have h1 := hsum_range_gaps gaps (fun q : ℝ × ℝ => dist q.1 q.2)
        have h2 := hdistlist gaps (fun q hq => (hgaps.1 q hq).2.2)
        simpa [m, I] using h1.trans h2
      have hlen_ac : (∑ i ∈ Finset.range m, dist (I i).1 (I i).2) < δ := by
        simpa [hgap_dist_sum] using hgap_len_lt
      have hgap_osc_lt :
          (∑ i ∈ Finset.range m, dist (H (I i).1) (H (I i).2)) < ε :=
        hACδ (m, I) hE hlen_ac
      have hgap_osc_list :
          (gaps.map (fun q : ℝ × ℝ => dist (H q.1) (H q.2))).sum < ε := by
        have h1 := hsum_range_gaps gaps (fun q : ℝ × ℝ => dist (H q.1) (H q.2))
        have h1' : (∑ i ∈ Finset.range m, dist (H (I i).1) (H (I i).2)) =
            (gaps.map (fun q : ℝ × ℝ => dist (H q.1) (H q.2))).sum := by
          simpa [m, I] using h1
        simpa [h1'] using hgap_osc_lt
      have hsel_one : ∀ x ∈ t,
          dist (H (x + r x)) (H (x - r x)) ≤ ε * (2 * r x) := by
        intro x hxT
        have hxr := hrad_pos x hxT
        have hLmem : x - r x ∈ Metric.closedBall x (r x) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          have : |x - r x - x| = r x := by
            rw [show x - r x - x = -r x by ring, abs_neg, abs_of_pos hxr]
          rw [this]
        have hUmem : x + r x ∈ Metric.closedBall x (r x) := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          have : |x + r x - x| = r x := by
            rw [show x + r x - x = r x by ring, abs_of_pos hxr]
          rw [this]
        have hLabs : |x - r x - x| = r x := by
          rw [show x - r x - x = -r x by ring, abs_neg, abs_of_pos hxr]
        have hUabs : |x + r x - x| = r x := by
          rw [show x + r x - x = r x by ring, abs_of_pos hxr]
        have hbL : |H (x - r x) - H x| ≤ (ε / 2) * r x := by
          simpa [hLabs, abs_of_pos hxr] using hball_bound x hxT (x - r x) hLmem
        have hbU : |H (x + r x) - H x| ≤ (ε / 2) * r x := by
          simpa [hUabs, abs_of_pos hxr] using hball_bound x hxT (x + r x) hUmem
        have hbLd : dist (H (x - r x)) (H x) ≤ (ε / 2) * r x := by
          simpa [Real.dist_eq] using hbL
        have hbUd : dist (H (x + r x)) (H x) ≤ (ε / 2) * r x := by
          simpa [Real.dist_eq] using hbU
        calc dist (H (x + r x)) (H (x - r x))
            ≤ dist (H (x + r x)) (H x) + dist (H x) (H (x - r x)) :=
              dist_triangle _ _ _
          _ = dist (H (x + r x)) (H x) + dist (H (x - r x)) (H x) := by
              rw [dist_comm (H x) (H (x - r x))]
          _ ≤ (ε / 2) * r x + (ε / 2) * r x := add_le_add hbUd hbLd
          _ = ε * r x := by ring
          _ ≤ ε * (2 * r x) := by nlinarith [hε, hxr]
      have hsel_osc_le :
          (xs.map (fun x => dist (H (x + r x)) (H (x - r x)))).sum ≤ ε * selLen := by
        have hgen : ∀ ys : List ℝ, (∀ x ∈ ys, x ∈ t) →
            (ys.map (fun x => dist (H (x + r x)) (H (x - r x)))).sum ≤
              ε * (ys.map (fun x => 2 * r x)).sum := by
          intro ys
          induction ys with
          | nil =>
            intro hmem
            simp
          | cons x rest ih =>
            intro hmem
            have hxT := hmem x (by simp)
            have hrest_mem : ∀ z ∈ rest, z ∈ t := by
              intro z hz
              exact hmem z (by simp [hz])
            have hxbound := hsel_one x hxT
            have hrest := ih hrest_mem
            simp only [List.map_cons, List.sum_cons]
            have hmul : ε * ((2 * r x) + (rest.map (fun z => 2 * r z)).sum) =
                ε * (2 * r x) + ε * (rest.map (fun z => 2 * r z)).sum := by ring
            rw [hmul]
            linarith
        simpa [selLen] using hgen xs hxs_mem
      have hchain : ∀ (ys : List ℝ) (p : ℝ),
          dist (H y) (H p) ≤
            ((gapsOf p ys).map (fun q : ℝ × ℝ => dist (H q.1) (H q.2))).sum +
            (ys.map (fun x => dist (H (x + r x)) (H (x - r x)))).sum := by
        intro ys
        induction ys with
        | nil =>
          intro p
          simp [gapsOf, dist_comm]
        | cons x rest ih =>
          intro p
          have htri : dist (H y) (H p) ≤
              dist (H y) (H (x + r x)) + dist (H (x + r x)) (H (x - r x)) +
                dist (H (x - r x)) (H p) := by
            have h1 := dist_triangle (H y) (H (x + r x)) (H p)
            have h2 := dist_triangle (H (x + r x)) (H (x - r x)) (H p)
            linarith
          have htail := ih (x + r x)
          have hcons : gapsOf p (x :: rest) =
              (p, x - r x) :: gapsOf (x + r x) rest := by simp [gapsOf]
          rw [hcons]
          simp only [List.map_cons, List.sum_cons]
          rw [dist_comm (H p) (H (x - r x))]
          linarith
      have hgap_len_nonneg : 0 ≤ (gaps.map (fun q : ℝ × ℝ => q.2 - q.1)).sum := by
        apply List.sum_nonneg
        intro z hz
        rcases List.mem_map.mp hz with ⟨q, hq, rfl⟩
        exact sub_nonneg.mpr (hgaps.1 q hq).2.2
      have hsel_le : selLen ≤ y - a := by
        have hsum := hgaps.2.2.2
        linarith
      have hmain := hchain xs a
      have hmain' : dist (H y) (H a) < ε + ε * selLen := by
        have hgap_list_eq :
            (gapsOf a xs) = gaps := rfl
        have hg := hgap_osc_list
        have hs := hsel_osc_le
        have hsum_lt : ((gapsOf a xs).map (fun q : ℝ × ℝ => dist (H q.1) (H q.2))).sum +
            (xs.map (fun x => dist (H (x + r x)) (H (x - r x)))).sum <
            ε + ε * selLen := by
          rw [hgap_list_eq]
          exact add_lt_add_of_lt_of_le hg hs
        exact lt_of_le_of_lt hmain hsum_lt
      have hfin : ε + ε * selLen ≤ ε * (y - a + 1) := by
        nlinarith [hε, hsel_le]
      have hdist_bound : dist (H y) (H a) ≤ ε * (y - a + 1) :=
        le_of_lt (lt_of_lt_of_le hmain' hfin)
      simpa [Real.dist_eq] using hdist_bound
    have habs : |H y - H a| = 0 := by
      by_contra hne
      have hpos : 0 < |H y - H a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      let ε := |H y - H a| / (2 * (y - a + 1))
      have hy_pos : 0 < y - a + 1 := by linarith
      have hε : 0 < ε := by positivity
      have hb := hbound ε hε
      have hεval : ε * (y - a + 1) = |H y - H a| / 2 := by
        dsimp [ε]
        field_simp [hy_pos.ne']
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  /- @proof-region region.target-node.session.a82ecdbb8f043634 end -/

end Statlib.Imported

