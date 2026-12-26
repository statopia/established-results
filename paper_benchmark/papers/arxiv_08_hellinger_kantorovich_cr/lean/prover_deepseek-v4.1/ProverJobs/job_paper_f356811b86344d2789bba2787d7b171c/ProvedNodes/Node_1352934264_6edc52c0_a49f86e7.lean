import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2524273246_75ae156d_b77d84ea

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem absolutely_continuous_constant_of_ae_deriv_zero_6edc52c0 : ∀ (h : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval h a b)
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), HasDerivAt h 0 x),
    h b = h a := by
  /- @proof-region region.target-node.session.82bb8710312dcd90 begin -/
  intro h a b hab hac hderiv
  by_cases heq : a = b
  · subst b
    rfl
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hcont : ContinuousOn h (Set.uIcc a b) := hac.continuousOn
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    have hcontIcc : ContinuousOn h (Set.Icc a b) := by simpa [huIcc] using hcont
    have hdiff_ae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIcc a b → DifferentiableAt ℝ h x :=
      hac.ae_differentiableAt
    have hIoo_subset_Icc : Set.Ioo a b ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self
    have hbound : ∀ η > 0, |h b - h a| < 2 * η := by
      intro η hη
      classical
      let ε := η / (b - a)
      have hε : 0 < ε := div_pos hη (sub_pos.mpr hlt)
      obtain ⟨δ0, hδ0pos, hδ0⟩ :=
        (absolutelyContinuousOnInterval_iff h a b).mp hac η hη
      let δ := min δ0 ((b - a) / 2)
      have hδpos : 0 < δ := lt_min hδ0pos (half_pos (sub_pos.mpr hlt))
      have hδlt : δ < b - a := by
        have hb : 0 < b - a := sub_pos.mpr hlt
        have hle : δ ≤ (b - a) / 2 := min_le_right _ _
        linarith
      have hδle : δ ≤ δ0 := min_le_left _ _
      let E : Set ℝ := {x | x ∈ Set.Ioo a b ∧ HasDerivAt h 0 x}
      have hEsub : ∀ x ∈ E, x ∈ Set.Ioo a b := fun x hx => hx.1
      have hE_meas : (volume : Measure ℝ) (Set.Ioo a b \ E) = 0 := by
        have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b → HasDerivAt h 0 x :=
          (ae_restrict_iff' measurableSet_Ioo).mp hderiv
        have hzero := ae_iff.mp hae
        have hset : {x : ℝ | ¬ (x ∈ Set.Ioo a b → HasDerivAt h 0 x)} =
            Set.Ioo a b \ E := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_diff, E]
          tauto
        rw [← hset]
        exact hzero
      have hlocal : ∀ x ∈ E,
          ∃ R0 : ℝ, 0 < R0 ∧ ∀ y : ℝ, |y - x| < R0 → |h y - h x| ≤ ε * |y - x| := by
        intro x hx
        have htend : Tendsto (fun y : ℝ => |y - x|⁻¹ * |h y - h x|) (𝓝 x) (𝓝 0) := by
          have h := hasDerivAt_iff_tendsto.mp hx.2
          simpa using h
        have hev : ∀ᶠ y in 𝓝 x, |y - x|⁻¹ * |h y - h x| < ε := by
          have h := (Metric.tendsto_nhds.mp htend) ε hε
          simpa [Real.dist_eq, abs_mul, abs_inv] using h
        rw [Metric.eventually_nhds_iff] at hev
        obtain ⟨r, hrpos, hr⟩ := hev
        refine ⟨r, hrpos, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · subst y
          simp
        · have hdist : |y - x|⁻¹ * |h y - h x| < ε :=
            hr (by simpa [Real.dist_eq] using hy)
          have hypos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
          have hmul := mul_lt_mul_of_pos_right hdist hypos
          have hcalc : |y - x|⁻¹ * |h y - h x| * |y - x| = |h y - h x| := by
            field_simp [ne_of_gt hypos]
          have : |h y - h x| < ε * |y - x| := by simpa [hcalc] using hmul
          exact le_of_lt this
      let R : ℝ → ℝ := fun x => if hx : x ∈ E then Classical.choose (hlocal x hx) else 1
      have hRspec : ∀ x (hx : x ∈ E),
          0 < R x ∧ ∀ y : ℝ, |y - x| < R x → |h y - h x| ≤ ε * |y - x| := by
        intro x hx
        simpa only [R, dif_pos hx] using Classical.choose_spec (hlocal x hx)
      obtain ⟨n, x, u, v, hxu, hRuv, horder, hlen⟩ :=
        ordered_disjoint_interval_cover_from_full_75ae156d a b δ hlt hδpos E hEsub hE_meas R
          (fun x hx => (hRspec x hx).1)
      have hsel_each : ∀ i : Fin n, |h (v i) - h (u i)| ≤ ε * (v i - u i) := by
        intro i
        have hxE : x i ∈ E := (hxu i).1
        have hux : u i < x i := (hxu i).2.2.1
        have hxv : x i < v i := (hxu i).2.2.2.1
        have hbound := (hRspec (x i) hxE).2
        have hu_abs : |u i - x i| = x i - u i := by
          rw [abs_of_neg (by linarith)]
          ring
        have hv_abs : |v i - x i| = v i - x i := by
          rw [abs_of_pos (by linarith)]
        have hbu : |h (u i) - h (x i)| ≤ ε * (x i - u i) := by
          have hd : |u i - x i| < R (x i) := by
            rw [hu_abs]
            exact (hRuv i).1
          simpa [hu_abs] using hbound (u i) hd
        have hbv : |h (v i) - h (x i)| ≤ ε * (v i - x i) := by
          have hd : |v i - x i| < R (x i) := by
            rw [hv_abs]
            exact (hRuv i).2
          simpa [hv_abs] using hbound (v i) hd
        calc
          |h (v i) - h (u i)| = |(h (v i) - h (x i)) + (h (x i) - h (u i))| := by
            congr 1
            ring
          _ ≤ |h (v i) - h (x i)| + |h (x i) - h (u i)| := abs_add_le _ _
          _ = |h (v i) - h (x i)| + |h (u i) - h (x i)| := by
            rw [abs_sub_comm (h (x i)) (h (u i))]
          _ ≤ ε * (v i - x i) + ε * (x i - u i) := add_le_add hbv hbu
          _ = ε * (v i - u i) := by ring
      have hn : 0 < n := by
        by_contra hnot
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
        subst n
        simp at hlen
        linarith
      let uf : ℕ → ℝ := fun k => if hk : k < n then u ⟨k, hk⟩ else 0
      let vf : ℕ → ℝ := fun k => if hk : k < n then v ⟨k, hk⟩ else 0
      let gapL : ℕ → ℝ := fun k => if hk : k = 0 then a else vf (k - 1)
      let gapR : ℕ → ℝ := fun k => if hk : k < n then uf k else b
      let gapI : ℕ → ℝ × ℝ := fun k => if hk : k < n + 1 then (gapL k, gapR k) else (0, 0)
      have hgL_le_gR : ∀ k, k < n + 1 → gapL k ≤ gapR k := by
        intro k hk
        by_cases hk0 : k = 0
        · subst k
          have h := (hxu ⟨0, hn⟩).2.1
          simpa [gapL, gapR, uf, hn] using h
        · have hk1 : k - 1 < n := by omega
          by_cases hkn : k < n
          · have hord := horder ⟨k - 1, hk1⟩ ⟨k, hkn⟩ (show k - 1 < k by omega)
            simpa [gapL, gapR, uf, vf, hk0, hkn, hk1] using le_of_lt hord
          · have hknEq : k = n := by omega
            subst k
            have hlast := (hxu ⟨n - 1, by omega⟩).2.2.2.2
            simpa [gapL, gapR, vf, Nat.ne_of_gt hn, hn] using hlast
      have ha_le_gL : ∀ k, k < n + 1 → a ≤ gapL k := by
        intro k hk
        by_cases hk0 : k = 0
        · subst k
          simp [gapL]
        · have hk1 : k - 1 < n := by omega
          have hu := (hxu ⟨k - 1, hk1⟩).2.1
          have hux := (hxu ⟨k - 1, hk1⟩).2.2.1
          have hxv := (hxu ⟨k - 1, hk1⟩).2.2.2.1
          have hv := (hxu ⟨k - 1, hk1⟩).2.2.2.1
          have hv' : u ⟨k - 1, hk1⟩ < v ⟨k - 1, hk1⟩ := by linarith
          have hg : gapL k = v ⟨k - 1, hk1⟩ := by
            simp [gapL, vf, hk0, hk1]
          rw [hg]
          linarith
      have hgR_le_b : ∀ k, k < n + 1 → gapR k ≤ b := by
        intro k hk
        by_cases hkn : k < n
        · have h1 := (hxu ⟨k, hkn⟩).2.1
          have h2 := (hxu ⟨k, hkn⟩).2.2.1
          have h3 := (hxu ⟨k, hkn⟩).2.2.2.1
          have h4 := (hxu ⟨k, hkn⟩).2.2.2.2
          have hu : gapR k = u ⟨k, hkn⟩ := by simp [gapR, uf, hkn]
          rw [hu]
          linarith
        · have hknEq : k = n := by omega
          subst k
          simp [gapR]
      have hgap_disj_ordered : ∀ i j, i < n + 1 → j < n + 1 → i < j →
          Disjoint (Set.uIoc (gapL i) (gapR i)) (Set.uIoc (gapL j) (gapR j)) := by
        intro i j hi hj hij
        have hin : i < n := by omega
        have hj0 : j ≠ 0 := by omega
        have hjm1 : j - 1 < n := by omega
        have huiv : u ⟨i, hin⟩ < v ⟨i, hin⟩ := by
          have h1 := (hxu ⟨i, hin⟩).2.2.1
          have h2 := (hxu ⟨i, hin⟩).2.2.2.1
          linarith
        have hltuv : u ⟨i, hin⟩ < v ⟨j - 1, hjm1⟩ := by
          by_cases heq : i = j - 1
          · subst i
            simpa using huiv
          · have hilt : i < j - 1 := by omega
            have hord := horder ⟨i, hin⟩ ⟨j - 1, hjm1⟩ (show i < j - 1 by exact hilt)
            have h1 := (hxu ⟨j - 1, hjm1⟩).2.2.1
            have h2 := (hxu ⟨j - 1, hjm1⟩).2.2.2.1
            linarith
        have hle : gapR i ≤ gapL j := by
          have hgapR : gapR i = u ⟨i, hin⟩ := by simp [gapR, uf, hin]
          have hgapL : gapL j = v ⟨j - 1, hjm1⟩ := by simp [gapL, vf, hj0, hjm1]
          rw [hgapR, hgapL]
          exact le_of_lt hltuv
        have hLiRi := hgL_le_gR i hi
        have hLjRj := hgL_le_gR j hj
        rw [Set.uIoc_of_le hLiRi, Set.uIoc_of_le hLjRj]
        exact Set.Ioc_disjoint_Ioc_of_le hle
      have hgap_mem : (n + 1, gapI) ∈ AbsolutelyContinuousOnInterval.disjWithin a b := by
        unfold AbsolutelyContinuousOnInterval.disjWithin
        constructor
        · intro i hi
          have hi' : i < n + 1 := Finset.mem_range.mp hi
          change (gapI i).1 ∈ Set.uIcc a b ∧ (gapI i).2 ∈ Set.uIcc a b
          rw [show gapI i = (gapL i, gapR i) by exact dif_pos hi']
          constructor
          · rw [huIcc]
            exact ⟨ha_le_gL i hi', le_trans (hgL_le_gR i hi') (hgR_le_b i hi')⟩
          · rw [huIcc]
            exact ⟨le_trans (ha_le_gL i hi') (hgL_le_gR i hi'), hgR_le_b i hi'⟩
        · intro i hi j hj hij
          have hi' : i < n + 1 := Finset.mem_range.mp hi
          have hj' : j < n + 1 := Finset.mem_range.mp hj
          change Disjoint (Set.uIoc (gapI i).1 (gapI i).2)
            (Set.uIoc (gapI j).1 (gapI j).2)
          rw [show gapI i = (gapL i, gapR i) by exact dif_pos hi',
            show gapI j = (gapL j, gapR j) by exact dif_pos hj']
          rcases lt_or_gt_of_ne hij with hijlt | hjilt
          · exact hgap_disj_ordered i j hi' hj' hijlt
          · exact (hgap_disj_ordered j i hj' hi' hjilt).symm
      have hsel_range : (∑ i : Fin n, (v i - u i)) =
          ∑ k ∈ Finset.range n, (vf k - uf k) := by
        calc
          (∑ i : Fin n, (v i - u i)) = ∑ i : Fin n, (vf (i : ℕ) - uf (i : ℕ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [vf, uf, i.2]
          _ = ∑ k ∈ Finset.range n, (vf k - uf k) :=
            Fin.sum_univ_eq_sum_range (fun k => vf k - uf k) n
      have hgap_dist_sum : ∑ k ∈ Finset.range (n + 1), dist (gapI k).1 (gapI k).2
          = ∑ k ∈ Finset.range (n + 1), (gapR k - gapL k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn1 : k < n + 1 := Finset.mem_range.mp hk
        have hgk : gapI k = (gapL k, gapR k) := dif_pos hkn1
        rw [hgk, Real.dist_eq]
        have hle : gapL k ≤ gapR k := hgL_le_gR k hkn1
        rw [show gapL k - gapR k = -(gapR k - gapL k) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hle)]
      have hpair : ∀ k ∈ Finset.range n,
          (gapR k - gapL k) + (vf k - uf k) = gapL (k + 1) - gapL k := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hgapR : gapR k = uf k := by simp [gapR, hkn]
        have hgapLnext : gapL (k + 1) = vf k := by
          have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp [gapL, hne]
        rw [hgapR, hgapLnext]
        ring
      have hsum_pair : (∑ k ∈ Finset.range n, (gapR k - gapL k)) +
          (∑ k ∈ Finset.range n, (vf k - uf k)) = gapL n - a := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ k ∈ Finset.range n, ((gapR k - gapL k) + (vf k - uf k))
              = ∑ k ∈ Finset.range n, (gapL (k + 1) - gapL k) :=
                Finset.sum_congr rfl hpair
          _ = gapL n - gapL 0 := Finset.sum_range_sub gapL n
          _ = gapL n - a := by simp [gapL]
      have hgaptotal : ∑ k ∈ Finset.range (n + 1), (gapR k - gapL k)
          = (∑ k ∈ Finset.range n, (gapR k - gapL k)) + (b - gapL n) := by
        rw [Finset.sum_range_succ]
        have hgn : gapR n - gapL n = b - gapL n := by simp [gapR]
        rw [hgn]
      have hpartition : (∑ i : Fin n, (v i - u i)) +
          ∑ k ∈ Finset.range (n + 1), (gapR k - gapL k) = b - a := by
        calc
          _ = (∑ k ∈ Finset.range n, (vf k - uf k)) +
              ((∑ k ∈ Finset.range n, (gapR k - gapL k)) + (b - gapL n)) := by
                rw [hsel_range, hgaptotal]
          _ = ((∑ k ∈ Finset.range n, (gapR k - gapL k)) +
                (∑ k ∈ Finset.range n, (vf k - uf k))) + (b - gapL n) := by ring
          _ = (gapL n - a) + (b - gapL n) := by rw [hsum_pair]
          _ = b - a := by ring
      have hgap_nonneg : 0 ≤ ∑ k ∈ Finset.range (n + 1), (gapR k - gapL k) := by
        apply Finset.sum_nonneg
        intro k hk
        exact sub_nonneg.mpr (hgL_le_gR k (Finset.mem_range.mp hk))
      have hsel_sum_le : (∑ i : Fin n, |h (v i) - h (u i)|) ≤ η := by
        calc
          (∑ i : Fin n, |h (v i) - h (u i)|)
              ≤ ∑ i : Fin n, ε * (v i - u i) :=
                Finset.sum_le_sum (fun i _ => hsel_each i)
          _ = ε * ∑ i : Fin n, (v i - u i) := by rw [Finset.mul_sum]
          _ ≤ ε * (b - a) := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            linarith [hpartition, hgap_nonneg]
          _ = η := by
            simp only [ε]
            field_simp [(sub_pos.mpr hlt).ne']
      have hgap_ltδ : (∑ k ∈ Finset.range (n + 1), (gapR k - gapL k)) < δ := by
        linarith [hpartition, hlen]
      have hgap_var : (∑ k ∈ Finset.range (n + 1),
          dist (h (gapI k).1) (h (gapI k).2)) < η := by
        apply hδ0 (n + 1, gapI) hgap_mem
        rw [hgap_dist_sum]
        exact lt_of_lt_of_le hgap_ltδ hδle
      have hvar_sel_range : (∑ i : Fin n, (h (v i) - h (u i))) =
          ∑ k ∈ Finset.range n, (h (vf k) - h (uf k)) := by
        calc
          (∑ i : Fin n, (h (v i) - h (u i))) =
              ∑ i : Fin n, (h (vf (i : ℕ)) - h (uf (i : ℕ))) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [vf, uf, i.2]
          _ = ∑ k ∈ Finset.range n, (h (vf k) - h (uf k)) :=
            Fin.sum_univ_eq_sum_range (fun k => h (vf k) - h (uf k)) n
      have hpairvar : ∀ k ∈ Finset.range n,
          (h (gapR k) - h (gapL k)) + (h (vf k) - h (uf k)) =
              h (gapL (k + 1)) - h (gapL k) := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        have hgapR : gapR k = uf k := by simp [gapR, hkn]
        have hgapLnext : gapL (k + 1) = vf k := by
          have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp [gapL, hne]
        rw [hgapR, hgapLnext]
        ring
      have hsum_pair_var : (∑ k ∈ Finset.range n, (h (gapR k) - h (gapL k))) +
          (∑ k ∈ Finset.range n, (h (vf k) - h (uf k))) =
              h (gapL n) - h a := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ k ∈ Finset.range n,
              ((h (gapR k) - h (gapL k)) + (h (vf k) - h (uf k)))
              = ∑ k ∈ Finset.range n, (h (gapL (k + 1)) - h (gapL k)) :=
                Finset.sum_congr rfl hpairvar
          _ = h (gapL n) - h (gapL 0) :=
            Finset.sum_range_sub (fun k => h (gapL k)) n
          _ = h (gapL n) - h a := by simp [gapL]
      have hgapvar_succ : ∑ k ∈ Finset.range (n + 1),
          (h (gapR k) - h (gapL k)) =
              (∑ k ∈ Finset.range n, (h (gapR k) - h (gapL k))) +
                (h b - h (gapL n)) := by
        rw [Finset.sum_range_succ]
        have hgn : h (gapR n) - h (gapL n) = h b - h (gapL n) := by
          simp [gapR]
        rw [hgn]
      have hvar_partition : (∑ i : Fin n, (h (v i) - h (u i))) +
          ∑ k ∈ Finset.range (n + 1), (h (gapR k) - h (gapL k)) =
              h b - h a := by
        calc
          _ = (∑ k ∈ Finset.range n, (h (vf k) - h (uf k))) +
              ((∑ k ∈ Finset.range n, (h (gapR k) - h (gapL k))) +
                (h b - h (gapL n))) := by
                  rw [hvar_sel_range, hgapvar_succ]
          _ = ((∑ k ∈ Finset.range n, (h (gapR k) - h (gapL k))) +
                (∑ k ∈ Finset.range n, (h (vf k) - h (uf k)))) +
                  (h b - h (gapL n)) := by ring
          _ = (h (gapL n) - h a) + (h b - h (gapL n)) := by rw [hsum_pair_var]
          _ = h b - h a := by ring
      have hgap_var_abs : (∑ k ∈ Finset.range (n + 1),
          |h (gapR k) - h (gapL k)|) < η := by
        have hdist_eq : (∑ k ∈ Finset.range (n + 1),
            |h (gapR k) - h (gapL k)|) =
              ∑ k ∈ Finset.range (n + 1),
                dist (h (gapI k).1) (h (gapI k).2) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkn1 : k < n + 1 := Finset.mem_range.mp hk
          have hgk : gapI k = (gapL k, gapR k) := dif_pos hkn1
          rw [hgk, Real.dist_eq, abs_sub_comm (h (gapR k)) (h (gapL k))]
        rw [hdist_eq]
        exact hgap_var
      have hstep1 : |h b - h a| ≤
          |∑ i : Fin n, (h (v i) - h (u i))| +
            |∑ k ∈ Finset.range (n + 1), (h (gapR k) - h (gapL k))| := by
        rw [← hvar_partition]
        exact abs_add_le _ _
      have hstep2 : |∑ i : Fin n, (h (v i) - h (u i))| ≤
          ∑ i : Fin n, |h (v i) - h (u i)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hstep3 : |∑ k ∈ Finset.range (n + 1), (h (gapR k) - h (gapL k))| ≤
          ∑ k ∈ Finset.range (n + 1), |h (gapR k) - h (gapL k)| :=
        Finset.abs_sum_le_sum_abs _ _
      calc
        |h b - h a| ≤
            |∑ i : Fin n, (h (v i) - h (u i))| +
              |∑ k ∈ Finset.range (n + 1), (h (gapR k) - h (gapL k))| := hstep1
        _ ≤ (∑ i : Fin n, |h (v i) - h (u i)|) +
              (∑ k ∈ Finset.range (n + 1), |h (gapR k) - h (gapL k)|) :=
            add_le_add hstep2 hstep3
        _ ≤ η + ∑ k ∈ Finset.range (n + 1), |h (gapR k) - h (gapL k)| :=
            add_le_add hsel_sum_le (le_refl _)
        _ < η + η := add_lt_add_of_le_of_lt (le_refl η) hgap_var_abs
        _ = 2 * η := by ring
    by_contra hne
    have hpos : 0 < |h b - h a| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlt := hbound (|h b - h a| / 2) (half_pos hpos)
    linarith
  /- @proof-region region.target-node.session.82bb8710312dcd90 end -/

end Statlib.Imported

