import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem eq_of_absolutely_continuous_ae_deriv_zero_414f70e9 : ∀ (H : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval H 0 1)
    (hzero : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivWithinAt H 0 (Set.Icc (0 : ℝ) 1) t),
    ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → H t = H 0 := by
  /- @proof-region region.target-node.session.a1d78d10b929ed9e begin -/
  intro H hAC hzero t ht
  classical
  by_cases ht0 : t = 0
  · rw [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hsmall : ∀ ε : ℝ, 0 < ε → |H t - H 0| ≤ ε * t + ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδAC⟩ := (absolutelyContinuousOnInterval_iff H 0 1).mp hAC ε hε
    let I : Set ℝ := Set.Icc 0 1
    let N : Set ℝ := {x ∈ I | ¬ HasDerivWithinAt H 0 I x}
    have hN : (volume : Measure ℝ) N = 0 := by
      change ∀ᵐ x ∂(volume.restrict I), HasDerivWithinAt H 0 I x at hzero
      have hm : MeasurableSet I := measurableSet_Icc
      rw [MeasureTheory.ae_iff, Measure.restrict_apply' hm] at hzero
      simpa only [N, Set.inter_comm] using hzero
    obtain ⟨O, hNO, hO, hOδ⟩ := N.exists_isOpen_lt_of_lt (μ := volume)
      (ENNReal.ofReal δ) (by rw [hN]; exact ENNReal.ofReal_pos.mpr hδ)
    have hloc : ∀ x ∈ Set.Icc 0 t, ∃ r : ℝ, 0 < r ∧
        (if x ∈ N then Metric.ball x r ⊆ O else
          ∀ y ∈ I, y ∈ Metric.ball x r → |H y - H x| ≤ ε * |y - x|) := by
      intro x hx
      split_ifs with hn
      · exact Metric.isOpen_iff.mp hO x (hNO hn)
      · have hxI : x ∈ I := ⟨hx.1, hx.2.trans ht.2⟩
        have hd : HasDerivWithinAt H 0 I x := by
          by_contra hd
          exact hn ⟨hxI, hd⟩
        have he := (hasDerivWithinAt_iff_isLittleO.mp hd).bound hε
        have he' : {y : ℝ | |H y - H x| ≤ ε * |y - x|} ∈ nhdsWithin x I := by
          simpa using he
        obtain ⟨r, hr, hs⟩ := Metric.mem_nhdsWithin_iff.mp he'
        exact ⟨r, hr, fun y hy hy' => hs ⟨hy', hy⟩⟩
    have hrad : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ (x ∈ Set.Icc 0 t →
        (if x ∈ N then Metric.ball x r ⊆ O else
          ∀ y ∈ I, y ∈ Metric.ball x r → |H y - H x| ≤ ε * |y - x|)) := by
      intro x
      by_cases hx : x ∈ Set.Icc 0 t
      · obtain ⟨r, hr, hs⟩ := hloc x hx
        exact ⟨r, hr, fun _ => hs⟩
      · exact ⟨1, by norm_num, fun h => (hx h).elim⟩
    choose ρ hρ hρloc using hrad
    let R : Set ℝ := {b | b ∈ Set.Icc 0 t ∧ ∃ (n : ℕ) (u z : ℕ → ℝ),
      u 0 = 0 ∧ u n = b ∧ Monotone u ∧
      ∀ i < n, z i ∈ Set.Icc (u i) (u (i + 1)) ∧
        u i ∈ Metric.ball (z i) (ρ (z i)) ∧ u (i + 1) ∈ Metric.ball (z i) (ρ (z i))}
    have h0R : (0 : ℝ) ∈ R := by
      exact ⟨⟨le_rfl, ht.1⟩, 0, fun _ => 0, fun _ => 0, rfl, rfl,
        fun _ _ _ => le_rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    have happ : ∀ a ∈ R, ∀ b ∈ Set.Icc a t, ∀ x ∈ Set.Icc a b,
        a ∈ Metric.ball x (ρ x) → b ∈ Metric.ball x (ρ x) → b ∈ R := by
      intro a ha b hb x hx hax hbx
      obtain ⟨haI, n, u, z, hu0, hun, hu, hz⟩ := ha
      let v : ℕ → ℝ := fun i => if i ≤ n then u i else b
      let w : ℕ → ℝ := fun i => if i < n then z i else x
      have hv : Monotone v := monotone_nat_of_le_succ (by
        intro i
        by_cases hi : i < n
        · simpa [v, show i ≤ n by omega, show i + 1 ≤ n by omega] using
            (hu (show i ≤ i + 1 by omega))
        · by_cases he : i = n
          · subst i
            simpa [v, hun, show ¬ n + 1 ≤ n by omega] using hb.1
          · simp [v, show ¬ i ≤ n by omega, show ¬ i + 1 ≤ n by omega])
      refine ⟨⟨haI.1.trans hb.1, hb.2⟩, n + 1, v, w, by simp [v, hu0],
        by simp [v, show ¬ n + 1 ≤ n by omega], hv, ?_⟩
      intro i hi
      by_cases hlt : i < n
      · simpa [v, w, hlt, show i ≤ n by omega, show i + 1 ≤ n by omega] using hz i hlt
      · have he : i = n := by omega
        subst i
        simpa [v, w, hun, show ¬ n + 1 ≤ n by omega] using And.intro hx (And.intro hax hbx)
    have hRne : R.Nonempty := ⟨0, h0R⟩
    have hRbd : BddAbove R := ⟨t, fun _ hb => hb.1.2⟩
    let s : ℝ := sSup R
    have hs0 : 0 ≤ s := le_csSup hRbd h0R
    have hst : s ≤ t := csSup_le hRne (fun _ hb => hb.1.2)
    obtain ⟨a, ha, has⟩ := exists_lt_of_lt_csSup hRne (show s - ρ s < s by linarith [hρ s])
    have has' : a ≤ s := le_csSup hRbd ha
    have haball : a ∈ Metric.ball s (ρ s) := by
      change dist a s < ρ s
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr has')]
      linarith
    have hsR : s ∈ R := happ a ha s ⟨has', hst⟩ s ⟨has', le_rfl⟩ haball (by
      change dist s s < ρ s
      simpa using hρ s)
    have hst' : s = t := by
      by_contra hne
      have hlt : s < t := lt_of_le_of_ne hst hne
      let b : ℝ := min t (s + ρ s / 2)
      have hsb : s < b := lt_min hlt (by linarith [hρ s])
      have hbt : b ≤ t := min_le_left _ _
      have hball : b ∈ Metric.ball s (ρ s) := by
        change dist b s < ρ s
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsb.le)]
        have hbρ : b ≤ s + ρ s / 2 := min_le_right _ _
        linarith [hρ s]
      have hbR := happ a ha b ⟨has'.trans hsb.le, hbt⟩ s ⟨has', hsb.le⟩ haball hball
      exact (not_lt_of_ge (le_csSup hRbd hbR)) hsb
    obtain ⟨_, n, u, z, hu0, hun, hu, hz⟩ := (hst' ▸ hsR : t ∈ R)
    have huI : ∀ i ≤ n, u i ∈ Set.Icc 0 t := by
      intro i hi
      refine ⟨?_, ?_⟩
      · simpa only [hu0] using hu (Nat.zero_le i)
      · simpa only [hun] using hu hi
    let p : ℕ → ℝ × ℝ := fun i => if z i ∈ N then (u i, u (i + 1)) else (0, 0)
    have hpord : ∀ i, (p i).1 ≤ (p i).2 := by
      intro i
      by_cases hi : z i ∈ N
      · simpa [p, hi] using hu (show i ≤ i + 1 by omega)
      · simp [p, hi]
    let C : ℕ → Set ℝ := fun i => Set.Ioc (p i).1 (p i).2
    have hCpair : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint C := by
      intro i hi j hj hij
      change Disjoint (C i) (C j)
      rw [Set.disjoint_left]
      intro y hy hy'
      have hzi : z i ∈ N := by
        by_contra h
        simp [C, p, h] at hy
      have hzj : z j ∈ N := by
        by_contra h
        simp [C, p, h] at hy'
      have hyi : u i < y ∧ y ≤ u (i + 1) := by simpa [C, p, hzi] using hy
      have hyj : u j < y ∧ y ≤ u (j + 1) := by simpa [C, p, hzj] using hy'
      rcases lt_or_gt_of_ne hij with hij' | hji'
      · exact (not_lt_of_ge (hyi.2.trans (hu (show i + 1 ≤ j by omega)))) hyj.1
      · exact (not_lt_of_ge (hyj.2.trans (hu (show j + 1 ≤ i by omega)))) hyi.1
    have hzI : ∀ i < n, z i ∈ Set.Icc 0 t := by
      intro i hi
      exact ⟨(huI i hi.le).1.trans (hz i hi).1.1,
        (hz i hi).1.2.trans (huI (i + 1) (by omega)).2⟩
    have hCO : (⋃ i ∈ Finset.range n, C i) ⊆ O := by
      intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hin, hyi⟩ := Set.mem_iUnion.mp hi
      have hi' := Finset.mem_range.mp hin
      by_cases hn : z i ∈ N
      · have hsub : Metric.ball (z i) (ρ (z i)) ⊆ O := by
          simpa only [hn, if_true] using hρloc (z i) (hzI i hi')
        apply hsub
        have hL := (hz i hi').2.1
        have hU := (hz i hi').2.2
        have hy' : u i < y ∧ y ≤ u (i + 1) := by simpa [C, p, hn] using hyi
        simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hL hU ⊢
        constructor <;> linarith
      · simp [C, p, hn] at hyi
    let D : ℕ → ℝ := fun i => dist (p i).1 (p i).2
    have hD : ∀ i, D i = (p i).2 - (p i).1 := by
      intro i
      simp [D, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hpord i))]
    have hCvol : ∀ i, (volume : Measure ℝ) (C i) = ENNReal.ofReal (D i) := by
      intro i
      rw [hD]
      exact Real.volume_Ioc
    have hsumD : ∀ m : ℕ, ENNReal.ofReal (∑ i ∈ Finset.range m, D i) =
        ∑ i ∈ Finset.range m, ENNReal.ofReal (D i) := by
      intro m
      induction m with
      | zero => simp
      | succ m hm =>
        simp only [Finset.sum_range_succ]
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => dist_nonneg) dist_nonneg, hm]
    have hDlt : ∑ i ∈ Finset.range n, D i < δ := by
      apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
      rw [hsumD]
      have hv : (volume : Measure ℝ) (⋃ i ∈ Finset.range n, C i) =
          ∑ i ∈ Finset.range n, ENNReal.ofReal (D i) := by
        calc
          _ = ∑ i ∈ Finset.range n, (volume : Measure ℝ) (C i) :=
            measure_biUnion_finset hCpair (fun i _ => measurableSet_Ioc)
          _ = _ := Finset.sum_congr rfl (fun i _ => hCvol i)
      rw [← hv]
      exact (measure_mono hCO).trans_lt hOδ
    have hpdisj : (n, p) ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
      unfold AbsolutelyContinuousOnInterval.disjWithin
      change (∀ i ∈ Finset.range n, (p i).1 ∈ Set.uIcc 0 1 ∧ (p i).2 ∈ Set.uIcc 0 1) ∧
        (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => Set.uIoc (p i).1 (p i).2)
      constructor
      · intro i hi
        have hin := Finset.mem_range.mp hi
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        by_cases hzi : z i ∈ N
        · have hleft := huI i hin.le
          have hright := huI (i + 1) (by omega)
          simpa only [p, hzi, if_true] using
            (show u i ∈ Set.Icc (0 : ℝ) 1 ∧ u (i + 1) ∈ Set.Icc (0 : ℝ) 1 from
              ⟨⟨hleft.1, hleft.2.trans ht.2⟩, ⟨hright.1, hright.2.trans ht.2⟩⟩)
        · simp [p, hzi]
      · simpa only [Set.uIoc_of_le (hpord _)] using hCpair
    have hbad : ∑ i ∈ Finset.range n, dist (H (p i).1) (H (p i).2) < ε :=
      hδAC (n, p) hpdisj hDlt
    have hcell : ∀ i ∈ Finset.range n, |H (u (i + 1)) - H (u i)| ≤
        ε * (u (i + 1) - u i) + dist (H (p i).1) (H (p i).2) := by
      intro i hi
      have hin := Finset.mem_range.mp hi
      have hlen : 0 ≤ u (i + 1) - u i := sub_nonneg.mpr (hu (by omega))
      by_cases hzi : z i ∈ N
      · have he : dist (H (p i).1) (H (p i).2) = |H (u (i + 1)) - H (u i)| := by
          simp only [p, hzi, if_true, Real.dist_eq]
          exact abs_sub_comm _ _
        rw [he]
        linarith [mul_nonneg hε.le hlen]
      · have hg := hρloc (z i) (hzI i hin)
        rw [if_neg hzi] at hg
        have hleft := huI i hin.le
        have hright := huI (i + 1) (by omega)
        have hL := hg (u i) ⟨hleft.1, hleft.2.trans ht.2⟩ (hz i hin).2.1
        have hU := hg (u (i + 1)) ⟨hright.1, hright.2.trans ht.2⟩ (hz i hin).2.2
        rw [abs_of_nonpos (sub_nonpos.mpr (hz i hin).1.1)] at hL
        rw [abs_of_nonneg (sub_nonneg.mpr (hz i hin).1.2)] at hU
        have htri := abs_sub_le (H (u (i + 1))) (H (z i)) (H (u i))
        rw [abs_sub_comm (H (z i)) (H (u i))] at htri
        simp only [p, hzi, if_false, dist_self, add_zero]
        linarith
    calc
      |H t - H 0| = |∑ i ∈ Finset.range n, (H (u (i + 1)) - H (u i))| := by
        rw [Finset.sum_range_sub (fun i => H (u i)), hu0, hun]
      _ ≤ ∑ i ∈ Finset.range n, |H (u (i + 1)) - H (u i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, (ε * (u (i + 1) - u i) + dist (H (p i).1) (H (p i).2)) :=
        Finset.sum_le_sum hcell
      _ ≤ ε * t + ε := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub, hu0, hun, sub_zero]
        linarith
  by_contra hne
  have hp : 0 < |H t - H 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hh := hsmall (|H t - H 0| / 3) (by positivity)
  have htt : t ≤ 1 := ht.2
  nlinarith
  /- @proof-region region.target-node.session.a1d78d10b929ed9e end -/

end

end Statlib.Imported

