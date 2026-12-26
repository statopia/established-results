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
theorem ac_on_unit_interval_const_of_ae_deriv_zero_46deac9d : ∀ (F : ℝ → ℝ)
    (hAC : AbsolutelyContinuousOnInterval F 0 1)
    (hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivWithinAt F 0 (Set.Icc (0 : ℝ) 1) t),
    ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → F b = F 0 := by
  /- @proof-region region.target-node.session.5c84dec0f915dd6f begin -/
  intro F hAC hderiv b hb
  by_cases hb0 : b = 0
  · subst b
    rfl
  have hbpos : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm hb0)
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  let bad : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧
    ¬ HasDerivWithinAt F 0 (Set.Icc (0 : ℝ) 1) t}
  have hbad : volume bad = 0 := by
    have he := (ae_restrict_iff' (by measurability : MeasurableSet (Set.Icc (0 : ℝ) 1))).mp hderiv
    have hz := ae_iff.mp he
    simpa only [bad, Classical.not_imp] using hz
  have hsmall : ∀ ε : ℝ, 0 < ε → |F b - F 0| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδac⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ E : ℕ × (ℕ → ℝ × ℝ),
        E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 →
        (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < δ →
        (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) < ε / 2 := by
      have he := (Metric.tendsto_nhds.mp hAC) (ε / 2) (by positivity)
      rw [Filter.eventually_inf_principal] at he
      obtain ⟨δ, hδ, hδ'⟩ :=
        (AbsolutelyContinuousOnInterval.hasBasis_totalLengthFilter.eventually_iff).mp he
      refine ⟨δ, hδ, ?_⟩
      intro E hE hlen
      have h := hδ' (x := E) hlen hE
      have hn : 0 ≤ ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) :=
        Finset.sum_nonneg (fun _ _ => dist_nonneg)
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by simpa only [Real.dist_eq] using hn)] using h
    obtain ⟨O, hObad, hOopen, hOvol⟩ := bad.exists_isOpen_lt_of_lt (μ := volume)
      (ENNReal.ofReal δ) (by rw [hbad]; positivity)
    have hr : ∀ t ∈ Set.Icc (0 : ℝ) b, ∃ r : ℝ, 0 < r ∧
        (t ∈ bad → Metric.ball t r ⊆ O) ∧
        (t ∉ bad → ∀ y ∈ Set.Icc (0 : ℝ) b, dist y t < r →
          |F y - F t| ≤ (ε / 2) * |y - t|) := by
      intro t ht
      by_cases htb : t ∈ bad
      · obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hOopen t (hObad htb)
        exact ⟨r, hr, fun _ => hrs, fun h => (h htb).elim⟩
      · have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hb.2⟩
        have hd : HasDerivWithinAt F 0 (Set.Icc (0 : ℝ) 1) t := by
          by_contra hn
          exact htb ⟨ht', hn⟩
        have he := (hasDerivWithinAt_iff_isLittleO.mp hd).def (show 0 < ε / 2 by positivity)
        rw [nhdsWithin, Filter.eventually_inf_principal] at he
        obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff.mp he
        refine ⟨r, hr, fun h => (htb h).elim, fun _ y hy hyt => ?_⟩
        simpa [Real.norm_eq_abs] using hrs hyt ⟨hy.1, hy.2.trans hb.2⟩
    classical
    let S : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) b ∧ ∃ n : ℕ, ∃ p : ℕ → ℝ × ℝ,
      (∀ i < n, 0 ≤ (p i).1 ∧ (p i).1 ≤ (p i).2 ∧ (p i).2 ≤ x ∧
        Set.Ioc (p i).1 (p i).2 ⊆ O) ∧
      (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun i => Set.Ioc (p i).1 (p i).2) ∧
      |F x - F 0| ≤ (ε / 2) * x +
        ∑ i ∈ Finset.range n, dist (F (p i).1) (F (p i).2)}
    have hS0 : 0 ∈ S := by
      refine ⟨⟨le_rfl, hb.1⟩, 0, fun _ => (0, 0), ?_, ?_, ?_⟩
      · simp
      · simp [Set.PairwiseDisjoint, Set.Pairwise]
      · simp
    have hSext : ∀ {x t y : ℝ}, x ∈ S → t ∈ Set.Icc (0 : ℝ) b → y ∈ Set.Icc (0 : ℝ) b →
        x ≤ t → t ≤ y → ∀ r : ℝ,
        (t ∈ bad → Metric.ball t r ⊆ O) →
        (t ∉ bad → ∀ z ∈ Set.Icc (0 : ℝ) b, dist z t < r →
          |F z - F t| ≤ (ε / 2) * |z - t|) →
        dist x t < r → dist y t < r → y ∈ S := by
      intro x t y hx ht hy hxt hty r hro hrg hxr hyr
      obtain ⟨hxI, n, p, hp, hpd, hf⟩ := hx
      have hxy := hxt.trans hty
      have htri : |F y - F 0| ≤ |F y - F x| + |F x - F 0| := by
        simpa only [Real.dist_eq] using (dist_triangle (F y) (F x) (F 0))
      by_cases htbad : t ∈ bad
      · have hsub : Set.Ioc x y ⊆ O := by
          intro z hz
          apply hro htbad
          change dist z t < r
          rw [Real.dist_eq, abs_lt]
          rw [Real.dist_eq, abs_lt] at hxr hyr
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        let q : ℕ → ℝ × ℝ := fun i => if i < n then p i else (x, y)
        have hq i (hi : i < n) : q i = p i := if_pos hi
        have hqn : q n = (x, y) := by simp [q]
        refine ⟨hy, n + 1, q, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hin : i < n
          · rw [hq i hin]
            obtain ⟨ha, hab, hbx, hO⟩ := hp i hin
            exact ⟨ha, hab, hbx.trans hxy, hO⟩
          · have he : i = n := by omega
            rw [he, hqn]
            exact ⟨hxI.1, hxy, le_rfl, hsub⟩
        · intro i hi j hj hij
          change Disjoint (Set.Ioc (q i).1 (q i).2) (Set.Ioc (q j).1 (q j).2)
          have hi' : i < n + 1 := Finset.mem_range.mp hi
          have hj' : j < n + 1 := Finset.mem_range.mp hj
          by_cases hin : i < n
          · rw [hq i hin]
            by_cases hjn : j < n
            · rw [hq j hjn]
              exact hpd (Finset.mem_range.mpr hin) (Finset.mem_range.mpr hjn) hij
            · have he : j = n := by omega
              rw [he, hqn]
              exact Set.disjoint_left.mpr (fun z hz hz' =>
                (not_lt_of_ge (hz.2.trans (hp i hin).2.2.1)) hz'.1)
          · have he : i = n := by omega
            have hjn : j < n := by omega
            rw [he, hqn, hq j hjn]
            apply Disjoint.symm
            exact Set.disjoint_left.mpr (fun z hz hz' =>
              (not_lt_of_ge (hz.2.trans (hp j hjn).2.2.1)) hz'.1)
        · rw [Finset.sum_range_succ, hqn]
          have heq : (∑ i ∈ Finset.range n, dist (F (q i).1) (F (q i).2)) =
              ∑ i ∈ Finset.range n, dist (F (p i).1) (F (p i).2) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hq i (Finset.mem_range.mp hi)]
          rw [heq, dist_comm (F x) (F y), Real.dist_eq]
          linarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ ε / 2 by positivity)]
      · have hfx := hrg htbad x hxI hxr
        have hfy := hrg htbad y hy hyr
        rw [abs_of_nonpos (sub_nonpos.mpr hxt)] at hfx
        rw [abs_of_nonneg (sub_nonneg.mpr hty)] at hfy
        have ht' : |F y - F x| ≤ |F y - F t| + |F x - F t| := by
          simpa only [dist_comm (F t) (F x), Real.dist_eq] using
            (dist_triangle (F y) (F t) (F x))
        refine ⟨hy, n, p, ?_, hpd, ?_⟩
        · intro i hi
          obtain ⟨ha, hab, hbx, hO⟩ := hp i hi
          exact ⟨ha, hab, hbx.trans hxy, hO⟩
        · linarith
    have hbS : b ∈ S := by
      have hne : S.Nonempty := ⟨0, hS0⟩
      have hub : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
      let c := sSup S
      have hc0 : 0 ≤ c := le_csSup hub hS0
      have hcb : c ≤ b := csSup_le hne (fun x hx => hx.1.2)
      have hc : c ∈ Set.Icc (0 : ℝ) b := ⟨hc0, hcb⟩
      obtain ⟨r, hrpos, hro, hrg⟩ := hr c hc
      obtain ⟨x, hx, hxr⟩ := exists_lt_of_lt_csSup hne (show c - r < c by linarith)
      have hxc : x ≤ c := le_csSup hub hx
      have hxd : dist x c < r := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxc)]
        linarith
      have heq : c = b := by
        by_contra hn
        have hlt : c < b := lt_of_le_of_ne hcb hn
        let y := min b (c + r / 2)
        have hcy : c < y := lt_min hlt (by linarith)
        have hyb : y ≤ b := min_le_left _ _
        have hyr : dist y c < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcy.le)]
          have hy' : y ≤ c + r / 2 := min_le_right _ _
          linarith
        have hyS := hSext hx hc ⟨hc0.trans hcy.le, hyb⟩ hxc hcy.le r hro hrg hxd hyr
        exact (not_lt_of_ge (le_csSup hub hyS)) hcy
      rw [← heq]
      exact hSext hx hc hc hxc le_rfl r hro hrg hxd (by simpa using hrpos)
    obtain ⟨_, n, p, hp, hpd, hf⟩ := hbS
    have hmem : (n, p) ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
      unfold AbsolutelyContinuousOnInterval.disjWithin
      simp only [Set.mem_setOf_eq, Prod.fst, Prod.snd]
      constructor
      · intro i hi
        have hin : i < n := by simpa using hi
        obtain ⟨ha, hab, hbb, _⟩ := hp i hin
        rw [Set.uIcc_of_le h01]
        exact ⟨⟨ha, hab.trans (hbb.trans hb.2)⟩, ⟨ha.trans hab, hbb.trans hb.2⟩⟩
      · intro i hi j hj hij
        have hin : i < n := by simpa using hi
        have hjn : j < n := by simpa using hj
        change Disjoint (Set.uIoc (p i).1 (p i).2) (Set.uIoc (p j).1 (p j).2)
        rw [Set.uIoc_of_le (hp i hin).2.1, Set.uIoc_of_le (hp j hjn).2.1]
        exact hpd (Finset.mem_range.mpr hin) (Finset.mem_range.mpr hjn) hij
    have hlen : (∑ i ∈ Finset.range n, dist (p i).1 (p i).2) < δ := by
      have hvol : volume (⋃ i ∈ Finset.range n, Set.Ioc (p i).1 (p i).2) ≤ volume O := by
        apply measure_mono
        intro z hz
        obtain ⟨i, hz⟩ := Set.mem_iUnion.mp hz
        obtain ⟨hi, hz⟩ := Set.mem_iUnion.mp hz
        exact (hp i (Finset.mem_range.mp hi)).2.2.2 hz
      rw [measure_biUnion_finset hpd (fun _ _ => by measurability)] at hvol
      have heq : (∑ i ∈ Finset.range n, volume (Set.Ioc (p i).1 (p i).2)) =
          ENNReal.ofReal (∑ i ∈ Finset.range n, dist (p i).1 (p i).2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Real.volume_Ioc, dist_comm, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (hp i (Finset.mem_range.mp hi)).2.1)]
      rw [heq] at hvol
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp (hvol.trans_lt hOvol)
    have ha := hδac (n, p) hmem hlen
    change (∑ i ∈ Finset.range n, dist (F (p i).1) (F (p i).2)) < ε / 2 at ha
    linarith [mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ ε / 2 by positivity)]
  have hz : |F b - F 0| = 0 := by
    by_contra hn
    exact (lt_irrefl _ (hsmall _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn))))
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  /- @proof-region region.target-node.session.5c84dec0f915dd6f end -/

end

end Statlib.Imported

