import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1123678209_ea4ca668_4c23fdb9
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3276218508_8365608e_c0b9b731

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
theorem ac_const_of_ae_deriv_zero_a629b902 : ∀ (h : ℝ → ℝ)
    (hac : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (a b : Fin m → ℝ),
        (∀ i : Fin m, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) →
        (∀ i j : Fin m, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        (∑ i : Fin m, (b i - a i)) < δ →
        (∑ i : Fin m, |h (b i) - h (a i)|) < ε)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasDerivAt h 0 t),
    (∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → h x = h 0) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → h b = h a) := by
  /- @proof-region region.target-node.session.3a03ef0be4e5cdca begin -/
  intro h hac hderiv
  have hac_le : ∀ (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (m : ℕ) (a b : Fin m → ℝ),
        (∀ i : Fin m, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
        (∀ i j : Fin m, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        (∑ i : Fin m, (b i - a i)) < δ →
        (∑ i : Fin m, |h (b i) - h (a i)|) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hH⟩ := hac ε hε
    refine ⟨δ, hδ, ?_⟩
    intro m
    induction m with
    | zero =>
        intro a b hac0 hdisj0 hsum0
        exact hH 0 a b (by intro i; exact Fin.elim0 i)
          (by intro i; exact Fin.elim0 i) hsum0
    | succ m ih =>
        intro a b hac0 hdisj0 hsum0
        by_cases hz : ∃ i : Fin (m + 1), a i = b i
        · obtain ⟨k, hk⟩ := hz
          let a' : Fin m → ℝ := fun j => a (k.succAbove j)
          let b' : Fin m → ℝ := fun j => b (k.succAbove j)
          have hb' : ∀ j : Fin m, 0 ≤ a' j ∧ a' j ≤ b' j ∧ b' j ≤ 1 :=
            fun j => hac0 (k.succAbove j)
          have hdisj' : ∀ j l : Fin m, j ≠ l →
              b' j ≤ a' l ∨ b' l ≤ a' j := by
            intro j l hjl
            exact hdisj0 _ _ (fun h => hjl (Fin.succAbove_right_injective h))
          have hsum' : (∑ j : Fin m, (b' j - a' j)) < δ := by
            have hs := Fin.sum_univ_succAbove
              (fun i : Fin (m + 1) => b i - a i) k
            have hk0 : b k - a k = 0 := by
              rw [hk, sub_self]
            rw [hs, hk0, zero_add] at hsum0
            simpa [a', b'] using hsum0
          have hres' := ih a' b' hb' hdisj' hsum'
          have hsAbs := Fin.sum_univ_succAbove
            (fun i : Fin (m + 1) => |h (b i) - h (a i)|) k
          have hkAbs : |h (b k) - h (a k)| = 0 := by
            rw [hk, sub_self, abs_zero]
          rw [hsAbs, hkAbs, zero_add]
          simpa [a', b'] using hres'
        · apply hH (m + 1) a b
          · intro i
            obtain ⟨h0, hle, h1⟩ := hac0 i
            exact ⟨h0, lt_of_le_of_ne hle (fun h => hz ⟨i, h⟩), h1⟩
          · exact hdisj0
          · exact hsum0
  have hAC : AbsolutelyContinuousOnInterval h 0 1 := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    obtain ⟨δ, hδ, hH⟩ := hac_le ε hε
    refine ⟨δ, hδ, ?_⟩
    intro E hE hlen
    unfold AbsolutelyContinuousOnInterval.disjWithin at hE
    rcases hE with ⟨hEsub, hEdisj⟩
    have huIoc : ∀ x y : ℝ, Set.uIoc x y = Set.Ioc (min x y) (max x y) := by
      intro x y
      rcases le_total x y with h | h
      · rw [Set.uIoc_of_le h, min_eq_left h, max_eq_right h]
      · rw [Set.uIoc_of_ge h, min_eq_right h, max_eq_left h]
    have hmem : ∀ i : Fin E.1,
        0 ≤ (E.2 i).1 ∧ (E.2 i).1 ≤ 1 ∧ 0 ≤ (E.2 i).2 ∧ (E.2 i).2 ≤ 1 := by
      intro i
      have hi := hEsub i (Finset.mem_range.mpr i.isLt)
      rcases hi with ⟨hx, hy⟩
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx hy
      exact ⟨hx.1, hx.2, hy.1, hy.2⟩
    let a : Fin E.1 → ℝ := fun i =>
      if (E.2 i).1 = (E.2 i).2 then 0 else min (E.2 i).1 (E.2 i).2
    let b : Fin E.1 → ℝ := fun i =>
      if (E.2 i).1 = (E.2 i).2 then 0 else max (E.2 i).1 (E.2 i).2
    have hab : ∀ i : Fin E.1, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 := by
      intro i
      rcases hmem i with ⟨hx0, hx1, hy0, hy1⟩
      by_cases hxy : (E.2 i).1 = (E.2 i).2
      · simp [a, b, hxy]
      · simp only [a, b, if_neg hxy]
        exact ⟨le_min hx0 hy0, min_le_max, max_le hx1 hy1⟩
    have hdis : ∀ i j : Fin E.1, i ≠ j → b i ≤ a j ∨ b j ≤ a i := by
      intro i j hij
      by_cases hxi : (E.2 i).1 = (E.2 i).2
      · left
        have hb0 : b i = 0 := by simp [b, hxi]
        rw [hb0]
        exact (hab j).1
      · by_cases hxj : (E.2 j).1 = (E.2 j).2
        · right
          have hb0 : b j = 0 := by simp [b, hxj]
          rw [hb0]
          exact (hab i).1
        · have hD : Disjoint (Set.uIoc (E.2 i).1 (E.2 i).2)
              (Set.uIoc (E.2 j).1 (E.2 j).2) := by
            refine hEdisj (Finset.mem_range.mpr i.isLt)
              (Finset.mem_range.mpr j.isLt) ?_
            intro h
            exact hij (Fin.ext h)
          have hD' : Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j)) := by
            simpa [a, b, hxi, hxj, huIoc] using hD
          have hle : min (b i) (b j) ≤ max (a i) (a j) :=
            (Set.Ioc_disjoint_Ioc.mp hD')
          have hlt_i : a i < b i := by
            rcases lt_or_gt_of_ne hxi with h | h
            · have hm := min_eq_left h.le
              have hM := max_eq_right h.le
              simp [a, b, hxi, hm, hM, h]
            · have hm := min_eq_right h.le
              have hM := max_eq_left h.le
              simp [a, b, hxi, hm, hM, h]
          have hlt_j : a j < b j := by
            rcases lt_or_gt_of_ne hxj with h | h
            · have hm := min_eq_left h.le
              have hM := max_eq_right h.le
              simp [a, b, hxj, hm, hM, h]
            · have hm := min_eq_right h.le
              have hM := max_eq_left h.le
              simp [a, b, hxj, hm, hM, h]
          by_cases h1 : b i ≤ a j
          · exact Or.inl h1
          · right
            by_contra h2
            have hrel : a j < b i := lt_of_not_ge h1
            have hajbi : a i < b j := lt_of_not_ge h2
            have hmax_lt_bi : max (a i) (a j) < b i := max_lt hlt_i hrel
            have hmax_lt_bj : max (a i) (a j) < b j := max_lt hajbi hlt_j
            have hmax_lt_min : max (a i) (a j) < min (b i) (b j) :=
              lt_min hmax_lt_bi hmax_lt_bj
            linarith
    have hterm_len : ∀ i : Fin E.1,
        b i - a i = dist ((E.2 i).1) ((E.2 i).2) := by
      intro i
      by_cases hxy : (E.2 i).1 = (E.2 i).2
      · simp [a, b, hxy]
      · simp only [a, b, if_neg hxy]
        rcases le_total (E.2 i).1 (E.2 i).2 with h | h
        · rw [min_eq_left h, max_eq_right h, Real.dist_eq]
          have hsub : (E.2 i).1 - (E.2 i).2 ≤ 0 := sub_nonpos.mpr h
          rw [abs_of_nonpos hsub]
          ring
        · rw [min_eq_right h, max_eq_left h, Real.dist_eq]
          have hsub : 0 ≤ (E.2 i).1 - (E.2 i).2 := sub_nonneg.mpr h
          rw [abs_of_nonneg hsub]
    have hsumlen : (∑ i : Fin E.1, (b i - a i)) < δ := by
      calc
        (∑ i : Fin E.1, (b i - a i))
            = ∑ i : Fin E.1, dist ((E.2 i).1) ((E.2 i).2) := by
                exact Finset.sum_congr rfl (fun i _ => hterm_len i)
        _ = ∑ i ∈ Finset.range E.1, dist ((E.2 i).1) ((E.2 i).2) := by
                exact Fin.sum_univ_eq_sum_range
                  (fun i => dist ((E.2 i).1) ((E.2 i).2)) E.1
        _ < δ := hlen
    have hout := hH E.1 a b hab hdis hsumlen
    have hterm_inc : ∀ i : Fin E.1,
        |h (b i) - h (a i)| = dist (h (E.2 i).1) (h (E.2 i).2) := by
      intro i
      by_cases hxy : (E.2 i).1 = (E.2 i).2
      · simp [a, b, hxy]
      · simp only [a, b, if_neg hxy]
        rcases le_total (E.2 i).1 (E.2 i).2 with h | h
        · rw [min_eq_left h, max_eq_right h, Real.dist_eq]
          exact abs_sub_comm _ _
        · rw [min_eq_right h, max_eq_left h, Real.dist_eq]
    calc
      (∑ i ∈ Finset.range E.1, dist (h (E.2 i).1) (h (E.2 i).2))
          = ∑ i : Fin E.1, dist (h (E.2 i).1) (h (E.2 i).2) := by
              exact Finset.sum_range
                (fun i => dist (h (E.2 i).1) (h (E.2 i).2))
      _ = ∑ i : Fin E.1, |h (b i) - h (a i)| := by
              exact Finset.sum_congr rfl (fun i _ => (hterm_inc i).symm)
      _ < ε := hout
  have hconst : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → h b = h a := by
    intro a b ha hab hb
    by_cases heq : a = b
    · subst b
      rfl
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hACab : AbsolutelyContinuousOnInterval h a b := by
        apply hAC.mono
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc ha hb
      let Fbad : Set ℝ := {t | ¬ HasDerivAt h 0 t} ∩ Set.Ioo (0 : ℝ) 1
      have hFbad : volume Fbad = 0 := by
        dsimp [Fbad]
        rw [← Measure.restrict_apply' (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).measurableSet]
        exact hderiv
      have hmain : ∀ η : ℝ, 0 < η → |h b - h a| < η := by
        intro η hη
        let ζ : ℝ := η / 2
        have hζ : 0 < ζ := by dsimp [ζ]; linarith
        obtain ⟨δ, hδ, hACδ⟩ := hac ζ hζ
        let ρ : ℝ := η / (4 * (b - a + 1))
        have hden : 0 < 4 * (b - a + 1) := by nlinarith
        have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos hη hden
        let s : Set ℝ := Set.Ioo a b ∩ {x | HasDerivAt h 0 x}
        have hs_pos : 0 < volume s := by
          have hsub : Set.Ioo a b \ Fbad ⊆ s := by
            intro x hx
            rcases hx with ⟨hxI, hxF⟩
            refine ⟨hxI, ?_⟩
            by_contra hbad
            exact hxF ⟨hbad, ⟨lt_of_le_of_lt ha hxI.1,
              lt_of_lt_of_le hxI.2 hb⟩⟩
          have hdiff : volume (Set.Ioo a b \ Fbad) = volume (Set.Ioo a b) :=
            measure_diff_null hFbad
          have hIoo : 0 < volume (Set.Ioo a b) := by
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (by linarith)
          have hle : volume (Set.Ioo a b) ≤ volume s := by
            rw [← hdiff]
            exact measure_mono hsub
          exact lt_of_lt_of_le hIoo hle
        let fam : ℝ → Set (Set ℝ) := fun x =>
          {I | ∃ y : ℝ, x < y ∧ y < b ∧ |h y - h x| ≤ ρ * (y - x) ∧
            I = Set.Icc x y}
        let vf : VitaliFamily (volume : Measure ℝ) :=
          IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1
        have hfam_sub : ∀ x ∈ s, fam x ⊆ vf.setsAt x := by
          intro x hx I hI
          rcases hI with ⟨y, hxy, hyb, hbound, rfl⟩
          exact Real.Icc_mem_vitaliFamily_at_right hxy
        have hfam_small : ∀ x ∈ s, ∀ ε : ℝ, 0 < ε →
            ∃ I ∈ fam x, I ⊆ Metric.closedBall x ε := by
          intro x hx ε hε
          rcases hx with ⟨hxI, hd⟩
          have hbx : 0 < b - x := by linarith [hxI.2]
          have hlim := hd.tendsto_slope_zero_right (f := h) (x := x)
          have hev := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ)
          rw [eventually_nhdsWithin_iff] at hev
          obtain ⟨d, hdpos, hdall⟩ := Metric.eventually_nhds_iff.mp hev
          let r : ℝ := min (min d ε) (b - x) / 2
          have hminpos : 0 < min (min d ε) (b - x) :=
            lt_min (lt_min hdpos hε) hbx
          have hrpos : 0 < r := by dsimp [r]; linarith
          have hrd : r < d := by
            have h1 : min (min d ε) (b - x) ≤ min d ε := min_le_left _ _
            have h2 : min d ε ≤ d := min_le_left _ _
            dsimp [r]; linarith
          have hre : r < ε := by
            have h1 : min (min d ε) (b - x) ≤ min d ε := min_le_left _ _
            have h2 : min d ε ≤ ε := min_le_right _ _
            dsimp [r]; linarith
          have hrb : r < b - x := by
            have h1 : min (min d ε) (b - x) ≤ b - x := min_le_right _ _
            dsimp [r]; linarith
          have hslope_lt : |r⁻¹ * (h (x + r) - h x)| < ρ := by
            have hdist : dist r (0 : ℝ) < d := by
              simpa [Real.dist_eq, abs_of_pos hrpos] using hrd
            have hmem : r ∈ Set.Ioi (0 : ℝ) := hrpos
            have hgot := hdall hdist hmem
            simpa [Real.dist_eq, smul_eq_mul] using hgot
          have hbound_lt : |h (x + r) - h x| < ρ * r := by
            have h1 : r⁻¹ * |h (x + r) - h x| < ρ := by
              rw [abs_mul] at hslope_lt
              rwa [abs_of_pos (inv_pos.mpr hrpos)] at hslope_lt
            have h2 := mul_lt_mul_of_pos_left h1 hrpos
            have hsimp : r * (r⁻¹ * |h (x + r) - h x|) =
                |h (x + r) - h x| := by
              field_simp [ne_of_gt hrpos]
            rwa [hsimp, mul_comm] at h2
          have hxy : x < x + r := by linarith
          have hyb : x + r < b := by linarith
          refine ⟨Set.Icc x (x + r), ?_, ?_⟩
          · exact ⟨x + r, hxy, hyb, by simpa using hbound_lt.le, rfl⟩
          · intro z hz
            rw [Metric.mem_closedBall, Real.dist_eq]
            have hz1 : x ≤ z := hz.1
            have hz2 : z ≤ x + r := hz.2
            have hznn : 0 ≤ z - x := sub_nonneg.mpr hz1
            rw [abs_of_nonneg hznn]
            linarith
        obtain ⟨T, hTsub, hTdisj, hTfam, hTcov⟩ :=
          vf.covering s fam hfam_sub hfam_small
        have hTcount : T.Countable := by
          refine Set.PairwiseDisjoint.countable_of_nonempty_interior
            (s := fun p : ℝ × Set ℝ => p.2) (a := T) hTdisj ?_
          intro p hp
          rcases hTfam p hp with ⟨y, hxy, hyb, hbound, hI⟩
          dsimp only
          rw [hI, interior_Icc]
          refine ⟨(p.1 + y) / 2, ?_⟩
          constructor <;> linarith
        have hTne : T.Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty] at hne
          have hcov0 : volume s = 0 := by
            simpa [hne] using hTcov
          exact (ne_of_gt hs_pos) hcov0
        let yOf : T → ℝ := fun p => Classical.choose (hTfam p.1 p.2)
        have hyOf : ∀ p : T, p.1.1 < yOf p ∧ yOf p < b ∧
            |h (yOf p) - h p.1.1| ≤ ρ * (yOf p - p.1.1) ∧
            p.1.2 = Set.Icc p.1.1 (yOf p) :=
          fun p => Classical.choose_spec (hTfam p.1 p.2)
        have hseq : ∃ l r : ℕ → ℝ,
            (∀ n : ℕ, a ≤ l n ∧ l n ≤ r n ∧ r n ≤ b) ∧
            (∀ i j : ℕ, i ≠ j → Disjoint (Set.Icc (l i) (r i))
              (Set.Icc (l j) (r j))) ∧
            (∀ n : ℕ, l n < r n → ∃ p ∈ T,
              p.2 = Set.Icc (l n) (r n)) ∧
            (∀ p ∈ T, ∃ n : ℕ, p.2 = Set.Icc (l n) (r n)) := by
          by_cases hinf : T.Infinite
          · haveI : Nonempty (Denumerable T) :=
              (Set.countable_infinite_iff_nonempty_denumerable.mp
                ⟨hTcount, hinf⟩)
            letI : Denumerable T := Classical.choice
              (inferInstance : Nonempty (Denumerable T))
            let e : ℕ ≃ T := (Denumerable.eqv T).symm
            let l : ℕ → ℝ := fun n => (e n).1.1
            let r : ℕ → ℝ := fun n => yOf (e n)
            refine ⟨l, r, ?_, ?_, ?_, ?_⟩
            · intro n
              have hx := hTsub (e n).1 (e n).2
              have hy := hyOf (e n)
              exact ⟨le_of_lt hx.1.1, le_of_lt hy.1, le_of_lt hy.2.1⟩
            · intro i j hij
              have hne : (e i : ℝ × Set ℝ) ≠ (e j : ℝ × Set ℝ) :=
                fun h => hij (e.injective (Subtype.ext h))
              have hD := hTdisj (e i).2 (e j).2 hne
              change Disjoint (e i).1.2 (e j).1.2 at hD
              simpa [l, r, (hyOf (e i)).2.2.2, (hyOf (e j)).2.2.2] using hD
            · intro n _hn
              refine ⟨e n, (e n).2, ?_⟩
              exact (hyOf (e n)).2.2.2
            · intro p hp
              refine ⟨e.symm ⟨p, hp⟩, ?_⟩
              have hpe : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply _
              have hx : yOf (e (e.symm ⟨p, hp⟩)) = yOf ⟨p, hp⟩ := by rw [hpe]
              simpa [l, r, hpe] using (hyOf ⟨p, hp⟩).2.2.2
          · have hfin : T.Finite := Set.not_infinite.mp hinf
            haveI : Nonempty T :=
              ⟨⟨hTne.choose, hTne.choose_spec⟩⟩
            letI : Fintype T := hfin.fintype
            let N : ℕ := Fintype.card T
            let e : T ≃ Fin N := Fintype.equivFin T
            obtain ⟨pmin, _hpmin_mem, hpmin_min⟩ :=
              Finset.exists_min_image (Finset.univ : Finset T)
                (fun p : T => p.1.1) Finset.univ_nonempty
            have hpmin_gt : a < pmin.1.1 := (hTsub pmin.1 pmin.2).1.1
            let gap : ℝ := min (pmin.1.1 - a) (b - a)
            have hgap : 0 < gap := by
              dsimp [gap]
              exact lt_min (by linarith) (by linarith)
            let pad : ℕ → ℝ := fun n => a + gap / ((n : ℝ) + 2)
            have hpad_inj : Function.Injective pad := by
              intro n m hnm
              have h1 : gap / ((n : ℝ) + 2) = gap / ((m : ℝ) + 2) := by
                dsimp [pad] at hnm
                linarith
              have hnpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
              have hmpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
              field_simp [ne_of_gt hgap, ne_of_gt hnpos, ne_of_gt hmpos] at h1
              norm_cast at h1
              omega
            have hpad_lt : ∀ n : ℕ, ∀ p : T, pad n < p.1.1 := by
              intro n p
              have hfrac_lt : gap / ((n : ℝ) + 2) < gap := by
                rw [div_lt_iff₀ (by positivity)]
                have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by
                  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                  linarith
                nlinarith
              have hpad_lt_a : pad n < a + gap := by
                dsimp [pad]
                linarith
              have hgap_le : gap ≤ p.1.1 - a := by
                dsimp [gap]
                exact le_trans (min_le_left _ _) (by linarith [hpmin_min p (Finset.mem_univ p)])
              linarith
            let l : ℕ → ℝ := fun n =>
              if h : n < N then (e.symm ⟨n, h⟩).1.1 else pad n
            let r : ℕ → ℝ := fun n =>
              if h : n < N then yOf (e.symm ⟨n, h⟩) else pad n
            refine ⟨l, r, ?_, ?_, ?_, ?_⟩
            · intro n
              by_cases h : n < N
              · simp only [l, r, dif_pos h]
                have hx := hTsub (e.symm ⟨n, h⟩).1 (e.symm ⟨n, h⟩).2
                have hy := hyOf (e.symm ⟨n, h⟩)
                exact ⟨le_of_lt hx.1.1, le_of_lt hy.1, le_of_lt hy.2.1⟩
              · simp only [l, r, dif_neg h]
                have hfrac_lt : gap / ((n : ℝ) + 2) < gap := by
                  rw [div_lt_iff₀ (by positivity)]
                  have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by
                    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                    linarith
                  nlinarith
                have hgap_le_b : gap ≤ b - a := by
                  dsimp [gap]; exact min_le_right _ _
                have hp_pad_a : a ≤ pad n := by
                  dsimp [pad]
                  have : 0 ≤ gap / ((n : ℝ) + 2) := by positivity
                  linarith
                have hp_pad_b : pad n ≤ b := by
                  dsimp [pad]
                  linarith
                exact ⟨hp_pad_a, le_refl _, hp_pad_b⟩
            · intro i j hij
              by_cases hi : i < N <;> by_cases hj : j < N
              · simp only [l, r, dif_pos hi, dif_pos hj]
                have hneT : (e.symm ⟨i, hi⟩ : ℝ × Set ℝ) ≠
                    (e.symm ⟨j, hj⟩ : ℝ × Set ℝ) := by
                  intro h
                  apply hij
                  have hfin : (⟨i, hi⟩ : Fin N) = ⟨j, hj⟩ :=
                    e.symm.injective (Subtype.ext h)
                  exact congrArg Fin.val hfin
                have hD := hTdisj (e.symm ⟨i, hi⟩).2
                  (e.symm ⟨j, hj⟩).2 hneT
                change Disjoint (e.symm ⟨i, hi⟩).1.2
                  (e.symm ⟨j, hj⟩).1.2 at hD
                simpa [(hyOf (e.symm ⟨i, hi⟩)).2.2.2,
                  (hyOf (e.symm ⟨j, hj⟩)).2.2.2] using hD
              · simp only [l, r, dif_pos hi, dif_neg hj]
                rw [Set.disjoint_left]
                intro z hzi hzj
                have hz_left : (e.symm ⟨i, hi⟩).1.1 ≤ z := hzi.1
                have hz_pad : z = pad j := by linarith [hzj.1, hzj.2]
                have hpadlt := hpad_lt j (e.symm ⟨i, hi⟩)
                linarith
              · simp only [l, r, dif_neg hi, dif_pos hj]
                rw [Set.disjoint_left]
                intro z hzi hzj
                have hzj_left : (e.symm ⟨j, hj⟩).1.1 ≤ z := hzj.1
                have hz_pad : z = pad i := by linarith [hzi.1, hzi.2]
                have hpadlt := hpad_lt i (e.symm ⟨j, hj⟩)
                linarith
              · simp only [l, r, dif_neg hi, dif_neg hj]
                rw [Set.disjoint_left]
                intro z hzi hzj
                have hzi' : z = pad i := by linarith [hzi.1, hzi.2]
                have hzj' : z = pad j := by linarith [hzj.1, hzj.2]
                exact hij (hpad_inj (hzi'.symm.trans hzj'))
            · intro n hn
              by_cases h : n < N
              · simp only [l, r, dif_pos h] at hn ⊢
                refine ⟨e.symm ⟨n, h⟩, (e.symm ⟨n, h⟩).2, ?_⟩
                exact (hyOf (e.symm ⟨n, h⟩)).2.2.2
              · simp only [l, r, dif_neg h] at hn
                exact (lt_irrefl _ hn).elim
            · intro p hp
              let k : Fin N := e ⟨p, hp⟩
              have hk : k.val < N := k.isLt
              refine ⟨k.val, ?_⟩
              have hek : e.symm ⟨k.val, hk⟩ = ⟨p, hp⟩ := by
                have : (⟨k.val, hk⟩ : Fin N) = k := by
                  exact Fin.ext rfl
                rw [this]
                exact e.symm_apply_apply ⟨p, hp⟩
              have hl : l k.val = p.1 := by
                simp only [l, dif_pos hk]
                rw [hek]
              have hr : r k.val = yOf ⟨p, hp⟩ := by
                simp only [r, dif_pos hk]
                rw [hek]
              rw [hl, hr]
              exact (hyOf ⟨p, hp⟩).2.2.2
        obtain ⟨l, r, hlb, hldisj, hposT, hcovT⟩ := hseq
        let Z : Set ℝ := Fbad ∪ (s \ ⋃ p ∈ T, p.2)
        have hZ : volume Z = 0 := by
          dsimp [Z]
          exact measure_union_null_iff.mpr ⟨hFbad, hTcov⟩
        have hl_sub : ∀ n : ℕ, Set.Icc (l n) (r n) ⊆ Set.Icc a b := by
          intro n z hz
          exact ⟨le_trans (hlb n).1 hz.1, le_trans hz.2 (hlb n).2.2⟩
        have hlr : ∀ n : ℕ, l n ≤ r n := fun n => (hlb n).2.1
        have hcoverZ : Set.Ioo a b ⊆
            (⋃ n : ℕ, Set.Icc (l n) (r n)) ∪ Z := by
          intro x hx
          by_cases hxF : x ∈ Fbad
          · exact Or.inr (Or.inl hxF)
          · have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
            by_cases hd : HasDerivAt h 0 x
            · have hxs : x ∈ s := ⟨hx, hd⟩
              by_cases hxU : x ∈ ⋃ p ∈ T, p.2
              · left
                simp only [Set.mem_iUnion] at hxU
                rcases hxU with ⟨p, hpT, hxp⟩
                rcases hcovT p hpT with ⟨n, hn⟩
                refine Set.mem_iUnion.mpr ⟨n, ?_⟩
                simpa [hn] using hxp
              · exact Or.inr (Or.inr ⟨hxs, hxU⟩)
            · exact (hxF ⟨hd, hx01⟩).elim
        obtain ⟨F, m, u, v, huv, huvsep, hsumu, hcovu⟩ :=
          vitali_cover_finite_gaps_measure_8365608e a b hlt Z hZ l r
            hl_sub hlr hldisj hcoverZ δ hδ
        let eF : Fin F.card ≃ {n : ℕ // n ∈ F} :=
          (Finset.equivFin F).symm
        let selL : Fin F.card → ℝ := fun i => l (eF i).1
        let selR : Fin F.card → ℝ := fun i => r (eF i).1
        have hsel_bounds : ∀ i : Fin F.card,
            a ≤ selL i ∧ selL i ≤ selR i ∧ selR i ≤ b := by
          intro i
          exact hlb (eF i).1
        have hsel_sep : ∀ i j : Fin F.card, i ≠ j →
            selR i ≤ selL j ∨ selR j ≤ selL i := by
          intro i j hij
          have hD : Disjoint (Set.Icc (selL i) (selR i))
              (Set.Icc (selL j) (selR j)) := by
            have hne : (eF i).1 ≠ (eF j).1 := by
              intro h
              exact hij (eF.injective (Subtype.ext h))
            simpa [selL, selR] using hldisj (eF i).1 (eF j).1 hne
          rw [Set.disjoint_left] at hD
          by_cases h1 : selR i ≤ selL j
          · exact Or.inl h1
          · right
            by_contra h2
            have hcj : selL j < selR i := lt_of_not_ge h1
            have hdi : selL i < selR j := lt_of_not_ge h2
            have hi_ri := (hsel_bounds i).2.1
            have hj_rj := (hsel_bounds j).2.1
            have hmax_i : max (selL i) (selL j) ∈
                Set.Icc (selL i) (selR i) :=
              ⟨le_max_left _ _, max_le hi_ri hcj.le⟩
            have hmax_j : max (selL i) (selL j) ∈
                Set.Icc (selL j) (selR j) :=
              ⟨le_max_right _ _, max_le hdi.le hj_rj⟩
            exact hD hmax_i hmax_j
        have hcover_trans : ∀ x : ℝ, a < x → x < b →
            (∃ i : Fin F.card, selL i ≤ x ∧ x ≤ selR i) ∨
            (∃ j : Fin m, u j < x ∧ x < v j) := by
          intro x hxa hxb
          rcases hcovu x hxa hxb with ⟨n, hnF, hxI⟩ | hg
          · left
            let ki : Fin F.card := (Finset.equivFin F) ⟨n, hnF⟩
            refine ⟨ki, ?_⟩
            have heFki : (eF ki).1 = n := by
              dsimp [eF, ki]
              simp
            simpa [selL, selR, heFki] using hxI
          · right
            exact hg
        obtain ⟨ng, ga, gb, hgab, hgsep, hgdisj, hgsum, hgcover, htele⟩ :=
          finite_selected_intervals_complement_gaps_ea4ca668 a b δ hlt hδ
            F.card m selL selR u v hsel_bounds hsel_sep huv huvsep hsumu
            hcover_trans
        have hterm_sel : ∀ i : Fin F.card,
            |h (selR i) - h (selL i)| ≤ ρ * (selR i - selL i) := by
          intro i
          let n : ℕ := (eF i).1
          have hnF : n ∈ F := (eF i).2
          change |h (r n) - h (l n)| ≤ ρ * (r n - l n)
          rcases lt_or_eq_of_le (hlr n) with hltn | heqn
          · obtain ⟨p, hpT, hpI⟩ := hposT n hltn
            rcases hTfam p hpT with ⟨y, hxy, hyb, hbound, hI⟩
            have hIeq : Set.Icc (l n) (r n) = Set.Icc p.1 y := by
              rw [← hpI, hI]
            have hp_mem : p.1 ∈ Set.Icc (l n) (r n) := by
              rw [hIeq]
              exact ⟨le_rfl, hxy.le⟩
            have l_mem : l n ∈ Set.Icc p.1 y := by
              rw [← hIeq]
              exact ⟨le_rfl, hlr n⟩
            have hx_eq : p.1 = l n := le_antisymm l_mem.1 hp_mem.1
            have y_mem : y ∈ Set.Icc (l n) (r n) := by
              rw [hIeq]
              exact ⟨hxy.le, le_rfl⟩
            have r_mem : r n ∈ Set.Icc p.1 y := by
              rw [← hIeq]
              exact ⟨hlr n, le_rfl⟩
            have hy_eq : y = r n := le_antisymm y_mem.2 r_mem.2
            simpa [hx_eq, hy_eq] using hbound
          · simp [heqn]
        have hsum_sel_le : (∑ i : Fin F.card, (selR i - selL i)) ≤ b - a := by
          have hlen_nonneg : ∀ i : Fin F.card, 0 ≤ selR i - selL i :=
            fun i => sub_nonneg.mpr (hsel_bounds i).2.1
          have hpair : Pairwise (Function.onFun Disjoint
              fun i : Fin F.card => Set.Icc (selL i) (selR i)) := by
            intro i j hij
            have hne : (eF i).1 ≠ (eF j).1 := by
              intro h
              exact hij (eF.injective (Subtype.ext h))
            simpa [selL, selR] using hldisj (eF i).1 (eF j).1 hne
          have hmu_union : volume
              (⋃ i : Fin F.card, Set.Icc (selL i) (selR i)) =
              ∑ i : Fin F.card, ENNReal.ofReal (selR i - selL i) := by
            calc
              volume (⋃ i : Fin F.card, Set.Icc (selL i) (selR i))
                  = ∑' i : Fin F.card,
                      volume (Set.Icc (selL i) (selR i)) :=
                    MeasureTheory.measure_iUnion hpair
                      (fun i => measurableSet_Icc)
              _ = ∑ i : Fin F.card,
                      volume (Set.Icc (selL i) (selR i)) := tsum_fintype _
              _ = ∑ i : Fin F.card,
                      ENNReal.ofReal (selR i - selL i) := by
                    refine Finset.sum_congr rfl ?_
                    intro i _hi
                    rw [Real.volume_Icc]
          have hlemu : volume
              (⋃ i : Fin F.card, Set.Icc (selL i) (selR i)) ≤
              volume (Set.Icc a b) := by
            apply measure_mono
            intro x hx
            rw [Set.mem_iUnion] at hx
            rcases hx with ⟨i, hxi⟩
            exact ⟨le_trans (hsel_bounds i).1 hxi.1,
              le_trans hxi.2 (hsel_bounds i).2.2⟩
          have hENN : ENNReal.ofReal
              (∑ i : Fin F.card, (selR i - selL i)) ≤
              ENNReal.ofReal (b - a) := by
            have hofsum : ENNReal.ofReal
                (∑ i : Fin F.card, (selR i - selL i)) =
                ∑ i : Fin F.card, ENNReal.ofReal (selR i - selL i) := by
              simpa using (ENNReal.ofReal_sum_of_nonneg
                (s := Finset.univ) (fun i _ => hlen_nonneg i))
            rw [hofsum]
            rw [← hmu_union]
            calc
              volume (⋃ i : Fin F.card, Set.Icc (selL i) (selR i))
                  ≤ volume (Set.Icc a b) := hlemu
              _ = ENNReal.ofReal (b - a) := Real.volume_Icc
          exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hENN
        have hsum_sel_bound : (∑ i : Fin F.card,
            |h (selR i) - h (selL i)|) ≤ ρ * (b - a) := by
          calc
            (∑ i : Fin F.card, |h (selR i) - h (selL i)|)
                ≤ ∑ i : Fin F.card, ρ * (selR i - selL i) :=
                  Finset.sum_le_sum (fun i _ => hterm_sel i)
            _ = ρ * ∑ i : Fin F.card, (selR i - selL i) := by
                  exact (Finset.mul_sum _ _ _).symm
            _ ≤ ρ * (b - a) :=
                  mul_le_mul_of_nonneg_left hsum_sel_le hρ.le
        have hga_AC_bounds : ∀ i : Fin ng,
            0 ≤ ga i ∧ ga i < gb i ∧ gb i ≤ 1 := by
          intro i
          rcases hgab i with ⟨h1, h2, h3⟩
          exact ⟨le_trans ha h1, h2, le_trans h3 hb⟩
        have hga_inc : (∑ i : Fin ng, |h (gb i) - h (ga i)|) < ζ :=
          hACδ ng ga gb hga_AC_bounds hgsep hgsum
        have habs_le : |h b - h a| ≤ ρ * (b - a) + ζ := by
          have htele_h := htele h
          calc
            |h b - h a| ≤ (∑ i : Fin F.card,
                |h (selR i) - h (selL i)|) +
                (∑ i : Fin ng, |h (gb i) - h (ga i)|) := htele_h
            _ ≤ ρ * (b - a) + ζ :=
                add_le_add hsum_sel_bound (le_of_lt hga_inc)
        have hρprod : ρ * (b - a) < η / 2 := by
          dsimp [ρ]
          have hfrac : (b - a) / (4 * (b - a + 1)) < (1 : ℝ) / 2 := by
            rw [div_lt_iff₀ hden]
            nlinarith
          calc
            η / (4 * (b - a + 1)) * (b - a)
                = η * ((b - a) / (4 * (b - a + 1))) := by ring
            _ < η * (1 / 2) := mul_lt_mul_of_pos_left hfrac hη
            _ = η / 2 := by ring
        have hfinal_lt : ρ * (b - a) + ζ < η := by
          dsimp [ζ]
          linarith
        exact lt_of_le_of_lt habs_le hfinal_lt
      by_contra hne
      have hp : 0 < |h b - h a| := abs_pos.mpr (sub_ne_zero.mpr hne)
      exact (lt_irrefl _) (hmain |h b - h a| hp)
  constructor
  · intro x hx
    exact hconst 0 x (by norm_num) hx.1 hx.2
  · exact hconst
  /- @proof-region region.target-node.session.3a03ef0be4e5cdca end -/

end Statlib.Imported

