import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2070298603_29fabf4c_35e1fdbe
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_2622816476_891c7891_5fd54e58
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_4001735757_1e105f96_ef85f9a6

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem brownian_scan_representation_a4b2f0a8 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega) (B : ℝ≥0 → Omega → ℝ)
    (hB : T21StandardBrownian (Q : Measure Omega) B)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
    let L : ℝ := b - a
    let penalty (x : ℝ) : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 / x))
    let score (s t : ℝ) (w : Omega) : ℝ :=
      |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) - penalty (t - s)
    let scores (minLen : ℝ) (w : Omega) : Set ℝ :=
      {z | ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ minLen ≤ t - s ∧ z = score s t w}
    let endpoint (u : ℚ) : ℝ := a + L * (u : ℝ)
    let rationalScan (minLen : ℝ) (w : Omega) : ℝ :=
      (sSup {z : EReal | ∃ u v : ℚ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
        minLen ≤ endpoint v - endpoint u ∧
        z = (score (endpoint u) (endpoint v) w : EReal)}).toReal
    let restrictedScan (d : ℝ) (w : Omega) : ℝ :=
      (sSup ((fun z : ℝ => (z : EReal)) '' scores (d * L) w)).toReal
    AEMeasurable (t21BrownianScan B a b) (Q : Measure Omega) ∧
    AEMeasurable (fun w : Omega => sSup (scores 0 w)) (Q : Measure Omega) ∧
    Measurable (rationalScan 0) ∧
    (∀ᵐ w ∂(Q : Measure Omega),
      (scores 0 w).Nonempty ∧ BddAbove (scores 0 w) ∧
      0 ≤ sSup (scores 0 w) ∧
      t21BrownianScan B a b w = sSup (scores 0 w) ∧
      t21BrownianScan B a b w = rationalScan 0 w) ∧
    (∀ d : ℝ, 0 < d → d < 1 →
      AEMeasurable (restrictedScan d) (Q : Measure Omega) ∧
      AEMeasurable (fun w : Omega => sSup (scores (d * L) w)) (Q : Measure Omega) ∧
      Measurable (rationalScan (d * L)) ∧
      (∀ᵐ w ∂(Q : Measure Omega),
        (scores (d * L) w).Nonempty ∧ BddAbove (scores (d * L) w) ∧
        restrictedScan d w = sSup (scores (d * L) w) ∧
        restrictedScan d w = rationalScan (d * L) w)) ∧
    (∀ cutoffs : ℕ → ℝ,
      (∀ m : ℕ, 0 < cutoffs m ∧ cutoffs m < 1) →
      Antitone cutoffs → Tendsto cutoffs atTop (𝓝 (0 : ℝ)) →
      ∀ᵐ w ∂(Q : Measure Omega),
        Monotone (fun m : ℕ => restrictedScan (cutoffs m) w) ∧
        Tendsto (fun m : ℕ => restrictedScan (cutoffs m) w) atTop
          (𝓝 (t21BrownianScan B a b w))) := by
  /- @proof-region region.target-node.session.abaea974bec20ae8 begin -/
  intro Omega _ Q B hB a b ha hab hb
  dsimp only
  let L : ℝ := b - a
  let penalty (x : ℝ) : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 / x))
  let score (s t : ℝ) (w : Omega) : ℝ :=
    |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) - penalty (t - s)
  let scores (c : ℝ) (w : Omega) : Set ℝ :=
    {z | ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ c ≤ t - s ∧ z = score s t w}
  have hL : 0 < L := sub_pos.mpr hab
  have hne (c : ℝ) (hc : c ≤ L) (w : Omega) : (scores c w).Nonempty :=
    ⟨score a b w, a, b, le_rfl, hab, le_rfl, hc, rfl⟩
  have hsub (c d : ℝ) (hcd : c ≤ d) (w : Omega) : scores d w ⊆ scores c w := by
    rintro z ⟨s, t, hs, hst, ht, hl, rfl⟩
    exact ⟨s, t, hs, hst, ht, hcd.trans hl, rfl⟩
  have hfull (w : Omega) : t21BrownianScan B a b w =
      (sSup ((fun z : ℝ => (z : EReal)) '' scores 0 w)).toReal := by
    unfold t21BrownianScan
    apply congrArg EReal.toReal
    apply congrArg (sSup : Set EReal → EReal)
    ext z
    constructor
    · rintro ⟨s, t, hs, hst, ht, rfl⟩
      exact ⟨score s t w, ⟨s, t, hs, hst, ht, sub_nonneg.mpr hst.le, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨s, t, hs, hst, ht, _, rfl⟩, rfl⟩
      exact ⟨s, t, hs, hst, ht, rfl⟩
  have hbounded : ∀ᵐ w ∂(Q : Measure Omega), BddAbove (scores 0 w) := by
    filter_upwards [brownian_unit_scores_bdd_above_1e105f96 Q B hB] with w hw
    obtain ⟨C, hC⟩ := hw
    refine ⟨C, ?_⟩
    rintro z ⟨s, t, hs, hst, ht, _, rfl⟩
    exact hC s t (ha.trans hs) hst (ht.trans hb)
  have hnonneg : ∀ᵐ w ∂(Q : Measure Omega), 0 ≤ sSup (scores 0 w) := by
    filter_upwards [hbounded, brownian_scores_near_nonnegative_891c7891 Q B hB a b ha hab hb]
      with w hw hn
    by_contra! h
    obtain ⟨s, t, hs, hst, ht, hz⟩ := hn (-sSup (scores 0 w)) (by linarith)
    have hm : score s t w ∈ scores 0 w := ⟨s, t, hs, hst, ht, sub_nonneg.mpr hst.le, rfl⟩
    have hle := le_csSup hw hm
    change - -sSup (scores 0 w) < score s t w at hz
    linarith
  let endpoint (u : ℚ) : ℝ := a + L * (u : ℝ)
  let ratScores (c : ℝ) (w : Omega) : Set EReal :=
    {z | ∃ u v : ℚ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ c ≤ endpoint v - endpoint u ∧
      z = (score (endpoint u) (endpoint v) w : EReal)}
  let ratScan (c : ℝ) (w : Omega) : ℝ := (sSup (ratScores c w)).toReal
  let resScan (d : ℝ) (w : Omega) : ℝ :=
    (sSup ((fun z : ℝ => (z : EReal)) '' scores (d * L) w)).toReal
  have hmScore (s t : ℝ) : Measurable (score s t) := by
    exact (((hB.measurable_eval t.toNNReal).sub (hB.measurable_eval s.toNNReal)).abs.div_const
      (Real.sqrt (t - s))).sub_const (penalty (t - s))
  have hmRat (c : ℝ) : Measurable (ratScan c) := by
    let I := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧
      c ≤ endpoint p.2 - endpoint p.1}
    let f (p : I) (w : Omega) : EReal := (score (endpoint p.1.1) (endpoint p.1.2) w : EReal)
    have heq (w : Omega) : sSup (ratScores c w) = ⨆ p : I, f p w := by
      apply le_antisymm
      · apply sSup_le
        rintro z ⟨u, v, hu, huv, hv, hl, rfl⟩
        exact le_iSup (fun p : I => f p w) ⟨(u, v), hu, huv, hv, hl⟩
      · apply iSup_le
        rintro ⟨⟨u, v⟩, hu, huv, hv, hl⟩
        exact le_sSup ⟨u, v, hu, huv, hv, hl, rfl⟩
    simp only [ratScan, heq]
    exact (Measurable.iSup fun p : I => (hmScore (endpoint p.1.1) (endpoint p.1.2)).coe_real_ereal).ereal_toReal
  have hreal (S : Set ℝ) (hneS : S.Nonempty) (hbS : BddAbove S) :
      (sSup ((fun z : ℝ => (z : EReal)) '' S)).toReal = sSup S := by
    let T := (fun z : ℝ => (z : EReal)) '' S
    have hle : sSup T ≤ ((sSup S : ℝ) : EReal) := by
      apply sSup_le
      rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (le_csSup hbS hx)
    obtain ⟨x, hx⟩ := hneS
    have hbot : ⊥ < sSup T := (EReal.bot_lt_coe x).trans_le (le_sSup ⟨x, hx, rfl⟩)
    have htop : sSup T < ⊤ := hle.trans_lt (EReal.coe_lt_top _)
    have hc := EReal.coe_toReal htop.ne hbot.ne'
    change (sSup T).toReal = sSup S
    apply le_antisymm
    · exact EReal.coe_le_coe_iff.mp (hc.trans_le hle)
    · apply csSup_le ⟨x, hx⟩
      intro y hy
      exact EReal.coe_le_coe_iff.mp ((le_sSup (show (y : EReal) ∈ T from ⟨y, hy, rfl⟩)).trans_eq hc.symm)
  have hcontScore (w : Omega) (hw : Continuous (fun t : ℝ≥0 => B t w))
      (s t : ℝ) (hst : s < t) : ContinuousAt (fun p : ℝ × ℝ => score p.1 p.2 w) (s,t) := by
    have hpath : Continuous (fun x : ℝ => B x.toNNReal w) := hw.comp continuous_real_toNNReal
    have hs : ContinuousAt (fun p : ℝ × ℝ => B p.1.toNNReal w) (s,t) :=
      (hpath.comp continuous_fst).continuousAt
    have ht : ContinuousAt (fun p : ℝ × ℝ => B p.2.toNNReal w) (s,t) :=
      (hpath.comp continuous_snd).continuousAt
    have hd : ContinuousAt (fun p : ℝ × ℝ => p.2 - p.1) (s,t) :=
      (continuous_snd.sub continuous_fst).continuousAt
    have hpos : 0 < t - s := sub_pos.mpr hst
    have hquot : ContinuousAt (fun p : ℝ × ℝ => Real.exp 1 / (p.2 - p.1)) (s,t) :=
      continuousAt_const.div hd hpos.ne'
    have hl : ContinuousAt (fun p : ℝ × ℝ => Real.log (Real.exp 1 / (p.2 - p.1))) (s,t) := by
      have hlog : ContinuousAt Real.log ((fun p : ℝ × ℝ => Real.exp 1 / (p.2 - p.1)) (s,t)) :=
        Real.continuousAt_log (div_pos (Real.exp_pos 1) hpos).ne'
      exact ContinuousAt.comp (f := fun p : ℝ × ℝ => Real.exp 1 / (p.2 - p.1)) hlog hquot
    have hsd := Real.continuous_sqrt.continuousAt.comp hd
    have hsl : ContinuousAt (fun p : ℝ × ℝ => Real.sqrt (2 * Real.log (Real.exp 1 / (p.2 - p.1)))) (s,t) := by
      have hm : ContinuousAt (fun p : ℝ × ℝ => 2 * Real.log (Real.exp 1 / (p.2 - p.1))) (s,t) :=
        continuousAt_const.mul hl
      exact Real.continuous_sqrt.continuousAt.comp hm
    exact ((ht.sub hs).abs.div hsd (Real.sqrt_pos.2 hpos).ne').sub hsl
  have hleft (s : ℝ) (hs : a ≤ s) (δ : ℝ) (hδ : 0 < δ) :
      ∃ u : ℚ, 0 ≤ u ∧ endpoint u ≤ s ∧ s - δ < endpoint u := by
    by_cases he : s = a
    · subst s
      exact ⟨0, le_rfl, by simp [endpoint], by simpa [endpoint] using sub_lt_self a hδ⟩
    · have has : a < s := lt_of_le_of_ne hs (Ne.symm he)
      have hgap : max 0 ((s - δ - a) / L) < (s - a) / L := by
        apply max_lt
        · exact div_pos (sub_pos.mpr has) hL
        · exact (div_lt_div_iff_of_pos_right hL).mpr (by linarith)
      obtain ⟨u, hu, hus⟩ := exists_rat_btwn hgap
      have h0 : (0 : ℝ) < (u : ℝ) := (le_max_left _ _).trans_lt hu
      refine ⟨u, by exact_mod_cast h0.le, ?_, ?_⟩
      · have h := (lt_div_iff₀ hL).mp hus
        dsimp [endpoint]
        rw [mul_comm L]
        linarith
      · have h := (div_lt_iff₀ hL).mp ((le_max_right _ _).trans_lt hu)
        dsimp [endpoint]
        rw [mul_comm L]
        linarith
  have hright (t : ℝ) (ht : t ≤ b) (δ : ℝ) (hδ : 0 < δ) :
      ∃ v : ℚ, v ≤ 1 ∧ t ≤ endpoint v ∧ endpoint v < t + δ := by
    by_cases he : t = b
    · subst t
      have hv : endpoint 1 = b := by simp [endpoint, L]
      exact ⟨1, le_rfl, hv.ge, hv ▸ lt_add_of_pos_right b hδ⟩
    · have htb : t < b := lt_of_le_of_ne ht he
      have hgap : (t - a) / L < min 1 ((t + δ - a) / L) := by
        apply lt_min
        · apply (div_lt_iff₀ hL).mpr
          dsimp [L]
          linarith
        · exact (div_lt_div_iff_of_pos_right hL).mpr (by linarith)
      obtain ⟨v, htv, hv⟩ := exists_rat_btwn hgap
      have h1 : (v : ℝ) < 1 := hv.trans_le (min_le_left _ _)
      refine ⟨v, by exact_mod_cast h1.le, ?_, ?_⟩
      · have h := (div_lt_iff₀ hL).mp htv
        dsimp [endpoint]
        rw [mul_comm L]
        linarith
      · have h := (lt_div_iff₀ hL).mp (hv.trans_le (min_le_right _ _))
        dsimp [endpoint]
        rw [mul_comm L]
        linarith
  have hmonoEnd : StrictMono endpoint := by
    intro u v huv
    have hc : (u : ℝ) < (v : ℝ) := Rat.cast_lt.mpr huv
    simpa only [endpoint, add_comm a] using add_lt_add_left (mul_lt_mul_of_pos_left hc hL) a
  have hends (u v : ℚ) (hu : 0 ≤ u) (hv : v ≤ 1) : a ≤ endpoint u ∧ endpoint v ≤ b := by
    have ha0 : endpoint 0 = a := by simp [endpoint]
    have hb1 : endpoint 1 = b := by simp [endpoint, L]
    exact ⟨ha0 ▸ hmonoEnd.monotone hu, hb1 ▸ hmonoEnd.monotone hv⟩
  have hsupRat (w : Omega) (hw : Continuous (fun t : ℝ≥0 => B t w))
      (c : ℝ) (hc : c ≤ L) (hbc : BddAbove (scores c w)) :
      sSup (ratScores c w) = ((sSup (scores c w) : ℝ) : EReal) := by
    let S := sSup (scores c w)
    let R := sSup (ratScores c w)
    have hle : R ≤ (S : EReal) := by
      apply sSup_le
      rintro z ⟨u, v, hu, huv, hv, hl, rfl⟩
      obtain ⟨hs, ht⟩ := hends u v hu hv
      exact EReal.coe_le_coe_iff.mpr (le_csSup hbc ⟨endpoint u, endpoint v, hs, hmonoEnd huv, ht, hl, rfl⟩)
    have he0 : endpoint 0 = a := by simp [endpoint]
    have he1 : endpoint 1 = b := by simp [endpoint, L]
    have hmem : (score a b w : EReal) ∈ ratScores c w := by
      refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, ?_, ?_⟩
      · simpa only [he0, he1] using hc
      · rw [he0, he1]
    have hR := EReal.coe_toReal (hle.trans_lt (EReal.coe_lt_top S)).ne
      ((EReal.bot_lt_coe (score a b w)).trans_le (le_sSup hmem)).ne'
    apply le_antisymm hle
    rw [← hR, EReal.coe_le_coe_iff]
    apply csSup_le (hne c hc w)
    rintro z ⟨s, t, hs, hst, ht, hl, rfl⟩
    by_contra! hbad
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcontScore w hw s t hst)
      (score s t w - R.toReal) (sub_pos.mpr hbad)
    obtain ⟨u, hu, hus, huδ⟩ := hleft s hs δ hδ
    obtain ⟨v, hv, htv, hvδ⟩ := hright t ht δ hδ
    have huv : u < v := by
      by_contra! hvu
      exact (hus.trans_lt (hst.trans_le htv)).not_ge (hmonoEnd.monotone hvu)
    have hd : dist (endpoint u, endpoint v) (s,t) < δ := by
      rw [Prod.dist_eq]
      apply max_lt
      · change dist (endpoint u) s < δ
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      · change dist (endpoint v) t < δ
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    have hnear := hclose hd
    change dist (score (endpoint u) (endpoint v) w) (score s t w) < _ at hnear
    rw [Real.dist_eq, abs_lt] at hnear
    have hm : (score (endpoint u) (endpoint v) w : EReal) ∈ ratScores c w :=
      ⟨u, v, hu, huv, hv, by linarith, rfl⟩
    have hub : score (endpoint u) (endpoint v) w ≤ R.toReal :=
      EReal.coe_le_coe_iff.mp ((le_sSup hm).trans_eq hR.symm)
    linarith [hnear.1]
  have hident (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ L) :
      ∀ᵐ w ∂(Q : Measure Omega), (scores c w).Nonempty ∧ BddAbove (scores c w) ∧
        (sSup ((fun z : ℝ => (z : EReal)) '' scores c w)).toReal = sSup (scores c w) ∧
        sSup (scores c w) = ratScan c w := by
    filter_upwards [hB.continuous_ae, hbounded] with w hw hb0
    have hN := hne c hc w
    have hD : BddAbove (scores c w) := hb0.mono (hsub 0 c hc0 w)
    refine ⟨hN, hD, hreal _ hN hD, ?_⟩
    change sSup (scores c w) = (sSup (ratScores c w)).toReal
    rw [hsupRat w hw c hc hD, EReal.toReal_coe]
  have hu : ∀ᵐ w ∂(Q : Measure Omega),
      (scores 0 w).Nonempty ∧ BddAbove (scores 0 w) ∧ 0 ≤ sSup (scores 0 w) ∧
        t21BrownianScan B a b w = sSup (scores 0 w) ∧ t21BrownianScan B a b w = ratScan 0 w := by
    filter_upwards [hident 0 le_rfl hL.le, hnonneg] with w hi hn
    obtain ⟨hN, hD, hE, hR⟩ := hi
    exact ⟨hN, hD, hn, (hfull w).trans hE, (hfull w).trans (hE.trans hR)⟩
  have haes (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ L) :
      AEMeasurable (fun w => sSup (scores c w)) (Q : Measure Omega) := by
    apply (hmRat c).aemeasurable.congr
    filter_upwards [hident c hc0 hc] with w h
    exact h.2.2.2.symm
  change AEMeasurable (t21BrownianScan B a b) (Q : Measure Omega) ∧
    AEMeasurable (fun w => sSup (scores 0 w)) (Q : Measure Omega) ∧ Measurable (ratScan 0) ∧
    (∀ᵐ w ∂(Q : Measure Omega), (scores 0 w).Nonempty ∧ BddAbove (scores 0 w) ∧
      0 ≤ sSup (scores 0 w) ∧ t21BrownianScan B a b w = sSup (scores 0 w) ∧
      t21BrownianScan B a b w = ratScan 0 w) ∧ _
  refine ⟨?_, haes 0 le_rfl hL.le, hmRat 0, hu, ?_, ?_⟩
  · apply (hmRat 0).aemeasurable.congr
    filter_upwards [hu] with w h
    exact h.2.2.2.2.symm
  · intro d hd hd1
    have hc0 : 0 ≤ d * L := mul_nonneg hd.le hL.le
    have hc : d * L ≤ L := by simpa using mul_le_mul_of_nonneg_right hd1.le hL.le
    have hId : ∀ᵐ w ∂(Q : Measure Omega), (scores (d * L) w).Nonempty ∧
        BddAbove (scores (d * L) w) ∧ resScan d w = sSup (scores (d * L) w) ∧
        resScan d w = ratScan (d * L) w := by
      filter_upwards [hident (d * L) hc0 hc] with w h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.1.trans h.2.2.2⟩
    refine ⟨?_, haes _ hc0 hc, hmRat _, hId⟩
    apply (hmRat (d * L)).aemeasurable.congr
    filter_upwards [hId] with w h
    exact h.2.2.2.symm
  · intro cutoffs hcuts hanti hlim
    filter_upwards [hu] with w hw
    change Monotone (fun m => resScan (cutoffs m) w) ∧
      Tendsto (fun m => resScan (cutoffs m) w) atTop (𝓝 (t21BrownianScan B a b w))
    let F (m : ℕ) := sSup (scores (cutoffs m * L) w)
    have hn (m : ℕ) : (scores (cutoffs m * L) w).Nonempty :=
      hne _ (by simpa using mul_le_mul_of_nonneg_right (hcuts m).2.le hL.le) w
    have hinc (m : ℕ) : scores (cutoffs m * L) w ⊆ scores 0 w :=
      hsub _ _ (mul_nonneg (hcuts m).1.le hL.le) w
    have hd (m : ℕ) : BddAbove (scores (cutoffs m * L) w) := hw.2.1.mono (hinc m)
    have hEq : (fun m => resScan (cutoffs m) w) = F := by
      funext m
      exact hreal _ (hn m) (hd m)
    rw [hEq, hw.2.2.2.1]
    have hmon : Monotone F := by
      intro i j hij
      exact csSup_le_csSup (hd j) (hn i)
        (hsub _ _ (mul_le_mul_of_nonneg_right (hanti hij) hL.le) w)
    have hub (m : ℕ) : F m ≤ sSup (scores 0 w) := csSup_le_csSup hw.2.1 (hn m) (hinc m)
    have hbd : BddAbove (Set.range F) := by
      refine ⟨sSup (scores 0 w), ?_⟩
      rintro x ⟨m, rfl⟩
      exact hub m
    have hsup : (⨆ m, F m) = sSup (scores 0 w) := by
      apply le_antisymm (ciSup_le hub)
      apply csSup_le hw.1
      rintro z ⟨s, t, hs, hst, ht, _, rfl⟩
      have hlen : 0 < t - s := sub_pos.mpr hst
      have hzero : Tendsto (fun m => cutoffs m * L) atTop (𝓝 (0 : ℝ)) := by
        simpa only [zero_mul] using hlim.mul_const L
      obtain ⟨m, hm⟩ := ((tendsto_order.mp hzero).2 (t - s) hlen).exists
      have hz : score s t w ∈ scores (cutoffs m * L) w := ⟨s, t, hs, hst, ht, hm.le, rfl⟩
      exact (le_csSup (hd m) hz).trans (le_ciSup hbd m)
    exact ⟨hmon, hsup ▸ tendsto_atTop_ciSup hmon hbd⟩
  /- @proof-region region.target-node.session.abaea974bec20ae8 end -/

end Statlib.Imported

