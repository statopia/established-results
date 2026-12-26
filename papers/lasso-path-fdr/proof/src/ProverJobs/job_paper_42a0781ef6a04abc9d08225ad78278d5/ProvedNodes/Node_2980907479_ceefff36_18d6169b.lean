import Statlib.StatFoundation.RandomVariable.Gaussian.Standard
import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_300425322_a72c93f7_327afd1c

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5
open scoped NNReal
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported

open scoped NNReal
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem mixed_risk_phase_geometry_ceefff36 : ∀ (delta : ℝ) (hDelta : 0 < delta),
    let R : ℝ → ℝ := fun t => 2 * lassoH t
    let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
    let e : ℝ := lassoEpsStar delta
    let roots : ℝ → Set ℝ := fun a => {t : ℝ | 0 < t ∧ lassoRisk a t = delta}
    let D : Set ℝ := {a : ℝ | 0 < a ∧ a < 1 ∧ (1 ≤ delta ∨ a ≤ e)}
    let T : ℝ → ℝ := fun a => sSup (roots a)
    (∀ t : ℝ, R t = delta ↔ t = lassoAlphaZero delta) ∧
    StrictAnti R ∧ Filter.Tendsto R Filter.atTop (nhds (0 : ℝ)) ∧
    (delta < 1 →
      0 < e ∧ e < 1 ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        (a < e → ∃ tLo tHi : ℝ, tLo < tHi ∧ roots a = {tLo, tHi}) ∧
        (a = e → ∃! t : ℝ, t ∈ roots a) ∧
        (e < a → roots a = ∅)) ∧
      (∀ a t : ℝ, 0 < a → a < 1 → 0 < t → lassoRisk a t < delta → a < e)) ∧
    (1 ≤ delta → ∀ a : ℝ, 0 < a → a < 1 → ∃! t : ℝ, t ∈ roots a) ∧
    StrictAntiOn T D ∧ ContinuousOn T D ∧
    Filter.Tendsto T (nhdsWithin (0 : ℝ) D) Filter.atTop ∧
    (∀ a : ℝ, a ∈ D →
      IsGreatest (roots a) (T a) ∧
      max (0 : ℝ) (lassoAlphaZero delta) < T a ∧
      (∀ s : ℝ, T a < s → delta < lassoRisk a s) ∧
      (delta < 1 ∧ a = e →
        (1 - a) * b (T a) + a = delta ∧ HasDerivAt (lassoRisk a) 0 (T a)) ∧
      (¬ (delta < 1 ∧ a = e) →
        (1 - a) * b (T a) + a < delta ∧ 0 < deriv (lassoRisk a) (T a))) := by
  /- @proof-region region.target-node.session.57ba66d45f56a848 begin -/
  intro delta hDelta R b e roots D T
  have risk_eq (a t : ℝ) : lassoRisk a t = (1 - a) * R t + a * (1 + t ^ 2) := by
    unfold lassoRisk R
    ring
  have root_mem (a t : ℝ) : t ∈ roots a ↔ 0 < t ∧ lassoRisk a t = delta := Iff.rfl
  have domain_mem (a : ℝ) : a ∈ D ↔ 0 < a ∧ a < 1 ∧ (1 ≤ delta ∨ a ≤ e) := Iff.rfl
  have cont_weight (t : ℝ) : Continuous (fun a : ℝ => lassoRisk a t) := by
    simp only [risk_eq]
    fun_prop
  obtain ⟨Pzero, gaussian, Ranti, Rlim⟩ := lasso_gaussian_tail_profile_a72c93f7
  change StrictAnti R at Ranti
  change Filter.Tendsto R Filter.atTop (nhds (0 : ℝ)) at Rlim
  have Rpos (t : ℝ) : 0 < R t := (gaussian t).2.2.2.1
  have Rzero : R 0 = 1 := by
    simp [R, lassoH, Pzero]
    <;> norm_num
  have risk_zero (a : ℝ) : lassoRisk a 0 = 1 := by
    rw [risk_eq, Rzero]
    ring
  have risk_weight (t : ℝ) (ht : 0 < t) : StrictMono (fun a : ℝ => lassoRisk a t) := by
    have hh := Ranti ht
    rw [Rzero] at hh
    intro a c hac
    have hc : 0 < (c - a) * (1 + t ^ 2 - R t) := by
      exact mul_pos (sub_pos.mpr hac) (by nlinarith [sq_nonneg t])
    change lassoRisk a t < lassoRisk c t
    rw [risk_eq, risk_eq]
    linarith
  let q (a t : ℝ) : ℝ := 4 * (1-a) * (t * lassoPhi (-t) - lassoPhiDensity t) + 2*a*t
  have deriv_risk (a t : ℝ) : HasDerivAt (lassoRisk a) (q a t) t := by
    have h1 : HasDerivAt R (4 * (t * lassoPhi (-t) - lassoPhiDensity t)) t := (gaussian t).2.2.2.2
    have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2*t) t := by
      convert ((hasDerivAt_id t).pow 2).const_add (1 : ℝ) using 1 <;> simp [id] <;> ring
    convert ((h1.const_mul (1-a)).add (h2.const_mul a)) using 1
    · funext x
      exact risk_eq a x
    · dsimp [q]
      ring
  have deriv_q (a t : ℝ) : HasDerivAt (q a) (4 * (1-a) * lassoPhi (-t) + 2*a) t := by
    have hp := (gaussian t).2.2.1
    have hf : HasDerivAt lassoPhiDensity (-t * lassoPhiDensity t) t :=
      Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal t
    convert ((((hasDerivAt_id t).mul hp).sub hf).const_mul (4 * (1-a))).add
      ((hasDerivAt_id t).const_mul (2*a)) using 1 <;> simp [q, id] <;> ring
  have qmono (a : ℝ) (ha : 0 < a) (ha' : a < 1) : StrictMono (q a) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(deriv_q a t).deriv]
    have hp := mul_nonneg (show 0 ≤ 4 * (1-a) by linarith) (gaussian t).1
    linarith
  have cont_risk (a : ℝ) : Continuous (lassoRisk a) := by
    exact continuous_iff_continuousAt.mpr fun t => (deriv_risk a t).continuousAt
  have risk_lower (a : ℝ) (ha' : a < 1) (t : ℝ) : a * (1 + t ^ 2) ≤ lassoRisk a t := by
    rw [risk_eq]
    have := mul_pos (sub_pos.mpr ha') (Rpos t)
    linarith
  have risk_selection (a t : ℝ) : lassoRisk a t = (1-a)*b t + a + t*q a t/2 := by
    rw [risk_eq]
    dsimp [R, b, q, lassoH]
    ring
  have Rsmall (K : ℝ) : ∃ t : ℝ, K < t ∧ R t < delta := by
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (Rlim.eventually_lt_const hDelta)
    refine ⟨max B (K + 1), ?_, hB _ (le_max_left _ _)⟩
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have pure_root : ∀ t : ℝ, R t = delta ↔ t = lassoAlphaZero delta := by
    obtain ⟨u, hu, hRu⟩ := Rsmall 0
    let l : ℝ := -(delta + 1)
    have hl : l < 0 := by dsimp [l]; linarith
    have hP : lassoPhi 0 ≤ lassoPhi (-l) := by
      have hpanti : StrictAnti (fun x : ℝ => lassoPhi (-x)) := by
        apply strictAnti_of_deriv_neg
        intro x
        rw [(gaussian x).2.2.1.deriv]
        have := (gaussian x).2.1
        linarith
      simpa using (hpanti hl).le
    rw [Pzero] at hP
    have hRl : delta ≤ R l := by
      change delta ≤ 2 * ((1 + l ^ 2) * lassoPhi (-l) - l * lassoPhiDensity l)
      have h1 := mul_nonneg (show 0 ≤ 1 + l ^ 2 by positivity) (sub_nonneg.mpr hP)
      have h2 : l * lassoPhiDensity l ≤ 0 := by
        have hh := mul_nonneg (neg_nonneg.mpr hl.le) (gaussian l).2.1.le
        linarith
      have h3 : delta ≤ 1 + l ^ 2 := by dsimp [l]; nlinarith [sq_nonneg delta]
      linarith
    have hcont : Continuous R := continuous_iff_continuousAt.mpr fun t =>
      (gaussian t).2.2.2.2.continuousAt
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc' (hl.le.trans hu.le) hcont.continuousOn
      (show delta ∈ Set.Icc (R u) (R l) from ⟨hRu.le, hRl⟩)
    have hset : {t : ℝ | lassoH t = delta / 2} = {z} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨?_, ?_⟩
      · change lassoH z = delta / 2
        change 2 * lassoH z = delta at hz
        linarith
      · intro t ht
        change lassoH t = delta / 2 at ht
        apply Ranti.injective
        rw [hz]
        change 2 * lassoH t = delta
        linarith
    rw [lassoAlphaZero, hset, csSup_singleton]
    intro t
    rw [← hz]
    exact ⟨fun h => Ranti.injective h, fun h => congrArg R h⟩
  have large_risk (a K : ℝ) (ha : 0 < a) (ha' : a < 1) :
      ∃ u : ℝ, K < u ∧ 0 < u ∧ delta < lassoRisk a u := by
    let u := max (max K 0) (delta / a) + 1
    have huK : K < u := by dsimp [u]; linarith [le_max_left K (0 : ℝ), le_max_left (max K 0) (delta / a)]
    have hu1 : 1 ≤ u := by dsimp [u]; linarith [le_max_right K (0 : ℝ), le_max_left (max K 0) (delta / a)]
    have huD : delta / a < u := by dsimp [u]; linarith [le_max_right (max K 0) (delta / a)]
    have h1 : delta < a * u := by
      have := (div_lt_iff₀ ha).mp huD
      linarith
    have h2 : a * u ≤ a * (1 + u ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ u - 1 by linarith)]
    exact ⟨u, huK, by linarith, h1.trans_le (h2.trans (risk_lower a ha' u))⟩
  have minimizer (a : ℝ) (ha : 0 < a) (ha' : a < 1) : ∃ m : ℝ,
      0 < m ∧ q a m = 0 ∧ StrictAntiOn (lassoRisk a) (Set.Iic m) ∧
      StrictMonoOn (lassoRisk a) (Set.Ici m) := by
    have h0 : q a 0 < 0 := by
      have hh := mul_pos (show 0 < 4 * (1-a) by linarith) (gaussian 0).2.1
      dsimp [q]
      simp
      linarith
    let u := 1 + (-q a 0) / a
    have hu : 0 < u := by
      have hn := div_pos (neg_pos.mpr h0) ha
      dsimp [u]
      linarith
    have hqu : 0 < q a u := by
      have hder : ∀ t : ℝ, 0 < deriv (fun x => q a x - a*x) t := by
        intro t
        have hh := (deriv_q a t).sub ((hasDerivAt_id t).const_mul a)
        change HasDerivAt (fun x => q a x - a*x) _ t at hh
        rw [hh.deriv]
        have hp := mul_nonneg (show 0 ≤ 4 * (1-a) by linarith) (gaussian t).1
        linarith
      have hlt : q a 0 - a*0 < q a u - a*u := strictMono_of_deriv_pos hder hu
      have hau : a*u = a - q a 0 := by
        dsimp [u]
        field_simp <;> ring
      linarith
    have hcont : Continuous (q a) := continuous_iff_continuousAt.mpr fun t => (deriv_q a t).continuousAt
    obtain ⟨m, hm, hqm⟩ := intermediate_value_Icc hu.le hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (q a 0) (q a u) from ⟨h0.le, hqu.le⟩)
    have hmpos : 0 < m := by
      refine lt_of_le_of_ne hm.1 ?_
      intro h
      rw [← h] at hqm
      linarith
    refine ⟨m, hmpos, hqm, ?_, ?_⟩
    · apply strictAntiOn_of_deriv_neg (convex_Iic m) (cont_risk a).continuousOn
      intro t ht
      rw [interior_Iic] at ht
      rw [(deriv_risk a t).deriv, ← hqm]
      exact qmono a ha ha' (show t < m from ht)
    · apply strictMonoOn_of_deriv_pos (convex_Ici m) (cont_risk a).continuousOn
      intro t ht
      rw [interior_Ici] at ht
      rw [(deriv_risk a t).deriv, ← hqm]
      exact qmono a ha ha' (show m < t from ht)
  classical
  let m (a : ℝ) : ℝ := if h : 0 < a ∧ a < 1 then (minimizer a h.1 h.2).choose else 0
  have m_spec (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      0 < m a ∧ q a (m a) = 0 ∧ StrictAntiOn (lassoRisk a) (Set.Iic (m a)) ∧
      StrictMonoOn (lassoRisk a) (Set.Ici (m a)) := by
    simpa only [m, dif_pos (And.intro ha ha')] using (minimizer a ha ha').choose_spec
  let v (a : ℝ) := lassoRisk a (m a)
  have v_min (a t : ℝ) (ha : 0 < a) (ha' : a < 1) (ht : t ≠ m a) :
      v a < lassoRisk a t := by
    have hs := m_spec a ha ha'
    rcases lt_or_gt_of_ne ht with h | h
    · exact hs.2.2.1 h.le (show m a ∈ Set.Iic (m a) by change m a ≤ m a; exact le_rfl) h
    · exact hs.2.2.2 (show m a ∈ Set.Ici (m a) by change m a ≤ m a; exact le_rfl) h.le h
  have v_le (a t : ℝ) (ha : 0 < a) (ha' : a < 1) : v a ≤ lassoRisk a t := by
    by_cases h : t = m a
    · rw [h]
    · exact (v_min a t ha ha' h).le
  have v_lt_one (a : ℝ) (ha : 0 < a) (ha' : a < 1) : v a < 1 := by
    rw [← risk_zero a]
    exact v_min a 0 ha ha' (ne_of_lt (m_spec a ha ha').1)
  have v_ge (a : ℝ) (ha : 0 < a) (ha' : a < 1) : a ≤ v a := by
    have hh := risk_lower a ha' (m a)
    have hp := mul_nonneg ha.le (sq_nonneg (m a))
    change a ≤ lassoRisk a (m a)
    linarith
  have v_mono : StrictMonoOn v (Set.Ioo (0 : ℝ) 1) := by
    intro a ha c hc hac
    exact (v_le a (m c) ha.1 ha.2).trans_lt (risk_weight (m c) (m_spec c hc.1 hc.2).1 hac)
  have cont_q_weight (t : ℝ) : Continuous (fun a => q a t) := by
    dsimp [q]
    fun_prop
  have cont_m : ContinuousOn m (Set.Ioo (0 : ℝ) 1) := by
    intro a ha
    have hzero := (m_spec a ha.1 ha.2).2.1
    change Filter.Tendsto m (nhdsWithin a (Set.Ioo 0 1)) (nhds (m a))
    apply tendsto_order.mpr
    constructor
    · intro l hl
      have hq : q a l < 0 := by rw [← hzero]; exact qmono a ha.1 ha.2 hl
      have hev : ∀ᶠ c in nhdsWithin a (Set.Ioo (0 : ℝ) 1), q c l < 0 :=
        ((cont_q_weight l).continuousAt.tendsto.eventually_lt_const hq).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hev] with c hc hqc
      have hz := (m_spec c hc.1 hc.2).2.1
      by_contra! hn
      have hh := (qmono c hc.1 hc.2).monotone hn
      linarith
    · intro u hu
      have hq : 0 < q a u := by rw [← hzero]; exact qmono a ha.1 ha.2 hu
      have hev : ∀ᶠ c in nhdsWithin a (Set.Ioo (0 : ℝ) 1), 0 < q c u :=
        ((cont_q_weight u).continuousAt.tendsto.eventually_const_lt hq).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hev] with c hc hqc
      have hz := (m_spec c hc.1 hc.2).2.1
      by_contra! hn
      have hh := (qmono c hc.1 hc.2).monotone hn
      linarith
  have cont_v : ContinuousOn v (Set.Ioo (0 : ℝ) 1) := by
    have hR : Continuous R := continuous_iff_continuousAt.mpr fun t =>
      (gaussian t).2.2.2.2.continuousAt
    have hRm : ContinuousOn (fun a => R (m a)) (Set.Ioo (0 : ℝ) 1) :=
      hR.continuousOn.comp cont_m (fun _ _ => Set.mem_univ _)
    change ContinuousOn (fun a => lassoRisk a (m a)) _
    simp only [risk_eq]
    fun_prop
  have upper_exists (a : ℝ) (ha : 0 < a) (ha' : a < 1) (hv : v a ≤ delta) :
      ∃ u : ℝ, m a ≤ u ∧ u ∈ roots a := by
    obtain ⟨U, hU, -, hGu⟩ := large_risk a (m a) ha ha'
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hU.le (cont_risk a).continuousOn
      (show delta ∈ Set.Icc (lassoRisk a (m a)) (lassoRisk a U) from ⟨hv, hGu.le⟩)
    exact ⟨u, hu.1, (root_mem a u).mpr ⟨(m_spec a ha ha').1.trans_le hu.1, he⟩⟩
  have upper_eq (a u t : ℝ) (ha : 0 < a) (ha' : a < 1)
      (hu : m a ≤ u) (ht : m a ≤ t) (hru : u ∈ roots a) (hrt : t ∈ roots a) : t = u := by
    apply (m_spec a ha ha').2.2.2.injOn ht hu
    exact ((root_mem a t).mp hrt).2.trans ((root_mem a u).mp hru).2.symm
  have two_roots (a : ℝ) (ha : 0 < a) (ha' : a < 1) (hd : delta < 1) (hv : v a < delta) :
      ∃ l u : ℝ, l < u ∧ roots a = {l, u} := by
    have hm := m_spec a ha ha'
    obtain ⟨u, hu, hru⟩ := upper_exists a ha ha' hv.le
    have hmu : m a < u := by
      refine lt_of_le_of_ne hu ?_
      intro h
      have hu' := (root_mem a u).mp hru
      rw [← h] at hu'
      exact hv.ne hu'.2
    obtain ⟨l, hl, he⟩ := intermediate_value_Icc' hm.1.le (cont_risk a).continuousOn
      (show delta ∈ Set.Icc (lassoRisk a (m a)) (lassoRisk a 0) from ⟨hv.le, (risk_zero a).symm ▸ hd.le⟩)
    have hL : 0 < l := by
      refine lt_of_le_of_ne hl.1 ?_
      intro h
      rw [← h, risk_zero] at he
      exact hd.ne he.symm
    have hrl := (root_mem a l).mpr ⟨hL, he⟩
    refine ⟨l, u, lt_of_le_of_lt hl.2 hmu, ?_⟩
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ht
      by_cases htm : t ≤ m a
      · left
        apply hm.2.2.1.injOn htm hl.2
        exact ((root_mem a t).mp ht).2.trans he.symm
      · exact Or.inr (upper_eq a u t ha ha' hu (le_of_not_ge htm) hru ht)
    · rintro (rfl | rfl)
      · exact hrl
      · exact hru
  have unique_min_root (a : ℝ) (ha : 0 < a) (ha' : a < 1) (hv : v a = delta) :
      ∃! t : ℝ, t ∈ roots a := by
    refine ⟨m a, (root_mem a _).mpr ⟨(m_spec a ha ha').1, hv⟩, ?_⟩
    intro t ht
    by_contra hne
    exact (v_min a t ha ha' hne).ne (hv.trans ((root_mem a t).mp ht).2.symm)
  have no_roots (a : ℝ) (ha : 0 < a) (ha' : a < 1) (hv : delta < v a) : roots a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (hv.trans_le (v_le a t ha ha')).ne ((root_mem a t).mp ht).2.symm
  have large_unique (hd : 1 ≤ delta) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      ∃! t : ℝ, t ∈ roots a := by
    have hv := (v_lt_one a ha ha').trans_le hd
    obtain ⟨u, hu, hru⟩ := upper_exists a ha ha' hv.le
    refine ⟨u, hru, ?_⟩
    intro t ht
    have hm : m a ≤ t := by
      by_contra! hh
      have ht' := (root_mem a t).mp ht
      have hlt := (m_spec a ha ha').2.2.1
        (show (0 : ℝ) ∈ Set.Iic (m a) from (m_spec a ha ha').1.le)
        (show t ∈ Set.Iic (m a) from hh.le) ht'.1
      rw [risk_zero, ht'.2] at hlt
      exact (not_lt_of_ge hd) hlt
    exact upper_eq a u t ha ha' hu hm hru ht
  have small_weight_at (t : ℝ) (ht : 0 < t) (hr : R t < delta) :
      ∃ a : ℝ, 0 < a ∧ a < 1 ∧ lassoRisk a t < delta := by
    let C := 1 + t^2 - R t
    have hC : 0 < C := by
      have hh := Ranti ht
      rw [Rzero] at hh
      dsimp [C]
      nlinarith [sq_nonneg t]
    let a := min (1/2) ((delta - R t) / (2*C))
    have ha : 0 < a := by
      dsimp [a]
      have hpos := div_pos (sub_pos.mpr hr) (show 0 < 2*C by positivity)
      positivity
    have ha' : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbound : a * (2*C) ≤ delta - R t :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    refine ⟨a, ha, ha', ?_⟩
    rw [risk_eq]
    dsimp [C] at hbound
    linarith
  have phase (hd : delta < 1) : 0 < e ∧ e < 1 ∧ v e = delta := by
    obtain ⟨t, ht, hr⟩ := Rsmall 0
    obtain ⟨a, ha, ha', hga⟩ := small_weight_at t ht hr
    have hva := (v_le a t ha ha').trans_lt hga
    let c := (1 + delta) / 2
    have hc : 0 < c := by dsimp [c]; linarith
    have hc' : c < 1 := by dsimp [c]; linarith
    have hvc : delta < v c := lt_of_lt_of_le (by dsimp [c]; linarith) (v_ge c hc hc')
    have hac : a ≤ c := by
      by_contra! hn
      have := v_mono (show c ∈ Set.Ioo (0 : ℝ) 1 from ⟨hc, hc'⟩)
        (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨ha, ha'⟩) hn
      linarith
    have hcont : ContinuousOn v (Set.Icc a c) := cont_v.mono (by
      intro x hx
      exact ⟨ha.trans_le hx.1, hx.2.trans_lt hc'⟩)
    obtain ⟨w, hw, hvw⟩ := intermediate_value_Icc hac hcont (show delta ∈ Set.Icc (v a) (v c) from ⟨hva.le, hvc.le⟩)
    have hw0 := ha.trans_le hw.1
    have hw1 := hw.2.trans_lt hc'
    have heq : {a : ℝ | 0 < a ∧ a < 1 ∧ (∃! t : ℝ, 0 < t ∧ lassoRisk a t = delta)} = {w} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨⟨hw0, hw1, unique_min_root w hw0 hw1 hvw⟩, ?_⟩
      intro a ha
      rcases ha with ⟨ha0, ha1, hu⟩
      have hval : v a = delta := by
        rcases lt_trichotomy (v a) delta with hlt | he | hgt
        · obtain ⟨l, u, hlu, hs⟩ := two_roots a ha0 ha1 hd hlt
          obtain ⟨z, hz, hzuniq⟩ := hu
          have hl : l ∈ roots a := by simp [hs]
          have hU : u ∈ roots a := by simp [hs]
          exact False.elim (hlu.ne ((hzuniq l hl).trans (hzuniq u hU).symm))
        · exact he
        · obtain ⟨z, hz, -⟩ := hu
          have hz' : z ∈ roots a := hz
          rw [no_roots a ha0 ha1 hgt] at hz'
          exact False.elim hz'
      apply v_mono.injOn (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨ha0, ha1⟩)
        (show w ∈ Set.Ioo (0 : ℝ) 1 from ⟨hw0, hw1⟩)
      exact hval.trans hvw.symm
    have he : e = w := by change lassoEpsStar delta = _; rw [lassoEpsStar, heq, csSup_singleton]
    rw [he]
    exact ⟨hw0, hw1, hvw⟩
  have phase_lt (hd : delta < 1) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
      v a < delta ↔ a < e := by
    obtain ⟨he, he', hv⟩ := phase hd
    rw [← hv]
    have hA : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha, ha'⟩
    have hE : e ∈ Set.Ioo (0 : ℝ) 1 := ⟨he, he'⟩
    exact ⟨fun hh => lt_of_not_ge (fun hn => (not_le_of_gt hh) (v_mono.monotoneOn hE hA hn)),
      fun hh => v_mono hA hE hh⟩
  have sublevel_phase (hd : delta < 1) (a t : ℝ) (ha : 0 < a) (ha' : a < 1)
      (_ht : 0 < t) (h : lassoRisk a t < delta) : a < e :=
    (phase_lt hd a ha ha').mp ((v_le a t ha ha').trans_lt h)
  have phase_geometry (hd : delta < 1) :
      0 < e ∧ e < 1 ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        (a < e → ∃ l u : ℝ, l < u ∧ roots a = {l, u}) ∧
        (a = e → ∃! t : ℝ, t ∈ roots a) ∧ (e < a → roots a = ∅)) ∧
      (∀ a t : ℝ, 0 < a → a < 1 → 0 < t → lassoRisk a t < delta → a < e) := by
    obtain ⟨he, he', hv⟩ := phase hd
    refine ⟨he, he', ?_, sublevel_phase hd⟩
    intro a ha ha'
    refine ⟨fun h => two_roots a ha ha' hd ((phase_lt hd a ha ha').mpr h), ?_, ?_⟩
    · rintro rfl
      exact unique_min_root e he he' hv
    · intro h
      apply no_roots a ha ha'
      rw [← hv]
      exact v_mono (show e ∈ Set.Ioo (0 : ℝ) 1 from ⟨he, he'⟩)
        (show a ∈ Set.Ioo (0 : ℝ) 1 from ⟨ha, ha'⟩) h
  have branch (a : ℝ) (ha : a ∈ D) : IsGreatest (roots a) (T a) ∧ m a ≤ T a := by
    obtain ⟨ha0, ha1, hda⟩ := (domain_mem a).mp ha
    have hv : v a ≤ delta := by
      rcases hda with hd | he
      · exact (v_lt_one a ha0 ha1).le.trans hd
      · by_cases hd : delta < 1
        · rcases lt_or_eq_of_le he with hlt | rfl
          · exact ((phase_lt hd a ha0 ha1).mpr hlt).le
          · exact (phase hd).2.2.le
        · exact (v_lt_one a ha0 ha1).le.trans (le_of_not_gt hd)
    obtain ⟨u, hu, hru⟩ := upper_exists a ha0 ha1 hv
    have hgreat : IsGreatest (roots a) u := by
      refine ⟨hru, ?_⟩
      intro t ht
      by_contra! hn
      exact hn.ne' (upper_eq a u t ha0 ha1 hu (hu.trans hn.le) hru ht)
    change IsGreatest (roots a) (sSup (roots a)) ∧ m a ≤ sSup (roots a)
    rw [hgreat.csSup_eq]
    exact ⟨hgreat, hu⟩
  have past (a s : ℝ) (ha : a ∈ D) (hs : T a < s) : delta < lassoRisk a s := by
    obtain ⟨ha0, ha1, -⟩ := (domain_mem a).mp ha
    obtain ⟨hg, hm⟩ := branch a ha
    rw [← ((root_mem a _).mp hg.1).2]
    exact (m_spec a ha0 ha1).2.2.2 hm (hm.trans hs.le) hs
  have root_after (a t : ℝ) (ha : a ∈ D) (ht : 0 < t) (h : lassoRisk a t < delta) : t < T a := by
    by_contra! hn
    rcases lt_or_eq_of_le hn with hp | he
    · exact (past a t ha hp).not_gt h
    · rw [← he, ((root_mem a _).mp (branch a ha).1.1).2] at h
      exact h.false
  have branch_anti : StrictAntiOn T D := by
    intro a ha c hc hac
    have h := (root_mem c _).mp (branch c hc).1.1
    apply root_after a (T c) ha h.1
    exact (risk_weight (T c) h.1 hac).trans_le h.2.le
  have endpoint (a : ℝ) (ha : a ∈ D) (h : delta < 1 ∧ a = e) : T a = m a := by
    obtain ⟨ha0, ha1, -⟩ := (domain_mem a).mp ha
    have hv : v a = delta := h.2.symm ▸ (phase h.1).2.2
    exact upper_eq a (m a) (T a) ha0 ha1 le_rfl (branch a ha).2
      ((root_mem a _).mpr ⟨(m_spec a ha0 ha1).1, hv⟩) (branch a ha).1.1
  have interior_root (a : ℝ) (ha : a ∈ D) (h : ¬ (delta < 1 ∧ a = e)) : m a < T a := by
    obtain ⟨ha0, ha1, hda⟩ := (domain_mem a).mp ha
    have hv : v a < delta := by
      by_cases hd : delta < 1
      · have hle := hda.resolve_left (not_le_of_gt hd)
        exact (phase_lt hd a ha0 ha1).mpr (lt_of_le_of_ne hle (fun he => h ⟨hd, he⟩))
      · exact (v_lt_one a ha0 ha1).trans_le (le_of_not_gt hd)
    refine lt_of_le_of_ne (branch a ha).2 ?_
    intro he
    have hr := ((root_mem a _).mp (branch a ha).1.1).2
    rw [← he] at hr
    exact hv.ne hr
  have branch_cont : ContinuousOn T D := by
    intro a ha
    have ⟨ha0, ha1, _⟩ := (domain_mem a).mp ha
    change Filter.Tendsto T (nhdsWithin a D) (nhds (T a))
    apply tendsto_order.mpr
    constructor
    · intro l hl
      by_cases h : delta < 1 ∧ a = e
      · filter_upwards [self_mem_nhdsWithin] with c hc
        have hca : c ≤ a := by
          rw [h.2]
          exact ((domain_mem c).mp hc).2.2.resolve_left (not_le_of_gt h.1)
        exact hl.trans_le (branch_anti.antitoneOn hc ha hca)
      · let z := (max l (m a) + T a) / 2
        have hx : max l (m a) < T a := max_lt hl (interior_root a ha h)
        have hz : z < T a := by dsimp [z]; linarith
        have hzm : m a ≤ z := by dsimp [z]; linarith [le_max_right l (m a)]
        have hzl : l < z := by dsimp [z]; linarith [le_max_left l (m a)]
        have hza : lassoRisk a z < delta := by
          rw [← ((root_mem a _).mp (branch a ha).1.1).2]
          exact (m_spec a ha0 ha1).2.2.2 hzm (branch a ha).2 hz
        have hev : ∀ᶠ c in nhdsWithin a D, lassoRisk c z < delta :=
          ((cont_weight z).continuousAt.tendsto.eventually_lt_const hza).filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hev] with c hc hcz
        exact hzl.trans (root_after c z hc ((m_spec a ha0 ha1).1.trans_le hzm) hcz)
    · intro u hu
      have hqu : 0 < q a u := by
        rw [← (m_spec a ha0 ha1).2.1]
        exact qmono a ha0 ha1 ((branch a ha).2.trans_lt hu)
      have hevq : ∀ᶠ c in nhdsWithin a D, 0 < q c u :=
        ((cont_q_weight u).continuousAt.tendsto.eventually_const_lt hqu).filter_mono nhdsWithin_le_nhds
      have hevr : ∀ᶠ c in nhdsWithin a D, delta < lassoRisk c u :=
        ((cont_weight u).continuousAt.tendsto.eventually_const_lt (past a u ha hu)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hevq, hevr] with c hc hqc hrc
      obtain ⟨hc0, hc1, -⟩ := (domain_mem c).mp hc
      have hm := m_spec c hc0 hc1
      have hmu : m c ≤ u := by
        by_contra! hn
        have hh := qmono c hc0 hc1 hn
        linarith [hm.2.1]
      by_contra! hn
      have hh := hm.2.2.2.monotoneOn hmu (branch c hc).2 hn
      rw [((root_mem c _).mp (branch c hc).1.1).2] at hh
      exact hrc.not_ge hh
  have branch_lim : Filter.Tendsto T (nhdsWithin (0 : ℝ) D) Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro K
    obtain ⟨t, ht, hr⟩ := Rsmall (max K 0)
    have htp := (le_max_right K 0).trans_lt ht
    have h0 : lassoRisk 0 t < delta := by simpa [risk_eq] using hr
    have hev : ∀ᶠ a in nhdsWithin (0 : ℝ) D, lassoRisk a t < delta :=
      ((cont_weight t).continuousAt.tendsto.eventually_lt_const h0).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hev] with a ha hga
    exact (le_max_left K 0).trans (ht.trans (root_after a t ha htp hga)).le
  refine ⟨pure_root, Ranti, Rlim, phase_geometry, large_unique, branch_anti, branch_cont, branch_lim, ?_⟩
  intro a ha
  obtain ⟨ha0, ha1, -⟩ := (domain_mem a).mp ha
  obtain ⟨hg, hm⟩ := branch a ha
  have hroot := (root_mem a _).mp hg.1
  have hRt : R (T a) < delta := by
    have hh := risk_weight (T a) hroot.1 ha0
    change lassoRisk 0 (T a) < lassoRisk a (T a) at hh
    simpa [risk_eq 0, hroot.2] using hh
  have hloc : lassoAlphaZero delta < T a := by
    by_contra! hn
    have hh := Ranti.antitone hn
    rw [(pure_root _).mpr rfl] at hh
    exact hRt.not_ge hh
  refine ⟨hg, max_lt hroot.1 hloc, fun s => past a s ha, ?_, ?_⟩
  · intro h
    have hz : q a (T a) = 0 := by rw [endpoint a ha h]; exact (m_spec a ha0 ha1).2.1
    refine ⟨?_, hz ▸ deriv_risk a (T a)⟩
    have hsel := risk_selection a (T a)
    rw [hroot.2, hz] at hsel
    linarith
  · intro h
    have hq : 0 < q a (T a) := by
      rw [← (m_spec a ha0 ha1).2.1]
      exact qmono a ha0 ha1 (interior_root a ha h)
    refine ⟨?_, (deriv_risk a _).deriv.symm ▸ hq⟩
    have hsel := risk_selection a (T a)
    rw [hroot.2] at hsel
    linarith [mul_pos hroot.1 hq]
  /- @proof-region region.target-node.session.57ba66d45f56a848 end -/

end

end Statlib.Imported

