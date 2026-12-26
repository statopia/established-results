import Statlib.StatFoundation.Convergence.AnalysisTools.CdfQuantile
import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_2980907479_ceefff36_18d6169b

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
theorem boundary_root_branch_df8dbf48 : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1),
    let U : ℝ := lassoUStar delta eps
    let I : Set ℝ := Set.Ioo (0 : ℝ) U
    let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
    ∃ T z : ℝ → ℝ,
      ContinuousOn T I ∧ ContinuousOn z I ∧ StrictAntiOn T I ∧
      Set.MapsTo z I (Set.Ioo (0 : ℝ) 1) ∧
      (∀ u : ℝ, u ∈ I →
        let a : ℝ := eps * z u
        max (0 : ℝ) (lassoAlphaZero delta) < T u ∧
        u = (1 - z u) * b (T u) + z u ∧
        lassoRisk a (T u) = delta ∧
        0 < deriv (lassoRisk a) (T u) ∧
        (1 - a) * b (T u) + a < delta ∧
        IsGreatest {t : ℝ | lassoBoundaryRoot delta eps u t} (T u) ∧
        lassoTStar delta eps u = ((T u : ℝ) : EReal) ∧
        lassoQStar delta eps u =
          ((1 - eps) * b (T u)) / ((1 - eps) * b (T u) + eps * u)) ∧
      ContinuousOn (lassoQStar delta eps) I := by
  /- @proof-region region.target-node.session.6d79d01094dd61bc begin -/
  intro delta eps hDelta hEpsPos hEpsLt
  let U : ℝ := lassoUStar delta eps
  let I : Set ℝ := Set.Ioo 0 U
  let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
  let R : ℝ → ℝ := fun t => 2 * lassoH t
  let e : ℝ := lassoEpsStar delta
  let roots : ℝ → Set ℝ := fun a => {t : ℝ | 0 < t ∧ lassoRisk a t = delta}
  let D : Set ℝ := {a : ℝ | 0 < a ∧ a < 1 ∧ (1 ≤ delta ∨ a ≤ e)}
  let B : ℝ → ℝ := fun a => sSup (roots a)
  obtain ⟨hRroot, hRanti, hRlim, hphase, hunique, hBanti, hBcont, hBlim, hB⟩ :=
    mixed_risk_phase_geometry_ceefff36 delta hDelta
  change StrictAntiOn B D at hBanti
  change ContinuousOn B D at hBcont
  change Filter.Tendsto B (nhdsWithin (0 : ℝ) D) Filter.atTop at hBlim
  change ∀ a ∈ D, IsGreatest (roots a) (B a) ∧
    max 0 (lassoAlphaZero delta) < B a ∧
    (∀ s : ℝ, B a < s → delta < lassoRisk a s) ∧
    (delta < 1 ∧ a = e → (1 - a) * b (B a) + a = delta ∧ HasDerivAt (lassoRisk a) 0 (B a)) ∧
    (¬ (delta < 1 ∧ a = e) → (1 - a) * b (B a) + a < delta ∧ 0 < deriv (lassoRisk a) (B a)) at hB
  let c : ℝ := if delta < 1 ∧ e < eps then e else eps
  have hcpos : 0 < c := by
    unfold c
    split
    · rename_i h
      exact (hphase h.1).1
    · exact hEpsPos
  have hceps : c ≤ eps := by
    unfold c
    split
    · rename_i h
      exact h.2.le
    · exact le_rfl
  have hD : ∀ a ∈ Set.Ioc (0 : ℝ) c, a ∈ D := by
    intro a ha
    refine ⟨ha.1, (ha.2.trans hceps).trans_lt hEpsLt, ?_⟩
    by_cases hd : delta < 1
    · right
      apply ha.2.trans
      by_cases he : e < eps
      · simp [c, hd, he]
      · simpa [c, hd, he] using le_of_not_gt he
    · exact Or.inl (le_of_not_gt hd)
  have hstrict : ∀ a ∈ Set.Ioo (0 : ℝ) c, ¬ (delta < 1 ∧ a = e) := by
    intro a ha he
    have hc' : c ≤ e := by
      by_cases h : e < eps
      · simp [c, he.1, h]
      · simpa [c, he.1, h] using le_of_not_gt h
    exact (ne_of_lt (ha.2.trans_le hc')) he.2
  let p : ℝ → ℝ := fun a => (1 - a / eps) * b (B a) + a / eps
  have hp_end : p c = U := by
    by_cases h : delta < 1 ∧ e < eps
    · have hce : c = e := if_pos h
      have hdc := hD c ⟨hcpos, le_rfl⟩
      have heq := ((hB c hdc).2.2.2.1 ⟨h.1, hce⟩).1
      have helt : e < 1 := h.2.trans hEpsLt
      rw [hce] at heq
      change p c = if delta < 1 ∧ e < eps then
        1 - (1 - delta) * (eps - e) / (eps * (1 - e)) else 1
      rw [if_pos h, hce]
      change (1 - e / eps) * b (B e) + e / eps = _
      have hb : b (B e) = (delta - e) / (1 - e) :=
        (eq_div_iff (sub_ne_zero.mpr (ne_of_gt helt))).2 (by linarith only [heq])
      rw [hb]
      field_simp [hEpsPos.ne', sub_ne_zero.mpr (ne_of_gt helt)]
      <;> ring
    · have hce : c = eps := if_neg h
      change p c = if delta < 1 ∧ e < eps then
        1 - (1 - delta) * (eps - e) / (eps * (1 - e)) else 1
      simp [h, hce, p, hEpsPos.ne']
  have hμ : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
  have hbLim : Filter.Tendsto b Filter.atTop (nhds (0 : ℝ)) := by
    have h := (tendsto_cdf_atBot (gaussianReal 0 1)).comp Filter.tendsto_neg_atTop_atBot
    simpa [b, lassoPhi, Function.comp_def] using h.const_mul (2 : ℝ)
  have hbcont : Continuous b := by
    have h := Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms
      (gaussianReal 0 1) inferInstance hμ
    exact continuous_const.mul (h.comp continuous_neg)
  have hpcont : ContinuousOn p (Set.Ioc (0 : ℝ) c) := by
    have ha : ContinuousOn (fun a : ℝ => a / eps) (Set.Ioc (0 : ℝ) c) :=
      (continuous_id.div_const eps).continuousOn
    exact ((continuousOn_const.sub ha).mul (hbcont.comp_continuousOn (hBcont.mono hD))).add ha
  have hpLim : Filter.Tendsto p (nhdsWithin (0 : ℝ) (Set.Ioc 0 c)) (nhds 0) := by
    have ht := hbLim.comp (hBlim.mono_left (nhdsWithin_mono 0 hD))
    have ha : Filter.Tendsto (fun a : ℝ => a / eps)
        (nhdsWithin (0 : ℝ) (Set.Ioc 0 c)) (nhds (0 : ℝ)) := by
      simpa [ContinuousWithinAt] using
        (continuous_id.div_const eps).continuousWithinAt (s := Set.Ioc (0 : ℝ) c) (x := 0)
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub ha).mul ht
    simpa [p, Function.comp_def] using hh.add ha
  have hPhiMono : StrictMono lassoPhi := by
    intro x y hxy
    have hne : (gaussianReal 0 1) (Set.Ioc x y) ≠ 0 := by
      intro hn
      have hz := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hn
      rw [Real.volume_Ioc] at hz
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne' hz
    have hp : 0 < (gaussianReal 0 1).real (Set.Ioc x y) :=
      ENNReal.toReal_pos hne (measure_ne_top _ _)
    rw [← Set.Iic_diff_Iic, measureReal_diff (Set.Iic_subset_Iic.mpr hxy.le) measurableSet_Iic] at hp
    simpa only [lassoPhi, cdf_eq_real] using (sub_pos.mp hp)
  have hbanti : StrictAnti b := by
    intro x y hxy
    exact mul_lt_mul_of_pos_left (hPhiMono (neg_lt_neg hxy)) (by norm_num)
  have hbpos (t : ℝ) : 0 < b t := by
    have hn : 0 ≤ b (t + 1) := mul_nonneg (by norm_num) (cdf_nonneg _ _)
    exact hn.trans_lt (hbanti (show t < t + 1 by linarith))
  have hbzero : b 0 = 1 := by
    let μ := gaussianReal 0 1
    have hmap : Measure.map (fun x : ℝ => -x) μ = μ := by
      simpa [μ] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
      ext x
      simp
    have hs : μ (Set.Iic 0) = μ (Set.Ici 0) := by
      rw [← hmap, Measure.map_apply measurable_neg measurableSet_Iic, hpre, hmap]
    have hs' : μ.real (Set.Iic 0) = μ.real (Set.Ici 0) := congrArg ENNReal.toReal hs
    have hd : Set.Iic (0 : ℝ) \ Set.Iio 0 = {0} := by
      ext x
      simp [le_antisymm_iff]
    have hz : μ.real ({0} : Set ℝ) = 0 := by
      change (μ ({0} : Set ℝ)).toReal = 0
      rw [hμ.measure_singleton, ENNReal.toReal_zero]
    rw [← hd, measureReal_diff (show Set.Iio (0 : ℝ) ⊆ Set.Iic 0 from fun _ hx => Set.mem_Iic.mpr (le_of_lt (Set.mem_Iio.mp hx)))
      measurableSet_Iio] at hz
    have hh := measureReal_compl (μ := μ) (s := Set.Iio (0 : ℝ)) measurableSet_Iio
    rw [Set.compl_Iio, probReal_univ] at hh
    change 2 * lassoPhi (-0) = 1
    rw [neg_zero, lassoPhi, cdf_eq_real]
    change 2 * μ.real (Set.Iic 0) = 1
    linarith
  have hblt (t : ℝ) (ht : 0 < t) : b t < 1 := by
    rw [← hbzero]
    exact hbanti ht
  have hBpos (a : ℝ) (ha : a ∈ D) : 0 < B a :=
    (le_max_left (0 : ℝ) (lassoAlphaZero delta)).trans_lt (hB a ha).2.1
  have hpmono : StrictMonoOn p (Set.Ioc (0 : ℝ) c) := by
    intro a ha d hd had
    have hz : a / eps < d / eps := div_lt_div_of_pos_right had hEpsPos
    have hdle : d / eps ≤ 1 := (div_le_iff₀ hEpsPos).2 (by simpa using hd.2.trans hceps)
    have hb := hbanti (hBanti (hD a ha) (hD d hd) had)
    have hba := hblt (B a) (hBpos a (hD a ha))
    change (1 - a / eps) * b (B a) + a / eps < (1 - d / eps) * b (B d) + d / eps
    have h₁ := mul_pos (sub_pos.mpr hz) (sub_pos.mpr hba)
    have h₂ := mul_nonneg (sub_nonneg.mpr hdle) (sub_nonneg.mpr hb.le)
    linarith only [h₁, h₂]
  have hppos (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) c) : 0 < p a := by
    have hz : a / eps ≤ 1 := (div_le_iff₀ hEpsPos).2 (by simpa using ha.2.trans hceps)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz) (hbpos _).le)
      (div_pos ha.1 hEpsPos)
  let p₀ : ℝ → ℝ := fun a => if a = 0 then 0 else p a
  have hp₀eq (a : ℝ) (ha : 0 < a) : p₀ a = p a := if_neg ha.ne'
  have hp₀zero : p₀ 0 = 0 := if_pos rfl
  have hp₀cont : ContinuousOn p₀ (Set.Icc (0 : ℝ) c) := by
    intro a ha
    by_cases hz : a = 0
    · subst a
      have hs : Set.Icc (0 : ℝ) c = insert 0 (Set.Ioc 0 c) := by
        ext x
        constructor
        · intro hx
          rcases eq_or_lt_of_le hx.1 with he | he
          · exact Or.inl he.symm
          · exact Or.inr ⟨he, hx.2⟩
        · intro hx
          rcases hx with hx | hx
          · subst x
            exact ⟨le_rfl, hcpos.le⟩
          · exact ⟨hx.1.le, hx.2⟩
      unfold ContinuousWithinAt
      rw [hp₀zero, hs, nhdsWithin_insert, Filter.tendsto_sup]
      refine ⟨Filter.tendsto_pure_left.mpr (fun s hs => by simpa only [hp₀zero] using mem_of_mem_nhds hs), ?_⟩
      exact Filter.Tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioc 0 c)] with x hx
        exact (hp₀eq x hx.1).symm) hpLim
    · have ha' : a ∈ Set.Ioc (0 : ℝ) c := ⟨lt_of_le_of_ne ha.1 (Ne.symm hz), ha.2⟩
      have hnh : nhdsWithin a (Set.Icc (0 : ℝ) c) ≤ nhdsWithin a (Set.Ioc 0 c) := by
        rw [nhdsWithin, nhdsWithin, le_inf_iff]
        refine ⟨inf_le_left, ?_⟩
        have hlt : Set.Ioi (0 : ℝ) ∈ nhds a := isOpen_Ioi.mem_nhds ha'.1
        have hmem : Set.Ioc (0 : ℝ) c ∈ nhdsWithin a (Set.Icc (0 : ℝ) c) := by
          filter_upwards [self_mem_nhdsWithin (a := a) (s := Set.Icc (0 : ℝ) c),
            (show Set.Ioi (0 : ℝ) ∈ nhdsWithin a (Set.Icc (0 : ℝ) c) from
              (show nhdsWithin a (Set.Icc (0 : ℝ) c) ≤ nhds a from inf_le_left) hlt)] with x hx₁ hx₂
          exact ⟨hx₂, hx₁.2⟩
        exact fun _ hs => Filter.mem_of_superset hmem (Filter.mem_principal.mp hs)
      unfold ContinuousWithinAt
      rw [hp₀eq a ha'.1]
      apply (Filter.Tendsto.congr' (f₂ := p₀) ?_ (hpcont a ha')).mono_left hnh
      filter_upwards [self_mem_nhdsWithin (a := a) (s := Set.Ioc 0 c)] with x hx
      exact (hp₀eq x hx.1).symm
  have hpSurj (u : ℝ) (hu : u ∈ I) : ∃ a ∈ Set.Ioo (0 : ℝ) c, p a = u := by
    have hu' : u ∈ Set.Icc (p₀ 0) (p₀ c) := by
      rw [hp₀zero, hp₀eq c hcpos, hp_end]
      exact ⟨hu.1.le, hu.2.le⟩
    obtain ⟨a, ha, heq⟩ := intermediate_value_Icc hcpos.le hp₀cont hu'
    have hap : 0 < a := by
      rcases eq_or_lt_of_le ha.1 with h | h
      · subst a
        rw [hp₀zero] at heq
        exact (hu.1.ne' heq.symm).elim
      · exact h
    have halt : a < c := by
      rcases eq_or_lt_of_le ha.2 with h | h
      · subst a
        rw [hp₀eq c hcpos, hp_end] at heq
        exact (hu.2.ne heq.symm).elim
      · exact h
    exact ⟨a, ⟨hap, halt⟩, (hp₀eq a hap).symm.trans heq⟩
  classical
  let J : Set ℝ := Set.Ioo 0 c
  have hJ (a : ℝ) (ha : a ∈ J) : a ∈ Set.Ioc (0 : ℝ) c := ⟨ha.1, ha.2.le⟩
  have hpMaps : Set.MapsTo p J I := by
    intro a ha
    exact ⟨hppos a (hJ a ha), hp_end ▸ hpmono (hJ a ha) ⟨hcpos, le_rfl⟩ ha.2⟩
  let A : ℝ → ℝ := fun u => if hu : u ∈ I then Classical.choose (hpSurj u hu) else 0
  have hA (u : ℝ) (hu : u ∈ I) : A u ∈ J ∧ p (A u) = u := by
    simpa only [A, dif_pos hu] using Classical.choose_spec (hpSurj u hu)
  have hAanti : StrictMonoOn A I := by
    intro u hu v hv huv
    by_contra! h
    rcases eq_or_lt_of_le h with he | hl
    · have hh := congrArg p he
      rw [(hA v hv).2, (hA u hu).2] at hh
      exact huv.ne hh.symm
    · have hh := hpmono (hJ _ (hA v hv).1) (hJ _ (hA u hu).1) hl
      rw [(hA v hv).2, (hA u hu).2] at hh
      exact huv.not_gt hh
  have hAcont : ContinuousOn A I := by
    let f : J → ℝ := fun a => p a
    have hf : StrictMono f := fun a d had => hpmono (hJ _ a.property) (hJ _ d.property) had
    have hr : Set.range f = I := by
      ext u
      constructor
      · rintro ⟨a, rfl⟩
        exact hpMaps a.property
      · intro hu
        exact ⟨⟨A u, (hA u hu).1⟩, (hA u hu).2⟩
    letI : J.OrdConnected := Set.ordConnected_Ioo
    have hemb : Topology.IsEmbedding f := hf.isEmbedding_of_ordConnected (hr ▸ (show I.OrdConnected from Set.ordConnected_Ioo))
    let g : I → J := fun u => ⟨A u, (hA u u.property).1⟩
    have hg : Continuous g := hemb.continuous_iff.mpr (by
      have hfg : f ∘ g = (Subtype.val : I → ℝ) := by
        funext u
        exact (hA u u.property).2
      rw [hfg]
      exact continuous_subtype_val)
    exact continuousOn_iff_continuous_restrict.mpr (continuous_subtype_val.comp hg)
  let T : ℝ → ℝ := fun u => B (A u)
  let z : ℝ → ℝ := fun u => A u / eps
  have hAD : Set.MapsTo A I D := by
    intro u hu
    exact hD _ (hJ _ (hA u hu).1)
  have hTcont : ContinuousOn T I := hBcont.comp hAcont hAD
  have hzcont : ContinuousOn z I := hAcont.div_const eps
  have hTanti : StrictAntiOn T I := by
    intro u hu v hv huv
    exact hBanti (hAD hu) (hAD hv) (hAanti hu hv huv)
  have hzMap : Set.MapsTo z I (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have ha := (hA u hu).1
    exact ⟨div_pos ha.1 hEpsPos, (div_lt_iff₀ hEpsPos).2 (by simpa using ha.2.trans_le hceps)⟩
  let K : ℝ → ℝ := fun s => (1 + s ^ 2) * (1 - b s) + 2 * s * lassoPhiDensity s
  have hKpos (s : ℝ) (hs : 0 < s) : 0 < K s := by
    have hd : 0 < lassoPhiDensity s := gaussianPDFReal_pos 0 1 s one_ne_zero
    have hsq : 0 < 1 + s ^ 2 := by positivity
    exact add_pos (mul_pos hsq (sub_pos.mpr (hblt s hs))) (by positivity)
  have hlin (a s : ℝ) : lassoRisk eps s - lassoRisk a s = (eps - a) * K s := by
    dsimp [lassoRisk, lassoH, K, b]
    ring
  have hweight (u : ℝ) : eps * z u = A u := by
    dsimp [z]
    field_simp
  have hpow (u : ℝ) (hu : u ∈ I) : u = (1 - z u) * b (T u) + z u :=
    (hA u hu).2.symm
  have hratio (u : ℝ) (hu : u ∈ I) : (1 - u) / (1 - b (T u)) = 1 - z u := by
    have ht : 0 < T u := hBpos _ (hAD hu)
    apply (div_eq_iff (sub_pos.mpr (hblt _ ht)).ne').2
    linarith only [hpow u hu]
  have hGreat (u : ℝ) (hu : u ∈ I) : IsGreatest {s : ℝ | lassoBoundaryRoot delta eps u s} (T u) := by
    obtain ⟨hlev, hbound, hright, htang, hcross⟩ := hB _ (hAD hu)
    have ht : 0 < T u := hBpos _ (hAD hu)
    have hmem : 0 < T u ∧ lassoRisk (A u) (T u) = delta := hlev.1
    have hlevel := hmem.2
    refine ⟨?_, ?_⟩
    · change 0 < T u ∧ (lassoRisk eps (T u) - delta) / (eps * K (T u)) = (1 - u) / (1 - b (T u))
      refine ⟨ht, ?_⟩
      rw [hratio u hu, ← hlevel, hlin, ← hweight u]
      field_simp [hEpsPos.ne', (hKpos _ ht).ne']
      <;> ring
    · intro s hs
      by_contra! hts
      have hsp : 0 < s := ht.trans hts
      have hs' : (lassoRisk eps s - delta) / (eps * K s) = (1 - u) / (1 - b s) := hs.2
      have hlt : 1 - z u < (lassoRisk eps s - delta) / (eps * K s) := by
        apply (lt_div_iff₀ (mul_pos hEpsPos (hKpos s hsp))).2
        have hl : lassoRisk eps s - lassoRisk (A u) s = (1 - z u) * (eps * K s) := by
          rw [hlin, ← hweight u]
          ring
        have hh := hright s hts
        linarith only [hl, hh]
      have hu' : 0 ≤ 1 - u := by
        rw [hpow u hu]
        have hh := mul_nonneg (sub_nonneg.mpr (hzMap hu).2.le) (sub_nonneg.mpr (hblt _ ht).le)
        linarith only [hh]
      have hle : (1 - u) / (1 - b s) ≤ (1 - u) / (1 - b (T u)) :=
        div_le_div_of_nonneg_left hu' (sub_pos.mpr (hblt _ ht)) (by linarith only [hbanti hts])
      rw [hs'] at hlt
      rw [hratio u hu] at hle
      exact hlt.not_ge hle
  have hTstar (u : ℝ) (hu : u ∈ I) : lassoTStar delta eps u = (T u : EReal) := by
    unfold lassoTStar
    apply le_antisymm
    · apply sSup_le
      intro s hs
      rcases hs with ⟨hz, _⟩ | ⟨t, ht, rfl⟩
      · exact (hu.1.ne' hz).elim
      · exact EReal.coe_le_coe_iff.mpr ((hGreat u hu).2 ht)
    · apply le_sSup
      exact Or.inr ⟨T u, (hGreat u hu).1, rfl⟩
  let qNum : ℝ → ℝ := fun u => (1 - eps) * b (T u)
  have hQstar (u : ℝ) (hu : u ∈ I) : lassoQStar delta eps u = qNum u / (qNum u + eps * u) := by
    simp only [lassoQStar, hTstar u hu, EReal.coe_ne_top, if_false, EReal.toReal_coe]
    dsimp [qNum, b]
    rw [show 2 * (1 - eps) = (1 - eps) * 2 by ring, mul_assoc]
  have hQcont : ContinuousOn (lassoQStar delta eps) I := by
    have hn : ContinuousOn qNum I := continuousOn_const.mul (hbcont.comp_continuousOn hTcont)
    have hd : ContinuousOn (fun u => qNum u + eps * u) I :=
      hn.add (continuousOn_const.mul continuous_id.continuousOn)
    apply (hn.div hd ?_).congr hQstar
    intro u hu
    have h₁ : 0 < qNum u := mul_pos (sub_pos.mpr hEpsLt) (hbpos _)
    exact (add_pos h₁ (mul_pos hEpsPos hu.1)).ne'
  refine ⟨T, z, hTcont, hzcont, hTanti, hzMap, ?_, hQcont⟩
  intro u hu
  obtain ⟨hlev, hbound, hright, htang, hcross⟩ := hB _ (hAD hu)
  obtain ⟨hgap, hderiv⟩ := hcross (hstrict _ (hA u hu).1)
  dsimp only
  rw [hweight u]
  have hmem : 0 < T u ∧ lassoRisk (A u) (T u) = delta := hlev.1
  exact ⟨hbound, hpow u hu, hmem.2, hderiv, hgap, hGreat u hu, hTstar u hu, hQstar u hu⟩
  /- @proof-region region.target-node.session.6d79d01094dd61bc end -/

end

end Statlib.Imported

