import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem interval_cdf_integral_deriv_within_support_80d07bbc : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (x : ℝ) (hx : x ∈ MeasureTheory.Measure.support ν)
    (δ : ℝ) (hδ : 0 < δ)
    (m : ℕ) (hm : 2 ≤ m)
    (h_ord : Set.OrdConnected
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (h_smooth : ContDiffOn ℝ (m : ℕ)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (a b : ℝ)
    (ha : a ∈ Set.Ioo (x - δ) (x + δ))
    (hb : b ∈ Set.Ioo (x - δ) (x + δ))
    (hab : a < b),
    Statlib.StatFoundation.Convergence.populationCDF ν b -
        Statlib.StatFoundation.Convergence.populationCDF ν a =
      ∫ t in a..b,
        @ite ℝ (t ∈ MeasureTheory.Measure.support ν)
          (Classical.propDecidable (t ∈ MeasureTheory.Measure.support ν))
          (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) t)
          (0 : ℝ) := by
  /- @proof-region region.target-node.session.d57f099e77a571d7 begin -/
  intro ν _ hF_cont x hx δ hδ m hm h_ord h_smooth a b ha hb hab
  classical
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let g : ℝ → ℝ := fun t =>
    @ite ℝ (t ∈ S) (Classical.propDecidable (t ∈ S))
      (derivWithin F S t) (0 : ℝ)
  change F b - F a = ∫ t in a..b, g t
  have hνcompl : ν Sᶜ = 0 := MeasureTheory.Measure.measure_compl_support
  have hCDF_diff : ∀ p q : ℝ, p < q → F q - F p = (ν (Set.Ioc p q)).toReal := by
    intro p q hpq
    have hF_eq : ∀ t : ℝ, F t = (ν (Set.Iic t)).toReal := by
      intro t
      rfl
    have hunion : Set.Iic q = Set.Iic p ∪ Set.Ioc p q := by
      ext t
      constructor
      · intro ht
        by_cases htp : t ≤ p
        · exact Or.inl htp
        · exact Or.inr ⟨lt_of_not_ge htp, ht⟩
      · rintro (ht | ht)
        · exact le_trans ht (le_of_lt hpq)
        · exact ht.2
    have hdisj : Disjoint (Set.Iic p) (Set.Ioc p q) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact (not_le_of_gt ht2.1) ht1
    rw [hF_eq p, hF_eq q, hunion,
      measure_union hdisj measurableSet_Ioc, ENNReal.toReal_add]
    · ring
    · exact measure_ne_top ν (Set.Iic p)
    · exact measure_ne_top ν (Set.Ioc p q)
  have h_atom : ∀ t : ℝ, ν {t} = 0 := by
    intro t
    let c : ℕ → ℝ := fun n => t - (1 : ℝ) / ((n : ℝ) + 1)
    have hc : Filter.Tendsto c Filter.atTop (nhds t) := by
      have hrec : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
          Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub := (tendsto_const_nhds (x := t)).sub hrec
      simpa [c] using hsub
    have hct : ∀ n : ℕ, c n < t := by
      intro n
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      dsimp [c]
      linarith
    have hseq_tendsto :
        Filter.Tendsto
          (fun n : ℕ => (ν (Set.Ioc (c n) t)).toReal)
          Filter.atTop (nhds 0) := by
      have hFlim : Filter.Tendsto (fun n : ℕ => F (c n))
          Filter.atTop (nhds (F t)) :=
        hF_cont.continuousAt.tendsto.comp hc
      have hsub := (tendsto_const_nhds (x := F t)).sub hFlim
      have heq : ∀ n : ℕ, F t - F (c n) = (ν (Set.Ioc (c n) t)).toReal := by
        intro n
        exact hCDF_diff (c n) t (hct n)
      simpa [heq] using hsub
    have hbound : ∀ n : ℕ, (ν {t}).toReal ≤ (ν (Set.Ioc (c n) t)).toReal := by
      intro n
      apply ENNReal.toReal_mono (measure_ne_top ν (Set.Ioc (c n) t))
      apply measure_mono
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst s
      exact ⟨hct n, le_rfl⟩
    have hreal_zero : (ν {t}).toReal ≤ 0 := by
      exact le_of_tendsto_of_tendsto
        (tendsto_const_nhds (x := (ν {t}).toReal)) hseq_tendsto
        (Filter.Eventually.of_forall hbound)
    have hreal_eq : (ν {t}).toReal = 0 := by
      exact le_antisymm hreal_zero ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff (ν {t})).mp hreal_eq with hzero | htop
    · exact hzero
    · exact absurd htop (measure_ne_top ν {t})
  have hgap : ∀ p q : ℝ, p ≤ q → Set.Ioo p q ∩ S = ∅ → F q = F p := by
    intro p q hpq hno
    rcases lt_or_eq_of_le hpq with hlt | rfl
    · have hsub : Set.Ioc p q ⊆ Sᶜ ∪ {q} := by
        intro z hz
        rcases hz with ⟨hpz, hzq⟩
        by_cases hzq_eq : z = q
        · exact Or.inr (by simp [hzq_eq])
        · refine Or.inl ?_
          intro hzS
          have hmem : z ∈ Set.Ioo p q ∩ S :=
            ⟨⟨hpz, lt_of_le_of_ne hzq hzq_eq⟩, hzS⟩
          rw [hno] at hmem
          exact hmem
      have hunion0 : ν (Sᶜ ∪ {q}) = 0 := by
        apply le_antisymm
        · calc
            ν (Sᶜ ∪ {q}) ≤ ν Sᶜ + ν {q} := measure_union_le _ _
            _ = 0 := by simp [hνcompl, h_atom q]
        · exact zero_le _
      have hnull : ν (Set.Ioc p q) = 0 :=
        measure_mono_null hsub hunion0
      have hdiff := hCDF_diff p q hlt
      rw [hnull] at hdiff
      simp only [ENNReal.toReal_zero, sub_eq_zero] at hdiff
      exact hdiff
    · rfl
  have hsupport_decomp :
      S ∩ Set.Icc a b = ∅ ∨
        ∃ u v : ℝ, u ∈ S ∧ v ∈ S ∧ a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
          S ∩ Set.Icc a b = Set.Icc u v := by
    let C : Set ℝ := S ∩ Set.Icc a b
    have hSclosed : IsClosed S := MeasureTheory.Measure.isClosed_support
    have hIccCompact : IsCompact (Set.Icc a b) := isCompact_Icc
    have hCcompact : IsCompact C := by
      have hint : IsCompact (Set.Icc a b ∩ S) :=
        hIccCompact.inter_right hSclosed
      simpa [C, Set.inter_comm] using hint
    by_cases hCne : C.Nonempty
    · obtain ⟨u, huC, humin⟩ :=
        hCcompact.exists_isMinOn hCne continuousOn_id
      obtain ⟨v, hvC, hvmax⟩ :=
        hCcompact.exists_isMaxOn hCne continuousOn_id
      have huS : u ∈ S := huC.1
      have hvS : v ∈ S := hvC.1
      have hau : a ≤ u := huC.2.1
      have hub : u ≤ b := huC.2.2
      have hvb : v ≤ b := hvC.2.2
      have hva : a ≤ v := hvC.2.1
      have huv : u ≤ v := by
        simpa using humin hvC
      have huWin : u ∈ S ∩ Set.Ioo (x - δ) (x + δ) := by
        refine ⟨huS, ?_⟩
        exact ⟨lt_of_lt_of_le ha.1 hau, lt_of_le_of_lt hub hb.2⟩
      have hvWin : v ∈ S ∩ Set.Ioo (x - δ) (x + δ) := by
        refine ⟨hvS, ?_⟩
        exact ⟨lt_of_lt_of_le ha.1 hva, lt_of_le_of_lt hvb hb.2⟩
      have hCeq : C = Set.Icc u v := by
        ext z
        constructor
        · intro hz
          refine ⟨?_, ?_⟩
          · simpa using humin hz
          · simpa using hvmax hz
        · rintro ⟨huz, hzv⟩
          have hzWin : z ∈ S ∩ Set.Ioo (x - δ) (x + δ) :=
            h_ord.out huWin hvWin ⟨huz, hzv⟩
          refine ⟨hzWin.1, ?_⟩
          exact ⟨le_trans hau huz, le_trans hzv hvb⟩
      refine Or.inr ⟨u, v, huS, hvS, hau, huv, hvb, ?_⟩
      simpa [C] using hCeq
    · left
      ext z
      constructor
      · intro hz
        exact False.elim (hCne ⟨z, hz⟩)
      · intro hz
        exact False.elim hz
  rcases hsupport_decomp with hEmpty | ⟨u, v, huS, hvS, hau, huv, hvb, hC⟩
  · have hno : Set.Ioo a b ∩ S = ∅ := by
      ext z
      constructor
      · rintro ⟨hzI, hzS⟩
        have hzIcc : z ∈ Set.Icc a b :=
          ⟨le_of_lt hzI.1, le_of_lt hzI.2⟩
        have hmem : z ∈ S ∩ Set.Icc a b := ⟨hzS, hzIcc⟩
        rw [hEmpty] at hmem
        exact hmem
      · intro hz
        exact False.elim hz
    have hb_eq_a : F b = F a := hgap a b (le_of_lt hab) hno
    have hint0 : ∫ t in a..b, g t = 0 := by
      have hpoint : ∀ x, x ∈ Set.uIoc a b → g x = 0 := by
        intro x hx
        rw [Set.uIoc_of_le (le_of_lt hab)] at hx
        have hxIcc : x ∈ Set.Icc a b := ⟨le_of_lt hx.1, hx.2⟩
        have hxnotS : x ∉ S := by
          intro hxS
          have hmem : x ∈ S ∩ Set.Icc a b := ⟨hxS, hxIcc⟩
          rw [hEmpty] at hmem
          exact hmem
        simp [g, hxnotS]
      calc
        ∫ t in a..b, g t = ∫ t in a..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          exact Filter.Eventually.of_forall hpoint
        _ = 0 := by simp
    rw [hb_eq_a, sub_self, hint0]
  · have hno_left : Set.Ioo a u ∩ S = ∅ := by
      ext z
      constructor
      · rintro ⟨hzI, hzS⟩
        have hzIcc : z ∈ Set.Icc a b :=
          ⟨le_of_lt hzI.1, le_trans (le_of_lt hzI.2) (le_trans huv hvb)⟩
        have hzuv : z ∈ Set.Icc u v := by
          rw [← hC]
          exact ⟨hzS, hzIcc⟩
        linarith [hzI.2, hzuv.1]
      · intro hz
        exact False.elim hz
    have hno_right : Set.Ioo v b ∩ S = ∅ := by
      ext z
      constructor
      · rintro ⟨hzI, hzS⟩
        have hzIcc : z ∈ Set.Icc a b :=
          ⟨le_trans (le_trans hau huv) (le_of_lt hzI.1), le_of_lt hzI.2⟩
        have hzuv : z ∈ Set.Icc u v := by
          rw [← hC]
          exact ⟨hzS, hzIcc⟩
        linarith [hzI.1, hzuv.2]
      · intro hz
        exact False.elim hz
    have hu_eq_a : F u = F a := hgap a u hau hno_left
    have hb_eq_v : F b = F v := hgap v b hvb hno_right
    have hzero_pair : ∀ p q : ℝ, p ≤ q → Set.Ioo p q ∩ S = ∅ →
        IntervalIntegrable g volume p q ∧ ∫ t in p..q, g t = 0 := by
      intro p q hpq hno
      rcases lt_or_eq_of_le hpq with hlt | hEq
      · have h_ae_vol : ∀ᵐ x : ℝ ∂volume,
            x ∈ Set.uIoc p q → g x = 0 := by
          rw [MeasureTheory.ae_iff]
          have hbad_sub : {x : ℝ | ¬ (x ∈ Set.uIoc p q → g x = 0)} ⊆
              ({q} : Set ℝ) := by
            intro x hx
            have hx' : x ∈ Set.uIoc p q ∧ g x ≠ 0 := by
              simpa only [Set.mem_setOf_eq, Classical.not_imp] using hx
            rcases hx' with ⟨hxIoc, hne⟩
            rw [Set.uIoc_of_le (le_of_lt hlt)] at hxIoc
            rcases lt_or_eq_of_le hxIoc.2 with hxq | rfl
            · have hxIoo : x ∈ Set.Ioo p q := ⟨hxIoc.1, hxq⟩
              have hxnotS : x ∉ S := by
                intro hxS
                have hmem : x ∈ Set.Ioo p q ∩ S := ⟨hxIoo, hxS⟩
                rw [hno] at hmem
                exact hmem
              have hg0 : g x = 0 := by simp [g, hxnotS]
              exact False.elim (hne hg0)
            · simp
          have hsing0 : volume ({q} : Set ℝ) = 0 := by simp
          exact measure_mono_null hbad_sub hsing0
        have hmeas : MeasurableSet (Set.uIoc p q) := by
          rw [Set.uIoc_of_le (le_of_lt hlt)]
          exact measurableSet_Ioc
        have h_ae_restrict : g =ᶠ[
            ae (volume.restrict (Set.uIoc p q))] (fun _ : ℝ => (0 : ℝ)) :=
          (MeasureTheory.ae_restrict_iff' hmeas).mpr h_ae_vol
        have hint : IntervalIntegrable g volume p q :=
          IntervalIntegrable.zero.congr_ae h_ae_restrict.symm
        have hint_zero : ∫ t in p..q, g t = 0 := by
          calc
            ∫ t in p..q, g t = ∫ t in p..q, (0 : ℝ) :=
              intervalIntegral.integral_congr_ae h_ae_vol
            _ = 0 := by simp
        exact ⟨hint, hint_zero⟩
      · rw [← hEq]
        have hset : Set.uIoc p p = ∅ := by
          rw [Set.uIoc_of_le le_rfl]
          ext y
          simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          exact (not_lt_of_ge h2) h1
        constructor
        · simpa [IntervalIntegrable, hset]
        · simp
    have hintint_uv : IntervalIntegrable g volume u v := by
      rcases lt_or_eq_of_le huv with huvlt | hEq
      · have hIcc_sub : Set.Icc u v ⊆ S ∩ Set.Ioo (x - δ) (x + δ) := by
          intro z hz
          have hzS : z ∈ S := by
            have hmem : z ∈ S ∩ Set.Icc a b := by
              rw [hC]
              exact hz
            exact hmem.1
          refine ⟨hzS, ?_⟩
          exact ⟨lt_of_lt_of_le ha.1 (le_trans hau hz.1),
            lt_of_le_of_lt (le_trans hz.2 hvb) hb.2⟩
        have h_unique : UniqueDiffOn ℝ (Set.Icc u v) :=
          uniqueDiffOn_Icc huvlt
        have h_smooth_icc : ContDiffOn ℝ (m : ℕ) F (Set.Icc u v) :=
          h_smooth.mono hIcc_sub
        have hderiv_cont : ContinuousOn (derivWithin F (Set.Icc u v))
            (Set.Icc u v) := by
          have hd : ContDiffOn ℝ (1 : WithTop ℕ∞)
              (derivWithin F (Set.Icc u v)) (Set.Icc u v) := by
            apply h_smooth_icc.derivWithin h_unique
            show ((1 : WithTop ℕ∞) + 1) ≤ (m : WithTop ℕ∞)
            exact_mod_cast hm
          exact hd.continuousOn
        have hderiv_cont' : ContinuousOn (derivWithin F (Set.Icc u v))
            (Set.uIcc u v) := by
          rwa [Set.uIcc_of_le (le_of_lt huvlt)]
        have hdint : IntervalIntegrable (derivWithin F (Set.Icc u v))
            volume u v := hderiv_cont'.intervalIntegrable
        have h_eq_interior : ∀ z ∈ Set.Ioo u v,
            derivWithin F (Set.Icc u v) z = g z := by
          intro z hz
          have hzIcc : z ∈ Set.Icc u v := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
          have hzS : z ∈ S := by
            have hmem : z ∈ S ∩ Set.Icc a b := by
              rw [hC]
              exact hzIcc
            exact hmem.1
          have hIcc_nhds : Set.Icc u v ∈ nhds z := by
            apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz)
            intro y hy
            exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
          have hsubS : Set.Ioo u v ⊆ S := by
            intro y hy
            have hyIcc : y ∈ Set.Icc u v := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
            have hmem : y ∈ S ∩ Set.Icc a b := by
              rw [hC]
              exact hyIcc
            exact hmem.1
          have hS_nhds : S ∈ nhds z :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) hsubS
          have hdIcc : derivWithin F (Set.Icc u v) z = deriv F z :=
            derivWithin_of_mem_nhds hIcc_nhds
          have hdS : derivWithin F S z = deriv F z :=
            derivWithin_of_mem_nhds hS_nhds
          have hgz : g z = derivWithin F S z := by
            simp [g, hzS]
          rw [hdIcc, hgz, hdS]
        have h_ae_vol : ∀ᵐ y : ℝ ∂volume,
            y ∈ Set.uIoc u v →
              derivWithin F (Set.Icc u v) y = g y := by
          rw [MeasureTheory.ae_iff]
          have hbad_sub :
              {y : ℝ | ¬ (y ∈ Set.uIoc u v →
                derivWithin F (Set.Icc u v) y = g y)} ⊆ ({v} : Set ℝ) := by
            intro y hy
            have hy' : y ∈ Set.uIoc u v ∧
                derivWithin F (Set.Icc u v) y ≠ g y := by
              simpa only [Set.mem_setOf_eq, Classical.not_imp] using hy
            rcases hy' with ⟨hyuIoc, hne⟩
            rw [Set.uIoc_of_le (le_of_lt huvlt)] at hyuIoc
            rcases lt_or_eq_of_le hyuIoc.2 with hyv | rfl
            · exact False.elim (hne (h_eq_interior y ⟨hyuIoc.1, hyv⟩))
            · simp
          have hsing0 : volume ({v} : Set ℝ) = 0 := by simp
          exact measure_mono_null hbad_sub hsing0
        have hmeas_uIoc : MeasurableSet (Set.uIoc u v) := by
          rw [Set.uIoc_of_le (le_of_lt huvlt)]
          exact measurableSet_Ioc
        have h_ae_restrict :
            derivWithin F (Set.Icc u v) =ᶠ[
              ae (volume.restrict (Set.uIoc u v))] g :=
          (MeasureTheory.ae_restrict_iff' hmeas_uIoc).mpr h_ae_vol
        exact hdint.congr_ae h_ae_restrict
      · subst v
        have hset : Set.uIoc u u = ∅ := by
          rw [Set.uIoc_of_le le_rfl]
          ext y
          simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          exact (not_lt_of_ge h2) h1
        simpa [IntervalIntegrable, hset]
    have hint_decomp : ∫ t in a..b, g t = ∫ t in u..v, g t := by
      obtain ⟨hint_au, hint_au_zero⟩ := hzero_pair a u hau hno_left
      obtain ⟨hint_vb, hint_vb_zero⟩ := hzero_pair v b hvb hno_right
      have hint_uvb : IntervalIntegrable g volume u b :=
        hintint_uv.trans hint_vb
      have hadd1 :=
        intervalIntegral.integral_add_adjacent_intervals hintint_uv hint_vb
      have hadd2 :=
        intervalIntegral.integral_add_adjacent_intervals hint_au hint_uvb
      have h_u_b : ∫ t in u..b, g t = ∫ t in u..v, g t := by
        have h := hadd1
        rw [hint_vb_zero, add_zero] at h
        exact h.symm
      have h_a_b : ∫ t in u..v, g t = ∫ t in a..b, g t := by
        have h := hadd2
        rw [hint_au_zero, zero_add, h_u_b] at h
        exact h
      exact h_a_b.symm
    have hint_core : ∫ t in u..v, g t = F v - F u := by
      rcases lt_or_eq_of_le huv with huvlt | rfl
      · have hdiff : ∀ t ∈ Set.Ioo u v, HasDerivAt F (g t) t := by
          intro t ht
          have htIcc : t ∈ Set.Icc u v := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
          have htS : t ∈ S := by
            have hmem : t ∈ S ∩ Set.Icc a b := by
              rw [hC]
              exact htIcc
            exact hmem.1
          have htWin : t ∈ Set.Ioo (x - δ) (x + δ) := by
            constructor
            · exact lt_of_lt_of_le ha.1 (le_trans hau (le_of_lt ht.1))
            · exact lt_of_le_of_lt (le_trans (le_of_lt ht.2) hvb) hb.2
          have htw : t ∈ S ∩ Set.Ioo (x - δ) (x + δ) := ⟨htS, htWin⟩
          have hm0 : (m : WithTop ℕ∞) ≠ 0 := by
            have hmpos : (0 : ℕ) < m := by omega
            exact_mod_cast hmpos.ne'
          have hdiff_t : DifferentiableWithinAt ℝ F
              (S ∩ Set.Ioo (x - δ) (x + δ)) t :=
            (h_smooth.differentiableOn hm0) t htw
          have hwithin := hdiff_t.hasDerivWithinAt
          have hsub : Set.Ioo u v ⊆ S ∩ Set.Ioo (x - δ) (x + δ) := by
            intro z hz
            have hzS : z ∈ S := by
              have hzIcc : z ∈ Set.Icc u v := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
              have hmem : z ∈ S ∩ Set.Icc a b := by
                rw [hC]
                exact hzIcc
              exact hmem.1
            refine ⟨hzS, ?_⟩
            exact ⟨lt_of_lt_of_le ha.1 (le_trans hau (le_of_lt hz.1)),
              lt_of_le_of_lt (le_trans (le_of_lt hz.2) hvb) hb.2⟩
          have hdom_nhds : S ∩ Set.Ioo (x - δ) (x + δ) ∈ nhds t :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hsub
          have hderiv_t := hwithin.hasDerivAt hdom_nhds
          have hS_nhds : S ∈ nhds t := by
            apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
            intro z hz
            exact (hsub hz).1
          have hdw1 : derivWithin F (S ∩ Set.Ioo (x - δ) (x + δ)) t =
              deriv F t := derivWithin_of_mem_nhds hdom_nhds
          have hdw2 : derivWithin F S t = deriv F t :=
            derivWithin_of_mem_nhds hS_nhds
          have hgS : g t = derivWithin F S t := by
            simp [g, htS]
          rw [hgS, hdw2, ← hdw1]
          exact hderiv_t
        have hintint : IntervalIntegrable g volume u v := by
          have hIcc_sub : Set.Icc u v ⊆ S ∩ Set.Ioo (x - δ) (x + δ) := by
            intro z hz
            have hzS : z ∈ S := by
              have hmem : z ∈ S ∩ Set.Icc a b := by
                rw [hC]
                exact hz
              exact hmem.1
            refine ⟨hzS, ?_⟩
            exact ⟨lt_of_lt_of_le ha.1 (le_trans hau hz.1),
              lt_of_le_of_lt (le_trans hz.2 hvb) hb.2⟩
          have h_unique : UniqueDiffOn ℝ (Set.Icc u v) :=
            uniqueDiffOn_Icc huvlt
          have h_smooth_icc : ContDiffOn ℝ (m : ℕ) F (Set.Icc u v) :=
            h_smooth.mono hIcc_sub
          have hderiv_cont : ContinuousOn (derivWithin F (Set.Icc u v))
              (Set.Icc u v) := by
            have hd : ContDiffOn ℝ (1 : WithTop ℕ∞)
                (derivWithin F (Set.Icc u v)) (Set.Icc u v) := by
              apply h_smooth_icc.derivWithin h_unique
              show ((1 : WithTop ℕ∞) + 1) ≤ (m : WithTop ℕ∞)
              exact_mod_cast hm
            exact hd.continuousOn
          have hderiv_cont' : ContinuousOn (derivWithin F (Set.Icc u v))
              (Set.uIcc u v) := by
            rwa [Set.uIcc_of_le (le_of_lt huvlt)]
          have hdint : IntervalIntegrable (derivWithin F (Set.Icc u v))
              volume u v := hderiv_cont'.intervalIntegrable
          have h_eq_interior : ∀ z ∈ Set.Ioo u v,
              derivWithin F (Set.Icc u v) z = g z := by
            intro z hz
            have hzIcc : z ∈ Set.Icc u v := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
            have hzS : z ∈ S := by
              have hmem : z ∈ S ∩ Set.Icc a b := by
                rw [hC]
                exact hzIcc
              exact hmem.1
            have hIcc_nhds : Set.Icc u v ∈ nhds z := by
              apply Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz)
              intro y hy
              exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
            have hsubS : Set.Ioo u v ⊆ S := by
              intro y hy
              have hyIcc : y ∈ Set.Icc u v := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
              have hmem : y ∈ S ∩ Set.Icc a b := by
                rw [hC]
                exact hyIcc
              exact hmem.1
            have hS_nhds : S ∈ nhds z :=
              Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) hsubS
            have hdIcc : derivWithin F (Set.Icc u v) z = deriv F z :=
              derivWithin_of_mem_nhds hIcc_nhds
            have hdS : derivWithin F S z = deriv F z :=
              derivWithin_of_mem_nhds hS_nhds
            have hgz : g z = derivWithin F S z := by
              simp [g, hzS]
            rw [hdIcc, hgz, hdS]
          have h_ae_vol : ∀ᵐ y : ℝ ∂volume,
              y ∈ Set.uIoc u v →
                derivWithin F (Set.Icc u v) y = g y := by
            rw [MeasureTheory.ae_iff]
            have hbad_sub :
                {y : ℝ | ¬ (y ∈ Set.uIoc u v →
                  derivWithin F (Set.Icc u v) y = g y)} ⊆ ({v} : Set ℝ) := by
              intro y hy
              have hy' : y ∈ Set.uIoc u v ∧
                  derivWithin F (Set.Icc u v) y ≠ g y := by
                simpa only [Set.mem_setOf_eq, Classical.not_imp] using hy
              rcases hy' with ⟨hyuIoc, hne⟩
              rw [Set.uIoc_of_le (le_of_lt huvlt)] at hyuIoc
              rcases lt_or_eq_of_le hyuIoc.2 with hyv | rfl
              · exact False.elim (hne (h_eq_interior y ⟨hyuIoc.1, hyv⟩))
              · simp
            have hsing0 : volume ({v} : Set ℝ) = 0 := by simp
            exact measure_mono_null hbad_sub hsing0
          have hmeas_uIoc : MeasurableSet (Set.uIoc u v) := by
            rw [Set.uIoc_of_le (le_of_lt huvlt)]
            exact measurableSet_Ioc
          have h_ae_restrict :
              derivWithin F (Set.Icc u v) =ᶠ[
                ae (volume.restrict (Set.uIoc u v))] g :=
            (MeasureTheory.ae_restrict_iff' hmeas_uIoc).mpr h_ae_vol
          exact hdint.congr_ae h_ae_restrict
        have htend_u : Filter.Tendsto F (nhdsWithin u (Set.Ioi u)) (nhds (F u)) := by
          exact hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have htend_v : Filter.Tendsto F (nhdsWithin v (Set.Iio v)) (nhds (F v)) := by
          exact hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
          huvlt hdiff hintint htend_u htend_v
      · simp
    have hmain : F b - F a = F v - F u := by
      rw [hb_eq_v, ← hu_eq_a]
    rw [hmain, hint_decomp, hint_core]
  /- @proof-region region.target-node.session.d57f099e77a571d7 end -/

end Statlib.Imported

