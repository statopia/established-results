import Lean
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Vocabulary
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Base

namespace PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem uniform_minorants_629d1b30 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : ℕ) (p : Fin K → Ω → unitInterval)
    (hp : ∀ i : Fin K, IsAveragingPVariable μ (p i)),
    let lam : Measure unitInterval := volume
    let ν : Measure (Ω × unitInterval) := μ.prod lam
    (∀ s : Set (Ω × unitInterval), MeasurableSet s → 0 < ν s →
      ∃ t : Set (Ω × unitInterval), MeasurableSet t ∧ t ⊆ s ∧ 0 < ν t ∧ ν t < ν s) ∧
    (∃ U : Fin K → Ω × unitInterval → unitInterval,
      (∀ i : Fin K, MeasurePreserving (U i) ν lam) ∧
      (∀ᵐ x : Ω × unitInterval ∂ν, ∀ i : Fin K, U i x ≤ p i x.1)) := by
  /- @proof-region region.target-node.session.7766eb58e4700eec begin -/
  intro Ω mΩ μ hμ K p hp
  dsimp only
  let lam : Measure unitInterval := volume
  let ν : Measure (Ω × unitInterval) := μ.prod lam
  change (∀ s : Set (Ω × unitInterval), MeasurableSet s → 0 < ν s →
    ∃ t, MeasurableSet t ∧ t ⊆ s ∧ 0 < ν t ∧ ν t < ν s) ∧
    (∃ U : Fin K → Ω × unitInterval → unitInterval,
      (∀ i, MeasurePreserving (U i) ν lam) ∧
      (∀ᵐ x ∂ν, ∀ i, U i x ≤ p i x.1))
  constructor
  · intro s hs hspos
    have hproj : MeasurePreserving (Prod.snd : Ω × unitInterval → unitInterval) ν lam :=
      measurePreserving_snd
    let B : unitInterval → Set (Ω × unitInterval) := fun a => s ∩ Prod.snd ⁻¹' Set.Iic a
    let f : unitInterval → ℝ := fun a => ν.real (B a)
    have hB (a : unitInterval) : MeasurableSet (B a) :=
      hs.inter (measurable_snd measurableSet_Iic)
    have hmono : Monotone f := by
      intro a b hab
      exact measureReal_mono (Set.inter_subset_inter_right _ (fun _ hx => le_trans hx hab))
    have hstep (a b : unitInterval) (hab : a ≤ b) : f b - f a ≤ (b : ℝ) - (a : ℝ) := by
      have hsub : B a ⊆ B b := Set.inter_subset_inter_right _ (fun _ hx => le_trans hx hab)
      have he : f b - f a = ν.real (B b \ B a) := (measureReal_diff hsub (hB a)).symm
      rw [he]
      have hincl : B b \ B a ⊆ Prod.snd ⁻¹' Set.Ioc a b := by
        intro x hx
        exact ⟨lt_of_not_ge (fun ha => hx.2 ⟨hx.1.1, ha⟩), hx.1.2⟩
      have hm := measureReal_mono (μ := ν) hincl
      have hvol := hproj.measure_preimage (measurableSet_Ioc (a := a) (b := b)).nullMeasurableSet
      have hd : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
      change (ν (B b \ B a)).toReal ≤ (ν (Prod.snd ⁻¹' Set.Ioc a b)).toReal at hm
      rw [hvol, show lam (Set.Ioc a b) = _ from unitInterval.volume_Ioc a b,
        ENNReal.toReal_ofReal hd] at hm
      exact hm
    have hdist (a b : unitInterval) (hab : a ≤ b) : dist (f a) (f b) ≤ dist a b := by
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (hmono hab)),
        abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ (b : ℝ) from hab))]
      linarith [hstep a b hab]
    have hcont : Continuous f := by
      apply (show LipschitzWith 1 f → Continuous f from LipschitzWith.continuous)
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simp only [NNReal.coe_one, one_mul]
      rcases le_total a b with hab | hba
      · exact hdist a b hab
      · simpa only [dist_comm] using hdist b a hba
    have hf0 : f 0 = 0 := by
      have hz : ν (Prod.snd ⁻¹' Set.Iic (0 : unitInterval)) = 0 := by
        rw [hproj.measure_preimage measurableSet_Iic.nullMeasurableSet]
        change volume (Set.Iic (0 : unitInterval)) = 0
        rw [unitInterval.volume_Iic]
        change ENNReal.ofReal 0 = 0
        simp
      have hbz : ν (B 0) = 0 := le_antisymm ((measure_mono Set.inter_subset_right).trans_eq hz) bot_le
      simp [f, Measure.real, hbz]
    have hf1 : f 1 = ν.real s := by
      have he : B 1 = s := by
        ext x
        exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2.2.2⟩⟩
      simp [f, he]
    have hsreal : 0 < ν.real s := ENNReal.toReal_pos hspos.ne' (measure_ne_top _ _)
    have hhalf : ν.real s / 2 ∈ Set.Icc (f 0) (f 1) := by
      rw [hf0, hf1]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 by norm_num)
      hcont.continuousOn hhalf
    refine ⟨B a, hB a, Set.inter_subset_left, ?_, ?_⟩
    · apply (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top _ _)).mp
      change (0 : ENNReal).toReal < f a
      simp only [ENNReal.toReal_zero, ha]
      linarith
    · apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      change f a < ν.real s
      rw [ha]
      linarith
  · have hone : ∀ i : Fin K, ∃ u : Ω × unitInterval → unitInterval,
        MeasurePreserving u ν lam ∧ ∀ x, u x ≤ p i x.1 := by
      intro i
      let X : Ω → ℝ := fun ω => (p i ω : ℝ)
      let F : ℝ → ℝ := fun c => μ.real {ω | X ω ≤ c}
      let G : ℝ → ℝ := fun c => μ.real {ω | X ω < c}
      have hF : Monotone F := by
        intro a b hab
        exact measureReal_mono (fun ω hω => le_trans hω hab)
      have hG : Monotone G := by
        intro a b hab
        exact measureReal_mono (fun ω hω => lt_of_lt_of_le hω hab)
      have hGF : ∀ c, G c ≤ F c := by
        intro c
        exact measureReal_mono (fun ω hω =>
          show X ω ≤ c from le_of_lt (show X ω < c from hω))
      have hX : Measurable X := measurable_subtype_coe.comp (hp i).1
      have hX0 (ω : Ω) : 0 ≤ X ω := (p i ω).2.1
      have hX1 (ω : Ω) : X ω ≤ 1 := (p i ω).2.2
      have hF1 : F 1 = 1 := by
        have he : {ω | X ω ≤ 1} = Set.univ := Set.eq_univ_of_forall hX1
        simp [F, he, Measure.real]
      have hFbound (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : F c ≤ c := by
        by_cases h0 : c = 0
        · subst c
          by_contra! hpos
          let e : ℝ := min (F 0 / 2) (1 / 2)
          have he0 : 0 < e := lt_min (by linarith) (by norm_num)
          have he1 : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
          have h₁ : F 0 ≤ F e := hF he0.le
          have h₂ : F e ≤ e := (hp i).2 e he0 he1
          have h₃ : e ≤ F 0 / 2 := min_le_left _ _
          linarith
        · rcases hc1.lt_or_eq with h1 | rfl
          · exact (hp i).2 c (lt_of_le_of_ne hc0 (Ne.symm h0)) h1
          · exact hF1.le
      let R : Ω × unitInterval → ℝ := fun x =>
        G (X x.1) + (x.2 : ℝ) * (F (X x.1) - G (X x.1))
      have hRmeas : Measurable R := by
        have hmX : Measurable (fun x : Ω × unitInterval => X x.1) := hX.comp measurable_fst
        have hmF := hF.measurable.comp hmX
        have hmG := hG.measurable.comp hmX
        exact hmG.add ((measurable_subtype_coe.comp measurable_snd).mul (hmF.sub hmG))
      have hRlow (x : Ω × unitInterval) : G (X x.1) ≤ R x := by
        exact le_add_of_nonneg_right (mul_nonneg x.2.2.1 (sub_nonneg.mpr (hGF _)))
      have hRhigh (x : Ω × unitInterval) : R x ≤ F (X x.1) := by
        have h := mul_le_mul_of_nonneg_right x.2.2.2 (sub_nonneg.mpr (hGF (X x.1)))
        dsimp [R]
        linarith
      let u : Ω × unitInterval → unitInterval := fun x =>
        ⟨R x, measureReal_nonneg.trans (hRlow x),
          (hRhigh x).trans ((hFbound _ (hX0 x.1) (hX1 x.1)).trans (hX1 x.1))⟩
      refine ⟨u, ?_, fun x => (hRhigh x).trans (hFbound _ (hX0 x.1) (hX1 x.1))⟩
      have hu : Measurable u := hRmeas.subtype_mk
      refine ⟨hu, ?_⟩
      suffices hlaw : ∀ t : unitInterval, ν {x | R x < (t : ℝ)} = ENNReal.ofReal (t : ℝ) by
        letI : IsProbabilityMeasure (ν.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
        refine Measure.ext_of_generateFrom_of_cover (S := Set.range (Set.Iio : unitInterval → _))
          (T := {Set.univ}) ((BorelSpace.measurable_eq (α := unitInterval)).trans
            (borel_eq_generateFrom_Iio unitInterval))
          (Set.countable_singleton _)
          isPiSystem_Iio (by simp) (fun _ _ => measure_ne_top _ _) ?_ ?_
        · rintro a ha b ⟨t, rfl⟩
          have : a = Set.univ := ha
          subst a
          rw [Set.inter_univ, Measure.map_apply hu measurableSet_Iio]
          exact (hlaw t).trans (unitInterval.volume_Iio t).symm
        · intro a ha
          have : a = Set.univ := ha
          subst a
          simp [lam]
      intro t
      by_cases ht : 0 < (t : ℝ)
      · let S : Set ℝ := {a | 0 ≤ a ∧ (t : ℝ) ≤ F a}
        have hS1 : (1 : ℝ) ∈ S := ⟨zero_le_one, hF1.symm ▸ t.2.2⟩
        have hSne : S.Nonempty := ⟨1, hS1⟩
        have hSb : BddBelow S := ⟨0, fun a ha => ha.1⟩
        let c : ℝ := sInf S
        have hc0 : 0 ≤ c := le_csInf hSne (fun a ha => ha.1)
        have hclt (a : ℝ) (hac : a < c) : F a < (t : ℝ) := by
          by_cases ha : 0 ≤ a
          · exact lt_of_not_ge (fun h => (not_le_of_gt hac) (csInf_le hSb ⟨ha, h⟩))
          · have he : {ω | X ω ≤ a} = ∅ := by
              ext ω
              exact ⟨fun hw => False.elim (ha ((hX0 ω).trans hw)), False.elim⟩
            simpa [F, he, Measure.real] using ht
        have hFcont : ContinuousWithinAt F (Set.Ici c) c := by
          letI : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
          have he : (ProbabilityTheory.cdf (μ.map X) : ℝ → ℝ) = F := by
            funext a
            rw [ProbabilityTheory.cdf_eq_real]
            change ((μ.map X) (Set.Iic a)).toReal = _
            rw [Measure.map_apply hX measurableSet_Iic]
            rfl
          rw [← he]
          exact (ProbabilityTheory.cdf (μ.map X)).right_continuous c
        have hcF : (t : ℝ) ≤ F c := by
          by_contra! h
          obtain ⟨δ, hδ, hδF⟩ := Metric.continuousWithinAt_iff.mp hFcont ((t : ℝ) - F c) (sub_pos.mpr h)
          obtain ⟨a, ha, haδ⟩ := exists_lt_of_csInf_lt hSne (show c < c + δ by linarith)
          have hca : c ≤ a := csInf_le hSb ha
          have hd : dist a c < δ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hca)]; linarith
          have hFa := hδF (show a ∈ Set.Ici c from hca) hd
          rw [Real.dist_eq] at hFa
          have haF : (t : ℝ) ≤ F a := ha.2
          linarith [le_abs_self (F a - F c)]
        have hcG : G c ≤ (t : ℝ) := by
          let Q : Set ℚ := {q | (q : ℝ) < c}
          let A : ℚ → Set Ω := fun q => {ω | X ω ≤ (q : ℝ)}
          have hd : DirectedOn (fun a b => A a ⊆ A b) Q := by
            intro a ha b hb
            rcases le_total a b with hab | hba
            · exact ⟨b, hb, fun ω hw => (show X ω ≤ (a : ℝ) from hw).trans (by exact_mod_cast hab), le_rfl⟩
            · exact ⟨a, ha, le_rfl, fun ω hw => (show X ω ≤ (b : ℝ) from hw).trans (by exact_mod_cast hba)⟩
          have he : {ω | X ω < c} = ⋃ q ∈ Q, A q := by
            ext ω
            simp only [Set.mem_setOf_eq, Set.mem_iUnion]
            constructor
            · intro hw
              obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hw
              exact ⟨q, hq₂, hq₁.le⟩
            · rintro ⟨q, hq, hw⟩
              exact lt_of_le_of_lt (show X ω ≤ (q : ℝ) from hw) hq
          have hm : μ {ω | X ω < c} ≤ ENNReal.ofReal (t : ℝ) := by
            rw [he, measure_biUnion_eq_iSup (Set.to_countable Q) hd]
            refine iSup₂_le (fun q hq => ?_)
            have h := ENNReal.ofReal_le_ofReal (hclt (q : ℝ) hq).le
            change ENNReal.ofReal (μ.real (A q)) ≤ ENNReal.ofReal (t : ℝ) at h
            rwa [ofReal_measureReal] at h
          have h := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (t : ℝ) ≠ ⊤) hm
          rwa [ENNReal.toReal_ofReal ht.le] at h
        let A : Set Ω := {ω | X ω < c}
        let C : Set Ω := {ω | X ω = c}
        let d : ℝ := F c - G c
        let E : Set unitInterval := {z | G c + (z : ℝ) * d < (t : ℝ)}
        have hA : MeasurableSet A := hX measurableSet_Iio
        have hC : MeasurableSet C := measurableSet_eq_fun hX measurable_const
        have hE : MeasurableSet E := by
          exact measurableSet_lt
            (measurable_const.add (measurable_subtype_coe.mul measurable_const)) measurable_const
        have hsub : A ⊆ {ω | X ω ≤ c} := fun ω hw =>
          show X ω ≤ c from (show X ω < c from hw).le
        have hC' : C = {ω | X ω ≤ c} \ A := by
          ext ω
          change X ω = c ↔ X ω ≤ c ∧ ¬ X ω < c
          constructor
          · intro he
            exact ⟨he.le, fun hlt => (ne_of_lt hlt) he⟩
          · exact fun h => h.1.antisymm (le_of_not_gt h.2)
        have hmass : μ.real C = d := by
          rw [hC', measureReal_diff hsub hA]
        have hsplit : {x | R x < (t : ℝ)} = (A ×ˢ Set.univ) ∪ (C ×ˢ E) := by
          ext x
          change R x < (t : ℝ) ↔ (X x.1 < c ∧ x.2 ∈ Set.univ) ∨
            (X x.1 = c ∧ x.2 ∈ E)
          have hslice (he : X x.1 = c) : R x < (t : ℝ) ↔ x.2 ∈ E := by
            change G (X x.1) + (x.2 : ℝ) * (F (X x.1) - G (X x.1)) < (t : ℝ) ↔
              G c + (x.2 : ℝ) * (F c - G c) < (t : ℝ)
            rw [he]
          constructor
          · intro hx
            rcases lt_trichotomy (X x.1) c with hlt | he | hgt
            · exact Or.inl ⟨hlt, Set.mem_univ _⟩
            · exact Or.inr ⟨he, (hslice he).mp hx⟩
            · have hg : F c ≤ G (X x.1) :=
                measureReal_mono (fun ω hw => show X ω < X x.1 from
                  lt_of_le_of_lt (show X ω ≤ c from hw) hgt)
              exact False.elim ((not_lt_of_ge (hcF.trans (hg.trans (hRlow x)))) hx)
          · rintro (⟨hlt, _⟩ | ⟨he, hz⟩)
            · exact (hRhigh x).trans_lt (hclt _ hlt)
            · exact (hslice he).mpr hz
        have hdisj : Disjoint (A ×ˢ (Set.univ : Set unitInterval)) (C ×ˢ E) := by
          refine Set.disjoint_left.mpr fun x hx hxc => ?_
          exact (ne_of_lt (show X x.1 < c from hx.1)) hxc.1
        have hcalc : ν.real {x | R x < (t : ℝ)} = G c + d * lam.real E := by
          rw [hsplit, measureReal_union hdisj (hC.prod hE)]
          change (μ.prod lam).real (A ×ˢ Set.univ) + (μ.prod lam).real (C ×ˢ E) = _
          rw [measureReal_prod_prod, measureReal_prod_prod, hmass]
          have hunit : lam.real Set.univ = 1 := by simp [lam, Measure.real]
          rw [hunit, mul_one]
        have hd : 0 ≤ d := sub_nonneg.mpr (hGF c)
        have hev : G c + d * lam.real E = (t : ℝ) := by
          rcases hd.lt_or_eq with hdpos | hd0
          · let q : ℝ := ((t : ℝ) - G c) / d
            have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hcG) hd
            have hq1 : q ≤ 1 := (div_le_iff₀ hdpos).mpr (by dsimp [d]; linarith)
            let z : unitInterval := ⟨q, hq0, hq1⟩
            have hEz : E = Set.Iio z := by
              ext w
              change G c + (w : ℝ) * d < (t : ℝ) ↔ (w : ℝ) < q
              change G c + (w : ℝ) * d < (t : ℝ) ↔ (w : ℝ) < ((t : ℝ) - G c) / d
              rw [lt_div_iff₀ hdpos]
              constructor <;> intro h <;> linarith only [h]
            have hvol : lam.real E = q := by
              rw [hEz]
              change (volume (Set.Iio z)).toReal = q
              rw [unitInterval.volume_Iio]
              exact ENNReal.toReal_ofReal hq0
            rw [hvol]
            change G c + d * (((t : ℝ) - G c) / d) = (t : ℝ)
            rw [mul_div_cancel₀ _ hdpos.ne']
            ring
          · have hz : d = 0 := hd0.symm
            have he : F c - G c = 0 := hz
            rw [hz, zero_mul, add_zero]
            linarith
        rw [← ofReal_measureReal, hcalc, hev]
      · have ht0 : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.2.1
        have he : {x | R x < (t : ℝ)} = ∅ := by
          ext x
          exact ⟨fun hx => False.elim ((not_lt_of_ge (measureReal_nonneg.trans (hRlow x)))
            (ht0 ▸ hx)), False.elim⟩
        rw [he, ht0]
        simp
    choose U hU hle using hone
    exact ⟨U, hU, Filter.Eventually.of_forall (fun x i => hle i x)⟩
  /- @proof-region region.target-node.session.7766eb58e4700eec end -/

end Statlib.Imported

