import Lean
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Vocabulary
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.ProvedNodes
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Base

namespace PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

theorem Theorem_2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (φ : unitInterval → EReal) (hφ_cont : Continuous φ)
    (hφ_mono : StrictMono φ ∨ StrictAnti φ)
    (hφ_int : IntegrableOn (averagingGeneratorReal φ) unitInterval volume)
    (K : ℕ) (hK : 2 ≤ K) (p : Fin K → Ω → unitInterval)
    (hp : ∀ i : Fin K, IsAveragingPVariable μ (p i)) :
    ∀ ε : ℝ, 0 < ε →
      if ε ≤ 1 then
        μ.real {ω : Ω | quasiArithmeticPMean φ (fun i : Fin K => p i ω) ≤
          averagingCriticalValue φ ε} ≤ ε
      else μ.real Set.univ ≤ ε
:= by
  /- @proof-region region.root.5229cfb59915 begin -/
  intro ε hε
  by_cases hε1 : ε < 1
  · rw [if_pos hε1.le]
    obtain ⟨hAtomless, U, hU, hdom⟩ := uniform_minorants_629d1b30 μ K p hp
    let ν : Measure (Ω × unitInterval) := μ.prod volume
    letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hUr : ∀ i : Fin K, Measurable (U i) ∧
        Measure.map (fun x => (U i x : ℝ)) ν =
          (ENNReal.ofReal (1 : ℝ))⁻¹ • ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
      intro i
      refine ⟨(hU i).measurable, ?_⟩
      simpa using (unitInterval.measurePreserving_coe.comp (hU i)).map_eq
    have hIncreasing : ∀ g : unitInterval → EReal, Continuous g → StrictMono g →
        IntegrableOn (averagingGeneratorReal g) unitInterval volume →
        ν.real {x | quasiArithmeticPMean g (fun i => U i x) ≤ averagingCriticalValue g ε} ≤ ε := by
      intro g hgc hgm hgi
      let Y : Ω × unitInterval → ℝ := fun x => quasiArithmeticPMean g (fun i => U i x)
      let c : ℝ := averagingCriticalValue g ε
      change ν.real {x | Y x ≤ c} ≤ ε
      by_contra! hn
      let a := (ε + min 1 (ν.real {x | Y x ≤ c})) / 2
      have hmin : ε < min 1 (ν.real {x | Y x ≤ c}) := lt_min hε1 hn
      have hea : ε < a := by dsimp [a]; linarith
      have ham : a < min 1 (ν.real {x | Y x ≤ c}) := by dsimp [a]; linarith
      have ha1 : a < 1 := ham.trans_le (min_le_left _ _)
      have hc : c < (averagingCriticalValue g a : ℝ) :=
        (averaging_cutoff_calibration_61823000 g hgc (Or.inl hgm) hgi).2 hgm ε a hε hea ha1
      have hq : (averagingCriticalValue g a : ℝ) ≤ sSup {t : ℝ | ν.real {x | Y x ≤ t} < a} :=
        uniform_quantile_bound_fdc6280a ν hAtomless K hK g hgc hgm hgi U hUr a (hε.trans hea) ha1
      have hne : {t : ℝ | ν.real {x | Y x ≤ t} < a}.Nonempty := by
        refine ⟨-1, ?_⟩
        change ν.real {x | Y x ≤ -1} < a
        have hs : {x | Y x ≤ -1} = ∅ := by
          ext x
          have hx : 0 ≤ Y x := (quasiArithmeticPMean g (fun i => U i x)).2.1
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          linarith
        simpa [hs] using hε.trans hea
      have hsup : sSup {t : ℝ | ν.real {x | Y x ≤ t} < a} ≤ c := by
        apply csSup_le hne
        intro t ht
        by_contra! hct
        have hle : ν.real {x | Y x ≤ c} ≤ ν.real {x | Y x ≤ t} :=
          measureReal_mono fun x hx => le_trans hx hct.le
        exact (not_lt_of_ge (ham.trans_le (min_le_right _ _)).le) (hle.trans_lt ht)
      exact (not_lt_of_ge (hq.trans hsup)) hc
    have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    let j : Fin K := ⟨0, by omega⟩
    have hmeanMono : Monotone (@averagingERealMean K) := by
      intro x y hxy
      by_cases xb : ∃ i, x i = ⊥
      · simp [averagingERealMean, xb]
      have yb : ¬ ∃ i, y i = ⊥ := by
        rintro ⟨i, hi⟩
        exact xb ⟨i, le_antisymm ((hxy i).trans hi.le) bot_le⟩
      by_cases yt : ∃ i, y i = ⊤
      · simp [averagingERealMean, yb, yt]
      have xt : ¬ ∃ i, x i = ⊤ := by
        rintro ⟨i, hi⟩
        exact yt ⟨i, le_antisymm le_top (hi.ge.trans (hxy i))⟩
      simp only [averagingERealMean, xb, yb, xt, yt, if_false, EReal.coe_le_coe_iff]
      apply div_le_div_of_nonneg_right _ hKr.le
      exact Finset.sum_le_sum fun i _ => EReal.toReal_le_toReal (hxy i)
        (fun hi => xb ⟨i, hi⟩) (fun hi => yt ⟨i, hi⟩)
    have hmeanConst : ∀ a : EReal, averagingERealMean (fun _ : Fin K => a) = a := by
      intro a
      by_cases hb : a = ⊥
      · subst a
        have hb' : ∃ _ : Fin K, True := ⟨j, trivial⟩
        simp only [averagingERealMean, if_pos hb']
      by_cases ht : a = ⊤
      · subst a
        have ht' : ∃ i : Fin K, (fun _ : Fin K => (⊤ : EReal)) i = ⊤ := ⟨j, rfl⟩
        simpa [averagingERealMean] using (if_pos ht' : (if ∃ i : Fin K, (fun _ : Fin K => (⊤ : EReal)) i = ⊤ then (⊤ : EReal) else 0) = ⊤)
      have hb' : ¬ ∃ i : Fin K, (fun _ : Fin K => a) i = ⊥ := fun ⟨_, hi⟩ => hb hi
      have ht' : ¬ ∃ i : Fin K, (fun _ : Fin K => a) i = ⊤ := fun ⟨_, hi⟩ => ht hi
      simp only [averagingERealMean, if_neg hb', if_neg ht', Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm, mul_div_cancel_right₀ _ hKr.ne', EReal.coe_toReal ht hb]
    have hmeanId : ∀ (g : unitInterval → EReal), Continuous g →
        (StrictMono g ∨ StrictAnti g) → ∀ v : Fin K → unitInterval,
        g (quasiArithmeticPMean g v) = averagingERealMean (fun i => g (v i)) := by
      intro g hgc hgm v
      let m := averagingERealMean (fun i => g (v i))
      have hm : m ∈ Set.uIcc (g 0) (g 1) := by
        rcases hgm with hm | hm
        · rw [Set.uIcc_of_le (hm.monotone (show (0 : unitInterval) ≤ 1 from zero_le_one))]
          exact ⟨by rw [← hmeanConst (g 0)]; exact hmeanMono fun i => hm.monotone (show 0 ≤ v i from (v i).2.1),
            by rw [← hmeanConst (g 1)]; exact hmeanMono fun i => hm.monotone (show v i ≤ 1 from (v i).2.2)⟩
        · rw [Set.uIcc_comm, Set.uIcc_of_le (hm.antitone (show (0 : unitInterval) ≤ 1 from zero_le_one))]
          exact ⟨by rw [← hmeanConst (g 1)]; exact hmeanMono fun i => hm.antitone (show v i ≤ 1 from (v i).2.2),
            by rw [← hmeanConst (g 0)]; exact hmeanMono fun i => hm.antitone (show 0 ≤ v i from (v i).2.1)⟩
      obtain ⟨z, _, hz⟩ := intermediate_value_uIcc (a := (0 : unitInterval))
        (b := (1 : unitInterval)) hgc.continuousOn hm
      have hi : Function.Injective g := hgm.elim StrictMono.injective StrictAnti.injective
      change g (Function.invFun g m) = m
      rw [← hz, Function.leftInverse_invFun hi z]
    have hquasiMono : Monotone (@quasiArithmeticPMean K φ) := by
      intro x y hxy
      have hx := hmeanId φ hφ_cont hφ_mono x
      have hy := hmeanId φ hφ_cont hφ_mono y
      rcases hφ_mono with hm | hm
      · apply le_of_not_gt
        intro h
        exact (not_lt_of_ge (by rw [hx, hy]; exact hmeanMono fun i => hm.monotone (hxy i))) (hm h)
      · apply le_of_not_gt
        intro h
        exact (not_lt_of_ge (by rw [hx, hy]; exact hmeanMono fun i => hm.antitone (hxy i))) (hm h)
    have hTransfer : ν.real {x | quasiArithmeticPMean φ (fun i => U i x) ≤ averagingCriticalValue φ ε} ≤ ε →
        μ.real {ω | quasiArithmeticPMean φ (fun i => p i ω) ≤ averagingCriticalValue φ ε} ≤ ε := by
      intro hbnd
      classical
      have hpx (i : Fin K) : Measurable (fun ω => φ (p i ω)) := hφ_cont.measurable.comp (hp i).1
      have hm : Measurable (fun ω => averagingERealMean (fun i => φ (p i ω))) := by
        have hB : MeasurableSet {ω | ∃ i : Fin K, φ (p i ω) = ⊥} := by
          have he : {ω | ∃ i : Fin K, φ (p i ω) = ⊥} = ⋃ i : Fin K, {ω | φ (p i ω) = ⊥} := by ext ω; simp
          rw [he]
          exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (hpx i) measurable_const
        have hT : MeasurableSet {ω | ∃ i : Fin K, φ (p i ω) = ⊤} := by
          have he : {ω | ∃ i : Fin K, φ (p i ω) = ⊤} = ⋃ i : Fin K, {ω | φ (p i ω) = ⊤} := by ext ω; simp
          rw [he]
          exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (hpx i) measurable_const
        unfold averagingERealMean
        exact Measurable.ite hB measurable_const (Measurable.ite hT measurable_const
          (measurable_coe_real_ereal.comp ((Finset.measurable_sum _ fun i _ => (hpx i).ereal_toReal).div_const _)))
      let s : Set Ω := {ω | quasiArithmeticPMean φ (fun i => p i ω) ≤ averagingCriticalValue φ ε}
      let t : Set (Ω × unitInterval) := {x | quasiArithmeticPMean φ (fun i => U i x) ≤ averagingCriticalValue φ ε}
      have hs : MeasurableSet s := by
        rcases hφ_mono with h | h
        · have he : s = {ω | averagingERealMean (fun i => φ (p i ω)) ≤ φ (averagingCriticalValue φ ε)} := by
            ext ω
            change (quasiArithmeticPMean φ (fun i => p i ω) ≤ averagingCriticalValue φ ε) ↔ _
            rw [Set.mem_setOf_eq, ← hmeanId φ hφ_cont (Or.inl h)]
            exact h.le_iff_le.symm
          rw [he]
          exact measurableSet_le hm measurable_const
        · have he : s = {ω | φ (averagingCriticalValue φ ε) ≤ averagingERealMean (fun i => φ (p i ω))} := by
            ext ω
            change (quasiArithmeticPMean φ (fun i => p i ω) ≤ averagingCriticalValue φ ε) ↔ _
            rw [Set.mem_setOf_eq, ← hmeanId φ hφ_cont (Or.inr h)]
            exact h.le_iff_ge.symm
          rw [he]
          exact measurableSet_le measurable_const hm
      have hf : MeasurePreserving (Prod.fst : Ω × unitInterval → Ω) ν μ := measurePreserving_fst
      have hsub : Prod.fst ⁻¹' s ≤ᶠ[ae ν] t := by
        filter_upwards [hdom] with x hx hxs
        exact (hquasiMono hx).trans hxs
      change μ.real s ≤ ε
      calc
        μ.real s = ν.real (Prod.fst ⁻¹' s) := congrArg ENNReal.toReal (hf.measure_preimage hs.nullMeasurableSet).symm
        _ ≤ ν.real t := ENNReal.toReal_mono (measure_ne_top ν t) (measure_mono_ae hsub)
        _ ≤ ε := hbnd
    apply hTransfer
    rcases hφ_mono with h | h
    · exact hIncreasing φ hφ_cont h hφ_int
    · let g : unitInterval → EReal := fun z => -φ z
      have hgc : Continuous g := hφ_cont.neg
      have hgm : StrictMono g := fun x y hxy => EReal.neg_lt_neg_iff.mpr (h hxy)
      have hf : averagingGeneratorReal g = -averagingGeneratorReal φ := by
        funext r
        by_cases hr : r ∈ unitInterval <;> simp [averagingGeneratorReal, hr, g, EReal.toReal_neg_eq]
      have hgi : IntegrableOn (averagingGeneratorReal g) unitInterval volume := hf ▸ hφ_int.neg
      have hcut : averagingCriticalValue g ε = averagingCriticalValue φ ε := by
        apply hgm.injective
        have hg := ((averaging_cutoff_calibration_61823000 g hgc (Or.inl hgm) hgi).1 ε hε hε1).1
        have hφ := ((averaging_cutoff_calibration_61823000 φ hφ_cont (Or.inr h) hφ_int).1 ε hε hε1).1
        calc
          g (averagingCriticalValue g ε) = -φ (averagingCriticalValue φ ε) := by
            rw [hg, hφ, hf]
            simp only [Pi.neg_apply, intervalIntegral.integral_neg, neg_div, EReal.coe_neg]
          _ = g (averagingCriticalValue φ ε) := rfl
      have hEndpoints : ∀ᵐ x ∂ν, ∀ i : Fin K, U i x ≠ 0 ∧ U i x ≠ 1 := by
        apply ae_all_iff.mpr
        intro i
        have hs : MeasurableSet {z : unitInterval | z ≠ 0 ∧ z ≠ 1} :=
          (MeasurableSet.singleton (0 : unitInterval)).compl.inter (MeasurableSet.singleton (1 : unitInterval)).compl
        apply (ae_map_iff (hU i).measurable.aemeasurable hs).mp
        rw [(hU i).map_eq]
        filter_upwards [(volume : Measure unitInterval).ae_ne 0, (volume : Measure unitInterval).ae_ne 1] with z hz0 hz1
        exact ⟨hz0, hz1⟩
      have hsame : ∀ᵐ x ∂ν, quasiArithmeticPMean φ (fun i => U i x) = quasiArithmeticPMean g (fun i => U i x) := by
        filter_upwards [hEndpoints] with x hx
        apply hgm.injective
        have hgt (i : Fin K) : φ (U i x) ≠ ⊤ := by
          have h0 : (0 : unitInterval) < U i x := lt_of_le_of_ne (show 0 ≤ U i x from (U i x).2.1) (hx i).1.symm
          exact ne_of_lt ((h h0).trans_le le_top)
        have hgb (i : Fin K) : φ (U i x) ≠ ⊥ := by
          have h1 : U i x < (1 : unitInterval) := lt_of_le_of_ne (show U i x ≤ 1 from (U i x).2.2) (hx i).2
          exact ne_of_gt (lt_of_le_of_lt bot_le (h h1))
        have hnt : ¬ ∃ i : Fin K, φ (U i x) = ⊤ := fun ⟨i, hi⟩ => hgt i hi
        have hnb : ¬ ∃ i : Fin K, φ (U i x) = ⊥ := fun ⟨i, hi⟩ => hgb i hi
        have hneg_t : ¬ ∃ i : Fin K, -φ (U i x) = ⊤ := fun ⟨i, hi⟩ => hgb i (EReal.neg_eq_top_iff.mp hi)
        have hneg_b : ¬ ∃ i : Fin K, -φ (U i x) = ⊥ := fun ⟨i, hi⟩ => hgt i (EReal.neg_eq_bot_iff.mp hi)
        calc
          g (quasiArithmeticPMean φ (fun i => U i x)) =
              -averagingERealMean (fun i => φ (U i x)) := by
            change -φ (quasiArithmeticPMean φ (fun i => U i x)) = _
            rw [hmeanId φ hφ_cont (Or.inr h)]
          _ = averagingERealMean (fun i => g (U i x)) := by
            simp only [g, averagingERealMean, hnt, hnb, hneg_t, hneg_b, if_false,
              EReal.toReal_neg_eq, Finset.sum_neg_distrib, neg_div, EReal.coe_neg]
          _ = g (quasiArithmeticPMean g (fun i => U i x)) := (hmeanId g hgc (Or.inl hgm) _).symm
      have he : {x | quasiArithmeticPMean φ (fun i => U i x) ≤ averagingCriticalValue φ ε} =ᶠ[ae ν]
          {x | quasiArithmeticPMean g (fun i => U i x) ≤ averagingCriticalValue g ε} := by
        filter_upwards [hsame] with x hx
        change (quasiArithmeticPMean φ (fun i => U i x) ≤ averagingCriticalValue φ ε) =
          (quasiArithmeticPMean g (fun i => U i x) ≤ averagingCriticalValue g ε)
        rw [hx, hcut]
      rw [measureReal_congr he]
      exact hIncreasing g hgc hgm hgi
  · have h1 : 1 ≤ ε := le_of_not_gt hε1
    split
    · calc
        _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real]
        _ ≤ ε := h1
    · exact (show μ.real Set.univ = 1 by simp [Measure.real]).le.trans h1
  /- @proof-region region.root.5229cfb59915 end -/

end Statlib.Imported

