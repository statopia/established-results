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
theorem asymptotic_b_matrix_limit_b4dc0a1d : ∀ (f : ℝ) (hf : 0 < f)
    (p : ℕ) (hp : 1 ≤ p)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (I : Set ℝ)
    (hI : I = Set.Icc (-1) 1 ∨ I = Set.Icc 0 1 ∨ I = Set.Icc (-1) 0)
    (U : ℕ → Set ℝ)
    (hU_meas : ∀ n : ℕ, NullMeasurableSet (U n) volume)
    (hU_conv : Filter.Tendsto
      (fun n : ℕ => volume (symmDiff (U n ∩ Set.Icc (-1) 1) I))
      Filter.atTop (nhds (0 : ENNReal))),
    let Bn : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun n i j =>
      f ^ 3 * ∫ u in U n,
        (∫ v in U n,
          (min u v * polyBasis p u i * polyBasis p v j * K u * K v) ∂volume) ∂volume;
    let B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun i j =>
      f ^ 3 * ∫ u in I,
        (∫ v in I,
          (min u v * polyBasis p u i * polyBasis p v j * K u * K v) ∂volume) ∂volume;
    (∀ i j : Fin (p + 1),
      Filter.Tendsto (fun n : ℕ => Bn n i j) Filter.atTop (nhds (B i j))) ∧
    Filter.Tendsto Bn Filter.atTop (nhds B) := by
  /- @proof-region region.target-node.session.84bd3befcb551b23 begin -/
  intro f hf p hp K hK_nonneg hK_cont hK_support I hI U hU_meas hU_lim
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    by_contra h
    have hmem : u ∈ Function.support K := h
    have hcl : u ∈ closure (Function.support K) := subset_closure hmem
    rw [hK_support] at hcl
    exact hu hcl
  have hK_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |K u| ≤ M := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hK_cont
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact le_trans (by simpa only [Real.norm_eq_abs] using hC u hu) (le_max_left _ _)
    · rw [hK_zero u hu, abs_zero]
      exact le_max_right _ _
  obtain ⟨M, hM_nonneg, hM_bound⟩ := hK_bound
  have measurable_of_contOn_of_zero_outside :
      ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (-1 : ℝ) 1) →
        (∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → g x = 0) → Measurable g := by
    intro g hg hgzero
    apply measurable_of_isClosed
    intro F hF
    let sf : Set (Set.Icc (-1 : ℝ) 1) := {x | g x ∈ F}
    have hsf : IsClosed sf := hF.preimage hg.restrict
    rw [isClosed_induced_iff] at hsf
    obtain ⟨C, hC, hCeq⟩ := hsf
    have hpart : Set.Icc (-1 : ℝ) 1 ∩ C =
        {x : ℝ | x ∈ Set.Icc (-1 : ℝ) 1 ∧ g x ∈ F} := by
      ext x
      constructor
      · intro hx
        have hx' : (⟨x, hx.1⟩ : Set.Icc (-1 : ℝ) 1) ∈
            (Subtype.val ⁻¹' C : Set (Set.Icc (-1 : ℝ) 1)) := hx.2
        rw [hCeq] at hx'
        exact ⟨hx.1, hx'⟩
      · intro hx
        refine ⟨hx.1, ?_⟩
        have hx' : (⟨x, hx.1⟩ : Set.Icc (-1 : ℝ) 1) ∈ sf := hx.2
        rw [← hCeq] at hx'
        exact hx'
    by_cases h0 : (0 : ℝ) ∈ F
    · have hpre : g ⁻¹' F =
          (Set.Icc (-1 : ℝ) 1 ∩ C) ∪ (Set.Icc (-1 : ℝ) 1)ᶜ := by
        ext x
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
        · constructor
          · intro hxF
            exact Or.inl (by rw [hpart]; exact ⟨hx, hxF⟩)
          · intro hmem
            rcases hmem with hmem | hmem
            · rw [hpart] at hmem
              exact hmem.2
            · exact absurd hmem (by simpa using hx)
        · constructor
          · intro _
            exact Or.inr hx
          · intro _
            change g x ∈ F
            rw [hgzero x hx]
            exact h0
      rw [hpre]
      exact (isClosed_Icc.measurableSet.inter hC.measurableSet).union
        isClosed_Icc.measurableSet.compl
    · have hpre : g ⁻¹' F = Set.Icc (-1 : ℝ) 1 ∩ C := by
        ext x
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
        · constructor
          · intro hxF
            rw [hpart]
            exact ⟨hx, hxF⟩
          · intro hxC
            rw [hpart] at hxC
            exact hxC.2
        · constructor
          · intro hxF
            exfalso
            apply h0
            rw [← hgzero x hx]
            exact hxF
          · intro hxC
            exact absurd hxC.1 hx
      rw [hpre]
      exact isClosed_Icc.measurableSet.inter hC.measurableSet
  have hK_meas : Measurable K :=
    measurable_of_contOn_of_zero_outside K hK_cont hK_zero
  dsimp only
  have entry_limit : ∀ i j : Fin (p + 1),
      Filter.Tendsto
        (fun n : ℕ => f ^ 3 * (∫ u in U n,
          (∫ v in U n,
            min u v * polyBasis p u i * polyBasis p v j * K u * K v ∂volume)
              ∂volume))
        Filter.atTop
        (nhds (f ^ 3 * (∫ u in I,
          (∫ v in I,
            min u v * polyBasis p u i * polyBasis p v j * K u * K v ∂volume)
              ∂volume))) := by
    intro i j
    let H : ℝ → ℝ → ℝ := fun u v =>
      min u v * polyBasis p u i * polyBasis p v j * K u * K v
    have hH_meas : Measurable (Function.uncurry H) := by
      simp only [Function.uncurry, H, polyBasis]
      measurability
    have hH_bound : ∀ u v : ℝ, |H u v| ≤ M ^ 2 := by
      intro u v
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · by_cases hv : v ∈ Set.Icc (-1 : ℝ) 1
        · have hmin : |min u v| ≤ 1 := by
            rw [abs_le]
            exact ⟨le_min hu.1 hv.1, le_trans (min_le_left u v) hu.2⟩
          have hui : |polyBasis p u i| ≤ 1 := by
            simp only [polyBasis, abs_pow]
            exact pow_le_one₀ (abs_nonneg u) (abs_le.mpr hu)
          have hvj : |polyBasis p v j| ≤ 1 := by
            simp only [polyBasis, abs_pow]
            exact pow_le_one₀ (abs_nonneg v) (abs_le.mpr hv)
          have hHu := hM_bound u
          have hHv := hM_bound v
          rw [show |H u v| = |min u v| * |polyBasis p u i| * |polyBasis p v j| *
              |K u| * |K v| by simp [H, abs_mul]]
          calc
            |min u v| * |polyBasis p u i| * |polyBasis p v j| * |K u| * |K v|
                ≤ 1 * 1 * 1 * M * M := by gcongr
            _ = M ^ 2 := by ring
        · have hzero : H u v = 0 := by simp [H, hK_zero v hv]
          rw [hzero, abs_zero]
          exact sq_nonneg M
      · have hzero : H u v = 0 := by simp [H, hK_zero u hu]
        rw [hzero, abs_zero]
        exact sq_nonneg M
    let A : ℕ → Set ℝ := fun n => U n ∩ Set.Icc (-1 : ℝ) 1
    have hδ : Filter.Tendsto (fun n => (volume (symmDiff (A n) I)).toReal)
        Filter.atTop (nhds (0 : ℝ)) := by
      have hcomp : Filter.Tendsto (fun n => (volume (symmDiff (A n) I)).toReal)
          Filter.atTop (nhds (0 : ENNReal).toReal) :=
        (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hU_lim
      simpa [A] using hcomp
    have hIcc_lt_top : volume (Set.Icc (-1 : ℝ) 1) < ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have setIntegral_sub_le :
        ∀ (s t : Set ℝ), NullMeasurableSet s (volume : Measure ℝ) →
          NullMeasurableSet t (volume : Measure ℝ) →
          s ⊆ Set.Icc (-1 : ℝ) 1 → t ⊆ Set.Icc (-1 : ℝ) 1 →
          ∀ (g : ℝ → ℝ) (C : ℝ), 0 ≤ C →
            AEStronglyMeasurable g (volume : Measure ℝ) →
            (∀ x : ℝ, |g x| ≤ C) →
            |(∫ x in s, g x ∂volume) - (∫ x in t, g x ∂volume)|
              ≤ 2 * C * (volume (symmDiff s t)).toReal := by
      intro s t hs ht hs_sub ht_sub g C hC hg hgb
      have hsdiff_sub : s \ t ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun x hx => hs_sub hx.1
      have htsdiff_sub : t \ s ⊆ Set.Icc (-1 : ℝ) 1 :=
        fun x hx => ht_sub hx.1
      have hsym_sub : symmDiff s t ⊆ Set.Icc (-1 : ℝ) 1 := by
        intro x hx
        rw [Set.mem_symmDiff] at hx
        rcases hx with ⟨hxs, _⟩ | ⟨hxt, _⟩
        · exact hs_sub hxs
        · exact ht_sub hxt
      have hsym_lt_top : volume (symmDiff s t) < ⊤ :=
        lt_of_le_of_lt (measure_mono hsym_sub) hIcc_lt_top
      have hsdiff_lt_top : volume (s \ t) < ⊤ :=
        lt_of_le_of_lt (measure_mono hsdiff_sub) hIcc_lt_top
      have htsdiff_lt_top : volume (t \ s) < ⊤ :=
        lt_of_le_of_lt (measure_mono htsdiff_sub) hIcc_lt_top
      have hInt_s : IntegrableOn g s volume :=
        MeasureTheory.IntegrableOn.of_bound
          (lt_of_le_of_lt (measure_mono hs_sub) hIcc_lt_top) hg.restrict C
          (Filter.Eventually.of_forall (fun x => by
            simpa only [Real.norm_eq_abs] using hgb x))
      have hInt_t : IntegrableOn g t volume :=
        MeasureTheory.IntegrableOn.of_bound
          (lt_of_le_of_lt (measure_mono ht_sub) hIcc_lt_top) hg.restrict C
          (Filter.Eventually.of_forall (fun x => by
            simpa only [Real.norm_eq_abs] using hgb x))
      have hInt_st : IntegrableOn g (s \ t) volume :=
        MeasureTheory.IntegrableOn.of_bound hsdiff_lt_top hg.restrict C
          (Filter.Eventually.of_forall (fun x => by
            simpa only [Real.norm_eq_abs] using hgb x))
      have hInt_ts : IntegrableOn g (t \ s) volume :=
        MeasureTheory.IntegrableOn.of_bound htsdiff_lt_top hg.restrict C
          (Filter.Eventually.of_forall (fun x => by
            simpa only [Real.norm_eq_abs] using hgb x))
      have hsdiff : NullMeasurableSet (s \ t) (volume : Measure ℝ) := hs.diff ht
      have htsdiff : NullMeasurableSet (t \ s) (volume : Measure ℝ) := ht.diff hs
      have hInd_s : Integrable (s.indicator g) (volume : Measure ℝ) :=
        hInt_s.integrable_indicator₀ hs
      have hInd_t : Integrable (t.indicator g) (volume : Measure ℝ) :=
        hInt_t.integrable_indicator₀ ht
      have hInd_st : Integrable ((s \ t).indicator g) (volume : Measure ℝ) :=
        hInt_st.integrable_indicator₀ hsdiff
      have hInd_ts : Integrable ((t \ s).indicator g) (volume : Measure ℝ) :=
        hInt_ts.integrable_indicator₀ htsdiff
      have hsubst :
          (∫ x in s, g x ∂volume) - (∫ x in t, g x ∂volume) =
            (∫ x in s \ t, g x ∂volume) - (∫ x in t \ s, g x ∂volume) := by
        rw [← MeasureTheory.integral_indicator₀ hs,
          ← MeasureTheory.integral_indicator₀ ht,
          ← MeasureTheory.integral_sub hInd_s hInd_t]
        have hfun : (fun x : ℝ => s.indicator g x - t.indicator g x) =
            fun x : ℝ => (s \ t).indicator g x - (t \ s).indicator g x := by
          funext x
          by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;>
            simp [Set.indicator, hxs, hxt]
        rw [hfun, MeasureTheory.integral_sub hInd_st hInd_ts,
          MeasureTheory.integral_indicator₀ hsdiff,
          MeasureTheory.integral_indicator₀ htsdiff]
      have hb_st : ‖∫ x in s \ t, g x ∂volume‖ ≤ C * volume.real (s \ t) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hsdiff_lt_top
          (fun x _ => by simpa only [Real.norm_eq_abs] using hgb x)
      have hb_ts : ‖∫ x in t \ s, g x ∂volume‖ ≤ C * volume.real (t \ s) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const htsdiff_lt_top
          (fun x _ => by simpa only [Real.norm_eq_abs] using hgb x)
      have hsub_st : s \ t ⊆ symmDiff s t := by
        intro x hx
        rw [Set.mem_symmDiff]
        exact Or.inl ⟨hx.1, hx.2⟩
      have hsub_ts : t \ s ⊆ symmDiff s t := by
        intro x hx
        rw [Set.mem_symmDiff]
        exact Or.inr ⟨hx.1, hx.2⟩
      have hmono_st : volume.real (s \ t) ≤ (volume (symmDiff s t)).toReal :=
        ENNReal.toReal_mono (ne_of_lt hsym_lt_top) (measure_mono hsub_st)
      have hmono_ts : volume.real (t \ s) ≤ (volume (symmDiff s t)).toReal :=
        ENNReal.toReal_mono (ne_of_lt hsym_lt_top) (measure_mono hsub_ts)
      calc
        |(∫ x in s, g x ∂volume) - (∫ x in t, g x ∂volume)|
            = |(∫ x in s \ t, g x ∂volume) - (∫ x in t \ s, g x ∂volume)| := by
              rw [hsubst]
        _ ≤ |∫ x in s \ t, g x ∂volume| + |∫ x in t \ s, g x ∂volume| := by
              have h := abs_add_le (∫ x in s \ t, g x ∂volume)
                (-(∫ x in t \ s, g x ∂volume))
              simpa [sub_eq_add_neg, abs_neg] using h
        _ = ‖∫ x in s \ t, g x ∂volume‖ + ‖∫ x in t \ s, g x ∂volume‖ := by
              simp only [Real.norm_eq_abs]
        _ ≤ C * volume.real (s \ t) + C * volume.real (t \ s) :=
              add_le_add hb_st hb_ts
        _ ≤ C * (volume (symmDiff s t)).toReal +
              C * (volume (symmDiff s t)).toReal := by
              exact add_le_add (mul_le_mul_of_nonneg_left hmono_st hC)
                (mul_le_mul_of_nonneg_left hmono_ts hC)
        _ = 2 * C * (volume (symmDiff s t)).toReal := by ring
    have setIntegral_inter_of_zero :
        ∀ (s : Set ℝ), NullMeasurableSet s (volume : Measure ℝ) → ∀ (g : ℝ → ℝ),
          (∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → g x = 0) →
          (∫ x in s, g x ∂volume) =
            ∫ x in s ∩ Set.Icc (-1 : ℝ) 1, g x ∂volume := by
      intro s hs g hg
      rw [← MeasureTheory.integral_indicator₀ hs]
      have hs' : NullMeasurableSet (s ∩ Set.Icc (-1 : ℝ) 1) (volume : Measure ℝ) :=
        hs.inter measurableSet_Icc.nullMeasurableSet
      rw [← MeasureTheory.integral_indicator₀ hs']
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs, hx]
      · by_cases hxs : x ∈ s
        · simp [Set.indicator, hxs, hx, hg x hx]
        · simp [Set.indicator, hxs, hx]
    have hJ_eq : ∀ n : ℕ,
        (∫ u in U n, (∫ v in U n, H u v ∂volume) ∂volume) =
          ∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume := by
      intro n
      have hinner : ∀ u : ℝ,
          (∫ v in U n, H u v ∂volume) = ∫ v in A n, H u v ∂volume := by
        intro u
        exact setIntegral_inter_of_zero (U n) (hU_meas n) (fun v => H u v) (by
          intro v hv
          simp [H, hK_zero v hv])
      calc
        (∫ u in U n, (∫ v in U n, H u v ∂volume) ∂volume)
            = ∫ u in U n, (∫ v in A n, H u v ∂volume) ∂volume := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with u
              exact hinner u
        _ = ∫ u in U n ∩ Set.Icc (-1 : ℝ) 1,
              (∫ v in A n, H u v ∂volume) ∂volume := by
              apply setIntegral_inter_of_zero (U n) (hU_meas n)
              intro u hu
              simp [H, hK_zero u hu]
        _ = ∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume := rfl
    have hA_meas : ∀ n : ℕ, NullMeasurableSet (A n) (volume : Measure ℝ) :=
      fun n => (hU_meas n).inter measurableSet_Icc.nullMeasurableSet
    have hA_sub : ∀ n : ℕ, A n ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun n x hx => hx.2
    have hI_sub : I ⊆ Set.Icc (-1 : ℝ) 1 := by
      rcases hI with rfl | rfl | rfl
      · exact subset_rfl
      · intro x hx
        exact ⟨by linarith [hx.1], hx.2⟩
      · intro x hx
        exact ⟨hx.1, by linarith [hx.2]⟩
    have hI_meas : NullMeasurableSet I (volume : Measure ℝ) := by
      rcases hI with rfl | rfl | rfl <;>
        exact measurableSet_Icc.nullMeasurableSet
    have hslice_aes : ∀ u : ℝ,
        AEStronglyMeasurable (fun v : ℝ => H u v) (volume : Measure ℝ) := by
      intro u
      have hmap : Measurable (fun v : ℝ => (u, v)) :=
        measurable_const.prodMk measurable_id
      exact (hH_meas.comp hmap).aestronglyMeasurable
    have hinner_bound : ∀ n : ℕ, ∀ u : ℝ,
        |(∫ v in A n, H u v ∂volume) - (∫ v in I, H u v ∂volume)|
          ≤ 2 * (M ^ 2) * (volume (symmDiff (A n) I)).toReal := by
      intro n u
      exact setIntegral_sub_le (A n) I (hA_meas n) hI_meas (hA_sub n) hI_sub
        (fun v => H u v) (M ^ 2) (sq_nonneg M) (hslice_aes u) (hH_bound u)
    have hIcc_real : volume.real (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [MeasureTheory.Measure.real, Real.volume_Icc]
      norm_num
    have hA_real_le : ∀ n : ℕ, volume.real (A n) ≤ 2 := by
      intro n
      have hle : volume.real (A n) ≤ volume.real (Set.Icc (-1 : ℝ) 1) :=
        ENNReal.toReal_mono (ne_of_lt hIcc_lt_top) (measure_mono (hA_sub n))
      simpa [hIcc_real] using hle
    have hI_real_le : volume.real I ≤ 2 := by
      have hle : volume.real I ≤ volume.real (Set.Icc (-1 : ℝ) 1) :=
        ENNReal.toReal_mono (ne_of_lt hIcc_lt_top) (measure_mono hI_sub)
      simpa [hIcc_real] using hle
    have hA_lt_top : ∀ n : ℕ, volume (A n) < ⊤ :=
      fun n => lt_of_le_of_lt (measure_mono (hA_sub n)) hIcc_lt_top
    have hI_lt_top : volume I < ⊤ :=
      lt_of_le_of_lt (measure_mono hI_sub) hIcc_lt_top
    have hH_sm : StronglyMeasurable (Function.uncurry H) :=
      hH_meas.stronglyMeasurable
    have hgA_sm : ∀ n : ℕ,
        StronglyMeasurable (fun u : ℝ => ∫ v in A n, H u v ∂volume) := by
      intro n
      exact MeasureTheory.StronglyMeasurable.integral_prod_right
        (ν := (volume : Measure ℝ).restrict (A n)) hH_sm
    have hgI_sm : StronglyMeasurable (fun u : ℝ => ∫ v in I, H u v ∂volume) :=
      MeasureTheory.StronglyMeasurable.integral_prod_right
        (ν := (volume : Measure ℝ).restrict I) hH_sm
    have hgA_bound : ∀ n : ℕ, ∀ u : ℝ,
        |∫ v in A n, H u v ∂volume| ≤ 2 * M ^ 2 := by
      intro n u
      have hb : ‖∫ v in A n, H u v ∂volume‖ ≤ (M ^ 2) * volume.real (A n) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const (hA_lt_top n)
          (fun v _ => by simpa only [Real.norm_eq_abs] using hH_bound u v)
      calc
        |∫ v in A n, H u v ∂volume| = ‖∫ v in A n, H u v ∂volume‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ (M ^ 2) * volume.real (A n) := hb
        _ ≤ (M ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (hA_real_le n) (sq_nonneg M)
        _ = 2 * M ^ 2 := by ring
    have hgI_bound : ∀ u : ℝ,
        |∫ v in I, H u v ∂volume| ≤ 2 * M ^ 2 := by
      intro u
      have hb : ‖∫ v in I, H u v ∂volume‖ ≤ (M ^ 2) * volume.real I :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hI_lt_top
          (fun v _ => by simpa only [Real.norm_eq_abs] using hH_bound u v)
      calc
        |∫ v in I, H u v ∂volume| = ‖∫ v in I, H u v ∂volume‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ (M ^ 2) * volume.real I := hb
        _ ≤ (M ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hI_real_le (sq_nonneg M)
        _ = 2 * M ^ 2 := by ring
    have houter1_bound : ∀ n : ℕ,
        |(∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
            (∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume)|
          ≤ 4 * M ^ 2 * (volume (symmDiff (A n) I)).toReal := by
      intro n
      have hIntA : IntegrableOn (fun u : ℝ => ∫ v in A n, H u v ∂volume)
          (A n) volume :=
        MeasureTheory.IntegrableOn.of_bound (hA_lt_top n)
          (hgA_sm n).aestronglyMeasurable.restrict (2 * M ^ 2)
          (Filter.Eventually.of_forall (fun u => by
            simpa only [Real.norm_eq_abs] using hgA_bound n u))
      have hIntIA : IntegrableOn (fun u : ℝ => ∫ v in I, H u v ∂volume)
          (A n) volume :=
        MeasureTheory.IntegrableOn.of_bound (hA_lt_top n)
          hgI_sm.aestronglyMeasurable.restrict (2 * M ^ 2)
          (Filter.Eventually.of_forall (fun u => by
            simpa only [Real.norm_eq_abs] using hgI_bound u))
      have heq :
          (∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
              (∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume) =
            ∫ u in A n,
              ((∫ v in A n, H u v ∂volume) - (∫ v in I, H u v ∂volume))
                ∂volume := by
        exact (MeasureTheory.integral_sub hIntA hIntIA).symm
      have hb : ‖∫ u in A n,
            ((∫ v in A n, H u v ∂volume) - (∫ v in I, H u v ∂volume))
              ∂volume‖
          ≤ (2 * M ^ 2 * (volume (symmDiff (A n) I)).toReal) *
              volume.real (A n) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const (hA_lt_top n)
          (fun u _ => by
            rw [Real.norm_eq_abs]
            exact hinner_bound n u)
      calc
        |(∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
            (∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume)|
            = |∫ u in A n,
                ((∫ v in A n, H u v ∂volume) - (∫ v in I, H u v ∂volume))
                  ∂volume| := by rw [heq]
        _ = ‖∫ u in A n,
                ((∫ v in A n, H u v ∂volume) - (∫ v in I, H u v ∂volume))
                  ∂volume‖ := by rw [Real.norm_eq_abs]
        _ ≤ (2 * M ^ 2 * (volume (symmDiff (A n) I)).toReal) *
              volume.real (A n) := hb
        _ ≤ (2 * M ^ 2 * (volume (symmDiff (A n) I)).toReal) * 2 := by
              apply mul_le_mul_of_nonneg_left (hA_real_le n)
              positivity
        _ = 4 * M ^ 2 * (volume (symmDiff (A n) I)).toReal := by ring
    have houter2_bound : ∀ n : ℕ,
        |(∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume) -
            (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)|
          ≤ 4 * M ^ 2 * (volume (symmDiff (A n) I)).toReal := by
      intro n
      have hb := setIntegral_sub_le (A n) I (hA_meas n) hI_meas (hA_sub n) hI_sub
        (fun u : ℝ => ∫ v in I, H u v ∂volume) (2 * M ^ 2)
        (mul_nonneg (by norm_num) (sq_nonneg M))
        hgI_sm.aestronglyMeasurable hgI_bound
      calc
        |(∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume) -
            (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)|
            ≤ 2 * (2 * M ^ 2) * (volume (symmDiff (A n) I)).toReal := hb
        _ = 4 * M ^ 2 * (volume (symmDiff (A n) I)).toReal := by ring
    have houter_bound : ∀ n : ℕ,
        |(∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
            (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)|
          ≤ 8 * M ^ 2 * (volume (symmDiff (A n) I)).toReal := by
      intro n
      have htri : |(∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
            (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)|
          ≤ |(∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
              (∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume)| +
            |(∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume) -
              (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)| := by
        have h := abs_add_le
          ((∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
            (∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume))
          ((∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume) -
            (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume))
        have hsum :
            ((∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
              (∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume)) +
            ((∫ u in A n, (∫ v in I, H u v ∂volume) ∂volume) -
              (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)) =
            (∫ u in A n, (∫ v in A n, H u v ∂volume) ∂volume) -
              (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume) := by ring
        rw [hsum] at h
        exact h
      have hsum := add_le_add (houter1_bound n) (houter2_bound n)
      have h8 : 4 * M ^ 2 * (volume (symmDiff (A n) I)).toReal +
            4 * M ^ 2 * (volume (symmDiff (A n) I)).toReal =
          8 * M ^ 2 * (volume (symmDiff (A n) I)).toReal := by ring
      rw [h8] at hsum
      exact le_trans htri hsum
    have hJ_bound : ∀ n : ℕ,
        |(∫ u in U n, (∫ v in U n, H u v ∂volume) ∂volume) -
            (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)|
          ≤ 8 * M ^ 2 * (volume (symmDiff (A n) I)).toReal := by
      intro n
      rw [hJ_eq n]
      exact houter_bound n
    have hcoef : Filter.Tendsto
        (fun n : ℕ => 8 * M ^ 2 * (volume (symmDiff (A n) I)).toReal)
        Filter.atTop (nhds (0 : ℝ)) := by
      have hmul := hδ.const_mul (8 * M ^ 2)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
    have habs_tendsto : Filter.Tendsto
        (fun n : ℕ =>
          |(∫ u in U n, (∫ v in U n, H u v ∂volume) ∂volume) -
            (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)|)
        Filter.atTop (nhds (0 : ℝ)) := by
      apply squeeze_zero
      · intro n
        exact abs_nonneg _
      · intro n
        exact hJ_bound n
      · exact hcoef
    have hJ_tendsto : Filter.Tendsto
        (fun n : ℕ => ∫ u in U n, (∫ v in U n, H u v ∂volume) ∂volume)
        Filter.atTop
        (nhds (∫ u in I, (∫ v in I, H u v ∂volume) ∂volume)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [Real.norm_eq_abs] using habs_tendsto
    exact hJ_tendsto.const_mul (f ^ 3)
  refine ⟨entry_limit, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  exact entry_limit i j
  /- @proof-region region.target-node.session.84bd3befcb551b23 end -/

end Statlib.Imported

