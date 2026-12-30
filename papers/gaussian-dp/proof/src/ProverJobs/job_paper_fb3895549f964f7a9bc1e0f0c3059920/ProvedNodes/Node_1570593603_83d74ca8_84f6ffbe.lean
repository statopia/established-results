import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem threshold_integral_measure_ext_83d74ca8 : ∀ (ν ν' : Measure ℝ≥0∞)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν_top : ν {⊤} = 0) (hν'_top : ν' {⊤} = 0)
    (hν_mom : ∫⁻ z : ℝ≥0∞, z ∂ν < ⊤)
    (hν'_mom : ∫⁻ z : ℝ≥0∞, z ∂ν' < ⊤)
    (hthreshold : ∀ t : ℝ, 0 ≤ t →
      ∫⁻ z : ℝ≥0∞, max (z - ENNReal.ofReal t) 0 ∂ν =
        ∫⁻ z : ℝ≥0∞, max (z - ENNReal.ofReal t) 0 ∂ν'),
    ν = ν' := by
  /- @proof-region region.target-node.session.74bc297c810c5fe8 begin -/
  intro ν ν' instν instν' hν_top hν'_top hν_mom hν'_mom hthreshold
  have hstep : ∀ (t h : ℝ), 0 ≤ t → 0 < h →
      (ν (Set.Ioi (ENNReal.ofReal (t + h))) ≤ ν' (Set.Ioi (ENNReal.ofReal t)) ∧
        ν' (Set.Ioi (ENNReal.ofReal (t + h))) ≤ ν (Set.Ioi (ENNReal.ofReal t))) := by
    intro t h ht hh
    have hCν_h : (∫⁻ z : ℝ≥0∞, max (z - ENNReal.ofReal (t + h)) 0 ∂ν) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono (fun z => ?_)) hν_mom
      exact max_le tsub_le_self (zero_le z)
    set a : ℝ≥0∞ := ENNReal.ofReal t
    set b : ℝ≥0∞ := ENNReal.ofReal (t + h)
    set r : ℝ≥0∞ := ENNReal.ofReal h
    have hb : b = a + r := by
      dsimp [a, b, r]
      exact ENNReal.ofReal_add ht hh.le
    have hba : a ≤ b := by
      rw [hb]
      exact le_add_right le_rfl
    have ha_ne_top : a ≠ ⊤ := by simp [a]
    have hr_ne_zero : r ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hh)
    have hsub_eq : ∀ z : ℝ≥0∞, b < z → z - b + r = z - a := by
      intro z hzb
      have hble : b ≤ z := le_of_lt hzb
      have hsub1 : z - b + b = z := tsub_add_cancel_of_le hble
      have hsub2 : z - a + a = z := tsub_add_cancel_of_le (le_trans hba hble)
      have hz1 : a + (z - b + r) = z := by
        calc
          a + (z - b + r) = (z - b + r) + a := by rw [add_comm]
          _ = (z - b) + (r + a) := by rw [add_assoc]
          _ = (z - b) + (a + r) := by rw [add_comm r a]
          _ = (z - b) + b := by rw [← hb]
          _ = z := hsub1
      have hz2 : a + (z - a) = z := by
        rw [add_comm]
        exact hsub2
      have hle : a + (z - b + r) ≤ a + (z - a) := by
        rw [hz1, hz2]
      have hle' : a + (z - a) ≤ a + (z - b + r) := by
        rw [hz1, hz2]
      exact le_antisymm
        (ENNReal.le_of_add_le_add_left ha_ne_top hle)
        (ENNReal.le_of_add_le_add_left ha_ne_top hle')
    have hpt1 : ∀ z : ℝ≥0∞,
        max (z - b) 0 + (Set.Ioi b).indicator (fun _ => r) z ≤ max (z - a) 0 := by
      intro z
      by_cases hzb : b < z
      · simpa [hzb, max_eq_right (zero_le _), hsub_eq z hzb]
      · have hzle : z ≤ b := le_of_not_gt hzb
        have hzb0 : z - b = 0 := tsub_eq_zero_of_le hzle
        simp [hzb, hzb0]
    have hpt2 : ∀ z : ℝ≥0∞,
        max (z - a) 0 ≤ max (z - b) 0 + (Set.Ioi a).indicator (fun _ => r) z := by
      intro z
      by_cases hza : a < z
      · by_cases hzb : b < z
        · simpa [hza, hzb, max_eq_right (zero_le _)] using
            le_of_eq (hsub_eq z hzb).symm
        · have hzle : z ≤ b := le_of_not_gt hzb
          have hzb0 : z - b = 0 := tsub_eq_zero_of_le hzle
          have hsubza : z - a + a = z := tsub_add_cancel_of_le (le_of_lt hza)
          have hle_add : a + (z - a) ≤ a + r := by
            calc
              a + (z - a) = z := by
                rw [add_comm]
                exact hsubza
              _ ≤ b := hzle
              _ = a + r := hb
          have hzsub_le_r : z - a ≤ r :=
            ENNReal.le_of_add_le_add_left ha_ne_top hle_add
          simpa [hza, hzb0, max_eq_right (zero_le _)] using hzsub_le_r
      · have hzle : z ≤ a := le_of_not_gt hza
        have hza0 : z - a = 0 := tsub_eq_zero_of_le hzle
        simp [hza, hza0]
    have hm_b : Measurable (fun z : ℝ≥0∞ => max (z - b) 0) :=
      (measurable_id.sub measurable_const).max measurable_const
    have hInt1 :
        (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν) + r * ν (Set.Ioi b) ≤
          ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν := by
      have hmono : (∫⁻ z : ℝ≥0∞,
          (max (z - b) 0 + (Set.Ioi b).indicator (fun _ => r) z) ∂ν) ≤
          ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν := lintegral_mono hpt1
      rw [lintegral_add_left hm_b, lintegral_indicator_const measurableSet_Ioi r] at hmono
      exact hmono
    have hInt2 :
        (∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν') ≤
          (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν' (Set.Ioi a) := by
      have hmono : (∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν') ≤
          ∫⁻ z : ℝ≥0∞,
            (max (z - b) 0 + (Set.Ioi a).indicator (fun _ => r) z) ∂ν' :=
        lintegral_mono hpt2
      rw [lintegral_add_left hm_b, lintegral_indicator_const measurableSet_Ioi r] at hmono
      exact hmono
    have hth_a := hthreshold t ht
    have hth_b := hthreshold (t + h) (add_nonneg ht hh.le)
    have hCν'_h : (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') < ⊤ := by
      rw [← hth_b]
      exact hCν_h
    have hchain :
        (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν (Set.Ioi b) ≤
          (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν' (Set.Ioi a) := by
      calc
        (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν (Set.Ioi b)
            = (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν) + r * ν (Set.Ioi b) := by
                rw [hth_b]
        _ ≤ ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν := hInt1
        _ = ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν' := hth_a
        _ ≤ (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν' (Set.Ioi a) := hInt2
    have hInt1' :
        (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν' (Set.Ioi b) ≤
          ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν' := by
      have hmono : (∫⁻ z : ℝ≥0∞,
          (max (z - b) 0 + (Set.Ioi b).indicator (fun _ => r) z) ∂ν') ≤
          ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν' := lintegral_mono hpt1
      rw [lintegral_add_left hm_b, lintegral_indicator_const measurableSet_Ioi r] at hmono
      exact hmono
    have hInt2' :
        (∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν) ≤
          (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν) + r * ν (Set.Ioi a) := by
      have hmono : (∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν) ≤
          ∫⁻ z : ℝ≥0∞,
            (max (z - b) 0 + (Set.Ioi a).indicator (fun _ => r) z) ∂ν :=
        lintegral_mono hpt2
      rw [lintegral_add_left hm_b, lintegral_indicator_const measurableSet_Ioi r] at hmono
      exact hmono
    have hmul_le : r * ν (Set.Ioi b) ≤ r * ν' (Set.Ioi a) :=
      ENNReal.le_of_add_le_add_left (ne_of_lt hCν'_h) hchain
    have hchain'
        : (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν' (Set.Ioi b) ≤
          (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν (Set.Ioi a) := by
      calc
        (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν' (Set.Ioi b)
            ≤ ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν' := hInt1'
        _ = ∫⁻ z : ℝ≥0∞, max (z - a) 0 ∂ν := hth_a.symm
        _ ≤ (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν) + r * ν (Set.Ioi a) := hInt2'
        _ = (∫⁻ z : ℝ≥0∞, max (z - b) 0 ∂ν') + r * ν (Set.Ioi a) := by
              rw [hth_b]
    have hmul_le' : r * ν' (Set.Ioi b) ≤ r * ν (Set.Ioi a) :=
      ENNReal.le_of_add_le_add_left (ne_of_lt hCν'_h) hchain'
    have hr_ne_top : r ≠ ⊤ := by simp [r]
    exact ⟨(ENNReal.mul_le_mul_left hr_ne_zero hr_ne_top).mp hmul_le,
      (ENNReal.mul_le_mul_left hr_ne_zero hr_ne_top).mp hmul_le'⟩
  have htail : ∀ t : ℝ, 0 ≤ t →
      ν (Set.Ioi (ENNReal.ofReal t)) = ν' (Set.Ioi (ENNReal.ofReal t)) := by
    intro t ht
    have hev : ∀ x : ℝ≥0∞,
        ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
          x ∈ Set.Ioi (ENNReal.ofReal (t + h)) ↔
            x ∈ Set.Ioi (ENNReal.ofReal t) := by
      intro x
      by_cases hx : ENNReal.ofReal t < x
      · have hb_tendsto : Tendsto (fun h : ℝ => ENNReal.ofReal (t + h))
            (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal t)) := by
          have hcont : Continuous (fun h : ℝ => ENNReal.ofReal (t + h)) :=
            ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)
          simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [hb_tendsto.eventually (isOpen_Iio.mem_nhds hx)] with h hh
        change ENNReal.ofReal (t + h) < x ↔ ENNReal.ofReal t < x
        exact iff_of_true hh hx
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hhpos : (0 : ℝ) < h := hh
        have hpos : (0 : ℝ) < t + h := by linarith
        have hab : ENNReal.ofReal t < ENNReal.ofReal (t + h) := by
          rw [ENNReal.ofReal_lt_ofReal_iff hpos]
          linarith
        change ENNReal.ofReal (t + h) < x ↔ ENNReal.ofReal t < x
        have hnot_b : ¬ ENNReal.ofReal (t + h) < x := fun hb => hx (lt_trans hab hb)
        exact ⟨fun hb => absurd hb hnot_b, fun ha => absurd ha hx⟩
    have hνlim : Tendsto (fun h : ℝ => ν (Set.Ioi (ENNReal.ofReal (t + h))))
        (𝓝[>] (0 : ℝ)) (𝓝 (ν (Set.Ioi (ENNReal.ofReal t)))) :=
      tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
        (L := 𝓝[>] (0 : ℝ))
        (A := Set.Ioi (ENNReal.ofReal t))
        (As := fun h : ℝ => Set.Ioi (ENNReal.ofReal (t + h)))
        (μ := ν) (fun _ => measurableSet_Ioi) hev
    have hν'lim : Tendsto (fun h : ℝ => ν' (Set.Ioi (ENNReal.ofReal (t + h))))
        (𝓝[>] (0 : ℝ)) (𝓝 (ν' (Set.Ioi (ENNReal.ofReal t)))) :=
      tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
        (L := 𝓝[>] (0 : ℝ))
        (A := Set.Ioi (ENNReal.ofReal t))
        (As := fun h : ℝ => Set.Ioi (ENNReal.ofReal (t + h)))
        (μ := ν') (fun _ => measurableSet_Ioi) hev
    have hle1 : ν (Set.Ioi (ENNReal.ofReal t)) ≤ ν' (Set.Ioi (ENNReal.ofReal t)) :=
      le_of_tendsto hνlim (by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hhpos : (0 : ℝ) < h := hh
        exact (hstep t h ht hhpos).1)
    have hle2 : ν' (Set.Ioi (ENNReal.ofReal t)) ≤ ν (Set.Ioi (ENNReal.ofReal t)) :=
      le_of_tendsto hν'lim (by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hhpos : (0 : ℝ) < h := hh
        exact (hstep t h ht hhpos).2)
    exact le_antisymm hle1 hle2
  have htail_all : ∀ a : ℝ≥0∞, ν (Set.Ioi a) = ν' (Set.Ioi a) := by
    intro a
    by_cases ha : a = ⊤
    · subst a
      simp
    · rw [← ENNReal.ofReal_toReal ha]
      exact htail a.toReal ENNReal.toReal_nonneg
  let C : Set (Set ℝ≥0∞) :=
    insert Set.univ (Set.range (Set.Ioi : ℝ≥0∞ → Set ℝ≥0∞))
  have hgenC : MeasurableSpace.generateFrom C =
      MeasurableSpace.generateFrom (Set.range (Set.Ioi : ℝ≥0∞ → Set ℝ≥0∞)) := by
    dsimp [C]
    exact MeasurableSpace.generateFrom_insert_univ _
  have hCpi : IsPiSystem C := by
    intro s hs t ht hne
    rcases hs with rfl | ⟨a, rfl⟩
    · simpa using ht
    · rcases ht with rfl | ⟨b, rfl⟩
      · simpa using (show Set.Ioi a ∈ C from Or.inr ⟨a, rfl⟩)
      · exact Or.inr
          ((isPiSystem_Ioi (α := ℝ≥0∞))
            (Set.Ioi a) (Set.mem_range_self a)
            (Set.Ioi b) (Set.mem_range_self b) hne)
  refine Measure.ext_of_generateFrom_of_iUnion
    (μ := ν) (ν := ν') C (fun _ : ℕ => Set.univ) ?_ hCpi ?_ ?_ ?_ ?_
  · rw [hgenC]
    exact borel_eq_generateFrom_Ioi ℝ≥0∞
  · ext x
    simp
  · intro i
    dsimp [C]
    exact Or.inl rfl
  · intro i
    simp
  · intro s hs
    rcases hs with rfl | hs
    · simp
    · rcases hs with ⟨a, rfl⟩
      exact htail_all a
  /- @proof-region region.target-node.session.74bc297c810c5fe8 end -/

end Statlib.Imported

