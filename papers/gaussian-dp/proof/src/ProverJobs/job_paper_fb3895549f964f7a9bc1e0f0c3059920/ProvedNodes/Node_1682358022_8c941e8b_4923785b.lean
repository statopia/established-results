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
theorem monotone_density_rearrangement_bound_8c941e8b : ∀ (g φ : ℝ → ℝ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hg_nonneg : ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ g x)
    (hg_mono : ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → g x ≤ g y)
    (hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1))
    (hφ_meas : Measurable φ)
    (hφ_range : ∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφ_int : ∫ x in Set.Icc (0 : ℝ) 1, φ x ≤ α),
    ∫ x in Set.Icc (0 : ℝ) 1, φ x * g x ≤
      ∫ x in Set.Icc (1 - α : ℝ) 1, g x := by
  /- @proof-region region.target-node.session.1d2d0cb5d4094790 begin -/
  intro g φ α hα0 hα1 hg_nonneg hg_mono hg_int hφ_meas hφ_range hφ_int
  have hα_nonneg : 0 ≤ α := hα0
  have hα_le_one : α ≤ 1 := hα1
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hg_monoOn : MonotoneOn g (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact hg_mono x y hx.1 hxy hy.2
  have hμ_le : μ ≤ volume.restrict (Set.Icc (0 : ℝ) 1) := by
    refine Measure.restrict_mono ?_ le_rfl
    intro x hx
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hg_ae_μ : AEStronglyMeasurable g μ :=
    hg_int.aestronglyMeasurable.mono_measure hμ_le
  have hφ_intble : IntegrableOn φ (Set.Icc (0 : ℝ) 1) := by
    refine (integrableOn_const (μ := volume) (s := Set.Icc (0 : ℝ) 1) (C := (1 : ℝ)) ?_ ?_).mono'
      (hφ_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    · simp [Real.volume_Icc]
    · simp
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_range x).1]
      exact (hφ_range x).2
  have hφg_intble : IntegrableOn (fun x => φ x * g x) (Set.Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Integrable.mono (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (f := fun x => φ x * g x) (g := g) hg_int ?_ ?_
    · exact (hφ_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        hg_int.aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_range x).1]
      nlinarith [abs_nonneg (g x), (hφ_range x).2]
  have hg_nonneg_ae_μ : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet : MeasurableSet (Set.Ioo (0 : ℝ) 1))] with x hx
    exact hg_nonneg x hx.1 hx.2
  have hφ_nonneg_ae_μ : ∀ᵐ x ∂μ, 0 ≤ φ x := Filter.Eventually.of_forall fun x => (hφ_range x).1
  have hφg_nonneg_ae_μ : ∀ᵐ x ∂μ, 0 ≤ φ x * g x := by
    filter_upwards [hφ_nonneg_ae_μ, hg_nonneg_ae_μ] with x hφx hgx
    exact mul_nonneg hφx hgx
  have hφ_intble_μ : Integrable φ μ :=
    hφ_intble.mono_set (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hφg_intble_μ : Integrable (fun x => φ x * g x) μ :=
    hφg_intble.mono_set (fun x hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hφ_int_mu : ∫ x, φ x ∂μ ≤ α := by
    have h := hφ_int
    rw [MeasureTheory.integral_Icc_eq_integral_Ioo] at h
    simpa [μ] using h
  have hφ_lintegral_eq : ENNReal.ofReal (∫ x, φ x ∂μ) = ∫⁻ x, ENNReal.ofReal (φ x) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφ_intble_μ hφ_nonneg_ae_μ
  have hφ_lintegral_le : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ ENNReal.ofReal α := by
    rw [← hφ_lintegral_eq]
    exact ENNReal.ofReal_le_ofReal hφ_int_mu
  let F : ℝ → ENNReal := fun x => ENNReal.ofReal (φ x)
  let ν : Measure ℝ := μ.withDensity F
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp hφ_meas
  have hLg_aemeas : AEMeasurable (fun x => ENNReal.ofReal (g x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hg_ae_μ.aemeasurable)
  have hφg_lintegral_eq : ENNReal.ofReal (∫ x, φ x * g x ∂μ) = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hφg_intble_μ hφg_nonneg_ae_μ]
    calc
      ∫⁻ x, ENNReal.ofReal (φ x * g x) ∂μ
          = ∫⁻ x, (F * fun y => ENNReal.ofReal (g y)) x ∂μ := by
            refine MeasureTheory.lintegral_congr fun x => ?_
            exact ENNReal.ofReal_mul (p := φ x) (q := g x) (hφ_range x).1
      _ = ∫⁻ x, ENNReal.ofReal (g x) ∂ν :=
            (MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀ hF_meas.aemeasurable hLg_aemeas).symm
  let T : Set ℝ := Set.Ioo (1 - α) 1
  have hT_subset_Ioo : T ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    refine ⟨?_, hx.2⟩
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    exact lt_of_le_of_lt h1α hx.1
  have hT_subset_Icc : T ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨le_of_lt (hT_subset_Ioo hx).1, le_of_lt hx.2⟩
  let μT : Measure ℝ := volume.restrict T
  have hg_intble_μT : Integrable g μT := hg_int.mono_set hT_subset_Icc
  have hg_nonneg_ae_μT : ∀ᵐ x ∂μT, 0 ≤ g x := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet : MeasurableSet T)] with x hx
    exact hg_nonneg x (hT_subset_Ioo hx).1 (hT_subset_Ioo hx).2
  have hF_le_one : F ≤ fun _ : ℝ => (1 : ENNReal) := by
    intro x
    simp only [F]
    simpa using ENNReal.ofReal_le_ofReal (hφ_range x).2
  have hν_le_μ : ν ≤ μ := by
    calc
      ν = μ.withDensity F := rfl
      _ ≤ μ.withDensity (fun _ : ℝ => (1 : ENNReal)) :=
            MeasureTheory.withDensity_mono (Filter.Eventually.of_forall hF_le_one)
      _ = μ := MeasureTheory.withDensity_one
  have hg_ae_ν : AEStronglyMeasurable g ν := hg_ae_μ.mono_measure hν_le_μ
  have hg_nonneg_ae_ν : ∀ᵐ x ∂ν, 0 ≤ g x :=
    MeasureTheory.ae_mono hν_le_μ hg_nonneg_ae_μ
  have hL_layercake :
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν =
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t < g x} :=
    MeasureTheory.lintegral_eq_lintegral_meas_lt ν hg_nonneg_ae_ν hg_ae_ν.aemeasurable
  have hT_int_eq : ∫ x in Set.Icc (1 - α : ℝ) 1, g x = ∫ x, g x ∂μT := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hR_layercake :
      ENNReal.ofReal (∫ x, g x ∂μT) =
        ∫⁻ t in Set.Ioi (0 : ℝ), μT {x | t < g x} := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_intble_μT hg_nonneg_ae_μT]
    exact MeasureTheory.lintegral_eq_lintegral_meas_lt μT hg_nonneg_ae_μT
      hg_intble_μT.aestronglyMeasurable.aemeasurable
  have hpoint : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ν {x | t < g x} ≤ μT {x | t < g x} := by
    have hbound : ∀ t : ℝ, 0 < t → ν {x | t < g x} ≤ μT {x | t < g x} := by
      intro t ht
      let S : Set ℝ := {x | x ∈ Set.Ioo (0 : ℝ) 1 ∧ t < g x}
      by_cases hS : S.Nonempty
      · have hS_bdd : BddBelow S := ⟨0, fun y hy => le_of_lt hy.1.1⟩
        let s : ℝ := sInf S
        have hs_nonneg : 0 ≤ s := le_csInf hS (fun y hy => le_of_lt hy.1.1)
        have hs_lt_one : s < 1 := by
          rcases hS with ⟨y, hy⟩
          exact lt_of_le_of_lt (csInf_le hS_bdd hy) hy.1.2
        have hIoo_subset : Set.Ioo s 1 ⊆ {x | t < g x} := by
          intro x hx
          rcases (csInf_lt_iff hS_bdd hS).mp hx.1 with ⟨y, hyS, hyx⟩
          exact lt_of_lt_of_le hyS.2 (hg_mono y x hyS.1.1 (le_of_lt hyx) hx.2)
        have hμ_singleton : μ {s} = 0 := by
          change (volume.restrict (Set.Ioo (0 : ℝ) 1)) {s} = 0
          rw [MeasureTheory.Measure.restrict_apply'
            (isOpen_Ioo.measurableSet : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
          exact measure_mono_null Set.inter_subset_left (by simp)
        have hν_singleton : ν {s} = 0 := by
          refine le_antisymm (le_trans (hν_le_μ {s}) (le_of_eq hμ_singleton)) (zero_le _)
        have hμ_diff : μ ({x | t < g x} \ Set.Ioo (0 : ℝ) 1) = 0 := by
          change (volume.restrict (Set.Ioo (0 : ℝ) 1))
            ({x | t < g x} \ Set.Ioo (0 : ℝ) 1) = 0
          rw [MeasureTheory.Measure.restrict_apply'
            (isOpen_Ioo.measurableSet : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
          have hdiff : ({x | t < g x} \ Set.Ioo (0 : ℝ) 1) ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
            ext x
            simp
          rw [hdiff, measure_empty]
        have hν_diff : ν ({x | t < g x} \ Set.Ioo (0 : ℝ) 1) = 0 := by
          refine le_antisymm (le_trans (hν_le_μ _) (le_of_eq hμ_diff)) (zero_le _)
        have hE_subset_union : {x | t < g x} ∩ Set.Ioo (0 : ℝ) 1 ⊆
            Set.Ioo s 1 ∪ {s} := by
          intro x hx
          have hxS : x ∈ S := ⟨hx.2, hx.1⟩
          have hsx : s ≤ x := csInf_le hS_bdd hxS
          rcases lt_or_eq_of_le hsx with hlt | heq
          · exact Or.inl ⟨hlt, hx.2.2⟩
          · exact Or.inr heq.symm
        have hν_le_Ioo : ν {x | t < g x} ≤ ν (Set.Ioo s 1) := by
          have hEeq : {x | t < g x} =
              ({x | t < g x} ∩ Set.Ioo (0 : ℝ) 1) ∪
                ({x | t < g x} \ Set.Ioo (0 : ℝ) 1) := by
            ext x
            by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx]
          have hEeqν : ν {x | t < g x} =
              ν (({x | t < g x} ∩ Set.Ioo (0 : ℝ) 1) ∪
                ({x | t < g x} \ Set.Ioo (0 : ℝ) 1)) :=
            congrArg ν hEeq
          rw [hEeqν]
          calc
            ν (({x | t < g x} ∩ Set.Ioo (0 : ℝ) 1) ∪
                ({x | t < g x} \ Set.Ioo (0 : ℝ) 1))
                ≤ ν ({x | t < g x} ∩ Set.Ioo (0 : ℝ) 1) +
                    ν ({x | t < g x} \ Set.Ioo (0 : ℝ) 1) :=
                  measure_union_le _ _
            _ = ν ({x | t < g x} ∩ Set.Ioo (0 : ℝ) 1) := by rw [hν_diff, add_zero]
            _ ≤ ν (Set.Ioo s 1 ∪ {s}) := measure_mono hE_subset_union
            _ ≤ ν (Set.Ioo s 1) + ν {s} := measure_union_le _ _
            _ = ν (Set.Ioo s 1) := by rw [hν_singleton, add_zero]
        have hμ_Ioo : μ (Set.Ioo s 1) = ENNReal.ofReal (1 - s) := by
          change (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo s 1) = _
          rw [MeasureTheory.Measure.restrict_apply' (isOpen_Ioo.measurableSet : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
          have hsub : Set.Ioo s 1 ⊆ Set.Ioo (0 : ℝ) 1 := by
            intro x hx
            exact ⟨lt_of_le_of_lt hs_nonneg hx.1, hx.2⟩
          rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
        have hμT_Ioo : μT (Set.Ioo s 1) = ENNReal.ofReal (1 - max s (1 - α)) := by
          change (volume.restrict T) (Set.Ioo s 1) = _
          rw [MeasureTheory.Measure.restrict_apply' (isOpen_Ioo.measurableSet : MeasurableSet T)]
          have hinter : Set.Ioo s 1 ∩ T = Set.Ioo (max s (1 - α)) 1 := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_Ioo, T, max_lt_iff]
            constructor
            · rintro ⟨⟨hsx, hx1⟩, h1x, -⟩
              exact ⟨⟨hsx, h1x⟩, hx1⟩
            · rintro ⟨⟨hsx, h1x⟩, hx1⟩
              exact ⟨⟨hsx, hx1⟩, h1x, hx1⟩
          rw [hinter, Real.volume_Ioo]
        have hmin_eq : ENNReal.ofReal (1 - max s (1 - α)) =
            min (ENNReal.ofReal (1 - s)) (ENNReal.ofReal α) := by
          rcases le_total s (1 - α) with hle | hle
          · have hmax : max s (1 - α) = 1 - α := max_eq_right hle
            have hle' : α ≤ 1 - s := by linarith
            rw [hmax, min_eq_right (ENNReal.ofReal_le_ofReal hle')]
            congr 1
            ring
          · have hmax : max s (1 - α) = s := max_eq_left hle
            have hle' : 1 - s ≤ α := by linarith
            rw [hmax, min_eq_left (ENNReal.ofReal_le_ofReal hle')]
        have hν_Ioo_self : ν (Set.Ioo s 1) = ∫⁻ x in Set.Ioo s 1, F x ∂μ := by
          exact MeasureTheory.withDensity_apply F (isOpen_Ioo.measurableSet : MeasurableSet (Set.Ioo s 1))
        have hν_Ioo_le_μ : ν (Set.Ioo s 1) ≤ μ (Set.Ioo s 1) := by
          rw [hν_Ioo_self]
          refine MeasureTheory.setLIntegral_le_meas (isOpen_Ioo.measurableSet : MeasurableSet (Set.Ioo s 1)) ?_ ?_
          · intro a ha hA
            exact hF_le_one a
          · intro a ha hA
            exact (hA ha).elim
        have hν_Ioo_le_α : ν (Set.Ioo s 1) ≤ ENNReal.ofReal α := by
          rw [hν_Ioo_self]
          exact (MeasureTheory.setLIntegral_le_lintegral (Set.Ioo s 1) F).trans hφ_lintegral_le
        have hν_Ioo_le_min : ν (Set.Ioo s 1) ≤
            min (μ (Set.Ioo s 1)) (ENNReal.ofReal α) :=
          le_min hν_Ioo_le_μ hν_Ioo_le_α
        calc
          ν {x | t < g x} ≤ ν (Set.Ioo s 1) := hν_le_Ioo
          _ ≤ min (μ (Set.Ioo s 1)) (ENNReal.ofReal α) := hν_Ioo_le_min
          _ = min (ENNReal.ofReal (1 - s)) (ENNReal.ofReal α) := by rw [hμ_Ioo]
          _ = ENNReal.ofReal (1 - max s (1 - α)) := hmin_eq.symm
          _ = μT (Set.Ioo s 1) := hμT_Ioo.symm
          _ ≤ μT {x | t < g x} := measure_mono hIoo_subset
      · have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
        have hE_inter_empty : {x | t < g x} ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxg, hxI⟩
          have hxS : x ∈ S := ⟨hxI, hxg⟩
          rw [hSempty] at hxS
          exact hxS
        have hμE : μ {x | t < g x} = 0 := by
          change (volume.restrict (Set.Ioo (0 : ℝ) 1)) {x | t < g x} = 0
          rw [MeasureTheory.Measure.restrict_apply'
            (isOpen_Ioo.measurableSet : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
          rw [hE_inter_empty, measure_empty]
        calc
          ν {x | t < g x} ≤ μ {x | t < g x} := hν_le_μ _
          _ = 0 := hμE
          _ ≤ μT {x | t < g x} := zero_le _
    filter_upwards [ae_restrict_mem (isOpen_Ioi.measurableSet : MeasurableSet (Set.Ioi (0 : ℝ)))] with t ht
    exact hbound t ht
  have hlin_le :
      ∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t < g x} ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), μT {x | t < g x} :=
    MeasureTheory.lintegral_mono_ae hpoint
  have hENN :
      ENNReal.ofReal (∫ x, φ x * g x ∂μ) ≤ ENNReal.ofReal (∫ x, g x ∂μT) := by
    calc
      ENNReal.ofReal (∫ x, φ x * g x ∂μ)
          = ∫⁻ x, ENNReal.ofReal (g x) ∂ν := hφg_lintegral_eq
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t < g x} := hL_layercake
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), μT {x | t < g x} := hlin_le
      _ = ENNReal.ofReal (∫ x, g x ∂μT) := hR_layercake.symm
  have hφg_int_eq : ∫ x in Set.Icc (0 : ℝ) 1, φ x * g x = ∫ x, φ x * g x ∂μ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hR_nonneg : 0 ≤ ∫ x, g x ∂μT :=
    MeasureTheory.integral_nonneg_of_ae hg_nonneg_ae_μT
  have hreal : ∫ x, φ x * g x ∂μ ≤ ∫ x, g x ∂μT :=
    (ENNReal.ofReal_le_ofReal_iff hR_nonneg).mp hENN
  simpa [hφg_int_eq, hT_int_eq] using hreal
  /- @proof-region region.target-node.session.1d2d0cb5d4094790 end -/

end Statlib.Imported

