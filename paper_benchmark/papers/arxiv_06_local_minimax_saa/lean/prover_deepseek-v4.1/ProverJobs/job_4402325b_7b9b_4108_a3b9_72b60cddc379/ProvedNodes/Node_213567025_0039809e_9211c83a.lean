import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem integral_tv_set_sup_bound_0039809e : ∀ {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hbound : ∀ A : Set X, MeasurableSet A → |μ.real A - ν.real A| ≤ δ)
    (f : X → ℝ) (hf_meas : Measurable f) (hf_bound : ∀ x : X, |f x| ≤ M),
    |(∫ x : X, f x ∂μ) - (∫ x : X, f x ∂ν)| ≤ 2 * M * δ := by
  /- @proof-region region.target-node.session.f7c18f8d8f81efe1 begin -/
  intro X hX μ ν hμ hν M δ hM hδ hbound f hf_meas hf_bound
  have layer_bound :
      ∀ (g : X → ℝ), Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ M) →
        |(∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal -
          (∫⁻ x, ENNReal.ofReal (g x) ∂ν).toReal| ≤ M * δ := by
    intro g hg hg0 hgM
    have one_dir : ∀ (ρ σ : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ],
        (∀ A : Set X, MeasurableSet A → ρ.real A ≤ σ.real A + δ) →
        (∫⁻ x, ENNReal.ofReal (g x) ∂ρ).toReal ≤
          (∫⁻ x, ENNReal.ofReal (g x) ∂σ).toReal + M * δ := by
      intro ρ σ hρ hσ hρσ
      have hA_meas : ∀ t : ℝ, MeasurableSet {x : X | t ≤ g x} :=
        fun t => measurableSet_le measurable_const hg
      have hpoint : ∀ t : ℝ,
          (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => ρ {x : X | s ≤ g x}) t ≤
            (Set.Ioc (0 : ℝ) M).indicator (fun _ : ℝ => ENNReal.ofReal δ) t +
            (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => σ {x : X | s ≤ g x}) t := by
        intro t
        by_cases ht0 : (0 : ℝ) < t
        · by_cases htM : t ≤ M
          · have hmeas : MeasurableSet {x : X | t ≤ g x} := hA_meas t
            have hreal := hρσ _ hmeas
            have hρA_ne : ρ {x : X | t ≤ g x} ≠ ⊤ := measure_ne_top ρ _
            have hσA_ne : σ {x : X | t ≤ g x} ≠ ⊤ := measure_ne_top σ _
            have hρA : ρ {x : X | t ≤ g x} ≤
                σ {x : X | t ≤ g x} + ENNReal.ofReal δ := by
              calc
                ρ {x : X | t ≤ g x} =
                    ENNReal.ofReal (ρ.real {x : X | t ≤ g x}) := by
                  rw [Measure.real_def, ENNReal.ofReal_toReal hρA_ne]
                _ ≤ ENNReal.ofReal (σ.real {x : X | t ≤ g x} + δ) :=
                  ENNReal.ofReal_le_ofReal hreal
                _ = ENNReal.ofReal (σ.real {x : X | t ≤ g x}) + ENNReal.ofReal δ :=
                  ENNReal.ofReal_add measureReal_nonneg hδ
                _ = σ {x : X | t ≤ g x} + ENNReal.ofReal δ := by
                  rw [Measure.real_def, ENNReal.ofReal_toReal hσA_ne]
            simpa [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht0),
              Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) M from ⟨ht0, htM⟩),
              add_comm] using hρA
          · have hnotIoc : t ∉ Set.Ioc (0 : ℝ) M := fun h => htM h.2
            have hset : {x : X | t ≤ g x} = ∅ := by
              ext x
              simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              linarith [hgM x]
            simp [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht0),
              Set.indicator_of_notMem hnotIoc, hset]
        · have hnotIoi : t ∉ Set.Ioi (0 : ℝ) := ht0
          have hnotIoc : t ∉ Set.Ioc (0 : ℝ) M := fun h => ht0 h.1
          simp [Set.indicator_of_notMem hnotIoi, Set.indicator_of_notMem hnotIoc]
      have hρ_layer : ∫⁻ x, ENNReal.ofReal (g x) ∂ρ =
          ∫⁻ t in Set.Ioi (0 : ℝ), ρ {x : X | t ≤ g x} :=
        lintegral_eq_lintegral_meas_le ρ (Filter.Eventually.of_forall hg0) hg.aemeasurable
      have hσ_layer : ∫⁻ x, ENNReal.ofReal (g x) ∂σ =
          ∫⁻ t in Set.Ioi (0 : ℝ), σ {x : X | t ≤ g x} :=
        lintegral_eq_lintegral_meas_le σ (Filter.Eventually.of_forall hg0) hg.aemeasurable
      have hρ_bound : (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≤ ENNReal.ofReal M := by
        calc
          (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≤ ∫⁻ x, ENNReal.ofReal M ∂ρ :=
            lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hgM x))
          _ = ENNReal.ofReal M * ρ Set.univ := lintegral_const _
          _ = ENNReal.ofReal M := by simp
      have hσ_bound : (∫⁻ x, ENNReal.ofReal (g x) ∂σ) ≤ ENNReal.ofReal M := by
        calc
          (∫⁻ x, ENNReal.ofReal (g x) ∂σ) ≤ ∫⁻ x, ENNReal.ofReal M ∂σ :=
            lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hgM x))
          _ = ENNReal.ofReal M * σ Set.univ := lintegral_const _
          _ = ENNReal.ofReal M := by simp
      have hLρ_ne : (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≠ ⊤ := by
        exact ne_of_lt (lt_of_le_of_lt hρ_bound (by simp))
      have hLσ_ne : (∫⁻ x, ENNReal.ofReal (g x) ∂σ) ≠ ⊤ := by
        exact ne_of_lt (lt_of_le_of_lt hσ_bound (by simp))
      have hENN_le :
          (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) ≤
            (∫⁻ x, ENNReal.ofReal (g x) ∂σ) + ENNReal.ofReal (M * δ) := by
        calc
          (∫⁻ x, ENNReal.ofReal (g x) ∂ρ) =
              ∫⁻ t, (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => ρ {x : X | s ≤ g x}) t := by
            rw [hρ_layer, ← lintegral_indicator measurableSet_Ioi]
          _ ≤ ∫⁻ t, ((Set.Ioc (0 : ℝ) M).indicator (fun _ : ℝ => ENNReal.ofReal δ) t +
              (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => σ {x : X | s ≤ g x}) t) :=
            lintegral_mono hpoint
          _ = (∫⁻ t, (Set.Ioc (0 : ℝ) M).indicator (fun _ : ℝ => ENNReal.ofReal δ) t) +
              (∫⁻ t, (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => σ {x : X | s ≤ g x}) t) :=
            lintegral_add_left (measurable_const.indicator measurableSet_Ioc) _
          _ = ENNReal.ofReal δ * volume (Set.Ioc (0 : ℝ) M) +
              (∫⁻ x, ENNReal.ofReal (g x) ∂σ) := by
            rw [lintegral_indicator_const measurableSet_Ioc,
              lintegral_indicator measurableSet_Ioi, ← hσ_layer]
          _ = (∫⁻ x, ENNReal.ofReal (g x) ∂σ) + ENNReal.ofReal (M * δ) := by
            rw [add_comm]
            congr 1
            rw [Real.volume_Ioc]
            simp only [sub_zero]
            rw [← ENNReal.ofReal_mul hδ, mul_comm δ M]
      have hright_ne :
          (∫⁻ x, ENNReal.ofReal (g x) ∂σ) + ENNReal.ofReal (M * δ) ≠ ⊤ := by
        simp [hLσ_ne]
      have hreal_le := ENNReal.toReal_mono hright_ne hENN_le
      rw [ENNReal.toReal_add hLσ_ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg hM hδ)] at hreal_le
      exact hreal_le
    have hμν_real : ∀ A : Set X, MeasurableSet A → μ.real A ≤ ν.real A + δ := by
      intro A hA
      linarith [(abs_le.mp (hbound A hA)).2]
    have hνμ_real : ∀ A : Set X, MeasurableSet A → ν.real A ≤ μ.real A + δ := by
      intro A hA
      linarith [(abs_le.mp (hbound A hA)).1]
    have hle₁ := one_dir μ ν hμν_real
    have hle₂ := one_dir ν μ hνμ_real
    rw [abs_le]
    constructor <;> linarith
  let fpos : X → ℝ := fun x => max (f x) 0
  let fneg : X → ℝ := fun x => max (-f x) 0
  have hfpos_meas : Measurable fpos := hf_meas.max measurable_const
  have hfneg_meas : Measurable fneg := hf_meas.neg.max measurable_const
  have hfpos_nonneg : ∀ x : X, 0 ≤ fpos x := fun x => le_max_right _ _
  have hfneg_nonneg : ∀ x : X, 0 ≤ fneg x := fun x => le_max_right _ _
  have hfpos_le : ∀ x : X, fpos x ≤ M := by
    intro x
    exact max_le (abs_le.mp (hf_bound x)).2 hM
  have hfneg_le : ∀ x : X, fneg x ≤ M := by
    intro x
    have hneg : -f x ≤ M := by
      linarith [(abs_le.mp (hf_bound x)).1]
    exact max_le hneg hM
  have hpos_layer := layer_bound fpos hfpos_meas hfpos_nonneg hfpos_le
  have hneg_layer := layer_bound fneg hfneg_meas hfneg_nonneg hfneg_le
  have hInt_μ : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs] using hf_bound x))
  have hInt_ν : Integrable f ν :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs] using hf_bound x))
  have hOfReal_pos : ∀ x : X, ENNReal.ofReal (f x) = ENNReal.ofReal (fpos x) := by
    intro x
    dsimp [fpos]
    by_cases hx : 0 ≤ f x
    · rw [max_eq_left hx]
    · have hxneg : f x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hxneg, ENNReal.ofReal_of_nonpos hxneg, ENNReal.ofReal_zero]
  have hOfReal_neg : ∀ x : X, ENNReal.ofReal (-f x) = ENNReal.ofReal (fneg x) := by
    intro x
    dsimp [fneg]
    by_cases hx : 0 ≤ -f x
    · rw [max_eq_left hx]
    · have hxneg : -f x ≤ 0 := le_of_not_ge hx
      rw [max_eq_right hxneg, ENNReal.ofReal_of_nonpos hxneg, ENNReal.ofReal_zero]
  have hlpos_μ : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (fpos x) ∂μ :=
    lintegral_congr (fun x => hOfReal_pos x)
  have hlneg_μ : (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (fneg x) ∂μ :=
    lintegral_congr (fun x => hOfReal_neg x)
  have hlpos_ν : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (fpos x) ∂ν :=
    lintegral_congr (fun x => hOfReal_pos x)
  have hlneg_ν : (∫⁻ x, ENNReal.ofReal (-f x) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (fneg x) ∂ν :=
    lintegral_congr (fun x => hOfReal_neg x)
  have hInt_μ_eq : (∫ x : X, f x ∂μ) =
      (∫⁻ x, ENNReal.ofReal (fpos x) ∂μ).toReal -
        (∫⁻ x, ENNReal.ofReal (fneg x) ∂μ).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt_μ, hlpos_μ, hlneg_μ]
  have hInt_ν_eq : (∫ x : X, f x ∂ν) =
      (∫⁻ x, ENNReal.ofReal (fpos x) ∂ν).toReal -
        (∫⁻ x, ENNReal.ofReal (fneg x) ∂ν).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt_ν, hlpos_ν, hlneg_ν]
  calc
    |(∫ x : X, f x ∂μ) - (∫ x : X, f x ∂ν)|
      = |((∫⁻ x, ENNReal.ofReal (fpos x) ∂μ).toReal -
            (∫⁻ x, ENNReal.ofReal (fneg x) ∂μ).toReal) -
           ((∫⁻ x, ENNReal.ofReal (fpos x) ∂ν).toReal -
            (∫⁻ x, ENNReal.ofReal (fneg x) ∂ν).toReal)| := by
        rw [hInt_μ_eq, hInt_ν_eq]
    _ = |((∫⁻ x, ENNReal.ofReal (fpos x) ∂μ).toReal -
            (∫⁻ x, ENNReal.ofReal (fpos x) ∂ν).toReal) +
           ((∫⁻ x, ENNReal.ofReal (fneg x) ∂ν).toReal -
            (∫⁻ x, ENNReal.ofReal (fneg x) ∂μ).toReal)| := by
        congr 1
        ring
    _ ≤ |(∫⁻ x, ENNReal.ofReal (fpos x) ∂μ).toReal -
            (∫⁻ x, ENNReal.ofReal (fpos x) ∂ν).toReal| +
          |(∫⁻ x, ENNReal.ofReal (fneg x) ∂ν).toReal -
            (∫⁻ x, ENNReal.ofReal (fneg x) ∂μ).toReal| := abs_add_le _ _
    _ = |(∫⁻ x, ENNReal.ofReal (fpos x) ∂μ).toReal -
            (∫⁻ x, ENNReal.ofReal (fpos x) ∂ν).toReal| +
          |(∫⁻ x, ENNReal.ofReal (fneg x) ∂μ).toReal -
            (∫⁻ x, ENNReal.ofReal (fneg x) ∂ν).toReal| := by
        rw [abs_sub_comm ((∫⁻ x, ENNReal.ofReal (fneg x) ∂ν).toReal)
          ((∫⁻ x, ENNReal.ofReal (fneg x) ∂μ).toReal)]
    _ ≤ M * δ + M * δ := add_le_add hpos_layer hneg_layer
    _ = 2 * M * δ := by ring
  /- @proof-region region.target-node.session.f7c18f8d8f81efe1 end -/

end Statlib.Imported

