import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem pi_product_sum_integrals_afce2c81 : ∀ (d n : ℕ) (hn : 0 < n)
    (μ : Measure (DataSpace d)) [IsProbabilityMeasure μ]
    (g h : DataSpace d → ℝ)
    (hg_meas : AEStronglyMeasurable g μ)
    (hg2 : Integrable (fun y : DataSpace d => (g y) ^ 2) μ)
    (hgmean : ∫ y : DataSpace d, g y ∂μ = 0)
    (hh : Integrable h μ),
    (∫ x : Fin n → DataSpace d,
        (∑ i : Fin n, g (x i)) ^ 2 ∂(Measure.pi (fun _ : Fin n => μ))
      = (n : ℝ) * ∫ y : DataSpace d, (g y) ^ 2 ∂μ) ∧
    (∫ x : Fin n → DataSpace d,
        (∑ i : Fin n, h (x i)) ∂(Measure.pi (fun _ : Fin n => μ))
      = (n : ℝ) * ∫ y : DataSpace d, h y ∂μ) := by
  /- @proof-region region.target-node.session.d51ce784a2e338dd begin -/
  intro d n hn μ hμ g h hg_meas hg2 hgmean hh
  have hlin : ∀ (f : DataSpace d → ℝ), Integrable f μ → ∀ m : ℕ,
      Integrable (fun x : Fin m → DataSpace d => ∑ i : Fin m, f (x i))
        (Measure.pi (fun _ : Fin m => μ)) ∧
      (∫ x : Fin m → DataSpace d, (∑ i : Fin m, f (x i))
          ∂(Measure.pi (fun _ : Fin m => μ))
        = (m : ℝ) * ∫ y : DataSpace d, f y ∂μ) := by
    intro f hf m
    induction m with
    | zero =>
      have h0 : (fun x : Fin 0 → DataSpace d => ∑ i : Fin 0, f (x i)) =
          fun _ => (0 : ℝ) := by
        funext x
        simp
      rw [h0]
      simp
    | succ m ih =>
      rcases ih with ⟨ih_int, ih_val⟩
      let S : (Fin m → DataSpace d) → ℝ := fun y => ∑ i : Fin m, f (y i)
      have hS_int : Integrable S (Measure.pi (fun _ : Fin m => μ)) := ih_int
      have hS_val : (∫ y, S y ∂(Measure.pi (fun _ : Fin m => μ))) =
          (m : ℝ) * ∫ y : DataSpace d, f y ∂μ := ih_val
      let F : DataSpace d × (Fin m → DataSpace d) → ℝ :=
        fun z => f z.1 + S z.2
      have hF_int : Integrable F (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
        simpa [F] using
          (hf.comp_fst (Measure.pi (fun _ : Fin m => μ))).add
            (hS_int.comp_snd μ)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => DataSpace d) 0
      have he : MeasurePreserving e
          (Measure.pi (fun _ : Fin (m + 1) => μ))
          (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
        simpa using measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) => μ) 0
      have hfun : (fun x : Fin (m + 1) → DataSpace d =>
            ∑ i : Fin (m + 1), f (x i)) = F ∘ e := by
        funext x
        rw [Fin.sum_univ_succAbove (fun i : Fin (m + 1) => f (x i)) 0]
        simp [F, S, e, Fin.tail]
      have hInt : Integrable
          (fun x : Fin (m + 1) → DataSpace d => ∑ i : Fin (m + 1), f (x i))
          (Measure.pi (fun _ : Fin (m + 1) => μ)) := by
        rw [hfun]
        exact (he.integrable_comp hF_int.aestronglyMeasurable).mpr hF_int
      refine ⟨hInt, ?_⟩
      calc
        (∫ x : Fin (m + 1) → DataSpace d, (∑ i : Fin (m + 1), f (x i))
            ∂(Measure.pi (fun _ : Fin (m + 1) => μ)))
            = ∫ x : Fin (m + 1) → DataSpace d, F (e x)
                ∂(Measure.pi (fun _ : Fin (m + 1) => μ)) := by
              rw [hfun]
              rfl
        _ = ∫ z : DataSpace d × (Fin m → DataSpace d), F z
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
              he.integral_comp e.measurableEmbedding F
        _ = ∫ z : DataSpace d × (Fin m → DataSpace d), (f z.1 + S z.2)
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ))) := rfl
        _ = (∫ z : DataSpace d × (Fin m → DataSpace d), f z.1
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) +
              (∫ z : DataSpace d × (Fin m → DataSpace d), S z.2
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) :=
              integral_add (hf.comp_fst (Measure.pi (fun _ : Fin m => μ)))
                (hS_int.comp_snd μ)
        _ = (∫ y : DataSpace d, f y ∂μ) +
              (∫ y, S y ∂(Measure.pi (fun _ : Fin m => μ))) := by
              have hf_prod : (∫ z : DataSpace d × (Fin m → DataSpace d), f z.1
                  ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) =
                  ∫ y : DataSpace d, f y ∂μ := by
                have h := integral_prod_mul (μ := μ)
                  (ν := Measure.pi (fun _ : Fin m => μ)) f (fun _ => (1 : ℝ))
                simpa using h
              have hS_prod : (∫ z : DataSpace d × (Fin m → DataSpace d), S z.2
                  ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) =
                  ∫ y, S y ∂(Measure.pi (fun _ : Fin m => μ)) := by
                have h := integral_prod_mul (μ := μ)
                  (ν := Measure.pi (fun _ : Fin m => μ)) (fun _ => (1 : ℝ)) S
                simpa using h
              rw [hf_prod, hS_prod]
        _ = ((m + 1 : ℕ) : ℝ) * ∫ y : DataSpace d, f y ∂μ := by
              rw [hS_val]
              push_cast
              ring
  have hsq : ∀ (f : DataSpace d → ℝ), AEStronglyMeasurable f μ →
      Integrable (fun y : DataSpace d => (f y) ^ 2) μ →
      (∫ y : DataSpace d, f y ∂μ = 0) → ∀ m : ℕ,
      Integrable (fun x : Fin m → DataSpace d =>
          (∑ i : Fin m, f (x i)) ^ 2)
        (Measure.pi (fun _ : Fin m => μ)) ∧
      (∫ x : Fin m → DataSpace d, (∑ i : Fin m, f (x i)) ^ 2
          ∂(Measure.pi (fun _ : Fin m => μ))
        = (m : ℝ) * ∫ y : DataSpace d, (f y) ^ 2 ∂μ) := by
    intro f hf_meas hf2 hfmean m
    have hf1 : Integrable f μ := by
      refine ((hf2.add (integrable_const (1 : ℝ))).mono' hf_meas ?_)
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      constructor
      · nlinarith [sq_nonneg (f y + 1 / 2)]
      · nlinarith [sq_nonneg (f y - 1 / 2)]
    induction m with
    | zero =>
      have h0 : (fun x : Fin 0 → DataSpace d =>
          (∑ i : Fin 0, f (x i)) ^ 2) = fun _ => (0 : ℝ) := by
        funext x
        simp
      rw [h0]
      simp
    | succ m ih =>
      rcases ih with ⟨ih_int, ih_val⟩
      rcases hlin f hf1 m with ⟨hS_int0, hS_val0⟩
      let S : (Fin m → DataSpace d) → ℝ := fun y => ∑ i : Fin m, f (y i)
      have hS_int : Integrable S (Measure.pi (fun _ : Fin m => μ)) := hS_int0
      have hS_zero : (∫ y, S y ∂(Measure.pi (fun _ : Fin m => μ))) = 0 := by
        change (∫ y : Fin m → DataSpace d, (∑ i : Fin m, f (y i))
          ∂(Measure.pi (fun _ : Fin m => μ))) = 0
        rw [hS_val0, hfmean, mul_zero]
      have hS2_int : Integrable (fun y : Fin m → DataSpace d => S y ^ 2)
          (Measure.pi (fun _ : Fin m => μ)) := ih_int
      have hS2_val : (∫ y : Fin m → DataSpace d, S y ^ 2
          ∂(Measure.pi (fun _ : Fin m => μ))) =
          (m : ℝ) * ∫ y : DataSpace d, (f y) ^ 2 ∂μ := ih_val
      let F : DataSpace d × (Fin m → DataSpace d) → ℝ :=
        fun z => (f z.1 + S z.2) ^ 2
      have hf2_fst : Integrable
          (fun z : DataSpace d × (Fin m → DataSpace d) => (f z.1) ^ 2)
          (μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
        hf2.comp_fst (Measure.pi (fun _ : Fin m => μ))
      have hS2_snd : Integrable
          (fun z : DataSpace d × (Fin m → DataSpace d) => S z.2 ^ 2)
          (μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
        hS2_int.comp_snd μ
      have hcross : Integrable
          (fun z : DataSpace d × (Fin m → DataSpace d) => f z.1 * S z.2)
          (μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
        hf1.mul_prod hS_int
      have hcross2 : Integrable
          (fun z : DataSpace d × (Fin m → DataSpace d) =>
            (2 : ℝ) * (f z.1 * S z.2))
          (μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
        hcross.const_mul 2
      have hF_int : Integrable F
          (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
        have hF_expand : F =
            fun z : DataSpace d × (Fin m → DataSpace d) =>
              ((f z.1) ^ 2 + (2 : ℝ) * (f z.1 * S z.2)) + S z.2 ^ 2 := by
          funext z
          simp [F]
          ring
        rw [hF_expand]
        exact (hf2_fst.add hcross2).add hS2_snd
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) => DataSpace d) 0
      have he : MeasurePreserving e
          (Measure.pi (fun _ : Fin (m + 1) => μ))
          (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
        simpa using measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) => μ) 0
      have hfun : (fun x : Fin (m + 1) → DataSpace d =>
            (∑ i : Fin (m + 1), f (x i)) ^ 2) = F ∘ e := by
        funext x
        rw [Fin.sum_univ_succAbove (fun i : Fin (m + 1) => f (x i)) 0]
        simp [F, S, e, Fin.tail]
      have hInt : Integrable
          (fun x : Fin (m + 1) → DataSpace d =>
            (∑ i : Fin (m + 1), f (x i)) ^ 2)
          (Measure.pi (fun _ : Fin (m + 1) => μ)) := by
        rw [hfun]
        exact (he.integrable_comp hF_int.aestronglyMeasurable).mpr hF_int
      refine ⟨hInt, ?_⟩
      have hf2_prod : (∫ z : DataSpace d × (Fin m → DataSpace d), (f z.1) ^ 2
          ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) =
          ∫ y : DataSpace d, (f y) ^ 2 ∂μ := by
        have h := integral_prod_mul (μ := μ)
          (ν := Measure.pi (fun _ : Fin m => μ))
          (fun y => (f y) ^ 2) (fun _ => (1 : ℝ))
        simpa using h
      have hS2_prod : (∫ z : DataSpace d × (Fin m → DataSpace d), S z.2 ^ 2
          ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) =
          ∫ y : Fin m → DataSpace d, S y ^ 2
            ∂(Measure.pi (fun _ : Fin m => μ)) := by
        have h := integral_prod_mul (μ := μ)
          (ν := Measure.pi (fun _ : Fin m => μ))
          (fun _ => (1 : ℝ)) (fun y => S y ^ 2)
        simpa using h
      have hcross2_prod : (∫ z : DataSpace d × (Fin m → DataSpace d),
            (2 : ℝ) * (f z.1 * S z.2)
          ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) = 0 := by
        have h := integral_prod_mul (μ := μ)
          (ν := Measure.pi (fun _ : Fin m => μ))
          (fun y => (2 : ℝ) * f y) S
        have heq : (fun z : DataSpace d × (Fin m → DataSpace d) =>
              (2 : ℝ) * (f z.1 * S z.2)) =
            fun z => ((fun y => (2 : ℝ) * f y) z.1) * S z.2 := by
          funext z
          ring
        rw [heq, h]
        simp [hS_zero]
      calc
        (∫ x : Fin (m + 1) → DataSpace d,
            (∑ i : Fin (m + 1), f (x i)) ^ 2
            ∂(Measure.pi (fun _ : Fin (m + 1) => μ)))
            = ∫ x : Fin (m + 1) → DataSpace d, F (e x)
                ∂(Measure.pi (fun _ : Fin (m + 1) => μ)) := by
              rw [hfun]
              rfl
        _ = ∫ z : DataSpace d × (Fin m → DataSpace d), F z
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ))) :=
              he.integral_comp e.measurableEmbedding F
        _ = ∫ z : DataSpace d × (Fin m → DataSpace d),
              ((f z.1) ^ 2 + (2 : ℝ) * (f z.1 * S z.2)) + S z.2 ^ 2
              ∂(μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
              apply integral_congr_ae
              filter_upwards with z
              simp [F]
              ring
        _ = (∫ z : DataSpace d × (Fin m → DataSpace d),
                (f z.1) ^ 2 + (2 : ℝ) * (f z.1 * S z.2)
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) +
              (∫ z : DataSpace d × (Fin m → DataSpace d), S z.2 ^ 2
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) :=
              integral_add (hf2_fst.add hcross2) hS2_snd
        _ = ((∫ z : DataSpace d × (Fin m → DataSpace d), (f z.1) ^ 2
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) +
              (∫ z : DataSpace d × (Fin m → DataSpace d),
                (2 : ℝ) * (f z.1 * S z.2)
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ))))) +
              (∫ z : DataSpace d × (Fin m → DataSpace d), S z.2 ^ 2
                ∂(μ.prod (Measure.pi (fun _ : Fin m => μ)))) := by
              rw [integral_add hf2_fst hcross2]
        _ = ((∫ y : DataSpace d, (f y) ^ 2 ∂μ) + 0) +
              (∫ y : Fin m → DataSpace d, S y ^ 2
                ∂(Measure.pi (fun _ : Fin m => μ))) := by
              rw [hf2_prod, hcross2_prod, hS2_prod]
        _ = ((m + 1 : ℕ) : ℝ) * ∫ y : DataSpace d, (f y) ^ 2 ∂μ := by
              rw [hS2_val]
              push_cast
              ring
  constructor
  · exact (hsq g hg_meas hg2 hgmean n).2
  · exact (hlin h hh n).2
  /- @proof-region region.target-node.session.d51ce784a2e338dd end -/

end Statlib.Imported

