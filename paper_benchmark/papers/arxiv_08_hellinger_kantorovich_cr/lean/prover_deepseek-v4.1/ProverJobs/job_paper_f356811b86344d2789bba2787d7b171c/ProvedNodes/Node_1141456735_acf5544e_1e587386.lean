import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem measurable_weighted_f_sq_lintegral_acf5544e : ∀ {m : ℕ}
    (μ : ℝ → Measure (DataSpace m))
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmeas : ∀ φ : DataSpace m → ℝ, Measurable φ →
      (∃ C : ℝ, ∀ x : DataSpace m, |φ x| ≤ C) →
      Measurable (fun r : Set.Icc (0 : ℝ) 1 =>
        ∫ x : DataSpace m, φ x ∂(μ (r : ℝ))))
    (f : DataSpace m → ℝ)
    (hf : Continuous f),
    AEMeasurable
      (fun r : ℝ => ∫⁻ x : DataSpace m, ENNReal.ofReal ((f x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  /- @proof-region region.target-node.session.17019b893a6dd4e8 begin -/
  intro m μ hprob hmeas f hf
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
  let φ : ℕ → DataSpace m → ℝ := fun n x => min ((f x) ^ 2) (n : ℝ)
  have hφ_cont : ∀ n, Continuous (φ n) := by
    intro n
    exact (hf.pow 2).min continuous_const
  have hφ_meas : ∀ n, Measurable (φ n) := fun n => (hφ_cont n).measurable
  have hφ_nonneg : ∀ n x, 0 ≤ φ n x := by
    intro n x
    exact le_min (sq_nonneg (f x)) (Nat.cast_nonneg n)
  have hφ_le : ∀ n x, φ n x ≤ (n : ℝ) := fun n x => min_le_right _ _
  have hφ_abs_le : ∀ n x, |φ n x| ≤ (n : ℝ) := by
    intro n x
    rw [abs_of_nonneg (hφ_nonneg n x)]
    exact hφ_le n x
  have hφ_bdd : ∀ n, ∃ C : ℝ, ∀ x : DataSpace m, |φ n x| ≤ C :=
    fun n => ⟨(n : ℝ), hφ_abs_le n⟩
  have hint_meas : ∀ n : ℕ,
      Measurable (fun r : Set.Icc (0 : ℝ) 1 =>
        ∫ x : DataSpace m, φ n x ∂(μ (r : ℝ))) :=
    fun n => hmeas (φ n) (hφ_meas n) (hφ_bdd n)
  let H : ℕ → Set.Icc (0 : ℝ) 1 → ENNReal := fun n r =>
    ENNReal.ofReal (∫ x : DataSpace m, φ n x ∂(μ (r : ℝ)))
  have hH_meas : ∀ n, Measurable (H n) := by
    intro n
    exact ENNReal.measurable_ofReal.comp (hint_meas n)
  let g : ℕ → DataSpace m → ENNReal := fun n x => ENNReal.ofReal (φ n x)
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n
    exact ENNReal.measurable_ofReal.comp (hφ_meas n)
  have hg_mono : Monotone g := by
    intro a b hab x
    exact ENNReal.ofReal_le_ofReal
      (min_le_min_left ((f x) ^ 2) (Nat.cast_le.mpr hab))
  have hg_sup : ∀ x : DataSpace m,
      (⨆ n, g n x) = ENNReal.ofReal ((f x) ^ 2) := by
    intro x
    apply le_antisymm
    · exact iSup_le (fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    · obtain ⟨N, hN⟩ := exists_nat_gt ((f x) ^ 2)
      have hN' : φ N x = (f x) ^ 2 := by
        dsimp [φ]
        exact min_eq_left (le_of_lt hN)
      have hEq : ENNReal.ofReal ((f x) ^ 2) = g N x := by
        simp [g, hN']
      rw [hEq]
      exact le_iSup (fun n => g n x) N
  have hH_eq : ∀ n (r : Set.Icc (0 : ℝ) 1),
      H n r = ∫⁻ x : DataSpace m, g n x ∂(μ (r : ℝ)) := by
    intro n r
    haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
    have hintegrable : Integrable (φ n) (μ (r : ℝ)) := by
      exact Integrable.of_bound (hφ_meas n).aestronglyMeasurable (n : ℝ)
        (Filter.Eventually.of_forall (fun x => by
          simpa using hφ_abs_le n x))
    have hnonneg : 0 ≤ᶠ[ae (μ (r : ℝ))] φ n :=
      Filter.Eventually.of_forall (hφ_nonneg n)
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintegrable hnonneg
  have hpoint : ∀ r : Set.Icc (0 : ℝ) 1,
      ∫⁻ x : DataSpace m, ENNReal.ofReal ((f x) ^ 2) ∂(μ (r : ℝ)) =
        ⨆ n, H n r := by
    intro r
    have hsup_fun : (fun x : DataSpace m => ⨆ n, g n x) =
        fun x : DataSpace m => ENNReal.ofReal ((f x) ^ 2) := funext hg_sup
    rw [← hsup_fun]
    rw [MeasureTheory.lintegral_iSup hg_meas hg_mono]
    apply iSup_congr
    intro n
    exact (hH_eq n r).symm
  have hsup_meas : Measurable (fun r : Set.Icc (0 : ℝ) 1 => ⨆ n, H n r) :=
    Measurable.iSup hH_meas
  rw [show (fun r : Set.Icc (0 : ℝ) 1 =>
      ∫⁻ x : DataSpace m, ENNReal.ofReal ((f x) ^ 2) ∂(μ (r : ℝ))) =
        fun r : Set.Icc (0 : ℝ) 1 => ⨆ n, H n r from funext hpoint]
  exact hsup_meas
  /- @proof-region region.target-node.session.17019b893a6dd4e8 end -/

end Statlib.Imported

