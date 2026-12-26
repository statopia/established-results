import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1904137129_e12c3cb1_d4cb49f5

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open scoped Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem countable_c1_dense_smooth_compact_77e75067 : ∀ (d : ℕ),
    ∃ F : ℕ → DataSpace d → ℝ,
      (∀ m : ℕ, SmoothCompactSupport (F m)) ∧
      (∀ (μ : Measure (DataSpace d)), IsProbabilityMeasure μ →
        ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
          ∃ mseq : ℕ → ℕ,
            Tendsto (fun k : ℕ => ∫ x : DataSpace d, (F (mseq k) x - f x) ^ 2 ∂μ)
              atTop (𝓝 (0 : ℝ)) ∧
            Tendsto (fun k : ℕ => ∫ x : DataSpace d,
                gradSq (fun y : DataSpace d => F (mseq k) y - f y) x ∂μ)
              atTop (𝓝 (0 : ℝ))) := by
  /- @proof-region region.target-node.session.67b76410d26fb70d begin -/
  intro d
  cases d with
  | zero =>
      obtain ⟨q, hqsurj⟩ := exists_surjective_nat ℚ
      let F : ℕ → DataSpace 0 → ℝ := fun m _ => (q m : ℝ)
      have hF : ∀ m : ℕ, SmoothCompactSupport (F m) := by
        intro m
        refine ⟨contDiff_const, ?_⟩
        unfold HasCompactSupport
        exact (Set.toFinite (tsupport (F m))).isCompact
      refine ⟨F, hF, ?_⟩
      intro μ hμ f hf
      haveI : IsProbabilityMeasure μ := hμ
      have hdense : DenseRange (fun r : ℚ => (r : ℝ)) :=
        Rat.isDenseEmbedding_coe_real.dense
      let x₀ : DataSpace 0 := 0
      have hex : ∀ k : ℕ, ∃ m : ℕ,
          |(q m : ℝ) - f x₀| < 1 / ((k : ℝ) + 1) := by
        intro k
        obtain ⟨r, hr⟩ := (Metric.denseRange_iff.mp hdense) (f x₀)
          (1 / ((k : ℝ) + 1)) (by positivity)
        obtain ⟨m, hm⟩ := hqsurj r
        refine ⟨m, ?_⟩
        have hdist : dist (f x₀) ((q m : ℝ)) < 1 / ((k : ℝ) + 1) := by
          simpa [hm] using hr
        rwa [Real.dist_eq, abs_sub_comm] at hdist
      let mseq : ℕ → ℕ := fun k => Classical.choose (hex k)
      have hmseq : ∀ k : ℕ,
          |(q (mseq k) : ℝ) - f x₀| < 1 / ((k : ℝ) + 1) :=
        fun k => Classical.choose_spec (hex k)
      refine ⟨mseq, ?_, ?_⟩
      · have hterm : ∀ k : ℕ,
            (∫ x : DataSpace 0, (F (mseq k) x - f x) ^ 2 ∂μ) =
              ((q (mseq k) : ℝ) - f x₀) ^ 2 := by
          intro k
          have hfun : (fun x : DataSpace 0 => (F (mseq k) x - f x) ^ 2) =
              (fun _ : DataSpace 0 => ((q (mseq k) : ℝ) - f x₀) ^ 2) := by
            funext x
            have hx : x = x₀ := Subsingleton.elim _ _
            simp [F, hx, x₀]
          rw [hfun, MeasureTheory.integral_const]
          simp [Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ]
        have hsquared : Tendsto
            (fun k : ℕ => ((q (mseq k) : ℝ) - f x₀) ^ 2)
            atTop (𝓝 (0 : ℝ)) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            tendsto_const_nhds
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
          · intro k
            exact sq_nonneg _
          · intro k
            let e : ℝ := (q (mseq k) : ℝ) - f x₀
            let b : ℝ := 1 / ((k : ℝ) + 1)
            have habs : |e| < b := hmseq k
            have hbpos : 0 < b := by positivity
            have hble1 : b ≤ 1 := by
              have hden : (1 : ℝ) ≤ (k : ℝ) + 1 := by
                have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
                linarith
              exact (div_le_one (by linarith)).mpr hden
            have hb2 : b ^ 2 ≤ b := by nlinarith
            have he2 : e ^ 2 = |e| ^ 2 := (sq_abs e).symm
            nlinarith [abs_nonneg e]
        simpa only [hterm] using hsquared
      · have hgrad : ∀ k : ℕ,
            (∫ x : DataSpace 0,
                gradSq (fun y : DataSpace 0 => F (mseq k) y - f y) x ∂μ) = 0 := by
          intro k
          have hfun : (fun x : DataSpace 0 =>
              gradSq (fun y : DataSpace 0 => F (mseq k) y - f y) x) =
              (fun _ : DataSpace 0 => (0 : ℝ)) := by
            funext x
            simp [gradSq]
          rw [hfun, MeasureTheory.integral_const]
          simp
        simpa only [hgrad] using (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
  | succ n =>
      obtain ⟨F, hF, happrox⟩ := countable_global_c1_dense_smooth_compact_e12c3cb1 (n + 1)
      refine ⟨F, hF, ?_⟩
      intro μ hμ f hf
      haveI : IsProbabilityMeasure μ := hμ
      obtain ⟨m, hm⟩ := happrox f hf
      refine ⟨m, ?_, ?_⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        let η : ℝ := min 1 (ε / 2)
        have hηpos : 0 < η := lt_min zero_lt_one (by linarith)
        have hη1 : η ≤ 1 := min_le_left _ _
        have hη2 : η ≤ ε / 2 := min_le_right _ _
        have hηsq_lt : η ^ 2 < ε := by
          have hηsq_le : η ^ 2 ≤ η := by nlinarith [sq_nonneg η]
          nlinarith
        obtain ⟨N, hN⟩ := hm η hηpos
        refine ⟨N, fun k hk => ?_⟩
        have hb := hN k hk
        have hcont : Continuous
            (fun x : DataSpace (n + 1) => (F (m k) x - f x) ^ 2) :=
          ((hF (m k)).1.continuous.sub hf.1.continuous).pow 2
        have hsq : ∀ x : DataSpace (n + 1), (F (m k) x - f x) ^ 2 ≤ η ^ 2 := by
          intro x
          have hx := (hb x (0 : Fin (n + 1))).1
          exact (sq_le_sq.mpr (by simpa [abs_of_nonneg (le_of_lt hηpos)] using hx))
        have hnorm : ∀ x : DataSpace (n + 1),
            ‖(F (m k) x - f x) ^ 2‖ ≤ η ^ 2 := by
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hsq x
        have hint : Integrable
            (fun x : DataSpace (n + 1) => (F (m k) x - f x) ^ 2) μ :=
          Integrable.of_bound hcont.aestronglyMeasurable (η ^ 2)
            (Filter.Eventually.of_forall hnorm)
        have hint_const : Integrable
            (fun _ : DataSpace (n + 1) => η ^ 2) μ := integrable_const _
        have hmono := MeasureTheory.integral_mono hint hint_const hsq
        have hconst : (∫ _ : DataSpace (n + 1), η ^ 2 ∂μ) = η ^ 2 := by
          rw [MeasureTheory.integral_const]
          simp [Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ]
        have hupper : (∫ x : DataSpace (n + 1),
            (F (m k) x - f x) ^ 2 ∂μ) ≤ η ^ 2 := by
          simpa [hconst] using hmono
        have hlower : 0 ≤ ∫ x : DataSpace (n + 1),
            (F (m k) x - f x) ^ 2 ∂μ :=
          MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hlower]
        exact lt_of_le_of_lt hupper hηsq_lt
      · rw [Metric.tendsto_atTop]
        intro ε hε
        let D : ℝ := ((n + 1 : ℕ) : ℝ)
        have hDpos : 0 < D := by dsimp [D]; positivity
        let η : ℝ := min 1 (ε / (2 * D))
        have hηpos : 0 < η := lt_min zero_lt_one (by positivity)
        have hη1 : η ≤ 1 := min_le_left _ _
        have hηD : η ≤ ε / (2 * D) := min_le_right _ _
        have hηsq_le : η ^ 2 ≤ η := by nlinarith [sq_nonneg η]
        have hDηsq_lt : D * η ^ 2 < ε := by
          have h1 : D * η ^ 2 ≤ D * η :=
            mul_le_mul_of_nonneg_left hηsq_le (le_of_lt hDpos)
          have h2 : D * η ≤ D * (ε / (2 * D)) :=
            mul_le_mul_of_nonneg_left hηD (le_of_lt hDpos)
          have h3 : D * (ε / (2 * D)) = ε / 2 := by
            field_simp [ne_of_gt hDpos]
          nlinarith
        obtain ⟨N, hN⟩ := hm η hηpos
        refine ⟨N, fun k hk => ?_⟩
        have hb := hN k hk
        let u : DataSpace (n + 1) → ℝ := fun y => F (m k) y - f y
        have hdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u :=
          (hF (m k)).1.sub hf.1
        have hfd : Continuous (fun x : DataSpace (n + 1) => fderiv ℝ u x) :=
          ContDiff.continuous_fderiv hdiff (by simp)
        have hp : ∀ a : Fin (n + 1),
            Continuous (fun x : DataSpace (n + 1) => pderiv u x a) := by
          intro a
          unfold pderiv
          exact hfd.clm_apply continuous_const
        have hgrad_cont : Continuous
            (fun x : DataSpace (n + 1) => gradSq u x) := by
          simp only [gradSq]
          exact continuous_finset_sum _ (fun a _ => (hp a).pow 2)
        have hgrad_nonneg : ∀ x : DataSpace (n + 1), 0 ≤ gradSq u x := by
          intro x
          simp only [gradSq]
          positivity
        have hgrad_le : ∀ x : DataSpace (n + 1),
            gradSq u x ≤ D * η ^ 2 := by
          intro x
          have hsum : gradSq u x ≤ ∑ _a : Fin (n + 1), η ^ 2 := by
            simp only [gradSq]
            apply Finset.sum_le_sum
            intro a _
            have hda := (hb x a).2
            exact (sq_le_sq.mpr
              (by simpa [abs_of_nonneg (le_of_lt hηpos)] using hda))
          have hcard : (∑ _a : Fin (n + 1), η ^ 2) = D * η ^ 2 := by
            simp [D]
          linarith
        have hnorm : ∀ x : DataSpace (n + 1),
            ‖gradSq u x‖ ≤ D * η ^ 2 := by
          intro x
          rw [Real.norm_eq_abs, abs_of_nonneg (hgrad_nonneg x)]
          exact hgrad_le x
        have hint : Integrable (fun x : DataSpace (n + 1) => gradSq u x) μ :=
          Integrable.of_bound hgrad_cont.aestronglyMeasurable (D * η ^ 2)
            (Filter.Eventually.of_forall hnorm)
        have hint_const : Integrable
            (fun _ : DataSpace (n + 1) => D * η ^ 2) μ := integrable_const _
        have hmono := MeasureTheory.integral_mono hint hint_const hgrad_le
        have hconst : (∫ _ : DataSpace (n + 1), D * η ^ 2 ∂μ) = D * η ^ 2 := by
          rw [MeasureTheory.integral_const]
          simp [Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ]
        have hupper : (∫ x : DataSpace (n + 1), gradSq u x ∂μ) ≤ D * η ^ 2 := by
          simpa [hconst] using hmono
        have hlower : 0 ≤ ∫ x : DataSpace (n + 1), gradSq u x ∂μ :=
          MeasureTheory.integral_nonneg hgrad_nonneg
        change dist (∫ x : DataSpace (n + 1),
            gradSq (fun y : DataSpace (n + 1) => F (m k) y - f y) x ∂μ) 0 < ε
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hlower]
        exact lt_of_le_of_lt hupper hDηsq_lt
  /- @proof-region region.target-node.session.67b76410d26fb70d end -/

end Statlib.Imported

