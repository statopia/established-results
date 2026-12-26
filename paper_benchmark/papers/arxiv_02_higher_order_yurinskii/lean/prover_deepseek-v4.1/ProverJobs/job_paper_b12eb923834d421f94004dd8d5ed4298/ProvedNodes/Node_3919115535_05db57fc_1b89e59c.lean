import Lean
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Vocabulary
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Base

namespace PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_max_abs_bound_variance_le_one_05db57fc : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 1 ≤ d)
    (Y : Ω → Fin d → ℝ)
    (hY : ∀ j : Fin d, Measurable (fun ω => Y ω j))
    (v : Fin d → NNReal)
    (hv : ∀ j : Fin d, (v j : ℝ) ≤ 1)
    (hlaw : ∀ j : Fin d,
      Measure.map (fun ω => Y ω j) μ = ProbabilityTheory.gaussianReal 0 (v j)),
    Integrable (fun ω => ⨆ j : Fin d, |Y ω j|) μ ∧
      ∫ ω, (⨆ j : Fin d, |Y ω j|) ∂μ ≤
        Real.sqrt (2 * Real.log (2 * (d : ℝ))) := by
  /- @proof-region region.target-node.session.60a984172edc211b begin -/
  intro Ω _ μ _ d hd Y hY v hv hlaw
  let M : Ω → ℝ := fun ω => ⨆ j : Fin d, |Y ω j|
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hM_eq_max : ∀ ω, ∃ j0 : Fin d, M ω = |Y ω j0| := by
    intro ω
    obtain ⟨j0, -, hj0⟩ :=
      Finset.exists_max_image Finset.univ (fun j : Fin d => |Y ω j|) Finset.univ_nonempty
    refine ⟨j0, ?_⟩
    have hbdd : BddAbove (Set.range fun j : Fin d => |Y ω j|) :=
      ⟨|Y ω j0|, by rintro _ ⟨j, rfl⟩; exact hj0 j (Finset.mem_univ j)⟩
    apply le_antisymm
    · exact ciSup_le (fun j => hj0 j (Finset.mem_univ j))
    · exact le_ciSup hbdd j0
  have hM_nonneg : ∀ ω, 0 ≤ M ω := by
    intro ω
    obtain ⟨j0, hj0⟩ := hM_eq_max ω
    rw [hj0]
    exact abs_nonneg _
  have hM_meas : Measurable M := by
    dsimp [M]
    exact Measurable.iSup (fun j => (hY j).abs)
  have hcoord_integrable (j : Fin d) (s : ℝ) :
      Integrable (fun ω => Real.exp (s * Y ω j)) μ := by
    have hGauss : Integrable (fun x : ℝ => Real.exp (|s| * |x|))
        (ProbabilityTheory.gaussianReal 0 (v j)) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_abs_gaussianReal 0 (v j) |s|
    have hMap : Integrable (fun x : ℝ => Real.exp (|s| * |x|))
        (Measure.map (fun ω => Y ω j) μ) := by
      rw [hlaw j]
      exact hGauss
    have hOmega : Integrable (fun ω => Real.exp (|s| * |Y ω j|)) μ := by
      simpa [Function.comp] using hMap.comp_measurable (hY j)
    refine Integrable.mono' hOmega ?_ ?_
    · exact (Real.measurable_exp.comp (measurable_const.mul (hY j))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc
        s * Y ω j ≤ |s * Y ω j| := le_abs_self _
        _ = |s| * |Y ω j| := abs_mul s (Y ω j)
  have hcoord_integral (j : Fin d) (s : ℝ) :
      ∫ ω, Real.exp (s * Y ω j) ∂μ =
        Real.exp (s ^ 2 * (v j : ℝ) / 2) := by
    have hmeasY : AEMeasurable (fun ω => Y ω j) μ := (hY j).aemeasurable
    have hmeasExp : AEStronglyMeasurable (fun x : ℝ => Real.exp (s * x))
        (Measure.map (fun ω => Y ω j) μ) :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    calc
      ∫ ω, Real.exp (s * Y ω j) ∂μ
          = ∫ x, Real.exp (s * x) ∂Measure.map (fun ω => Y ω j) μ :=
              (MeasureTheory.integral_map hmeasY hmeasExp).symm
      _ = ∫ x, Real.exp (s * x) ∂ProbabilityTheory.gaussianReal 0 (v j) := by
            rw [hlaw j]
      _ = Real.exp (s ^ 2 * (v j : ℝ) / 2) := by
            have hg :=
              Statlib.StatFoundation.Statistics.Asymptotic.gaussianReal_integral_exp
                s (v j : ℝ) (v j).2
            simpa using hg
  have hsumIntegrable (t : ℝ) :
      Integrable (fun ω => ∑ j : Fin d,
        (Real.exp (t * Y ω j) + Real.exp ((-t) * Y ω j))) μ := by
    refine MeasureTheory.integrable_finset_sum Finset.univ ?_
    intro j _
    exact (hcoord_integrable j t).add (hcoord_integrable j (-t))
  have hExpM_le_sum (t : ℝ) (ht : 0 < t) :
      ∀ ω, Real.exp (t * M ω) ≤
        ∑ j : Fin d, (Real.exp (t * Y ω j) + Real.exp ((-t) * Y ω j)) := by
    intro ω
    obtain ⟨j0, hj0⟩ := hM_eq_max ω
    have hsingle : Real.exp (t * M ω) ≤
        Real.exp (t * Y ω j0) + Real.exp ((-t) * Y ω j0) := by
      rw [hj0]
      rcases le_total 0 (Y ω j0) with hx | hx
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hx]
        have hneg : t * -Y ω j0 = (-t) * Y ω j0 := by ring
        rw [hneg]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact le_trans hsingle <|
      Finset.single_le_sum
        (s := Finset.univ)
        (f := fun j : Fin d =>
          Real.exp (t * Y ω j) + Real.exp ((-t) * Y ω j))
        (fun j _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Finset.mem_univ j0)
  have hExpIntegrable (t : ℝ) (ht : 0 < t) :
      Integrable (fun ω => Real.exp (t * M ω)) μ := by
    refine Integrable.mono' (hsumIntegrable t) ?_ ?_
    · exact (Real.measurable_exp.comp (measurable_const.mul hM_meas)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hExpM_le_sum t ht ω
  have hExpIntegralBound (t : ℝ) (ht : 0 < t) :
      ∫ ω, Real.exp (t * M ω) ∂μ ≤
        (2 * (d : ℝ)) * Real.exp (t ^ 2 / 2) := by
    have hIntSum :
        ∫ ω, (∑ j : Fin d,
          (Real.exp (t * Y ω j) + Real.exp ((-t) * Y ω j))) ∂μ =
        ∑ j : Fin d,
          (Real.exp (t ^ 2 * (v j : ℝ) / 2) +
            Real.exp ((-t) ^ 2 * (v j : ℝ) / 2)) := by
      rw [MeasureTheory.integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [MeasureTheory.integral_add (hcoord_integrable j t) (hcoord_integrable j (-t))]
        rw [hcoord_integral j t, hcoord_integral j (-t)]
      · intro j _
        exact (hcoord_integrable j t).add (hcoord_integrable j (-t))
    calc
      ∫ ω, Real.exp (t * M ω) ∂μ
          ≤ ∫ ω, (∑ j : Fin d,
              (Real.exp (t * Y ω j) + Real.exp ((-t) * Y ω j))) ∂μ :=
            MeasureTheory.integral_mono (hExpIntegrable t ht) (hsumIntegrable t)
              (hExpM_le_sum t ht)
      _ = ∑ j : Fin d,
            (Real.exp (t ^ 2 * (v j : ℝ) / 2) +
              Real.exp ((-t) ^ 2 * (v j : ℝ) / 2)) := hIntSum
      _ ≤ ∑ _j : Fin d,
            (Real.exp (t ^ 2 / 2) + Real.exp (t ^ 2 / 2)) := by
          apply Finset.sum_le_sum
          intro j _
          have hmul : t ^ 2 * (v j : ℝ) ≤ t ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (hv j) (sq_nonneg t)
          have hle : t ^ 2 * (v j : ℝ) / 2 ≤ t ^ 2 / 2 := by linarith
          have h1 : Real.exp (t ^ 2 * (v j : ℝ) / 2) ≤ Real.exp (t ^ 2 / 2) :=
            Real.exp_le_exp.mpr hle
          have h2 : Real.exp ((-t) ^ 2 * (v j : ℝ) / 2) ≤ Real.exp (t ^ 2 / 2) := by
            rw [neg_sq]
            exact h1
          exact add_le_add h1 h2
      _ = (2 * (d : ℝ)) * Real.exp (t ^ 2 / 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  have hM_integrable : Integrable M μ := by
    refine Integrable.mono' (hExpIntegrable 1 zero_lt_one) hM_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hM_nonneg ω)]
    have h1 : M ω + 1 ≤ Real.exp (M ω) := Real.add_one_le_exp (M ω)
    have hone : (1 : ℝ) * M ω = M ω := one_mul _
    rw [hone]
    linarith
  have h_bound : ∫ ω, M ω ∂μ ≤ Real.sqrt (2 * Real.log (2 * (d : ℝ))) := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hLpos : 0 < Real.log (2 * (d : ℝ)) := by
      apply Real.log_pos
      nlinarith
    let t : ℝ := Real.sqrt (2 * Real.log (2 * (d : ℝ)))
    have ht : 0 < t := by
      exact Real.sqrt_pos.mpr (by nlinarith [hLpos])
    have ht_sq : t ^ 2 = 2 * Real.log (2 * (d : ℝ)) := by
      dsimp [t]
      exact Real.sq_sqrt (by nlinarith [hLpos])
    have hJensen : Real.exp (t * ∫ ω, M ω ∂μ) ≤
        ∫ ω, Real.exp (t * M ω) ∂μ := by
      have hj := ConvexOn.map_integral_le
        (μ := μ) (s := Set.univ) (f := fun ω => t * M ω) (g := Real.exp)
        convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall (fun _ => trivial))
        (hM_integrable.const_mul t)
        (by simpa [Function.comp] using hExpIntegrable t ht)
      simpa [Function.comp, MeasureTheory.integral_const_mul] using hj
    have hExpBound : Real.exp (t * ∫ ω, M ω ∂μ) ≤
        (2 * (d : ℝ)) * Real.exp (t ^ 2 / 2) :=
      le_trans hJensen (hExpIntegralBound t ht)
    have hLog := Real.log_le_log (Real.exp_pos _) hExpBound
    rw [Real.log_exp] at hLog
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by nlinarith
    have h2d_ne : (2 * (d : ℝ)) ≠ 0 := ne_of_gt h2d_pos
    have hexp_ne : Real.exp (t ^ 2 / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
    rw [Real.log_mul h2d_ne hexp_ne, Real.log_exp] at hLog
    have hdiv := div_le_div_of_nonneg_right hLog ht.le
    have hmul : (t * (∫ ω, M ω ∂μ)) / t = ∫ ω, M ω ∂μ := by
      field_simp [ne_of_gt ht]
    have hrhs : (Real.log (2 * (d : ℝ)) + t ^ 2 / 2) / t =
        Real.log (2 * (d : ℝ)) / t + t / 2 := by
      field_simp [ne_of_gt ht]
    rw [hmul, hrhs] at hdiv
    have hL_eq : Real.log (2 * (d : ℝ)) = t ^ 2 / 2 := by linarith
    have ht_eq : Real.log (2 * (d : ℝ)) / t + t / 2 = t := by
      rw [hL_eq]
      field_simp [ne_of_gt ht]
      norm_num
    calc
      ∫ ω, M ω ∂μ ≤ Real.log (2 * (d : ℝ)) / t + t / 2 := hdiv
      _ = t := ht_eq
      _ = Real.sqrt (2 * Real.log (2 * (d : ℝ))) := by rfl
  exact ⟨by simpa [M] using hM_integrable, by simpa [M] using h_bound⟩
  /- @proof-region region.target-node.session.60a984172edc211b end -/

end Statlib.Imported

