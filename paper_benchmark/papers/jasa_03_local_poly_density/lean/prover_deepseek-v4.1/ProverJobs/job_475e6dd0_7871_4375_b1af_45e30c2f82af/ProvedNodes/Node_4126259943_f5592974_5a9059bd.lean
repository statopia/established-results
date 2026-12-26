import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

import Statlib.StatFoundation.Convergence.CentralLimitTheorem.LindebergFeller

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
theorem statopia_math_node_4126259943_f5592974 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (s : ℕ → ℝ)
    (hY_meas : ∀ (n : ℕ) (j : Fin n), Measurable (Y n j))
    (hY_indep : ∀ (n : ℕ), 1 ≤ n → ProbabilityTheory.iIndepFun (Y n) μ)
    (hY_center : ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n, ∫ ω : Ω, Y n j ω ∂μ = 0)
    (hY_four : ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n,
      Integrable (fun ω : Ω => |Y n j ω| ^ (4 : ℕ)) μ)
    (hs_pos : ∀ (n : ℕ), 1 ≤ n → 0 < s n)
    (hs_sq : ∀ (n : ℕ), 1 ≤ n →
      s n ^ (2 : ℕ) = ∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ)
    (hlyap : Filter.Tendsto
      (fun n : ℕ =>
        (∑ j : Fin n, ∫ ω : Ω, |Y n j ω| ^ (4 : ℕ) ∂μ) /
          (∑ j : Fin n, ∫ ω : Ω, (Y n j ω) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ))
      Filter.atTop (nhds (0 : ℝ))),
    Statlib.StatFoundation.Convergence.WeakConvergence
      (lawSequence μ
        (fun (n : ℕ) (ω : Ω) => (∑ j : Fin n, Y n j ω) / s n)
        (by
          intro n
          have hsum : Measurable (fun ω : Ω => ∑ j : Fin n, Y n j ω) := by
            simpa using
              (Finset.measurable_sum (Finset.univ : Finset (Fin n))
                (fun j (_ : j ∈ Finset.univ) => hY_meas n j))
          exact (hsum.div_const (s n)).aemeasurable))
      standardNormalLaw := by
  /- @proof-region region.external.1bb2b8ba56ec879e8bfc30969ed1740a begin -/
  classical
  intro Ω _ μ _ Y s hY_meas hY_indep hY_center hY_four hs_pos hs_sq hlyap
  have hZ : ∀ n : ℕ,
      AEMeasurable (fun ω : Ω => (∑ j : Fin n, Y n j ω) / s n) μ := by
    intro n
    have hsum : Measurable (fun ω : Ω => ∑ j : Fin n, Y n j ω) := by
      simpa using
        (Finset.measurable_sum (Finset.univ : Finset (Fin n))
          (fun j (_ : j ∈ Finset.univ) => hY_meas n j))
    exact (hsum.div_const (s n)).aemeasurable
  let k : ℕ → ℕ := fun n => n + 1
  let X : (n : ℕ) → Fin (k n) → Ω → ℝ := fun n => Y (n + 1)
  let s' : ℕ → ℝ := fun n => s (n + 1)
  have hk : ∀ n : ℕ, 0 < k n := fun n => Nat.succ_pos n
  have hs' : ∀ n : ℕ, 0 < s' n := fun n => hs_pos (n + 1) (by omega)
  have hmeas' : ∀ n (j : Fin (k n)), Measurable (X n j) := fun n => hY_meas (n + 1)
  have hindep' : ∀ n, ProbabilityTheory.iIndepFun (X n) μ :=
    fun n => hY_indep (n + 1) (by omega)
  have hcenter' : ∀ n (j : Fin (k n)), ∫ ω, X n j ω ∂μ = 0 :=
    fun n j => hY_center (n + 1) (by omega) j
  have hmem2 : ∀ n (j : Fin (k n)), MeasureTheory.MemLp (X n j) 2 μ := by
    intro n j
    have hInt4 : Integrable (fun ω => |X n j ω| ^ 4) μ := by
      simpa [X] using hY_four (n + 1) (by omega) j
    have hInt2 : Integrable (fun ω => (X n j ω) ^ 2) μ := by
      have hdom : Integrable (fun ω => (1 : ℝ) + |X n j ω| ^ 4) μ :=
        (integrable_const (1 : ℝ)).add hInt4
      refine MeasureTheory.Integrable.mono' hdom ?_ ?_
      · simpa [pow_two] using ((hmeas' n j).mul (hmeas' n j)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnonneg := sq_nonneg (|X n j ω| ^ 2 - 1)
        have hx : (X n j ω) ^ 2 = |X n j ω| ^ 2 := (sq_abs _).symm
        nlinarith
    exact (MeasureTheory.memLp_two_iff_integrable_sq
      (hmeas' n j).aestronglyMeasurable).mpr hInt2
  have hsum' : ∀ n, ∑ j : Fin (k n), (∫ ω, (X n j ω) ^ 2 ∂μ) = s' n ^ 2 := by
    intro n
    exact (hs_sq (n + 1) (by omega)).symm
  have hL : ∀ ε > 0,
      Filter.Tendsto
        (fun n => Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum
          μ (X n) (s' n) ε)
        Filter.atTop (nhds 0) := by
    intro ε hε
    have hsucc : Filter.Tendsto (fun n : ℕ => n + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro a
      rw [Filter.eventually_atTop]
      exact ⟨a, fun n hna => le_trans hna (Nat.le_succ n)⟩
    have hshift : Filter.Tendsto
        (fun n => (∑ j : Fin (n + 1), (∫ ω, |Y (n + 1) j ω| ^ 4 ∂μ)) /
          ((∑ j : Fin (n + 1), (∫ ω, (Y (n + 1) j ω) ^ 2 ∂μ)) ^ 2))
        Filter.atTop (nhds 0) :=
      hlyap.comp hsucc
    dsimp only [Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum]
    refine squeeze_zero_norm (a := fun n => (1 / ε ^ 2) *
      ((∑ j : Fin (n + 1), (∫ ω, |Y (n + 1) j ω| ^ 4 ∂μ)) /
        ((∑ j : Fin (n + 1), (∫ ω, (Y (n + 1) j ω) ^ 2 ∂μ)) ^ 2))) ?_ ?_
    · intro n
      let C : ℝ := 1 / (ε * s' n) ^ 2
      have hIj : ∀ j : Fin (k n),
          (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ) ≤
            C * (∫ ω, |X n j ω| ^ 4 ∂μ) := by
        intro j
        have hc_pos : 0 < ε * s' n := mul_pos hε (hs' n)
        have hmset : MeasurableSet {ω | ε * s' n < |X n j ω|} :=
          measurableSet_lt measurable_const ((hmeas' n j).abs)
        have hInt2 : Integrable (fun ω => (X n j ω) ^ 2) μ := by
          have h2 := (hmem2 n j).integrable_norm_pow'
          simpa [Real.norm_eq_abs, sq_abs] using h2
        have hInt4 : Integrable (fun ω => |X n j ω| ^ 4) μ := by
          simpa [X] using hY_four (n + 1) (by omega) j
        have hpoint : ∀ ω ∈ {ω | ε * s' n < |X n j ω|},
            (X n j ω) ^ 2 ≤ C * |X n j ω| ^ 4 := by
          intro ω hω
          have ha_pos : 0 < |X n j ω| := lt_trans hc_pos hω
          have hsq_pos : 0 < (ε * s' n) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hc_pos)
          have hineq : |X n j ω| ^ 2 ≤ |X n j ω| ^ 4 / (ε * s' n) ^ 2 := by
            rw [le_div_iff₀ hsq_pos]
            have h1 : (ε * s' n) ^ 2 < |X n j ω| ^ 2 := by
              have hprod := mul_pos (sub_pos.mpr hω) (add_pos hc_pos ha_pos)
              nlinarith
            have h2 : |X n j ω| ^ 2 * (ε * s' n) ^ 2 <
                |X n j ω| ^ 2 * |X n j ω| ^ 2 :=
              mul_lt_mul_of_pos_left h1 (sq_pos_of_pos ha_pos)
            nlinarith
          rw [← sq_abs (X n j ω)]
          calc
            |X n j ω| ^ 2 ≤ |X n j ω| ^ 4 * ((ε * s' n) ^ 2)⁻¹ := by
              simpa [div_eq_mul_inv] using hineq
            _ = C * |X n j ω| ^ 4 := by
              simp [C, one_div, mul_comm]
        calc
          (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ)
              ≤ ∫ ω in {ω | ε * s' n < |X n j ω|}, C * |X n j ω| ^ 4 ∂μ :=
            setIntegral_mono_on hInt2.integrableOn (hInt4.const_mul C).integrableOn
              hmset hpoint
          _ = C * (∫ ω in {ω | ε * s' n < |X n j ω|}, |X n j ω| ^ 4 ∂μ) :=
            integral_const_mul C _
          _ ≤ C * (∫ ω, |X n j ω| ^ 4 ∂μ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_le_integral hInt4
              (Filter.Eventually.of_forall fun ω => pow_nonneg (abs_nonneg _) 4)
      have hsum_ineq :
          (∑ j : Fin (k n),
            (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ)) ≤
            C * (∑ j : Fin (k n), (∫ ω, |X n j ω| ^ 4 ∂μ)) := by
        calc
          (∑ j : Fin (k n),
              (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ))
              ≤ ∑ j : Fin (k n), C * (∫ ω, |X n j ω| ^ 4 ∂μ) :=
            Finset.sum_le_sum fun j _ => hIj j
          _ = C * (∑ j : Fin (k n), (∫ ω, |X n j ω| ^ 4 ∂μ)) := by
            rw [Finset.mul_sum]
      have htotal :
          1 / s' n ^ 2 *
              (∑ j : Fin (k n),
                (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ)) ≤
            1 / s' n ^ 2 *
              (C * (∑ j : Fin (k n), (∫ ω, |X n j ω| ^ 4 ∂μ))) :=
        mul_le_mul_of_nonneg_left hsum_ineq (by positivity)
      have hstep :
          1 / s' n ^ 2 *
              (C * (∑ j : Fin (k n), (∫ ω, |X n j ω| ^ 4 ∂μ))) =
            (1 / ε ^ 2) *
              ((∑ j : Fin (n + 1), (∫ ω, |Y (n + 1) j ω| ^ 4 ∂μ)) /
                ((∑ j : Fin (n + 1), (∫ ω, (Y (n + 1) j ω) ^ 2 ∂μ)) ^ 2)) := by
        have hsn_ne : s' n ≠ 0 := ne_of_gt (hs' n)
        have hT : (∑ j : Fin (n + 1), (∫ ω, (Y (n + 1) j ω) ^ 2 ∂μ)) = s' n ^ 2 := by
          simpa [X, k] using hsum' n
        simp only [X, k]
        rw [hT]
        simp only [C]
        field_simp [hε.ne', hsn_ne]
      have hnonneg :
          0 ≤ 1 / s' n ^ 2 *
              (∑ j : Fin (k n),
                (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ)) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg ?_)
        intro j _
        exact integral_nonneg (fun ω => sq_nonneg (X n j ω))
      calc
        ‖1 / s' n ^ 2 *
            (∑ j : Fin (k n),
              (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ))‖
            = 1 / s' n ^ 2 *
              (∑ j : Fin (k n),
                (∫ ω in {ω | ε * s' n < |X n j ω|}, (X n j ω) ^ 2 ∂μ)) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        _ ≤ 1 / s' n ^ 2 *
              (C * (∑ j : Fin (k n), (∫ ω, |X n j ω| ^ 4 ∂μ))) := htotal
        _ = (1 / ε ^ 2) *
              ((∑ j : Fin (n + 1), (∫ ω, |Y (n + 1) j ω| ^ 4 ∂μ)) /
                ((∑ j : Fin (n + 1), (∫ ω, (Y (n + 1) j ω) ^ 2 ∂μ)) ^ 2)) := hstep
    · simpa using hshift.const_mul ((ε ^ 2)⁻¹)
  have hclt :=
    Statlib.StatFoundation.Convergence.LindebergFeller.lindeberg_feller_central_limit_theorem
      hk hs' hmeas' hindep' hcenter' hmem2 hsum' hL
  rcases hclt with ⟨μ₀, hchar, hconv⟩
  have hcharStd : ∀ t : ℝ, charFun (↑μ₀) t = charFun (↑standardNormalLaw) t := by
    intro t
    simpa [standardNormalLaw] using hchar t
  have hμ₀ : μ₀ = standardNormalLaw :=
    Statlib.StatFoundation.Convergence.probMeasure_eq_of_charFun_eq hcharStd
  have hconv' : Filter.Tendsto
      (fun n => lawSequence μ
        (fun m ω => (∑ j : Fin m, Y m j ω) / s m) hZ (n + 1))
      Filter.atTop (nhds μ₀) := by
    simpa [lawSequence, X, s', k] using hconv
  rw [hμ₀] at hconv'
  change Filter.Tendsto
    (lawSequence μ (fun n ω => (∑ j : Fin n, Y n j ω) / s n) hZ)
    Filter.atTop (nhds standardNormalLaw)
  rw [Filter.tendsto_def] at hconv' ⊢
  intro U hU
  have hshiftU : ∀ᶠ m in Filter.atTop, lawSequence μ
      (fun n ω => (∑ j : Fin n, Y n j ω) / s n) hZ (m + 1) ∈ U :=
    hconv' U hU
  rw [Filter.eventually_atTop] at hshiftU
  rcases hshiftU with ⟨N, hN⟩
  show ∀ᶠ n in Filter.atTop,
    lawSequence μ (fun n ω => (∑ j : Fin n, Y n j ω) / s n) hZ n ∈ U
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hN m (by omega)
  /- @proof-region region.external.1bb2b8ba56ec879e8bfc30969ed1740a end -/

end Statlib.Imported

