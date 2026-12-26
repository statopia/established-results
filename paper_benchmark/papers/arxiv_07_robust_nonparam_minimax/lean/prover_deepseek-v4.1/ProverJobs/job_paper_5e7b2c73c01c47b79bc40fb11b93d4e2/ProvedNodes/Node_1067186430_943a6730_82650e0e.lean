import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.ProvedNodes.Node_245859163_0fb0e0fc_d68dc0c2

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem truncated_variable_moments_and_bound_943a6730 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_L2 : MemLp Y 2 μ)
    (V0 : ℝ) (hV0 : 0 < V0)
    (hY_mean : ∫ ω, Y ω ∂μ = 0)
    (hY_sq : ∫ ω, (Y ω) ^ 2 ∂μ ≤ V0)
    (t : ℝ) (ht : 0 < t)
    (q : ℝ) (hq_def : q = t ^ 2 / V0) (hq_pos : 0 < q)
    (hq_le : q ≤ (1 : ℝ) / 36)
    (eta : ℝ) (heta_nonneg : 0 ≤ eta)
    (heta_le : eta ≤ q / ((10 : ℝ) ^ 8))
    (A0 : ℝ) (hA0_pos : 0 < A0)
    (hA0_le : A0 ≤ (1 : ℝ) / 192)
    (tau : ℝ) (htau : tau = 8 * eta + 96 * A0 * q)
    (p : ℝ) (hp : p = (3 / 2 : ℝ) * tau)
    (ell : ℝ) (hell : ell = 2 * Real.sqrt (V0 / tau))
    (v : ℝ) (hv_lower : -ell ≤ v)
    (hv_ge : p ≤ μ.real {ω | v ≤ Y ω})
    (hv_gt : μ.real {ω | v < Y ω} ≤ p),
    let X : Ω → ℝ := fun ω => truncateAB (-ell) v (Y ω)
    let mX : ℝ := ∫ ω, X ω ∂μ
    let D : ℝ := ∫ ω, max (Y ω - v) 0 ∂μ
    let D_low : ℝ := ∫ ω, max (-ell - Y ω) 0 ∂μ
    let b : ℝ := D / t
    let theta : ℝ := if 0 ≤ v then 1 else 1 - 2 * p
    let M0 : ℝ := (101 / 100 : ℝ) * ell
    let W : Ω → ℝ := fun ω => -X ω + mX
    let s : ℝ := 1 - b
    let delta1 : ℝ := 6 * eta / Real.sqrt (tau * q)
    let s0 : ℝ := s - delta1
    (mX = -D + D_low) ∧
    (0 ≤ D_low ∧ D_low ≤ Real.sqrt (V0 * tau) / 2 ∧
      Real.sqrt (V0 * tau) / 2 = tau * ell / 4) ∧
    (0 ≤ D ∧ 0 ≤ b ∧
      b ≤ Real.sqrt ((3 / 2 : ℝ) * (tau / q)) / (1 - p) ∧
      Real.sqrt ((3 / 2 : ℝ) * (tau / q)) / (1 - p) < (89 / 100 : ℝ)) ∧
    ((∫ ω, (X ω - mX) ^ 2 ∂μ ≤ ∫ ω, (X ω) ^ 2 ∂μ) ∧
      (∫ ω, (X ω) ^ 2 ∂μ ≤ V0 - theta * D ^ 2 / p)) ∧
    (∀ᵐ ω ∂μ, |W ω| ≤ M0) ∧
    (0 ≤ delta1 ∧ delta1 < (11 : ℝ) / 50000 ∧ 0 < s0) := by
  /- @proof-region region.target-node.session.f8786964da7436cc begin -/
  intro Ω _ μ _ Y hY_meas hY_L2 V0 hV0 hY_mean hY_sq t ht q hq_def hq_pos hq_le
    eta heta_nonneg heta_le A0 hA0_pos hA0_le tau htau p hp ell hell v hv_lower hv_ge hv_gt
  dsimp only
  have hYint : Integrable Y μ := hY_L2.integrable (by norm_num)
  have hY2int : Integrable (fun ω => (Y ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hY_meas.aestronglyMeasurable).mp hY_L2
  have hpt : ∀ y : ℝ, truncateAB (-ell) v y = y - max (y - v) 0 + max (-ell - y) 0 := by
    intro y
    unfold truncateAB
    by_cases h1 : y ≤ -ell
    · have h2 : y ≤ v := le_trans h1 hv_lower
      rw [if_pos h1, max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · by_cases h2 : y ≤ v
      · rw [if_neg h1, if_pos h2, max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [if_neg h1, if_neg h2, max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
  have hU_int : Integrable (fun ω => max (Y ω - v) 0) μ := by
    have h : Integrable (fun ω => Y ω - v) μ := hYint.sub (integrable_const v)
    have h' : Integrable (fun ω => ((Y ω - v) + |Y ω - v|) / 2) μ := (h.add h.abs).div_const 2
    refine h'.congr ?_
    filter_upwards with ω
    rcases le_total (Y ω - v) 0 with hc | hc
    · rw [max_eq_right hc, abs_of_nonpos hc]; ring
    · rw [max_eq_left hc, abs_of_nonneg hc]; ring
  have hL_int : Integrable (fun ω => max (-ell - Y ω) 0) μ := by
    have h : Integrable (fun ω => -ell - Y ω) μ := (integrable_const (-ell)).sub hYint
    have h' : Integrable (fun ω => ((-ell - Y ω) + |-ell - Y ω|) / 2) μ := (h.add h.abs).div_const 2
    refine h'.congr ?_
    filter_upwards with ω
    rcases le_total (-ell - Y ω) 0 with hc | hc
    · rw [max_eq_right hc, abs_of_nonpos hc]; ring
    · rw [max_eq_left hc, abs_of_nonneg hc]; ring
  have hX_int : Integrable (fun ω => truncateAB (-ell) v (Y ω)) μ := by
    have hcomb : Integrable (fun ω => Y ω - max (Y ω - v) 0 + max (-ell - Y ω) 0) μ :=
      (hYint.sub hU_int).add hL_int
    refine hcomb.congr ?_
    filter_upwards with ω
    exact (hpt (Y ω)).symm
  have hmean : (∫ ω, truncateAB (-ell) v (Y ω) ∂μ)
      = -(∫ ω, max (Y ω - v) 0 ∂μ) + (∫ ω, max (-ell - Y ω) 0 ∂μ) := by
    have hcongr : (∫ ω, truncateAB (-ell) v (Y ω) ∂μ)
        = ∫ ω, (Y ω - max (Y ω - v) 0 + max (-ell - Y ω) 0) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (fun ω => hpt (Y ω)))
    have hadd : (∫ ω, (Y ω - max (Y ω - v) 0 + max (-ell - Y ω) 0) ∂μ)
        = (∫ ω, (Y ω - max (Y ω - v) 0) ∂μ) + (∫ ω, max (-ell - Y ω) 0 ∂μ) :=
      integral_add (hYint.sub hU_int) hL_int
    have hsub : (∫ ω, (Y ω - max (Y ω - v) 0) ∂μ)
        = (∫ ω, Y ω ∂μ) - (∫ ω, max (Y ω - v) 0 ∂μ) :=
      integral_sub hYint hU_int
    rw [hcongr, hadd, hsub, hY_mean]
    ring
  have htau_pos : 0 < tau := by
    rw [htau]
    have h96 : 0 < 96 * A0 * q := by positivity
    linarith
  have hell_pos : 0 < ell := by
    rw [hell]
    have : 0 < V0 / tau := div_pos hV0 htau_pos
    positivity
  have hconj2 : 0 ≤ (∫ ω, max (-ell - Y ω) 0 ∂μ) ∧
      (∫ ω, max (-ell - Y ω) 0 ∂μ) ≤ Real.sqrt (V0 * tau) / 2 ∧
      Real.sqrt (V0 * tau) / 2 = tau * ell / 4 := by
    refine ⟨?_, ?_, ?_⟩
    · exact integral_nonneg (f := fun ω => max (-ell - Y ω) 0)
        (fun ω => le_max_right (-ell - Y ω) 0)
    · have hpt : ∀ ω, max (-ell - Y ω) 0 ≤ (Y ω) ^ 2 / ell := by
        intro ω
        have hle : -ell - Y ω ≤ (Y ω) ^ 2 / ell := by
          rw [le_div_iff₀ hell_pos]
          nlinarith [sq_nonneg (Y ω + ell / 2), sq_nonneg ell, hell_pos]
        exact max_le hle (div_nonneg (sq_nonneg (Y ω)) (le_of_lt hell_pos))
      have hInt_le : Integrable (fun ω => (Y ω) ^ 2 / ell) μ := hY2int.div_const ell
      have hDl_le : (∫ ω, max (-ell - Y ω) 0 ∂μ) ≤ ∫ ω, (Y ω) ^ 2 / ell ∂μ :=
        integral_mono_ae hL_int hInt_le (Filter.Eventually.of_forall hpt)
      have hval : (∫ ω, (Y ω) ^ 2 / ell ∂μ) = (∫ ω, (Y ω) ^ 2 ∂μ) / ell := by
        rw [integral_div]
      have h2 : V0 / ell = Real.sqrt (V0 * tau) / 2 := by
        have hmul : Real.sqrt (V0 / tau) * Real.sqrt (V0 * tau) = V0 := by
          rw [← Real.sqrt_mul (le_of_lt (div_pos hV0 htau_pos))]
          have hsq : (V0 / tau) * (V0 * tau) = V0 ^ 2 := by
            field_simp
          rw [hsq, Real.sqrt_sq (le_of_lt hV0)]
        have hell_sqrt : ell * Real.sqrt (V0 * tau) = 2 * V0 := by
          rw [hell, mul_assoc, hmul]
        rw [div_eq_div_iff (ne_of_gt hell_pos) (by norm_num : (2 : ℝ) ≠ 0)]
        rw [mul_comm (Real.sqrt (V0 * tau)) ell]
        linarith [hell_sqrt]
      have hbound : (∫ ω, (Y ω) ^ 2 / ell ∂μ) ≤ Real.sqrt (V0 * tau) / 2 := by
        rw [hval, ← h2]
        exact div_le_div_of_nonneg_right hY_sq (le_of_lt hell_pos)
      exact le_trans hDl_le hbound
    · rw [hell]
      have hsqrt : tau * Real.sqrt (V0 / tau) = Real.sqrt (V0 * tau) := by
        rw [mul_comm V0 tau]
        have hstep : Real.sqrt (tau ^ 2 * (V0 / tau)) = tau * Real.sqrt (V0 / tau) := by
          rw [Real.sqrt_mul (sq_nonneg tau), Real.sqrt_sq (le_of_lt htau_pos)]
        rw [← hstep]
        congr 1
        field_simp
      rw [← hsqrt]
      ring
  have hconj3 : 0 ≤ (∫ ω, max (Y ω - v) 0 ∂μ) ∧
      0 ≤ (∫ ω, max (Y ω - v) 0 ∂μ) / t ∧
      (∫ ω, max (Y ω - v) 0 ∂μ) / t ≤ Real.sqrt ((3 / 2 : ℝ) * (tau / q)) / (1 - p) ∧
      Real.sqrt ((3 / 2 : ℝ) * (tau / q)) / (1 - p) < (89 / 100 : ℝ) := by
    have hD_nonneg : 0 ≤ ∫ ω, max (Y ω - v) 0 ∂μ :=
      integral_nonneg (f := fun ω => max (Y ω - v) 0) (fun ω => le_max_right (Y ω - v) 0)
    refine ⟨hD_nonneg, ?_, ?_, ?_⟩
    · exact div_nonneg hD_nonneg (le_of_lt ht)
    · -- b ≤ √((3/2)(τ/q))/(1-p)
      have hp_pos : 0 < p := by rw [hp]; linarith [htau_pos]
      have hτq_le : tau / q ≤ 501 / 1000 := by
        rw [htau, add_div]
        have h1 : 96 * A0 * q / q = 96 * A0 := by field_simp
        rw [h1]
        have h2 : 8 * eta / q ≤ 8 * (1 / 10 ^ 8) := by
          have hd : eta / q ≤ 1 / 10 ^ 8 := by
            rw [div_le_iff₀ hq_pos]
            calc eta ≤ q / 10 ^ 8 := heta_le
              _ = (1 / 10 ^ 8) * q := by ring
          rw [mul_div_assoc]; nlinarith [hd]
        have hA0' : 96 * A0 ≤ 1 / 2 := by nlinarith [hA0_le]
        linarith [h2, hA0']
      have hp_le : p ≤ 21 / 1000 := by
        rw [hp]
        have hprod : (tau / q) * q ≤ (501 / 1000) * (1 / 36) :=
          mul_le_mul hτq_le hq_le (le_of_lt hq_pos) (by norm_num)
        have heq : (3 / 2 : ℝ) * tau = (3 / 2) * ((tau / q) * q) := by
          have h : (tau / q) * q = tau := by field_simp
          rw [h]
        rw [heq]; nlinarith [hprod]
      have h1p_pos : 0 < 1 - p := by linarith [hp_le]
      have ht_sq : t ^ 2 = q * V0 := by rw [hq_def]; field_simp
      have ht_eq : t = Real.sqrt (q * V0) := by
        rw [← ht_sq]; exact (Real.sqrt_sq (le_of_lt ht)).symm
      have hY2_ind : ∀ (B : Set Ω), MeasurableSet B →
          Integrable (fun ω => (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω) μ := by
        intro B hB
        have heq : (fun ω => (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
            = B.indicator (fun ω => (Y ω) ^ 2) := by
          funext ω; by_cases h : ω ∈ B
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
        rw [heq]; exact hY2int.indicator hB
      have hind1 : ∀ (B : Set Ω), MeasurableSet B →
          Integrable (B.indicator (fun _ => (1 : ℝ))) μ := by
        intro B hB; exact (integrable_const (1 : ℝ)).indicator hB
      have hDbound : (∫ ω, max (Y ω - v) 0 ∂μ) ≤ Real.sqrt (p * V0) / (1 - p) := by
        by_cases hv0 : 0 ≤ v
        · -- v ≥ 0
          set B : Set Ω := {ω | v < Y ω} with hBdef
          have hBm : MeasurableSet B := hY_meas measurableSet_Ioi
          have hμB : μ.real B ≤ p := hv_gt
          set lam := Real.sqrt (V0 / p) with hlamdef
          have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hV0 hp_pos)
          have hpt : ∀ ω, max (Y ω - v) 0
              ≤ (1 / (2 * lam)) * ((Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
                + (lam / 2) * B.indicator (fun _ => (1 : ℝ)) ω := by
            intro ω
            by_cases h : ω ∈ B
            · have hyv : v < Y ω := h
              have h1 : max (Y ω - v) 0 ≤ Y ω := by rw [max_eq_left (by linarith)]; linarith [hv0]
              have h2 : Y ω ≤ (1 / (2 * lam)) * (Y ω) ^ 2 + lam / 2 := by
                rw [← sub_nonneg]
                have heq : (1 / (2 * lam)) * (Y ω) ^ 2 + lam / 2 - Y ω
                    = (Y ω - lam) ^ 2 / (2 * lam) := by field_simp; ring
                rw [heq]; exact div_nonneg (sq_nonneg _) (by positivity)
              rw [Set.indicator_of_mem h, mul_one, mul_one]
              linarith [h1, h2]
            · have hle : Y ω ≤ v := not_lt.mp h
              rw [Set.indicator_of_notMem h]
              rw [max_eq_right (by linarith : Y ω - v ≤ 0)]
              simp
          have hInt_rhs : Integrable (fun ω => (1 / (2 * lam)) * ((Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
              + (lam / 2) * B.indicator (fun _ => (1 : ℝ)) ω) μ :=
            ((hY2_ind B hBm).const_mul (1 / (2 * lam))).add ((hind1 B hBm).const_mul (lam / 2))
          have hmono := integral_mono_ae hU_int hInt_rhs (Filter.Eventually.of_forall hpt)
          have hRHS : (∫ ω, ((1 / (2 * lam)) * ((Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
              + (lam / 2) * B.indicator (fun _ => (1 : ℝ)) ω) ∂μ)
              = (1 / (2 * lam)) * (∫ ω, (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω ∂μ)
                + (lam / 2) * μ.real B := by
            rw [integral_add ((hY2_ind B hBm).const_mul (1 / (2 * lam))) ((hind1 B hBm).const_mul (lam / 2))]
            congr 1
            · rw [integral_const_mul]
            · rw [integral_const_mul]
              congr 1
              rw [integral_indicator hBm]
              exact setIntegral_one_eq_measureReal
          rw [hRHS] at hmono
          have hI2_le : (∫ ω, (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω ∂μ) ≤ V0 := by
            have heq : (fun ω => (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
                = B.indicator (fun ω => (Y ω) ^ 2) := by
              funext ω; by_cases h : ω ∈ B
              · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
              · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
            rw [heq]
            have hle := integral_mono_ae (hY2int.indicator hBm) hY2int
              (Filter.Eventually.of_forall (fun ω => by
                by_cases h : ω ∈ B
                · rw [Set.indicator_of_mem h]
                · rw [Set.indicator_of_notMem h]; exact sq_nonneg _))
            exact le_trans hle hY_sq
          have hA : V0 / lam = Real.sqrt (p * V0) := by
            have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
            have hkey : lam * Real.sqrt (p * V0) = V0 := by
              rw [hlamdef, ← Real.sqrt_mul (le_of_lt (div_pos hV0 hp_pos))]
              have hsq : (V0 / p) * (p * V0) = V0 ^ 2 := by field_simp
              rw [hsq, Real.sqrt_sq (le_of_lt hV0)]
            rw [div_eq_iff hlam_ne, mul_comm (Real.sqrt (p * V0)) lam]
            exact hkey.symm
          have hBp : lam * p = Real.sqrt (p * V0) := by
            rw [hlamdef]
            have hsq : p * V0 = p ^ 2 * (V0 / p) := by field_simp
            rw [hsq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq (le_of_lt hp_pos)]
            ring
          have hcalc : (1 / (2 * lam)) * V0 + (lam / 2) * p = Real.sqrt (p * V0) := by
            have h1 : (1 / (2 * lam)) * V0 = (1 / 2) * (V0 / lam) := by field_simp
            have h2 : (lam / 2) * p = (1 / 2) * (lam * p) := by ring
            rw [h1, h2, hA, hBp]; ring
          have hcv0 : (∫ ω, max (Y ω - v) 0 ∂μ) ≤ Real.sqrt (p * V0) := by
            have h2 := mul_le_mul_of_nonneg_left hI2_le (by positivity : (0 : ℝ) ≤ 1 / (2 * lam))
            have h3 := mul_le_mul_of_nonneg_left hμB (by positivity : (0 : ℝ) ≤ lam / 2)
            linarith [hmono, h2, h3, hcalc]
          calc (∫ ω, max (Y ω - v) 0 ∂μ) ≤ Real.sqrt (p * V0) := hcv0
            _ ≤ Real.sqrt (p * V0) / (1 - p) := by
                rw [le_div_iff₀ h1p_pos]; nlinarith [Real.sqrt_nonneg (p * V0), hp_pos]
        · -- v < 0
          have hvneg : v < 0 := not_le.mp hv0
          set B : Set Ω := {ω | v < Y ω} with hBdef
          have hBm : MeasurableSet B := hY_meas measurableSet_Ioi
          have hBcm : MeasurableSet Bᶜ := hBm.compl
          have hq_le : μ.real B ≤ p := hv_gt
          have hint1 : ∀ (C : Set Ω), MeasurableSet C →
              (∫ ω, C.indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real C := by
            intro C hC; rw [integral_indicator hC]; exact setIntegral_one_eq_measureReal
          have hY_ind : ∀ (C : Set Ω), MeasurableSet C →
              Integrable (fun ω => Y ω * C.indicator (fun _ => (1 : ℝ)) ω) μ := by
            intro C hC
            have heq : (fun ω => Y ω * C.indicator (fun _ => (1 : ℝ)) ω) = C.indicator Y := by
              funext ω; by_cases h : ω ∈ C
              · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
              · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
            rw [heq]; exact hYint.indicator hC
          set NA : ℝ := ∫ ω, (-Y ω) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ with hNA
          have hNA_int : Integrable (fun ω => (-Y ω) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω) μ := by
            have heq : (fun ω => (-Y ω) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω)
                = fun ω => -(Y ω * Bᶜ.indicator (fun _ => (1 : ℝ)) ω) := by funext ω; ring
            rw [heq]; exact (hY_ind Bᶜ hBcm).neg
          have hIBc : (∫ ω, (-Y ω) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ)
              = -(∫ ω, Y ω * Bᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ) := by
            rw [← integral_neg]
            congr 1; funext ω; ring
          have hsplit : (∫ ω, Y ω ∂μ)
              = (∫ ω, Y ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ)
                + (∫ ω, Y ω * Bᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ) := by
            rw [← integral_add (hY_ind B hBm) (hY_ind Bᶜ hBcm)]
            congr 1; funext ω; by_cases h : ω ∈ B
            · rw [Set.indicator_of_mem h, mul_one, Set.indicator_of_notMem (by simp [h]), mul_zero]; ring
            · rw [Set.indicator_of_notMem h, mul_zero, Set.indicator_of_mem (by simp [h]), mul_one]; ring
          have hNA_eq : NA = ∫ ω, Y ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
            rw [hNA, hIBc]
            have hz : (∫ ω, Y ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ)
                + (∫ ω, Y ω * Bᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ) = 0 := by
              rw [← hsplit]; exact hY_mean
            linarith [hz]
          have hD_IB : (∫ ω, max (Y ω - v) 0 ∂μ)
              = NA + (-v) * μ.real B := by
            have hpt : (fun ω => max (Y ω - v) 0)
                = fun ω => Y ω * B.indicator (fun _ => (1 : ℝ)) ω + (-v) * B.indicator (fun _ => (1 : ℝ)) ω := by
              funext ω; by_cases h : ω ∈ B
              · have hyv : v < Y ω := h
                rw [Set.indicator_of_mem h, mul_one, mul_one, max_eq_left (by linarith)]; ring
              · have hle : Y ω ≤ v := not_lt.mp h
                rw [Set.indicator_of_notMem h, mul_zero, mul_zero, max_eq_right (by linarith)]; ring
            rw [hpt, integral_add (hY_ind B hBm) ((hind1 B hBm).const_mul (-v)), integral_const_mul]
            rw [hint1 B hBm, ← hNA_eq]
          have hNA_ineq : (-v) * (1 - μ.real B) ≤ NA := by
            have hmono := integral_mono_ae ((hind1 Bᶜ hBcm).const_mul (-v)) hNA_int
              (Filter.Eventually.of_forall (fun ω => by
                change -v * Bᶜ.indicator (fun _ => (1 : ℝ)) ω ≤ (-Y ω) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω
                by_cases h : ω ∈ Bᶜ
                · rw [Set.indicator_of_mem h, mul_one, mul_one]
                  have hy : Y ω ≤ v := by
                    rw [Set.mem_compl_iff, hBdef] at h; exact not_lt.mp h
                  linarith
                · simp [Set.indicator_of_notMem h]))
            have hL : (∫ ω, (-v) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ) = (-v) * (1 - μ.real B) := by
              rw [integral_const_mul, hint1 Bᶜ hBcm, measureReal_compl hBm, measureReal_univ_eq_one]
            rw [hL] at hmono
            exact hmono
          have hNA_le : NA ≤ Real.sqrt (p * V0) := by
            rw [hNA_eq]
            set lam := Real.sqrt (V0 / p) with hlamdef
            have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hV0 hp_pos)
            have hpt : ∀ ω, Y ω * B.indicator (fun _ => (1 : ℝ)) ω
                ≤ (1 / (2 * lam)) * ((Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
                  + (lam / 2) * B.indicator (fun _ => (1 : ℝ)) ω := by
              intro ω
              by_cases h : ω ∈ B
              · have h2 : Y ω ≤ (1 / (2 * lam)) * (Y ω) ^ 2 + lam / 2 := by
                  rw [← sub_nonneg]
                  have heq : (1 / (2 * lam)) * (Y ω) ^ 2 + lam / 2 - Y ω
                      = (Y ω - lam) ^ 2 / (2 * lam) := by field_simp; ring
                  rw [heq]; exact div_nonneg (sq_nonneg _) (by positivity)
                rw [Set.indicator_of_mem h, mul_one, mul_one]; linarith [h2]
              · rw [Set.indicator_of_notMem h, mul_zero, mul_zero]; simp
            have hInt_rhs : Integrable (fun ω => (1 / (2 * lam)) * ((Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
                + (lam / 2) * B.indicator (fun _ => (1 : ℝ)) ω) μ :=
              ((hY2_ind B hBm).const_mul (1 / (2 * lam))).add ((hind1 B hBm).const_mul (lam / 2))
            have hmono := integral_mono_ae (hY_ind B hBm) hInt_rhs (Filter.Eventually.of_forall hpt)
            have hRHS : (∫ ω, ((1 / (2 * lam)) * ((Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω)
                + (lam / 2) * B.indicator (fun _ => (1 : ℝ)) ω) ∂μ)
                = (1 / (2 * lam)) * (∫ ω, (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω ∂μ)
                  + (lam / 2) * μ.real B := by
              rw [integral_add ((hY2_ind B hBm).const_mul (1 / (2 * lam))) ((hind1 B hBm).const_mul (lam / 2))]
              congr 1
              · rw [integral_const_mul]
              · rw [integral_const_mul, hint1 B hBm]
            rw [hRHS] at hmono
            have hI2_le : (∫ ω, (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω ∂μ) ≤ V0 := by
              have heq : (fun ω => (Y ω) ^ 2 * B.indicator (fun _ => (1 : ℝ)) ω) = B.indicator (fun ω => (Y ω) ^ 2) := by
                funext ω; by_cases h : ω ∈ B
                · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
                · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
              rw [heq]
              have hle := integral_mono_ae (hY2int.indicator hBm) hY2int
                (Filter.Eventually.of_forall (fun ω => by
                  by_cases h : ω ∈ B
                  · rw [Set.indicator_of_mem h]
                  · rw [Set.indicator_of_notMem h]; exact sq_nonneg _))
              exact le_trans hle hY_sq
            have hAlam : V0 / lam = Real.sqrt (p * V0) := by
              have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
              have hkey : lam * Real.sqrt (p * V0) = V0 := by
                rw [hlamdef, ← Real.sqrt_mul (le_of_lt (div_pos hV0 hp_pos))]
                have hsq : (V0 / p) * (p * V0) = V0 ^ 2 := by field_simp
                rw [hsq, Real.sqrt_sq (le_of_lt hV0)]
              rw [div_eq_iff hlam_ne, mul_comm (Real.sqrt (p * V0)) lam]
              exact hkey.symm
            have hBlp : lam * p = Real.sqrt (p * V0) := by
              rw [hlamdef]
              have hsq : p * V0 = p ^ 2 * (V0 / p) := by field_simp
              rw [hsq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq (le_of_lt hp_pos)]
              ring
            have hcalc : (1 / (2 * lam)) * V0 + (lam / 2) * p = Real.sqrt (p * V0) := by
              have h1 : (1 / (2 * lam)) * V0 = (1 / 2) * (V0 / lam) := by field_simp
              have h2 : (lam / 2) * p = (1 / 2) * (lam * p) := by ring
              rw [h1, h2, hAlam, hBlp]; ring
            have h2 := mul_le_mul_of_nonneg_left hI2_le (by positivity : (0 : ℝ) ≤ 1 / (2 * lam))
            have h3 := mul_le_mul_of_nonneg_left hq_le (by positivity : (0 : ℝ) ≤ lam / 2)
            linarith [hmono, h2, h3, hcalc]
          have hNA_nonneg : 0 ≤ NA := by
            rw [hNA]
            refine integral_nonneg (f := fun ω => (-Y ω) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω) (fun ω => ?_)
            change (0 : ℝ) ≤ (-Y ω) * Bᶜ.indicator (fun _ => (1 : ℝ)) ω
            by_cases h : ω ∈ Bᶜ
            · rw [Set.indicator_of_mem h, mul_one]
              have hy : Y ω ≤ v := by rw [Set.mem_compl_iff, hBdef] at h; exact not_lt.mp h
              linarith [hvneg]
            · simp [Set.indicator_of_notMem h]
          have hq1 : 1 - p ≤ 1 - μ.real B := by linarith [hq_le]
          have h1q_pos : 0 < 1 - μ.real B := by linarith [hq_le, hp_le]
          have hstep1 : (-v) ≤ NA / (1 - μ.real B) := by
            rw [le_div_iff₀ h1q_pos]; linarith [hNA_ineq]
          have hD_le_NA : (∫ ω, max (Y ω - v) 0 ∂μ) ≤ NA / (1 - μ.real B) := by
            have hkey : NA / (1 - μ.real B) - (NA + (-v) * μ.real B)
                = μ.real B * (NA / (1 - μ.real B) - (-v)) := by
              field_simp; ring
            have hnn : 0 ≤ μ.real B * (NA / (1 - μ.real B) - (-v)) :=
              mul_nonneg measureReal_nonneg (by linarith [hstep1])
            rw [hD_IB]; linarith [hkey, hnn]
          have hle2 : NA / (1 - μ.real B) ≤ NA / (1 - p) := by
            have hinv : (1 - μ.real B)⁻¹ ≤ (1 - p)⁻¹ := by
              rw [← one_div, ← one_div]
              exact one_div_le_one_div_of_le h1p_pos hq1
            calc NA / (1 - μ.real B) = NA * (1 - μ.real B)⁻¹ := by rw [div_eq_mul_inv]
              _ ≤ NA * (1 - p)⁻¹ := mul_le_mul_of_nonneg_left hinv hNA_nonneg
              _ = NA / (1 - p) := by rw [div_eq_mul_inv]
          have hle3 : NA / (1 - p) ≤ Real.sqrt (p * V0) / (1 - p) :=
            div_le_div_of_nonneg_right hNA_le (le_of_lt h1p_pos)
          exact le_trans (le_trans hD_le_NA hle2) hle3
      have hratio : Real.sqrt (p * V0) / t = Real.sqrt (p / q) := by
        rw [ht_eq, ← Real.sqrt_div (le_of_lt (mul_pos hp_pos hV0))]
        congr 1
        field_simp
      have hpq : p / q = (3 / 2 : ℝ) * (tau / q) := by rw [hp, mul_div_assoc]
      have hfinal : (Real.sqrt (p * V0) / (1 - p)) / t
          = Real.sqrt ((3 / 2 : ℝ) * (tau / q)) / (1 - p) := by
        rw [div_div, mul_comm (1 - p) t, ← div_div, hratio, hpq]
      calc (∫ ω, max (Y ω - v) 0 ∂μ) / t
          ≤ (Real.sqrt (p * V0) / (1 - p)) / t := div_le_div_of_nonneg_right hDbound (le_of_lt ht)
        _ = Real.sqrt ((3 / 2 : ℝ) * (tau / q)) / (1 - p) := hfinal
    · have heta_div : eta / q ≤ 1 / 10 ^ 8 := by
        rw [div_le_iff₀ hq_pos]
        calc eta ≤ q / 10 ^ 8 := heta_le
          _ = (1 / 10 ^ 8) * q := by ring
      have hτq_le : tau / q ≤ 501 / 1000 := by
        rw [htau, add_div]
        have h1 : 96 * A0 * q / q = 96 * A0 := by field_simp
        rw [h1]
        have h2 : 8 * eta / q ≤ 8 * (1 / 10 ^ 8) := by
          rw [mul_div_assoc]; nlinarith [heta_div]
        have hA0' : 96 * A0 ≤ 1 / 2 := by nlinarith [hA0_le]
        linarith [h2, hA0']
      have hp_le : p ≤ 21 / 1000 := by
        rw [hp]
        have hprod : (tau / q) * q ≤ (501 / 1000) * (1 / 36) :=
          mul_le_mul hτq_le hq_le (le_of_lt hq_pos) (by norm_num)
        have hqne : q ≠ 0 := ne_of_gt hq_pos
        have heq : (3 / 2 : ℝ) * tau = (3 / 2) * ((tau / q) * q) := by
          have h : (tau / q) * q = tau := by field_simp
          rw [h]
        rw [heq]
        nlinarith [hprod]
      have h1mp : (979 / 1000 : ℝ) ≤ 1 - p := by linarith [hp_le]
      have h1p_pos : 0 < 1 - p := by linarith [hp_le]
      have hr_le : (3 / 2 : ℝ) * (tau / q) ≤ 7515 / 10000 := by nlinarith [hτq_le]
      have hsqrt_le : Real.sqrt ((3 / 2 : ℝ) * (tau / q)) ≤ 867 / 1000 := by
        have hsq : (867 / 1000 : ℝ) ^ 2 = 751689 / 1000000 := by norm_num
        have hle : (3 / 2 : ℝ) * (tau / q) ≤ (867 / 1000) ^ 2 := by
          rw [hsq]; nlinarith [hr_le]
        calc Real.sqrt ((3 / 2 : ℝ) * (tau / q)) ≤ Real.sqrt ((867 / 1000) ^ 2) :=
              Real.sqrt_le_sqrt hle
          _ = 867 / 1000 := Real.sqrt_sq (by norm_num)
      have hA : Real.sqrt ((3 / 2 : ℝ) * (tau / q)) / (1 - p) ≤ (867 / 1000) / (1 - p) :=
        div_le_div_of_nonneg_right hsqrt_le (le_of_lt h1p_pos)
      have hB : (867 / 1000 : ℝ) / (1 - p) ≤ (867 / 1000) / (979 / 1000) := by
        rw [div_le_iff₀ h1p_pos]
        have hsimp : ((867 / 1000 : ℝ) / (979 / 1000)) = 867 / 979 := by norm_num
        rw [hsimp]
        nlinarith [h1mp, (by norm_num : (0 : ℝ) < 867 / 979)]
      have hC : (867 / 1000 : ℝ) / (979 / 1000) < 89 / 100 := by norm_num
      linarith [hA, hB, hC]
  have hconj4 : ((∫ ω, (truncateAB (-ell) v (Y ω)
        - (∫ ω, truncateAB (-ell) v (Y ω) ∂μ)) ^ 2 ∂μ
        ≤ ∫ ω, (truncateAB (-ell) v (Y ω)) ^ 2 ∂μ) ∧
      (∫ ω, (truncateAB (-ell) v (Y ω)) ^ 2 ∂μ
        ≤ V0 - (if 0 ≤ v then (1 : ℝ) else 1 - 2 * p)
          * (∫ ω, max (Y ω - v) 0 ∂μ) ^ 2 / p)) := by
    have hp_pos : 0 < p := by rw [hp]; linarith [htau_pos]
    have hXbridge : ∀ ω, min v (max (-ell) (Y ω)) = truncateAB (-ell) v (Y ω) := by
      intro ω
      unfold truncateAB
      by_cases h1 : Y ω ≤ -ell
      · rw [if_pos h1, max_eq_left h1, min_eq_right hv_lower]
      · have hle : -ell ≤ Y ω := le_of_lt (not_le.mp h1)
        by_cases h2 : Y ω ≤ v
        · rw [if_neg h1, if_pos h2, max_eq_right hle, min_eq_right h2]
        · rw [if_neg h1, if_neg h2, max_eq_right hle, min_eq_left (le_of_lt (not_le.mp h2))]
    have hchild := truncated_variable_second_moment_bound_0fb0e0fc μ inferInstance Y hY_meas hY_L2
      V0 hV0 hY_mean hY_sq p hp_pos ell (le_of_lt hell_pos) v hv_lower hv_gt
    simp only [hXbridge] at hchild
    exact hchild
  refine ⟨hmean, hconj2, hconj3, hconj4, ?_, ?_⟩
  · -- conjunct (v): almost-sure bound on W
    have hXb : ∀ y : ℝ, -ell ≤ truncateAB (-ell) v y ∧ truncateAB (-ell) v y ≤ v := by
      intro y
      unfold truncateAB
      by_cases h1 : y ≤ -ell
      · rw [if_pos h1]; exact ⟨le_refl _, hv_lower⟩
      · have hyle : -ell ≤ y := le_of_lt (not_le.mp h1)
        by_cases h2 : y ≤ v
        · rw [if_neg h1, if_pos h2]; exact ⟨hyle, h2⟩
        · rw [if_neg h1, if_neg h2]; exact ⟨hv_lower, le_refl _⟩
    have ht2 : t ^ 2 = q * V0 := by
      rw [hq_def]; field_simp
    have hell2 : ell ^ 2 = 4 * V0 / tau := by
      rw [hell, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hV0 htau_pos))]
      ring
    have htauq_pos : 0 < tau * q := mul_pos htau_pos hq_pos
    have ht_ell : t / ell = Real.sqrt (tau * q) / 2 := by
      have hLHS : (t / ell) ^ 2 = tau * q / 4 := by
        rw [div_pow, ht2, hell2]
        field_simp
      have hRHS : (Real.sqrt (tau * q) / 2) ^ 2 = tau * q / 4 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt htauq_pos)]
        norm_num
      have hsq_eq : (t / ell) ^ 2 = (Real.sqrt (tau * q) / 2) ^ 2 := by
        rw [hLHS, hRHS]
      have h1 : 0 ≤ t / ell := div_nonneg (le_of_lt ht) (le_of_lt hell_pos)
      have h2 : 0 ≤ Real.sqrt (tau * q) / 2 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
      have h := congrArg Real.sqrt hsq_eq
      rwa [Real.sqrt_sq h1, Real.sqrt_sq h2] at h
    have htau_lt : tau < 1 / 25 := by
      rw [htau]
      have hA0' : 96 * A0 ≤ 1 / 2 := by linarith [hA0_le]
      have h2 : 96 * A0 * q ≤ (1 / 2) * q := mul_le_mul_of_nonneg_right hA0' (le_of_lt hq_pos)
      have hqm : q / 10 ^ 8 ≤ q / 16 := by
        have h1e8 : (0 : ℝ) < 10 ^ 8 := by norm_num
        have h16le : (16 : ℝ) ≤ 10 ^ 8 := by norm_num
        rw [div_le_iff₀ h1e8]
        have hrw : (q / 16) * 10 ^ 8 = q * (10 ^ 8 / 16) := by ring
        rw [hrw]
        have hcoef : (1 : ℝ) ≤ 10 ^ 8 / 16 := by linarith
        nlinarith [hcoef, hq_pos]
      have heta16 : eta ≤ q / 16 := le_trans heta_le hqm
      have h1 : 8 * eta ≤ (1 / 2) * q := by
        have h := mul_le_mul_of_nonneg_left heta16 (by norm_num : (0 : ℝ) ≤ 8)
        have heq : (8 : ℝ) * (q / 16) = (1 / 2) * q := by ring
        linarith [h, heq]
      have hnum : (1 : ℝ) / 36 < 1 / 25 := by norm_num
      linarith [h1, h2, hq_le, hnum]
    have htq_lt : tau * q < 1 / 900 := by
      have h1 : tau * q < (1 / 25) * q := mul_lt_mul_of_pos_right htau_lt hq_pos
      have h2 : (1 / 25 : ℝ) * q ≤ (1 / 25) * (1 / 36) :=
        mul_le_mul_of_nonneg_left hq_le (by norm_num)
      linarith [h1, h2]
    have hsqrt_lt : Real.sqrt (tau * q) < 1 / 30 := by
      have hnn : 0 ≤ Real.sqrt (tau * q) := Real.sqrt_nonneg _
      have hsq : (Real.sqrt (tau * q)) ^ 2 < (1 / 30 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt htauq_pos)]
        have h : (1 / 30 : ℝ) ^ 2 = 1 / 900 := by norm_num
        rw [h]; exact htq_lt
      have h := sq_lt_sq.mp hsq
      rwa [abs_of_nonneg hnn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 30)] at h
    have ht_ell_lt : t / ell < 1 / 60 := by
      rw [ht_ell]
      have h := div_lt_div_of_pos_right hsqrt_lt (by norm_num : (0 : ℝ) < 2)
      have heq : (1 / 30 : ℝ) / 2 = 1 / 60 := by norm_num
      rwa [heq] at h
    have hb_lt5 : (∫ ω, max (Y ω - v) 0 ∂μ) / t < 89 / 100 :=
      lt_of_le_of_lt hconj3.2.2.1 hconj3.2.2.2
    have hD_le : (∫ ω, max (Y ω - v) 0 ∂μ) ≤ (1 / 50 : ℝ) * ell := by
      have hDt : (∫ ω, max (Y ω - v) 0 ∂μ)
          = ((∫ ω, max (Y ω - v) 0 ∂μ) / t) * t := by field_simp
      rw [hDt]
      have h1 : ((∫ ω, max (Y ω - v) 0 ∂μ) / t) * t < (89 / 100) * t :=
        mul_lt_mul_of_pos_right hb_lt5 ht
      have h2 : (89 / 100 : ℝ) * t < (1 / 50) * ell := by
        have ht_eq : t = (t / ell) * ell := by field_simp
        have ht_lt : (t / ell) * ell < (1 / 60) * ell :=
          mul_lt_mul_of_pos_right ht_ell_lt hell_pos
        have hstep : (89 / 100) * t < (89 / 100) * ((1 / 60) * ell) := by
          rw [ht_eq]; exact mul_lt_mul_of_pos_left ht_lt (by norm_num)
        have hfin : (89 / 100) * ((1 / 60) * ell) < (1 / 50) * ell := by
          have hnum : (89 / 100 : ℝ) * (1 / 60) < 1 / 50 := by norm_num
          nlinarith [hnum, hell_pos]
        linarith [hstep, hfin]
      linarith [h1, h2]
    have hv_le_of_pos : 0 < v → v ≤ (41 / 100 : ℝ) * ell := by
      intro hvgt
      have hp_pos : 0 < p := by rw [hp]; linarith [htau_pos]
      have hincl : {ω : Ω | v ≤ Y ω} ⊆ {ω : Ω | v ^ 2 ≤ (Y ω) ^ 2} := by
        intro ω hω
        have hω' : v ≤ Y ω := hω
        have hYnn : 0 ≤ Y ω := le_trans (le_of_lt hvgt) hω'
        have hsq : v * v ≤ Y ω * Y ω := mul_self_le_mul_self (le_of_lt hvgt) hω'
        simpa only [pow_two] using hsq
      have hmarkov : v ^ 2 * μ.real {ω : Ω | v ^ 2 ≤ (Y ω) ^ 2} ≤ ∫ ω, (Y ω) ^ 2 ∂μ :=
        MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall (fun ω => sq_nonneg (Y ω))) hY2int (v ^ 2)
      have hple : p ≤ μ.real {ω : Ω | v ^ 2 ≤ (Y ω) ^ 2} := by
        have h1 : μ.real {ω : Ω | v ≤ Y ω} ≤ μ.real {ω : Ω | v ^ 2 ≤ (Y ω) ^ 2} :=
          MeasureTheory.measureReal_mono hincl (measure_ne_top _ _)
        linarith [hv_ge, h1]
      have hv2p : v ^ 2 * p ≤ V0 := by
        have h1 : v ^ 2 * p ≤ v ^ 2 * μ.real {ω : Ω | v ^ 2 ≤ (Y ω) ^ 2} :=
          mul_le_mul_of_nonneg_left hple (sq_nonneg v)
        linarith [h1, hmarkov, hY_sq]
      have hv2_le : v ^ 2 ≤ V0 / p := by
        rw [le_div_iff₀ hp_pos]; linarith [hv2p]
      have hv_le_sqrt : v ≤ Real.sqrt (V0 / p) := by
        have h := Real.sqrt_le_sqrt hv2_le
        rwa [Real.sqrt_sq (le_of_lt hvgt)] at h
      have hV0tau_pos : 0 < V0 / tau := div_pos hV0 htau_pos
      have hrhs_nn : 0 ≤ (41 / 100 : ℝ) * ell := by linarith [hell_pos]
      have hkey : V0 / p ≤ ((41 / 100 : ℝ) * ell) ^ 2 := by
        have hVp : V0 / p = (2 / 3) * (V0 / tau) := by rw [hp]; field_simp
        have hsq : ((41 / 100 : ℝ) * ell) ^ 2 = (1681 / 2500) * (V0 / tau) := by
          rw [hell, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hV0tau_pos)]
          ring
        rw [hVp, hsq]
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hV0tau_pos)
        norm_num
      have hsqrt_le : Real.sqrt (V0 / p) ≤ (41 / 100 : ℝ) * ell := by
        calc Real.sqrt (V0 / p) ≤ Real.sqrt (((41 / 100 : ℝ) * ell) ^ 2) :=
              Real.sqrt_le_sqrt hkey
          _ = (41 / 100 : ℝ) * ell := Real.sqrt_sq hrhs_nn
      linarith [hv_le_sqrt, hsqrt_le]
    have hvp_le : max v 0 ≤ (41 / 100 : ℝ) * ell := by
      apply max_le
      · by_cases hvle : v ≤ 0
        · linarith [hell_pos]
        · exact hv_le_of_pos (not_le.mp hvle)
      · linarith [hell_pos]
    have hDl_le : (∫ ω, max (-ell - Y ω) 0 ∂μ) ≤ tau * ell / 4 := by
      rw [← hconj2.2.2]; exact hconj2.2.1
    have hm_le : (∫ ω, truncateAB (-ell) v (Y ω) ∂μ) ≤ (∫ ω, max (-ell - Y ω) 0 ∂μ) := by
      have hDnn : 0 ≤ ∫ ω, max (Y ω - v) 0 ∂μ := hconj3.1
      rw [hmean]; linarith
    have hm_ge : -(∫ ω, max (Y ω - v) 0 ∂μ) ≤ (∫ ω, truncateAB (-ell) v (Y ω) ∂μ) := by
      have hDlnn : 0 ≤ ∫ ω, max (-ell - Y ω) 0 ∂μ := hconj2.1
      rw [hmean]; linarith
    have hmul : tau * ell < (1 / 25 : ℝ) * ell := mul_lt_mul_of_pos_right htau_lt hell_pos
    refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [abs_le]
    constructor
    · have hXle : truncateAB (-ell) v (Y ω) ≤ v := (hXb (Y ω)).2
      have hXle_max : truncateAB (-ell) v (Y ω) ≤ max v 0 := le_trans hXle (le_max_left v 0)
      linarith [hXle_max, hvp_le, hD_le, hm_ge]
    · have hXlo : -ell ≤ truncateAB (-ell) v (Y ω) := (hXb (Y ω)).1
      have h1 : -(truncateAB (-ell) v (Y ω)) ≤ ell := by linarith
      linarith [h1, hm_le, hDl_le, hmul]
  · -- conjunct (vi)
    have htauq_pos : 0 < tau * q := mul_pos htau_pos hq_pos
    have hd1_nonneg : 0 ≤ 6 * eta / Real.sqrt (tau * q) :=
      div_nonneg (mul_nonneg (by norm_num) heta_nonneg) (Real.sqrt_nonneg _)
    have hb_lt : (∫ ω, max (Y ω - v) 0 ∂μ) / t < 89 / 100 :=
      lt_of_le_of_lt hconj3.2.2.1 hconj3.2.2.2
    have hd1_lt : 6 * eta / Real.sqrt (tau * q) < (11 : ℝ) / 50000 := by
      rcases eq_or_lt_of_le heta_nonneg with he0 | hepos
      · rw [← he0]; norm_num
      · have hge : 8 * eta * q ≤ tau * q := by
          rw [htau, add_mul]
          have h96 : 0 ≤ 96 * A0 * q * q := by positivity
          linarith
        have hq_eta : eta / q ≤ 1 / 10 ^ 8 := by
          rw [div_le_iff₀ hq_pos]
          calc eta ≤ q / 10 ^ 8 := heta_le
            _ = (1 / 10 ^ 8) * q := by ring
        have hd1_sq : (6 * eta / Real.sqrt (tau * q)) ^ 2 = 36 * eta ^ 2 / (tau * q) := by
          rw [div_pow, Real.sq_sqrt (le_of_lt htauq_pos)]
          ring
        have hpos8 : 0 < 8 * eta * q := by positivity
        have hle1 : 36 * eta ^ 2 / (tau * q) ≤ 36 * eta ^ 2 / (8 * eta * q) := by
          have hdiff : 36 * eta ^ 2 / (8 * eta * q) - 36 * eta ^ 2 / (tau * q)
              = 36 * eta ^ 2 * (tau * q - 8 * eta * q) / ((8 * eta * q) * (tau * q)) := by
            field_simp
          have hnn : 0 ≤ 36 * eta ^ 2 * (tau * q - 8 * eta * q) / ((8 * eta * q) * (tau * q)) :=
            div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
          linarith
        have heq2 : 36 * eta ^ 2 / (8 * eta * q) = (36 / 8) * (eta / q) := by
          field_simp
        have hd1_sq_lt : (6 * eta / Real.sqrt (tau * q)) ^ 2 < (11 / 50000) ^ 2 := by
          rw [hd1_sq]
          calc 36 * eta ^ 2 / (tau * q) ≤ 36 * eta ^ 2 / (8 * eta * q) := hle1
            _ = (36 / 8) * (eta / q) := heq2
            _ ≤ (36 / 8) * (1 / 10 ^ 8) := mul_le_mul_of_nonneg_left hq_eta (by norm_num)
            _ < (11 / 50000) ^ 2 := by norm_num
        have hsq := sq_lt_sq.mp hd1_sq_lt
        rwa [abs_of_nonneg hd1_nonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 50000)] at hsq
    refine ⟨hd1_nonneg, hd1_lt, ?_⟩
    linarith [hb_lt, hd1_lt]
  /- @proof-region region.target-node.session.f8786964da7436cc end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

