import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3400922419_d27d8261_04a7f62b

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
theorem local_mass_and_kernel_projection_bound_5f032da8 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    let g : ℕ → Fin (p + 1) → ℝ → ℝ → ℝ := fun n i y z =>
      ((y - x) / h n) ^ (i : ℕ) *
        ((if z ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) *
        K ((y - x) / h n);
    ∃ A C : ℝ, ∃ N : ℕ, 0 ≤ A ∧ 0 ≤ C ∧ 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ A * h n ∧
        (∀ (i : Fin (p + 1)) (z : ℝ),
          Integrable (fun y : ℝ => g n i y z) ν) ∧
        (∀ z : ℝ,
          ∑ i : Fin (p + 1), |∫ y : ℝ, g n i y z ∂ν| ^ 2
            ≤ C ^ 2 * (h n) ^ 2) ∧
        (∀ y z : ℝ,
          ∑ i : Fin (p + 1),
            |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2
              ≤ C ^ 2 *
                ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2) := by
  /- @proof-region region.target-node.session.295e41a99dc6a4b6 begin -/
  intro ν _inst p hp x hx_support hF_cont hf_pos h_support_smooth
    K hK_nonneg hK_cont hK_support h hh_pos hh_zero
  dsimp only
  let g : ℕ → Fin (p + 1) → ℝ → ℝ → ℝ := fun n i y z =>
    ((y - x) / h n) ^ (i : ℕ) *
      ((if z ≤ y then (1 : ℝ) else 0) -
        Statlib.StatFoundation.Convergence.populationCDF ν y) *
      K ((y - x) / h n)
  have h_mass : ∃ r0 : ℝ, 0 < r0 ∧ ∃ A0 : ℝ, 0 ≤ A0 ∧
      ∀ r : ℝ, 0 < r → r < r0 →
        (ν (Set.Icc (x - r) (x + r))).toReal ≤ A0 * r := by
    exact cdf_local_mass_linear_bound_d27d8261 ν p hp x hx_support
      h_support_smooth hF_cont
  obtain ⟨r0, hr0_pos, A0, hA0_nonneg, hA0_bound⟩ := h_mass
  have hN_ex : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → h n < r0 := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop, h n < r0 :=
      hh_zero.eventually (Iio_mem_nhds hr0_pos)
    exact Filter.eventually_atTop.mp hev
  obtain ⟨N0, hN0⟩ := hN_ex
  have hK_bound_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |K u| ≤ M := by
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont
    refine ⟨max 0 C₀, le_max_left _ _, ?_⟩
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hu' : |K u| ≤ C₀ := by
        simpa only [Real.norm_eq_abs] using hC₀ u hu
      exact le_trans hu' (le_max_right _ _)
    · have hu_zero : K u = 0 := by
        by_contra hne
        have hmem : u ∈ closure (Function.support K) :=
          subset_closure (by simpa only [Function.mem_support] using hne)
        rw [hK_support] at hmem
        exact hu hmem
      simp only [hu_zero, abs_zero]
      exact le_max_left _ _
  obtain ⟨M, hM_nonneg, hK_bound⟩ := hK_bound_ex
  have hK_zero_out : ∀ u : ℝ, 1 < |u| → K u = 0 := by
    intro u hu
    by_contra hne
    have hmem : u ∈ closure (Function.support K) :=
      subset_closure (by simpa only [Function.mem_support] using hne)
    rw [hK_support] at hmem
    have hmem' : -1 ≤ u ∧ u ≤ 1 := hmem
    have hle : |u| ≤ 1 := abs_le.mpr hmem'
    exact (not_le_of_gt hu) hle
  have hK_meas : Measurable K := by
    classical
    have hpiece : Measurable ((Set.Icc (-1 : ℝ) 1).piecewise K (fun _ => (0 : ℝ))) :=
      ContinuousOn.measurable_piecewise hK_cont continuousOn_const measurableSet_Icc
    have heq : (Set.Icc (-1 : ℝ) 1).piecewise K (fun _ => (0 : ℝ)) = K := by
      funext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.piecewise, hu, ↓reduceIte]
      · have hgt : 1 < |u| := by
          refine lt_of_not_ge ?_
          intro hle
          exact hu (abs_le.mp hle)
        simp only [Set.piecewise, hu, ↓reduceIte, hK_zero_out u hgt]
    rwa [heq] at hpiece
  have hF_range : ∀ y : ℝ,
      0 ≤ Statlib.StatFoundation.Convergence.populationCDF ν y ∧
        Statlib.StatFoundation.Convergence.populationCDF ν y ≤ 1 := by
    intro y
    unfold Statlib.StatFoundation.Convergence.populationCDF
    constructor
    · exact ENNReal.toReal_nonneg
    · have hle : ν (Set.Iic y) ≤ (1 : ENNReal) := by
        have hle0 : ν (Set.Iic y) ≤ ν Set.univ := by
          exact measure_mono (Set.subset_univ (Set.Iic y))
        simpa only [measure_univ] using hle0
      have hcast : (ν (Set.Iic y)).toReal ≤ (1 : ENNReal).toReal :=
        ENNReal.toReal_mono (by simp) hle
      simpa using hcast
  have hg_abs_le_M : ∀ (n : ℕ) (i : Fin (p + 1)) (y z : ℝ),
      |g n i y z| ≤ M := by
    intro n i y z
    by_cases hle : |(y - x) / h n| ≤ 1
    · have hpow : |((y - x) / h n) ^ (i : ℕ)| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hle
      have hdiff :
          |(if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 1 := by
        obtain ⟨hF0, hF1⟩ := hF_range y
        by_cases hzy : z ≤ y
        · simp only [hzy, ↓reduceIte]
          rw [abs_of_nonneg (sub_nonneg.mpr hF1)]
          linarith
        · simp only [hzy, ↓reduceIte, zero_sub, abs_neg]
          rw [abs_of_nonneg hF0]
          exact hF1
      have hfirst :
          |((y - x) / h n) ^ (i : ℕ)| *
              |(if z ≤ y then (1 : ℝ) else 0) -
                Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 1 := by
        have := mul_le_mul hpow hdiff (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using this
      calc
        |g n i y z| =
            |((y - x) / h n) ^ (i : ℕ)| *
              |(if z ≤ y then (1 : ℝ) else 0) -
                Statlib.StatFoundation.Convergence.populationCDF ν y| *
              |K ((y - x) / h n)| := by
          simp only [g, abs_mul, mul_assoc]
        _ ≤ 1 * M := by
          exact mul_le_mul hfirst (hK_bound _) (abs_nonneg _)
            (by norm_num : (0 : ℝ) ≤ 1)
        _ = M := one_mul M
    · have hgt : 1 < |(y - x) / h n| := lt_of_not_ge hle
      have hk0 : K ((y - x) / h n) = 0 := hK_zero_out _ hgt
      simp only [g, hk0, mul_zero, abs_zero]
      exact hM_nonneg
  have hg_zero_out : ∀ (n : ℕ) (i : Fin (p + 1)) (y z : ℝ),
      h n < |y - x| → g n i y z = 0 := by
    intro n i y z hy
    have hu : 1 < |(y - x) / h n| := by
      rw [abs_div, abs_of_pos (hh_pos n)]
      have hdiv : h n / h n < |y - x| / h n :=
        div_lt_div_of_pos_right hy (hh_pos n)
      have hhne : h n ≠ 0 := ne_of_gt (hh_pos n)
      rwa [div_self hhne] at hdiv
    have hk0 : K ((y - x) / h n) = 0 := hK_zero_out _ hu
    simp only [g, hk0, mul_zero]
  have hg_meas : ∀ (n : ℕ) (i : Fin (p + 1)) (z : ℝ),
      Measurable (fun y : ℝ => g n i y z) := by
    intro n i z
    have hF_meas : Measurable (Statlib.StatFoundation.Convergence.populationCDF ν) :=
      hF_cont.measurable
    have hq_cont : Continuous (fun y : ℝ => (y - x) / h n) :=
      (continuous_id.sub continuous_const).div_const (h n)
    have hq_meas : Measurable (fun y : ℝ => (y - x) / h n) :=
      hq_cont.measurable
    have hqpow : Measurable (fun y : ℝ => ((y - x) / h n) ^ (i : ℕ)) :=
      (hq_cont.pow (i : ℕ)).measurable
    have hind_meas :
        Measurable (fun y : ℝ => (if z ≤ y then (1 : ℝ) else 0)) := by
      have hconst : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
      have h := hconst.indicator (measurableSet_Ici (a := z))
      simpa only [Set.indicator, Set.mem_Ici] using h
    have hdiff_meas :
        Measurable (fun y : ℝ =>
          (if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) :=
      hind_meas.sub hF_meas
    have hKcomp : Measurable
        (fun y : ℝ => K ((y - x) / h n)) :=
      hK_meas.comp hq_meas
    have hprod := (hqpow.mul hdiff_meas).mul hKcomp
    simpa only [g] using hprod
  let C : ℝ := Real.sqrt ((p : ℝ) + 1) * M * (1 + A0)
  have hC_nonneg : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg ((p : ℝ) + 1)) hM_nonneg)
      (by linarith [hA0_nonneg])
  have hC_sq : C ^ 2 = ((p : ℝ) + 1) * M ^ 2 * (1 + A0) ^ 2 := by
    dsimp only [C]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  let N : ℕ := max N0 1
  refine ⟨A0, C, N, hA0_nonneg, hC_nonneg, le_max_right N0 1, ?_⟩
  intro n hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left N0 1) hn
  have hhn_lt : h n < r0 := hN0 n hnN0
  have hhn_pos : 0 < h n := hh_pos n
  let s : Set ℝ := Set.Icc (x - h n) (x + h n)
  have hmass_n : (ν s).toReal ≤ A0 * h n :=
    hA0_bound (h n) hhn_pos hhn_lt
  have h_int : ∀ (i : Fin (p + 1)) (z : ℝ),
      Integrable (fun y : ℝ => g n i y z) ν := by
    intro i z
    exact MeasureTheory.Integrable.of_bound
      (hg_meas n i z).aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs] using hg_abs_le_M n i y z))
  have hH_bound : ∀ (i : Fin (p + 1)) (z : ℝ),
      |∫ y : ℝ, g n i y z ∂ν| ≤ M * A0 * h n := by
    intro i z
    have hs_meas : MeasurableSet s := by
      dsimp only [s]
      exact measurableSet_Icc
    have hpoint : ∀ y : ℝ,
        |g n i y z| ≤ s.indicator (fun _ : ℝ => M) y := by
      intro y
      by_cases hy : y ∈ s
      · simp only [Set.indicator, hy, ↓reduceIte]
        exact hg_abs_le_M n i y z
      · have hiff : |y - x| ≤ h n ↔
            y ∈ Set.Icc (x - h n) (x + h n) := by
          simp only [Set.mem_Icc, abs_le]
          constructor <;> intro h <;> constructor <;> linarith
        have hgt_abs : h n < |y - x| := by
          apply lt_of_not_ge
          intro hle
          exact hy (hiff.mp hle)
        have hzero : g n i y z = 0 := hg_zero_out n i y z hgt_abs
        simp only [hzero, abs_zero, Set.indicator, hy, ↓reduceIte]
        exact le_rfl
    have hind_meas : Measurable (s.indicator (fun _ : ℝ => M)) :=
      measurable_const.indicator hs_meas
    have hind_int : Integrable (fun y : ℝ => s.indicator (fun _ : ℝ => M) y) ν := by
      refine MeasureTheory.Integrable.of_bound hind_meas.aestronglyMeasurable M ?_
      refine Filter.Eventually.of_forall ?_
      intro y
      by_cases hy : y ∈ s
      · simp only [Set.indicator, hy, ↓reduceIte, Real.norm_eq_abs,
          abs_of_nonneg hM_nonneg]
        exact le_rfl
      · simp only [Set.indicator, hy, ↓reduceIte, Real.norm_eq_abs, abs_zero]
        exact hM_nonneg
    have hint_abs_int : Integrable (fun y : ℝ => |g n i y z|) ν :=
      (h_int i z).abs
    have hInt_le : |∫ y : ℝ, g n i y z ∂ν| ≤ ∫ y : ℝ, |g n i y z| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun y : ℝ => g n i y z)
    have hInt_le2 : ∫ y : ℝ, |g n i y z| ∂ν ≤
        ∫ y : ℝ, s.indicator (fun _ : ℝ => M) y ∂ν :=
      MeasureTheory.integral_mono hint_abs_int hind_int hpoint
    have hInd_eq :
        ∫ y : ℝ, s.indicator (fun _ : ℝ => M) y ∂ν = M * (ν s).toReal := by
      rw [MeasureTheory.integral_indicator hs_meas,
        MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def]
      simp only [smul_eq_mul, mul_comm]
    calc
      |∫ y : ℝ, g n i y z ∂ν| ≤ ∫ y : ℝ, |g n i y z| ∂ν := hInt_le
      _ ≤ ∫ y : ℝ, s.indicator (fun _ : ℝ => M) y ∂ν := hInt_le2
      _ = M * (ν s).toReal := hInd_eq
      _ ≤ M * (A0 * h n) := mul_le_mul_of_nonneg_left hmass_n hM_nonneg
      _ = M * A0 * h n := by rw [mul_assoc]
  change (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ A0 * h n ∧
    (∀ (i : Fin (p + 1)) (z : ℝ),
      Integrable (fun y : ℝ => g n i y z) ν) ∧
    (∀ z : ℝ,
      ∑ i : Fin (p + 1), |∫ y : ℝ, g n i y z ∂ν| ^ 2
        ≤ C ^ 2 * (h n) ^ 2) ∧
    (∀ y z : ℝ,
      ∑ i : Fin (p + 1),
        |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2
          ≤ C ^ 2 *
            ((if |y - x| ≤ h n then (1 : ℝ) else 0) + h n) ^ 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hA0_bound (h n) hhn_pos hhn_lt
  · intro i z
    exact h_int i z
  · intro z
    have hsum_le :
        ∑ i : Fin (p + 1), |∫ y : ℝ, g n i y z ∂ν| ^ 2 ≤
          ∑ _ : Fin (p + 1), (M * A0 * h n) ^ 2 := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact pow_le_pow_left₀ (abs_nonneg _) (hH_bound i z) 2
    have hsum_const :
        ∑ _ : Fin (p + 1), (M * A0 * h n) ^ 2 =
          ((p : ℝ) + 1) * (M * A0 * h n) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hp1_nonneg : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
    have hMA_le : M * A0 ≤ M * (1 + A0) :=
      mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
    have hMAh_le : M * A0 * h n ≤ M * (1 + A0) * h n :=
      mul_le_mul_of_nonneg_right hMA_le hhn_pos.le
    have hsq_le : (M * A0 * h n) ^ 2 ≤
        (M * (1 + A0) * h n) ^ 2 := by
      refine pow_le_pow_left₀ ?_ hMAh_le 2
      exact mul_nonneg (mul_nonneg hM_nonneg hA0_nonneg) hhn_pos.le
    calc
      ∑ i : Fin (p + 1), |∫ y : ℝ, g n i y z ∂ν| ^ 2
        ≤ ∑ _ : Fin (p + 1), (M * A0 * h n) ^ 2 := hsum_le
      _ = ((p : ℝ) + 1) * (M * A0 * h n) ^ 2 := hsum_const
      _ ≤ ((p : ℝ) + 1) * (M * (1 + A0) * h n) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le hp1_nonneg
      _ = C ^ 2 * (h n) ^ 2 := by
          rw [hC_sq]
          ring
  · intro y z
    by_cases hy : |y - x| ≤ h n
    · let D : ℝ := M * (1 + A0) * (1 + h n)
      have hMA_le : M * A0 ≤ M * (1 + A0) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
      have hD_i : ∀ i : Fin (p + 1),
          |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ≤ D := by
        intro i
        have htri : |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ≤
            |g n i y z| + |∫ t : ℝ, g n i t z ∂ν| := by
          simpa only [Real.norm_eq_abs] using
            norm_sub_le (g n i y z) (∫ t : ℝ, g n i t z ∂ν)
        calc
          |g n i y z - (∫ t : ℝ, g n i t z ∂ν)|
              ≤ |g n i y z| + |∫ t : ℝ, g n i t z ∂ν| := htri
          _ ≤ M + M * A0 * h n :=
              add_le_add (hg_abs_le_M n i y z) (hH_bound i z)
          _ ≤ D := by
              have hM_le : M ≤ M * (1 + A0) := by
                calc
                  M = M * 1 := by rw [mul_one]
                  _ ≤ M * (1 + A0) :=
                      mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
              have hMh_le : M * A0 * h n ≤ M * (1 + A0) * h n :=
                mul_le_mul_of_nonneg_right hMA_le hhn_pos.le
              have hsum := add_le_add hM_le hMh_le
              dsimp only [D]
              calc
                M + M * A0 * h n
                    ≤ M * (1 + A0) + M * (1 + A0) * h n := hsum
                _ = M * (1 + A0) * (1 + h n) := by ring
      have hsum_le :
          ∑ i : Fin (p + 1),
              |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2 ≤
            ∑ _ : Fin (p + 1), D ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hD_i i) 2
      have hsum_const :
          ∑ _ : Fin (p + 1), D ^ 2 = ((p : ℝ) + 1) * D ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hfinal :
          ∑ i : Fin (p + 1),
              |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2 ≤
            C ^ 2 * (1 + h n) ^ 2 := by
        calc
          ∑ i : Fin (p + 1),
              |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2
              ≤ ∑ _ : Fin (p + 1), D ^ 2 := hsum_le
          _ = ((p : ℝ) + 1) * D ^ 2 := hsum_const
          _ = C ^ 2 * (1 + h n) ^ 2 := by
              rw [hC_sq]
              dsimp only [D]
              ring
      simpa only [hy, ↓reduceIte] using hfinal
    · have hgt : h n < |y - x| := lt_of_not_ge hy
      have hE_i : ∀ i : Fin (p + 1),
          |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ≤ M * A0 * h n := by
        intro i
        have hzero : g n i y z = 0 := hg_zero_out n i y z hgt
        rw [hzero, zero_sub, abs_neg]
        exact hH_bound i z
      have hsum_le :
          ∑ i : Fin (p + 1),
              |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2 ≤
            ∑ _ : Fin (p + 1), (M * A0 * h n) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact pow_le_pow_left₀ (abs_nonneg _) (hE_i i) 2
      have hsum_const :
          ∑ _ : Fin (p + 1), (M * A0 * h n) ^ 2 =
            ((p : ℝ) + 1) * (M * A0 * h n) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hp1_nonneg : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
      have hMA_le : M * A0 ≤ M * (1 + A0) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nonneg
      have hMAh_le : M * A0 * h n ≤ M * (1 + A0) * h n :=
        mul_le_mul_of_nonneg_right hMA_le hhn_pos.le
      have hsq_le : (M * A0 * h n) ^ 2 ≤
          (M * (1 + A0) * h n) ^ 2 := by
        refine pow_le_pow_left₀ ?_ hMAh_le 2
        exact mul_nonneg (mul_nonneg hM_nonneg hA0_nonneg) hhn_pos.le
      have hfinal :
          ∑ i : Fin (p + 1),
              |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2 ≤
            C ^ 2 * (h n) ^ 2 := by
        calc
          ∑ i : Fin (p + 1),
              |g n i y z - (∫ t : ℝ, g n i t z ∂ν)| ^ 2
              ≤ ∑ _ : Fin (p + 1), (M * A0 * h n) ^ 2 := hsum_le
          _ = ((p : ℝ) + 1) * (M * A0 * h n) ^ 2 := hsum_const
          _ ≤ ((p : ℝ) + 1) * (M * (1 + A0) * h n) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le hp1_nonneg
          _ = C ^ 2 * (h n) ^ 2 := by
              rw [hC_sq]
              ring
      simpa only [hy, ↓reduceIte, zero_add] using hfinal
  /- @proof-region region.target-node.session.295e41a99dc6a4b6 end -/

end Statlib.Imported

