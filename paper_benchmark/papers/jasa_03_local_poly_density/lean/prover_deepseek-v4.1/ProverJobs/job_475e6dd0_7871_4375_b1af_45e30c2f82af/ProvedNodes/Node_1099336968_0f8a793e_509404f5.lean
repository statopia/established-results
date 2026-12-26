import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2015605516_ceb21ae5_8adf25b0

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
theorem cdf_projection_vector_bound_0f8a793e : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (normFn : (Fin (p + 1) → ℝ) → ℝ)
    (hnorm_nonneg : ∀ v : Fin (p + 1) → ℝ, 0 ≤ normFn v)
    (hnorm_eq_zero : ∀ v : Fin (p + 1) → ℝ, normFn v = 0 ↔ v = 0)
    (hnorm_smul : ∀ (c : ℝ) (v : Fin (p + 1) → ℝ), normFn (c • v) = |c| * normFn v)
    (hnorm_add_le : ∀ v w : Fin (p + 1) → ℝ, normFn (v + w) ≤ normFn v + normFn w),
    ∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ,
        (∀ i : Fin (p + 1),
          Integrable
            (fun y : ℝ =>
              ((if z ≤ y then (1 : ℝ) else 0) -
                  Statlib.StatFoundation.Convergence.populationCDF ν y) *
                K ((y - x) / h n) *
                ((y - x) / h n) ^ (i : ℕ))
            ν) ∧
        normFn
          (fun i : Fin (p + 1) =>
            ∫ y : ℝ,
              ((if z ≤ y then (1 : ℝ) else 0) -
                  Statlib.StatFoundation.Convergence.populationCDF ν y) *
                K ((y - x) / h n) *
                ((y - x) / h n) ^ (i : ℕ) ∂ν)
          ≤ C_H * h n := by
  /- @proof-region region.target-node.session.ed7a9987a40f60f5 begin -/
  classical
  intro ν _ p hp x hx_support hF_cont h_support_smooth K hK_cont hK_support
    h hh_pos hh_zero normFn hnorm_nonneg hnorm_eq_zero hnorm_smul hnorm_add_le
  obtain ⟨C, hC_nonneg, n₀, hCmass⟩ :=
    support_interval_mass_order_h_ceb21ae5 ν p hp x hx_support hF_cont
      h_support_smooth h hh_pos hh_zero
  obtain ⟨M, hMbound⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hK_cont
  have hM_nonneg : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    exact le_trans (norm_nonneg (K 0)) (hMbound 0 h0)
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    by_contra hne
    have hu_supp : u ∈ Function.support K := hne
    have hu_cl : u ∈ closure (Function.support K) := subset_closure hu_supp
    rw [hK_support] at hu_cl
    exact hu hu_cl
  have hK_meas : Measurable K := by
    have hpiece : Measurable (Set.piecewise (Set.Icc (-1 : ℝ) 1) K (fun _ => (0 : ℝ))) := by
      exact hK_cont.measurable_piecewise continuousOn_const measurableSet_Icc
    have hK_eq : K = Set.piecewise (Set.Icc (-1 : ℝ) 1) K (fun _ => (0 : ℝ)) := by
      funext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · simp [Set.piecewise, hu]
      · simp [Set.piecewise, hu, hK_zero u hu]
    rw [hK_eq]
    exact hpiece
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let e : Fin (p + 1) → (Fin (p + 1) → ℝ) := fun i => Pi.single i (1 : ℝ)
  let W : ℝ := ∑ i : Fin (p + 1), normFn (e i)
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    exact Finset.sum_nonneg (fun i _ => hnorm_nonneg (e i))
  let C_H : ℝ := W * (M * C)
  have hCH_nonneg : 0 ≤ C_H := by
    dsimp [C_H]
    exact mul_nonneg hW_nonneg (mul_nonneg hM_nonneg hC_nonneg)
  have htri_sum : ∀ (s : Finset (Fin (p + 1)))
      (w : Fin (p + 1) → (Fin (p + 1) → ℝ)),
      normFn (∑ i ∈ s, w i) ≤ ∑ i ∈ s, normFn (w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro w
        have hz : normFn (0 : Fin (p + 1) → ℝ) = 0 := (hnorm_eq_zero 0).mpr rfl
        exact le_of_eq hz
    | insert a s ha ih =>
        intro w
        calc
          normFn (∑ i ∈ insert a s, w i) = normFn (w a + ∑ i ∈ s, w i) := by
            rw [Finset.sum_insert ha]
          _ ≤ normFn (w a) + normFn (∑ i ∈ s, w i) := hnorm_add_le _ _
          _ ≤ normFn (w a) + ∑ i ∈ s, normFn (w i) := by
            linarith [ih w]
          _ = ∑ i ∈ insert a s, normFn (w i) := by
            rw [Finset.sum_insert ha]
  have hnorm_le_sum : ∀ v : Fin (p + 1) → ℝ,
      normFn v ≤ ∑ i : Fin (p + 1), |v i| * normFn (e i) := by
    intro v
    have hdecomp : v = ∑ i : Fin (p + 1), v i • e i := by
      funext j
      simp [e, Pi.single_apply]
    calc
      normFn v = normFn (∑ i : Fin (p + 1), v i • e i) := congrArg normFn hdecomp
      _ ≤ ∑ i : Fin (p + 1), normFn (v i • e i) :=
        htri_sum Finset.univ (fun i => v i • e i)
      _ = ∑ i : Fin (p + 1), |v i| * normFn (e i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hnorm_smul]
  have hmain : ∀ n : ℕ, n ≥ n₀ → ∀ z : ℝ,
      (∀ i : Fin (p + 1),
        Integrable
          (fun y : ℝ =>
            ((if z ≤ y then (1 : ℝ) else 0) -
                Statlib.StatFoundation.Convergence.populationCDF ν y) *
              K ((y - x) / h n) *
              ((y - x) / h n) ^ (i : ℕ))
          ν) ∧
      normFn
        (fun i : Fin (p + 1) =>
          ∫ y : ℝ,
            ((if z ≤ y then (1 : ℝ) else 0) -
                Statlib.StatFoundation.Convergence.populationCDF ν y) *
              K ((y - x) / h n) *
              ((y - x) / h n) ^ (i : ℕ) ∂ν)
        ≤ C_H * h n := by
    intro n hn z
    let u : ℝ → ℝ := fun y => (y - x) / h n
    let I : Set ℝ := Set.Icc (x - h n) (x + h n)
    have hI_meas : MeasurableSet I := measurableSet_Icc
    have hmem_I_iff : ∀ y : ℝ, y ∈ I ↔ |u y| ≤ 1 := by
      intro y
      dsimp [I, u]
      rw [Set.mem_Icc]
      have hpos : 0 < h n := hh_pos n
      constructor
      · rintro ⟨h1, h2⟩
        rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
        constructor <;> linarith
      · intro hu
        rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le] at hu
        constructor <;> linarith
    have h_est : ∀ i : Fin (p + 1),
        Integrable
          (fun y : ℝ =>
            ((if z ≤ y then (1 : ℝ) else 0) - F y) *
              K (u y) * (u y) ^ (i : ℕ)) ν ∧
        |∫ y : ℝ,
            ((if z ≤ y then (1 : ℝ) else 0) - F y) *
              K (u y) * (u y) ^ (i : ℕ) ∂ν| ≤ (M * C) * h n := by
      intro i
      let fi : ℝ → ℝ := fun y =>
        ((if z ≤ y then (1 : ℝ) else 0) - F y) *
          K (u y) * (u y) ^ (i : ℕ)
      have hf_point_bound : ∀ y : ℝ,
          |fi y| ≤ I.indicator (fun _ : ℝ => M) y := by
        intro y
        by_cases hy : y ∈ I
        · have hu_le : |u y| ≤ 1 := (hmem_I_iff y).mp hy
          have hu_mem : u y ∈ Set.Icc (-1 : ℝ) 1 := by
            rw [Set.mem_Icc]
            exact abs_le.mp hu_le
          have hK_bound : |K (u y)| ≤ M := by
            have := hMbound (u y) hu_mem
            simpa [Real.norm_eq_abs] using this
          have hpow_bound : |(u y) ^ (i : ℕ)| ≤ 1 := by
            rw [abs_pow]
            exact pow_le_one₀ (abs_nonneg (u y)) hu_le
          have hF0 : 0 ≤ F y := by
            dsimp [F]
            exact measureReal_nonneg
          have hF1 : F y ≤ 1 := by
            dsimp [F]
            exact measureReal_le_one
          have hdiff_bound : |(if z ≤ y then (1 : ℝ) else 0) - F y| ≤ 1 := by
            by_cases hzy : z ≤ y
            · simp only [hzy, if_true]
              rw [abs_le]
              constructor <;> linarith
            · simp only [hzy, if_false, zero_sub, abs_neg]
              rw [abs_of_nonneg hF0]
              exact hF1
          have hfi_abs : |fi y| =
              |(if z ≤ y then (1 : ℝ) else 0) - F y| *
                |K (u y)| * |(u y) ^ (i : ℕ)| := by
            dsimp [fi]
            rw [abs_mul, abs_mul]
          rw [hfi_abs, Set.indicator_of_mem hy]
          have hdK : |(if z ≤ y then (1 : ℝ) else 0) - F y| * |K (u y)| ≤ 1 * M := by
            exact mul_le_mul hdiff_bound hK_bound (abs_nonneg _) (by norm_num)
          have hdKp : (|(if z ≤ y then (1 : ℝ) else 0) - F y| * |K (u y)|) *
              |(u y) ^ (i : ℕ)| ≤ (1 * M) * 1 := by
            exact mul_le_mul hdK hpow_bound (abs_nonneg _) (by positivity)
          nlinarith
        · have hu_gt : 1 < |u y| := by
            exact lt_of_not_ge (fun hle => hy ((hmem_I_iff y).mpr hle))
          have hu_not : u y ∉ Set.Icc (-1 : ℝ) 1 := by
            intro humem
            have : |u y| ≤ 1 := abs_le.mpr humem
            linarith
          have hfi_zero : fi y = 0 := by
            dsimp [fi]
            rw [hK_zero (u y) hu_not]
            ring
          rw [hfi_zero, abs_zero]
          simp [Set.indicator, hy]
      have hf_meas : Measurable fi := by
        have h_aff_meas : Measurable u := by
          dsimp [u]
          exact (measurable_id.sub measurable_const).div_const (h n)
        have hKcomp_meas : Measurable (fun y : ℝ => K (u y)) :=
          hK_meas.comp h_aff_meas
        have hpow_meas : Measurable (fun y : ℝ => (u y) ^ (i : ℕ)) :=
          h_aff_meas.pow measurable_const
        have hind_meas : Measurable (fun y : ℝ => if z ≤ y then (1 : ℝ) else 0) := by
          exact Measurable.ite measurableSet_Ici
            (measurable_const : Measurable fun _ : ℝ => (1 : ℝ))
            (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))
        have hF_meas : Measurable F := by
          dsimp [F]
          exact hF_cont.measurable
        dsimp [fi]
        exact ((hind_meas.sub hF_meas).mul hKcomp_meas).mul hpow_meas
      have hf_int : Integrable fi ν := by
        refine MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable M
          (Filter.Eventually.of_forall ?_)
        intro y
        rw [Real.norm_eq_abs]
        refine le_trans (hf_point_bound y) ?_
        by_cases hy : y ∈ I
        · simp [Set.indicator, hy]
        · simp [Set.indicator, hy, hM_nonneg]
      have hg_int : Integrable (I.indicator (fun _ : ℝ => M)) ν := by
        exact (integrable_const (M : ℝ)).indicator hI_meas
      have hint_le : ∫ y : ℝ, |fi y| ∂ν ≤
          ∫ y : ℝ, I.indicator (fun _ : ℝ => M) y ∂ν := by
        exact MeasureTheory.integral_mono hf_int.abs hg_int hf_point_bound
      have hIint : ∫ y : ℝ, I.indicator (fun _ : ℝ => M) y ∂ν = M * ν.real I := by
        rw [MeasureTheory.integral_indicator hI_meas]
        rw [MeasureTheory.integral_const]
        simp [MeasureTheory.Measure.real, Measure.restrict_apply, mul_comm]
      have hcoord : |∫ y : ℝ, fi y ∂ν| ≤ (M * C) * h n := by
        have h1 : |∫ y : ℝ, fi y ∂ν| ≤ ∫ y : ℝ, |fi y| ∂ν := by
          simpa [Real.norm_eq_abs] using
            (MeasureTheory.norm_integral_le_integral_norm (μ := ν) fi)
        have h2 : ∫ y : ℝ, |fi y| ∂ν ≤ M * ν.real I := by
          rw [← hIint]
          exact hint_le
        have h3 : M * ν.real I ≤ M * (C * h n) := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nonneg
          dsimp [I]
          exact hCmass n hn
        calc
          |∫ y : ℝ, fi y ∂ν| ≤ ∫ y : ℝ, |fi y| ∂ν := h1
          _ ≤ M * ν.real I := h2
          _ ≤ M * (C * h n) := h3
          _ = (M * C) * h n := by ring
      refine ⟨?_, ?_⟩
      · simpa [fi] using hf_int
      · simpa [fi] using hcoord
    refine ⟨?_, ?_⟩
    · intro i
      exact (h_est i).1
    · let v : Fin (p + 1) → ℝ := fun i =>
        ∫ y : ℝ,
          ((if z ≤ y then (1 : ℝ) else 0) - F y) *
            K (u y) * (u y) ^ (i : ℕ) ∂ν
      calc
        normFn v ≤ ∑ i : Fin (p + 1), |v i| * normFn (e i) :=
          hnorm_le_sum v
        _ ≤ ∑ i : Fin (p + 1), ((M * C) * h n) * normFn (e i) := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact mul_le_mul_of_nonneg_right (by simpa [v] using (h_est i).2) (hnorm_nonneg (e i))
        _ = ((M * C) * h n) * W := by
          dsimp [W]
          rw [← Finset.mul_sum]
        _ = C_H * h n := by
          dsimp [C_H]
          ring
  refine ⟨C_H, hCH_nonneg, ?_⟩
  exact Filter.eventually_atTop.mpr ⟨n₀, hmain⟩
  /- @proof-region region.target-node.session.ed7a9987a40f60f5 end -/

end Statlib.Imported

