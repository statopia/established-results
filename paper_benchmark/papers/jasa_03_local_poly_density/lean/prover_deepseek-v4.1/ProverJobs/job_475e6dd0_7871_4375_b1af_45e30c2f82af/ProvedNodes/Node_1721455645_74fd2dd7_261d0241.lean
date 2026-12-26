import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3053307483_b3082e74_32ad6dcd
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_4176423424_c98caf26_b76ef927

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
theorem entry_second_moment_bound_74fd2dd7 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩
        Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ) (h : ℕ → ℝ)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i : ℕ,
      ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) ν μ)
    (hX_support : ∀ i : ℕ,
      ∀ᵐ ω ∂μ, X i ω ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous
      (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto
      (fun n : ℕ => (n : ℝ) * h n) Filter.atTop Filter.atTop),
    ∀ a b : ℕ, a ≤ p → b ≤ p →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        Integrable (fun ω : Ω =>
          ((((n : ℝ) * h n)⁻¹ *
              (∑ i ∈ Finset.range n,
                ((((X i ω - x) / h n) ^ (a + b)) *
                  K ((X i ω - x) / h n)))) -
            densityAt ν x *
              (∫ u in scaledSupport ν x (h n),
                (u ^ (a + b)) * K u)) ^ 2) μ ∧
        (∫ ω : Ω,
            ((((n : ℝ) * h n)⁻¹ *
                (∑ i ∈ Finset.range n,
                  ((((X i ω - x) / h n) ^ (a + b)) *
                    K ((X i ω - x) / h n)))) -
              densityAt ν x *
                (∫ u in scaledSupport ν x (h n),
                  (u ^ (a + b)) * K u)) ^ 2 ∂μ
          ≤ C * (h n + Real.sqrt ((1 : ℝ) / ((n : ℝ) * h n))) ^ 2) := by
  /- @proof-region region.target-node.session.3141afbf7965d954 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep
    hX_ident hX_law hX_support hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos
    hh_zero hh_bal a b ha hb
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    have hu' : u ∉ closure (Function.support K) := by simpa [hK_support] using hu
    by_contra h
    exact hu' (subset_closure h)
  have hK_meas : Measurable K := by
    have hK_cont_left : ContinuousOn K (Set.Iio (-1 : ℝ)) := by
      refine (continuousOn_const (s := Set.Iio (-1 : ℝ)) (c := (0 : ℝ))).congr ?_
      intro u hu
      exact hK_zero u (by
        intro huI
        have h1 : -1 ≤ u := huI.1
        have h2 : u < -1 := hu
        linarith)
    have hK_cont_mid : ContinuousOn K (Set.Ioo (-1 : ℝ) 1) :=
      hK_cont.mono (by
        intro u hu
        exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
    have hK_cont_right : ContinuousOn K (Set.Ioi (1 : ℝ)) := by
      refine (continuousOn_const (s := Set.Ioi (1 : ℝ)) (c := (0 : ℝ))).congr ?_
      intro u hu
      exact hK_zero u (by
        intro huI
        have h1 : u ≤ 1 := huI.2
        have h2 : 1 < u := hu
        linarith)
    have hK_compl_eq : ({(-1 : ℝ), 1} : Set ℝ)ᶜ =
        Set.Iio (-1) ∪ (Set.Ioo (-1) 1 ∪ Set.Ioi 1) := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_union, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · intro hu
        have hne1 : u ≠ -1 := fun h => hu (Or.inl h)
        have hne2 : u ≠ 1 := fun h => hu (Or.inr h)
        by_cases hlt : u < -1
        · exact Or.inl hlt
        · right
          by_cases hmid : u < 1
          · left
            exact ⟨lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne1), hmid⟩
          · right
            exact lt_of_le_of_ne (le_of_not_gt hmid) (Ne.symm hne2)
      · rintro (h | ⟨h1, h2⟩ | h)
        · rintro (rfl | rfl) <;> linarith
        · rintro (rfl | rfl) <;> linarith
        · rintro (rfl | rfl) <;> linarith
    have hK_cont_compl : ContinuousOn K ({(-1 : ℝ), 1} : Set ℝ)ᶜ := by
      rw [hK_compl_eq]
      exact ContinuousOn.union_of_isOpen hK_cont_left
        (ContinuousOn.union_of_isOpen hK_cont_mid hK_cont_right isOpen_Ioo isOpen_Ioi)
        isOpen_Iio (isOpen_Ioo.union isOpen_Ioi)
    have hrestrict_meas : Measurable (({(-1 : ℝ), 1} : Set ℝ)ᶜ.restrict K) :=
      (continuousOn_iff_continuous_restrict.mp hK_cont_compl).measurable
    exact measurable_of_measurable_on_compl_finite ({(-1 : ℝ), 1} : Set ℝ)
      (by simp) hrestrict_meas
  have hs : a + b ≤ 2 * p := by omega
  obtain ⟨C₁, C₂, hC₁, hC₂, n₁, hn₁, hlocal⟩ :=
    local_kernel_moment_estimates_b3082e74 ν p hp (a + b) hs x hx_support
      h_support_smooth hF_cont hf_pos K hK_cont hK_support h hh_pos hh_zero
  let g : ℕ → ℝ → ℝ := fun n t => ((t - x) / h n) ^ (a + b) * K ((t - x) / h n)
  have hg_meas : ∀ n, Measurable (g n) := by
    intro n
    have hlin : Continuous fun t : ℝ => (t - x) / h n := by continuity
    have hprod : Measurable fun t : ℝ =>
        ((t - x) / h n) ^ (a + b) * K ((t - x) / h n) :=
      (hlin.pow (a + b)).measurable.mul (hK_meas.comp hlin.measurable)
    simpa [g] using hprod
  let C : ℝ := 2 * max (C₁ ^ 2) C₂
  have hC : 0 ≤ C := by
    have hmax : 0 ≤ max (C₁ ^ 2) C₂ :=
      le_trans (sq_nonneg C₁) (le_max_left _ _)
    exact mul_nonneg (by norm_num) hmax
  refine ⟨C, hC, max n₁ 1, Nat.le_max_right n₁ 1, ?_⟩
  intro n hn
  have hn₁le : n₁ ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hn_pos_nat : 1 ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hhn_pos : 0 < h n := hh_pos n
  have hden_pos : 0 < (n : ℝ) * h n := mul_pos hnR_pos hhn_pos
  obtain ⟨hg_int, hg_sq_int, hg_mean_bd, hg_sq_bd⟩ := hlocal n hn₁le
  change Integrable (g n) ν at hg_int
  change Integrable (fun t : ℝ => (g n t) ^ 2) ν at hg_sq_int
  change |(∫ t : ℝ, g n t ∂ν) -
      h n * (densityAt ν x *
        ∫ u in scaledSupport ν x (h n), u ^ (a + b) * K u)| ≤
      C₁ * (h n) ^ 2 at hg_mean_bd
  change (∫ t : ℝ, (g n t) ^ 2 ∂ν) ≤ C₂ * h n at hg_sq_bd
  have hmean_eq : ∀ i : ℕ, (∫ ω : Ω, g n (X i ω) ∂μ) = ∫ t : ℝ, g n t ∂ν := by
    intro i
    exact (hX_law i).integral_comp (f := g n) hg_int.aestronglyMeasurable
  have hsq_int_mu : ∀ i : ℕ, Integrable (fun ω : Ω => (g n (X i ω)) ^ 2) μ := by
    intro i
    have hmp : MeasurePreserving (X i) μ ν :=
      (hX_law i).measurePreserving (hX_meas i)
    exact (hmp.integrable_comp (g := fun t : ℝ => (g n t) ^ 2)
      hg_sq_int.aestronglyMeasurable).mpr hg_sq_int
  have hsq_int_eq : ∀ i : ℕ,
      (∫ ω : Ω, (g n (X i ω)) ^ 2 ∂μ) = ∫ t : ℝ, (g n t) ^ 2 ∂ν := by
    intro i
    exact (hX_law i).integral_comp (f := fun t : ℝ => (g n t) ^ 2)
      hg_sq_int.aestronglyMeasurable
  have hA_nonneg : 0 ≤ C₂ * h n := mul_nonneg hC₂ (le_of_lt hhn_pos)
  have hcenter := independent_centered_sum_square_bound_c98caf26
    μ X hX_meas hX_indep n hn_pos_nat (h n) hhn_pos (g n) (hg_meas n)
    (C₂ * h n) hA_nonneg hsq_int_mu (fun i => by rw [hsq_int_eq i]; exact hg_sq_bd)
  let m : ℕ → ℝ := fun i => ∫ ω : Ω, g n (X i ω) ∂μ
  let U : Ω → ℝ := fun ω => ((n : ℝ) * h n)⁻¹ *
    ∑ i ∈ Finset.range n, (g n (X i ω) - m i)
  let V : ℝ := (∫ t : ℝ, g n t ∂ν) / h n -
    densityAt ν x * ∫ u in scaledSupport ν x (h n), u ^ (a + b) * K u
  have hU_sq_int : Integrable (fun ω => (U ω) ^ 2) μ := by
    simpa [U, m] using hcenter.1
  have hU_sq_bd : (∫ ω, (U ω) ^ 2 ∂μ) ≤ C₂ / ((n : ℝ) * h n) := by
    have hb := hcenter.2
    have hcancel : (C₂ * h n) / ((n : ℝ) * (h n) ^ 2) =
        C₂ / ((n : ℝ) * h n) := by
      field_simp [ne_of_gt hhn_pos, ne_of_gt hnR_pos]
    calc
      (∫ ω, (U ω) ^ 2 ∂μ)
          = ∫ ω, (((n : ℝ) * h n)⁻¹ *
              ∑ i ∈ Finset.range n, (g n (X i ω) - m i)) ^ 2 ∂μ := by
                rfl
      _ ≤ (C₂ * h n) / ((n : ℝ) * (h n) ^ 2) := hb
      _ = C₂ / ((n : ℝ) * h n) := hcancel
  have hV_abs : |V| ≤ C₁ * h n := by
    dsimp [V]
    have hdiff_eq : (∫ t : ℝ, g n t ∂ν) / h n -
        densityAt ν x * ∫ u in scaledSupport ν x (h n), u ^ (a + b) * K u =
        ((∫ t : ℝ, g n t ∂ν) -
          h n * (densityAt ν x *
            ∫ u in scaledSupport ν x (h n), u ^ (a + b) * K u)) / h n := by
      field_simp [ne_of_gt hhn_pos]
    rw [hdiff_eq, abs_div, abs_of_pos hhn_pos, div_le_iff₀ hhn_pos]
    simpa [pow_two, mul_assoc] using hg_mean_bd
  have hV_sq_le : V ^ 2 ≤ C₁ ^ 2 * (h n) ^ 2 := by
    have hR : 0 ≤ C₁ * h n := mul_nonneg hC₁ (le_of_lt hhn_pos)
    have hsq : |V| ^ 2 ≤ (C₁ * h n) ^ 2 := by
      nlinarith [abs_nonneg V, hV_abs, hR, sq_nonneg (C₁ * h n - |V|)]
    calc
      V ^ 2 = |V| ^ 2 := (sq_abs V).symm
      _ ≤ (C₁ * h n) ^ 2 := hsq
      _ = C₁ ^ 2 * (h n) ^ 2 := by ring
  have hU_meas : Measurable U := by
    dsimp [U]
    refine measurable_const.mul ?_
    refine Finset.measurable_sum (Finset.range n) ?_
    intro i _
    exact ((hg_meas n).comp (hX_meas i)).sub measurable_const
  have hU_int : Integrable U μ := by
    have hdom_int : Integrable (fun ω : Ω => 1 + (U ω) ^ 2) μ := by
      have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ :=
        MeasureTheory.integrable_const 1
      simpa [add_comm] using hU_sq_int.add h1
    refine hdom_int.mono' hU_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|U ω| - 1), abs_nonneg (U ω), sq_abs (U ω)]
  let E : Ω → ℝ := fun ω =>
    ((n : ℝ) * h n)⁻¹ * (∑ i ∈ Finset.range n, g n (X i ω)) -
      densityAt ν x * ∫ u in scaledSupport ν x (h n), u ^ (a + b) * K u
  have hsum_m : ∑ i ∈ Finset.range n, m i =
      (n : ℝ) * (∫ t : ℝ, g n t ∂ν) := by
    dsimp [m]
    simp [hmean_eq]
  have hE_eq : ∀ ω : Ω, E ω = U ω + V := by
    intro ω
    dsimp [E, U, V]
    rw [Finset.sum_sub_distrib, hsum_m]
    field_simp [ne_of_gt hnR_pos, ne_of_gt hhn_pos]
    ring
  have hE_sq_int : Integrable (fun ω : Ω => (E ω) ^ 2) μ := by
    have hlin : Integrable (fun ω : Ω => (2 * V) * U ω) μ :=
      hU_int.const_mul (2 * V)
    have hconst : Integrable (fun _ : Ω => V ^ 2) μ :=
      MeasureTheory.integrable_const (V ^ 2)
    have hpoly : Integrable (fun ω : Ω =>
        (U ω) ^ 2 + (2 * V) * U ω + V ^ 2) μ :=
      (hU_sq_int.add hlin).add hconst
    have hpoly' : Integrable (fun ω : Ω => (U ω + V) ^ 2) μ := by
      refine hpoly.congr ?_
      filter_upwards with ω
      ring
    refine hpoly'.congr ?_
    filter_upwards with ω
    rw [hE_eq ω]
  have hpoint_le : (fun ω : Ω => (E ω) ^ 2) ≤
      (fun ω : Ω => 2 * (U ω) ^ 2 + 2 * V ^ 2) := by
    intro ω
    change (E ω) ^ 2 ≤ 2 * (U ω) ^ 2 + 2 * V ^ 2
    rw [hE_eq ω]
    nlinarith [sq_nonneg (U ω - V)]
  have hrhs_int : Integrable (fun ω : Ω => 2 * (U ω) ^ 2 + 2 * V ^ 2) μ := by
    have h1 : Integrable (fun ω : Ω => 2 * (U ω) ^ 2) μ :=
      hU_sq_int.const_mul 2
    have h2 : Integrable (fun _ : Ω => 2 * V ^ 2) μ :=
      MeasureTheory.integrable_const (2 * V ^ 2)
    exact h1.add h2
  have hint_le : (∫ ω : Ω, (E ω) ^ 2 ∂μ) ≤
      ∫ ω : Ω, (2 * (U ω) ^ 2 + 2 * V ^ 2) ∂μ :=
    MeasureTheory.integral_mono hE_sq_int hrhs_int hpoint_le
  have hrhs_val : (∫ ω : Ω, (2 * (U ω) ^ 2 + 2 * V ^ 2) ∂μ) =
      2 * (∫ ω : Ω, (U ω) ^ 2 ∂μ) + 2 * V ^ 2 := by
    have h1 : Integrable (fun ω : Ω => 2 * (U ω) ^ 2) μ :=
      hU_sq_int.const_mul 2
    have h2 : Integrable (fun _ : Ω => 2 * V ^ 2) μ :=
      MeasureTheory.integrable_const (2 * V ^ 2)
    rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const]
    simp
  have hbound : (∫ ω : Ω, (E ω) ^ 2 ∂μ) ≤
      C * (h n + Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 := by
    rw [hrhs_val] at hint_le
    have hsum_bound : 2 * (∫ ω : Ω, (U ω) ^ 2 ∂μ) + 2 * V ^ 2 ≤
        2 * (C₂ / ((n : ℝ) * h n)) + 2 * (C₁ ^ 2 * (h n) ^ 2) := by
      nlinarith [hU_sq_bd, hV_sq_le]
    have hinv_nonneg : 0 ≤ 1 / ((n : ℝ) * h n) :=
      le_of_lt (one_div_pos.mpr hden_pos)
    have hM : 0 ≤ max (C₁ ^ 2) C₂ :=
      le_trans (sq_nonneg C₁) (le_max_left _ _)
    have hC₂M : C₂ ≤ max (C₁ ^ 2) C₂ := le_max_right _ _
    have hC₁M : C₁ ^ 2 ≤ max (C₁ ^ 2) C₂ := le_max_left _ _
    have hprod2 : C₂ * (1 / ((n : ℝ) * h n)) ≤
        max (C₁ ^ 2) C₂ * (1 / ((n : ℝ) * h n)) :=
      mul_le_mul_of_nonneg_right hC₂M hinv_nonneg
    have hprod1 : C₁ ^ 2 * (h n) ^ 2 ≤ max (C₁ ^ 2) C₂ * (h n) ^ 2 :=
      mul_le_mul_of_nonneg_right hC₁M (sq_nonneg (h n))
    have hr_sq_ge : (h n) ^ 2 + 1 / ((n : ℝ) * h n) ≤
        (h n + Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hinv_nonneg]
      nlinarith [Real.sqrt_nonneg (1 / ((n : ℝ) * h n)),
        mul_nonneg (le_of_lt hhn_pos)
          (Real.sqrt_nonneg (1 / ((n : ℝ) * h n)))]
    have hmulr : 2 * max (C₁ ^ 2) C₂ *
        ((h n) ^ 2 + 1 / ((n : ℝ) * h n)) ≤
        2 * max (C₁ ^ 2) C₂ *
          (h n + Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 :=
      mul_le_mul_of_nonneg_left hr_sq_ge (by positivity)
    have hmid : 2 * (C₂ / ((n : ℝ) * h n)) +
        2 * (C₁ ^ 2 * (h n) ^ 2) ≤
        C * (h n + Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 := by
      dsimp [C]
      calc
        2 * (C₂ / ((n : ℝ) * h n)) + 2 * (C₁ ^ 2 * (h n) ^ 2)
            = 2 * (C₂ * (1 / ((n : ℝ) * h n))) +
                2 * (C₁ ^ 2 * (h n) ^ 2) := by ring
        _ ≤ 2 * (max (C₁ ^ 2) C₂ * (1 / ((n : ℝ) * h n))) +
              2 * (max (C₁ ^ 2) C₂ * (h n) ^ 2) := by
            nlinarith [hprod2, hprod1]
        _ = 2 * max (C₁ ^ 2) C₂ *
              ((h n) ^ 2 + 1 / ((n : ℝ) * h n)) := by ring
        _ ≤ 2 * max (C₁ ^ 2) C₂ *
              (h n + Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 := hmulr
    exact le_trans hint_le (le_trans hsum_bound hmid)
  exact ⟨show Integrable (fun ω : Ω => (E ω) ^ 2) μ from hE_sq_int, hbound⟩
  /- @proof-region region.target-node.session.3141afbf7965d954 end -/

end Statlib.Imported

