import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1358958808_eba17da5_2f98997e
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3945624028_260c489a_edc94394
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_439682058_13aec813_aa79c5bd
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_876651760_04d73484_82d6f925

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem projection_variance_expansion_74f84ef8 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ)
    (h : ℕ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hF_cont : Continuous
      (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (H : ℕ → ℝ → Fin (p + 1) → ℝ)
    (hH_eq : ∀ (n : ℕ) (z : ℝ) (i : Fin (p + 1)),
      H n z i =
        ∫ y : ℝ,
          (((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n) *
            polyBasis p ((y - x) / h n) i) ∂ν)
    (hH_bound : ∃ C_H : ℝ, 0 ≤ C_H ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, ‖H n z‖ ≤ C_H * h n)
    (hA_inv : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∃ n_A : ℕ, ∀ n : ℕ, n_A ≤ n →
      IsUnit (asymptoticA ν p K x (h n)) ∧
        ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A)
    (q : ℕ → Fin (p + 1) → ℝ)
    (hq_def : ∀ n : ℕ,
      q n = (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p))
    (V : ℕ → ℝ)
    (hV_def : ∀ n : ℕ,
      V n = ∑ i : Fin (p + 1),
        q n i * ((asymptoticB ν p K x (h n)).mulVec (q n)) i)
    (hV_bounds : ∃ c_V C_V : ℝ, ∃ n_V : ℕ,
      0 < c_V ∧ c_V ≤ C_V ∧ ∀ n : ℕ, n_V ≤ n →
        c_V ≤ V n ∧ V n ≤ C_V),
    let Z : ℕ → ℕ → Ω → ℝ := fun n j ω =>
      ∑ i : Fin (p + 1), q n i * H n (X j ω) i
    (∃ C_Z : ℝ, 0 ≤ C_Z ∧ ∃ N_Z : ℕ, ∀ n : ℕ, N_Z ≤ n →
        ∀ j : Fin n,
          Integrable (fun ω : Ω => Z n (j : ℕ) ω) μ ∧
          (∫ ω : Ω, Z n (j : ℕ) ω ∂μ) = 0 ∧
          (∀ᵐ ω ∂μ, |Z n (j : ℕ) ω| ≤ C_Z * h n)) ∧
      (∃ N_id : ℕ, ∀ n : ℕ, N_id ≤ n →
        ProbabilityTheory.iIndepFun
          (fun j : Fin n => fun ω : Ω => Z n (j : ℕ) ω) μ ∧
        ∀ i j : Fin n,
          ProbabilityTheory.IdentDistrib
            (fun ω : Ω => Z n (i : ℕ) ω)
            (fun ω : Ω => Z n (j : ℕ) ω) μ μ) ∧
      (∃ N_var : ℕ, ∃ C_var : ℝ, 0 ≤ C_var ∧ ∀ n : ℕ, N_var ≤ n →
        Integrable (fun ω : Ω => (Z n 0 ω) ^ 2) μ ∧
        (∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) =
          ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ ∧
        |ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ -
            (h n) ^ 3 * V n| ≤ C_var * (h n) ^ 4) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ /
            ((h n) ^ 3 * V n))
        Filter.atTop (nhds (1 : ℝ)) ∧
      Statlib.StatFoundation.Vocabulary.IsBigOInProbability μ
        (fun n : ℕ => fun ω : Ω => ∑ j : Fin n, Z n (j : ℕ) ω)
        (fun n : ℕ => Real.sqrt (n : ℝ) * Real.sqrt ((h n) ^ (3 : ℕ)))
        Filter.atTop := by
  /- @proof-region region.target-node.session.50b8726ae989b036 begin -/
  classical
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep
    hX_ident hX_law hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero
    H hH_eq hH_bound hA_inv q hq_def V hV_def hV_bounds
  dsimp only
  let Z : ℕ → ℕ → Ω → ℝ :=
    fun n j ω => ∑ i : Fin (p + 1), q n i * H n (X j ω) i
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    have hnot : u ∉ Function.support K := by
      intro hmem
      exact hu (by
        have hcl : u ∈ closure (Function.support K) := subset_closure hmem
        rwa [hK_support] at hcl)
    simpa [Function.support] using hnot
  have hK_meas : Measurable K := by
    intro U hU
    let g : Set.Icc (-1 : ℝ) 1 → ℝ := fun u => K u
    have hg_cont : Continuous g :=
      (continuousOn_iff_continuous_restrict.mp hK_cont)
    have hpre_g : MeasurableSet (g ⁻¹' U) := hg_cont.measurable hU
    have h_in_meas :
        MeasurableSet (Set.Icc (-1 : ℝ) 1 ∩ K ⁻¹' U) := by
      have himage := MeasurableSet.subtype_image
        (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc hpre_g
      have himage_eq :
          (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) '' (g ⁻¹' U) =
            Set.Icc (-1 : ℝ) 1 ∩ K ⁻¹' U := by
        ext x
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.2, by simpa [g] using hy⟩
        · rintro ⟨hx, hxKU⟩
          exact ⟨⟨x, hx⟩, by simpa [g] using hxKU, rfl⟩
      rwa [← himage_eq]
    have h_out_meas :
        MeasurableSet (K ⁻¹' U ∩ (Set.Icc (-1 : ℝ) 1)ᶜ) := by
      by_cases h0 : (0 : ℝ) ∈ U
      · have hset : K ⁻¹' U ∩ (Set.Icc (-1 : ℝ) 1)ᶜ =
            (Set.Icc (-1 : ℝ) 1)ᶜ := by
          ext u
          constructor
          · intro hu
            exact hu.2
          · intro hu
            refine ⟨?_, hu⟩
            simp [hK_zero u (by simpa using hu), h0]
        rw [hset]
        exact measurableSet_Icc.compl
      · have hset : K ⁻¹' U ∩ (Set.Icc (-1 : ℝ) 1)ᶜ = ∅ := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hu, huc⟩
          have hzero : K u = 0 := hK_zero u (by simpa using huc)
          exact h0 (by simpa [hzero] using hu)
        rw [hset]
        exact MeasurableSet.empty
    have hsplit : K ⁻¹' U =
        (Set.Icc (-1 : ℝ) 1 ∩ K ⁻¹' U) ∪
          (K ⁻¹' U ∩ (Set.Icc (-1 : ℝ) 1)ᶜ) := by
      ext u
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]
    rw [hsplit]
    exact h_in_meas.union h_out_meas
  have hK_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |K u| ≤ B := by
    rcases (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hK_cont with ⟨B, hB⟩
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · calc
        |K u| = ‖K u‖ := by rw [Real.norm_eq_abs]
        _ ≤ B := hB u hu
        _ ≤ max B 0 := le_max_left _ _
    · simp [hK_zero u hu]
  have hF_abs : ∀ y : ℝ,
      |Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 1 := by
    intro y
    have h0 : 0 ≤ ν.real (Set.Iic y) :=
      MeasureTheory.measureReal_nonneg (μ := ν) (s := Set.Iic y)
    have h1 : ν.real (Set.Iic y) ≤ 1 :=
      MeasureTheory.measureReal_le_one (μ := ν) (s := Set.Iic y)
    rw [show Statlib.StatFoundation.Convergence.populationCDF ν y =
      ν.real (Set.Iic y) from rfl, abs_le]
    exact ⟨by linarith, h1⟩
  rcases hK_bdd with ⟨B_K, hB_K, hKB⟩
  have hKpoly_bound : ∀ (n : ℕ) (y : ℝ) (i : Fin (p + 1)),
      |K ((y - x) / h n) * polyBasis p ((y - x) / h n) i| ≤ B_K := by
    intro n y i
    set u : ℝ := (y - x) / h n
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hKle : |K u| ≤ B_K := hKB u
      have hpoly : |polyBasis p u i| ≤ 1 := by
        rw [polyBasis, abs_pow]
        have hle : |u| ≤ 1 := abs_le.mpr hu
        calc
          |u| ^ (i : ℕ) ≤ 1 ^ (i : ℕ) :=
            pow_le_pow_left₀ (abs_nonneg _) hle _
          _ = 1 := one_pow _
      calc
        |K u * polyBasis p u i| = |K u| * |polyBasis p u i| := abs_mul _ _
        _ ≤ B_K * 1 := mul_le_mul hKle hpoly (abs_nonneg _) hB_K
        _ = B_K := mul_one _
    · have hzero : K u = 0 := hK_zero u hu
      simpa [hzero] using hB_K
  have hg_coord_int : ∀ (n : ℕ) (z : ℝ) (i : Fin (p + 1)),
      Integrable (fun y : ℝ =>
        (((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) *
          polyBasis p ((y - x) / h n) i) ν := by
    intro n z i
    have h_ind : Measurable (fun y : ℝ =>
        if z ≤ y then (1 : ℝ) else 0) := by
      simpa only [Set.mem_Ici] using
        (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).ite
          (measurableSet_Ici (a := z))
          (measurable_const : Measurable fun _ : ℝ => (0 : ℝ))
    have h_aff : Measurable (fun y : ℝ => (y - x) / h n) := by fun_prop
    have h_Kcomp : Measurable (fun y : ℝ => K ((y - x) / h n)) :=
      hK_meas.comp h_aff
    have h_poly : Measurable
        (fun y : ℝ => polyBasis p ((y - x) / h n) i) := by
      dsimp [polyBasis]
      fun_prop
    have h_meas_scalar : Measurable (fun y : ℝ =>
        (((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) *
          polyBasis p ((y - x) / h n) i) := by
      exact ((h_ind.sub hF_cont.measurable).mul h_Kcomp).mul h_poly
    apply MeasureTheory.Integrable.of_bound h_meas_scalar.aestronglyMeasurable
      (2 * B_K)
    filter_upwards with y
    rw [Real.norm_eq_abs]
    have hind_abs : |if z ≤ y then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    have hdiff_abs :
        |(if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 2 := by
      calc
        |(if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y|
            ≤ |if z ≤ y then (1 : ℝ) else 0| +
                |Statlib.StatFoundation.Convergence.populationCDF ν y| :=
              abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hind_abs (hF_abs y)
        _ = 2 := by norm_num
    calc
      |(((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) *
          polyBasis p ((y - x) / h n) i|
          = |(if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y| *
            |K ((y - x) / h n) * polyBasis p ((y - x) / h n) i| := by
              simp only [abs_mul]
              ring
      _ ≤ 2 * B_K := by
            exact mul_le_mul hdiff_abs (hKpoly_bound n y i)
              (abs_nonneg _) (by norm_num)
  let H0 : ℕ → ℝ → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun n z => ∫ y : ℝ,
      ((((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) *
        K ((y - x) / h n)) •
        WithLp.toLp 2 (polyBasis p ((y - x) / h n))) ∂ν
  have hdep := hoeffding_projection_degenerate_remainder_260c489a
    (μ := μ) (ν := ν) (X := X) p hp x hx_support h_support_smooth hf_pos K
    hK_nonneg hK_cont hK_support h hh_pos hh_zero hX_meas hX_indep hX_ident
    hX_law hF_cont
  rcases hdep with
    ⟨hH0_meas, _hH0_bound, hH0_int_center, _hU_id, _hpsi_int,
      _hpsi_bigO, _hR_int, _hR_bigO, _hR_op⟩
  have hH_vec : ∀ (n : ℕ) (z : ℝ),
      WithLp.toLp 2 (H n z) = H0 n z := by
    intro n z
    ext i
    have hI : ∀ i : Fin (p + 1),
        Integrable (fun y : ℝ =>
          (((((if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n)) •
            WithLp.toLp 2 (polyBasis p ((y - x) / h n))).ofLp i)) ν := by
      intro i
      simpa using hg_coord_int n z i
    have heval := MeasureTheory.eval_integral_piLp
      (μ := ν)
      (f := fun y : ℝ =>
        ((((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) •
          WithLp.toLp 2 (polyBasis p ((y - x) / h n))))
      hI i
    calc
      (WithLp.toLp 2 (H n z)).ofLp i = H n z i := by simp
      _ = ∫ y : ℝ,
          (((if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n) *
            polyBasis p ((y - x) / h n) i) ∂ν := hH_eq n z i
      _ = ∫ y : ℝ,
          (((((if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n)) •
            WithLp.toLp 2 (polyBasis p ((y - x) / h n))).ofLp i) ∂ν := by
            simp [mul_assoc]
      _ = (H0 n z).ofLp i := by
            dsimp [H0]
            exact heval.symm
  have hZ_eq_inner : ∀ (n j : ℕ) (ω : Ω),
      Z n j ω = ⟪WithLp.toLp 2 (q n), H0 n (X j ω)⟫_ℝ := by
    intro n j ω
    calc
      Z n j ω = ∑ i : Fin (p + 1), q n i * H n (X j ω) i := rfl
      _ = ∑ i : Fin (p + 1), H n (X j ω) i * q n i := by
            apply Finset.sum_congr rfl
            intro i _hi
            ring
      _ = ⟪WithLp.toLp 2 (q n),
            WithLp.toLp 2 (H n (X j ω))⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp]
            simp [dotProduct]
      _ = ⟪WithLp.toLp 2 (q n), H0 n (X j ω)⟫_ℝ := by
            rw [hH_vec n (X j ω)]
  have hZ_meas_all : ∀ (n j : ℕ), Measurable (Z n j) := by
    intro n j
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (p + 1)) =>
        ⟪WithLp.toLp 2 (q n), v⟫_ℝ) := by fun_prop
    have hmeas_inner : Measurable (fun ω : Ω =>
        ⟪WithLp.toLp 2 (q n), H0 n (X j ω)⟫_ℝ) :=
      hcont.measurable.comp ((hH0_meas n).comp (hX_meas j))
    have hfun : Z n j = fun ω : Ω =>
        ⟪WithLp.toLp 2 (q n), H0 n (X j ω)⟫_ℝ :=
      funext (hZ_eq_inner n j)
    rwa [hfun]
  have hZ0_center0 : ∀ n : ℕ, ∫ ω : Ω, Z n 0 ω ∂μ = 0 := by
    intro n
    let L : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ :=
      innerSL ℝ (WithLp.toLp 2 (q n))
    have hfun : Z n 0 = fun ω : Ω => L (H0 n (X 0 ω)) := by
      funext ω
      exact hZ_eq_inner n 0 ω
    rw [hfun]
    calc
      (∫ ω : Ω, L (H0 n (X 0 ω)) ∂μ) =
          L (∫ ω : Ω, H0 n (X 0 ω) ∂μ) :=
        ContinuousLinearMap.integral_comp_comm L (hH0_int_center n).1
      _ = L 0 := by rw [(hH0_int_center n).2]
      _ = 0 := by simp
  have hID_all : ∀ (n j : ℕ),
      ProbabilityTheory.IdentDistrib (Z n j) (Z n 0) μ μ := by
    intro n j
    let G : ℝ → ℝ := fun z => ⟪WithLp.toLp 2 (q n), H0 n z⟫_ℝ
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (p + 1)) =>
        ⟪WithLp.toLp 2 (q n), v⟫_ℝ) := by fun_prop
    have hG_meas : Measurable G :=
      hcont.measurable.comp (hH0_meas n)
    have hcomp := (hX_ident j).comp hG_meas
    have hZj : (G ∘ X j) = Z n j :=
      funext (fun ω => (hZ_eq_inner n j ω).symm)
    have hZ0 : (G ∘ X 0) = Z n 0 :=
      funext (fun ω => (hZ_eq_inner n 0 ω).symm)
    simpa [hZj, hZ0] using hcomp
  have hZ_center_all : ∀ (n j : ℕ), ∫ ω : Ω, Z n j ω ∂μ = 0 := by
    intro n j
    exact (hID_all n j).integral_eq.trans (hZ0_center0 n)
  have hZ_indep_all : ∀ n : ℕ,
      ProbabilityTheory.iIndepFun
        (fun j : Fin n => fun ω : Ω => Z n (j : ℕ) ω) μ := by
    intro n
    have hbase : ProbabilityTheory.iIndepFun
        (fun j : Fin n => X (j : ℕ)) μ :=
      ProbabilityTheory.iIndepFun.precomp
        (g := fun j : Fin n => (j : ℕ)) (fun a b h => Fin.ext h) hX_indep
    let G : ℝ → ℝ := fun z => ⟪WithLp.toLp 2 (q n), H0 n z⟫_ℝ
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (p + 1)) =>
        ⟪WithLp.toLp 2 (q n), v⟫_ℝ) := by fun_prop
    have hG : Measurable G := hcont.measurable.comp (hH0_meas n)
    have hcomp := hbase.comp (fun _ : Fin n => G) (fun _ => hG)
    have hfun : (fun j : Fin n => G ∘ X (j : ℕ)) =
        fun j : Fin n => Z n (j : ℕ) := by
      funext j ω
      exact (hZ_eq_inner n (j : ℕ) ω).symm
    simpa [hfun] using hcomp
  have hA_transpose : ∀ n : ℕ,
      (asymptoticA ν p K x (h n)).transpose =
        asymptoticA ν p K x (h n) := by
    intro n
    ext i j
    dsimp [asymptoticA, Matrix.transpose]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    ring
  have hAinv_transpose : ∀ n : ℕ,
      (asymptoticA ν p K x (h n))⁻¹.transpose =
        (asymptoticA ν p K x (h n))⁻¹ := by
    intro n
    rw [Matrix.transpose_nonsing_inv, hA_transpose n]
  have hV_eq_var : ∀ n : ℕ, varianceCoeff ν p K x (h n) = V n := by
    intro n
    let A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      asymptoticA ν p K x (h n)
    let B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      asymptoticB ν p K x (h n)
    let e : Fin (p + 1) → ℝ := slopeSelector p
    have hAT : A⁻¹.transpose = A⁻¹ := hAinv_transpose n
    have hq : q n = A⁻¹.mulVec e := hq_def n
    have hmul : ((A⁻¹ * B) * A⁻¹).mulVec e =
        A⁻¹.mulVec (B.mulVec (A⁻¹.mulVec e)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hdot : e ⬝ᵥ (A⁻¹.mulVec (B.mulVec (A⁻¹.mulVec e))) =
        (A⁻¹.mulVec e) ⬝ᵥ (B.mulVec (A⁻¹.mulVec e)) := by
      rw [Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul e A⁻¹ = A⁻¹.mulVec e := by
        calc
          Matrix.vecMul e A⁻¹ = A⁻¹.transpose.mulVec e :=
            (Matrix.mulVec_transpose A⁻¹ e).symm
          _ = A⁻¹.mulVec e := by rw [hAT]
      rw [hvec]
    calc
      varianceCoeff ν p K x (h n) =
          e ⬝ᵥ (((A⁻¹ * B) * A⁻¹).mulVec e) := by
            simp [varianceCoeff, e, A, B, dotProduct]
      _ = e ⬝ᵥ (A⁻¹.mulVec (B.mulVec (A⁻¹.mulVec e))) := by rw [hmul]
      _ = (A⁻¹.mulVec e) ⬝ᵥ (B.mulVec (A⁻¹.mulVec e)) := hdot
      _ = q n ⬝ᵥ (B.mulVec (q n)) := by rw [hq]
      _ = V n := by
            rw [hV_def n]
            simp [dotProduct, B]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hA_inv with ⟨M_A, hMA, n_A, hA_bound⟩
    rcases hH_bound with ⟨C_H, hC_H, hH_ev⟩
    rcases Filter.eventually_atTop.mp hH_ev with ⟨n_H, hnH⟩
    let C_Z : ℝ := ((p + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) * M_A) * C_H
    have hC_Z : 0 ≤ C_Z := by
      dsimp [C_Z]
      positivity
    refine ⟨C_Z, hC_Z, max n_A n_H, ?_⟩
    intro n hn j
    have hnA : n_A ≤ n := le_trans (le_max_left _ _) hn
    have hnH' : n_H ≤ n := le_trans (le_max_right _ _) hn
    have hA_n := hA_bound n hnA
    have hqn_bound : ∀ i : Fin (p + 1),
        |q n i| ≤ ((p + 1 : ℕ) : ℝ) * M_A := by
      intro i
      rw [hq_def n]
      change |∑ l : Fin (p + 1),
          (asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l| ≤
        ((p + 1 : ℕ) : ℝ) * M_A
      calc
        |∑ l : Fin (p + 1),
            (asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l|
            ≤ ∑ l : Fin (p + 1),
                |(asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin (p + 1), M_A := by
              apply Finset.sum_le_sum
              intro l _hl
              have hentry :
                  |(asymptoticA ν p K x (h n))⁻¹ i l| ≤ M_A := by
                calc
                  |(asymptoticA ν p K x (h n))⁻¹ i l|
                      ≤ ‖(asymptoticA ν p K x (h n))⁻¹‖ :=
                        Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm
                          ((asymptoticA ν p K x (h n))⁻¹) i l
                  _ ≤ M_A := hA_n.2
              have hsel : |slopeSelector p l| ≤ 1 := by
                dsimp [slopeSelector]
                split_ifs <;> norm_num
              calc
                |(asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l|
                    = |(asymptoticA ν p K x (h n))⁻¹ i l| *
                        |slopeSelector p l| := abs_mul _ _
                _ ≤ M_A * 1 := by
                  exact mul_le_mul hentry hsel (abs_nonneg _) hMA
                _ = M_A := mul_one _
        _ = ((p + 1 : ℕ) : ℝ) * M_A := by simp
    have hH_coord : ∀ (z : ℝ) (i : Fin (p + 1)),
        |H n z i| ≤ C_H * h n := by
      intro z i
      calc
        |H n z i| = ‖H n z i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖H n z‖ := norm_le_pi_norm (H n z) i
        _ ≤ C_H * h n := hnH n hnH' z
    have hZ_bound_all : ∀ ω : Ω, |Z n (j : ℕ) ω| ≤ C_Z * h n := by
      intro ω
      calc
        |Z n (j : ℕ) ω| =
            |∑ i : Fin (p + 1), q n i * H n (X (j : ℕ) ω) i| := rfl
        _ ≤ ∑ i : Fin (p + 1),
              |q n i * H n (X (j : ℕ) ω) i| :=
                Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (p + 1),
              (((p + 1 : ℕ) : ℝ) * M_A) * (C_H * h n) := by
              apply Finset.sum_le_sum
              intro i _hi
              rw [abs_mul]
              exact mul_le_mul (hqn_bound i) (hH_coord (X (j : ℕ) ω) i)
                (abs_nonneg _) (by positivity)
        _ = C_Z * h n := by
              dsimp [C_Z]
              simp [Finset.sum_const]
              ring
    have hZ_meas : Measurable (Z n (j : ℕ)) :=
      hZ_meas_all n (j : ℕ)
    have hZ_int : Integrable (Z n (j : ℕ)) μ := by
      refine MeasureTheory.Integrable.of_bound hZ_meas.aestronglyMeasurable
        (C_Z * h n) ?_
      filter_upwards with ω
      simpa [Real.norm_eq_abs] using hZ_bound_all ω
    have hcenter : ∫ ω : Ω, Z n (j : ℕ) ω ∂μ = 0 :=
      (hID_all n (j : ℕ)).integral_eq.trans (hZ0_center0 n)
    have hbound_ae : ∀ᵐ ω : Ω ∂μ, |Z n (j : ℕ) ω| ≤ C_Z * h n :=
      Filter.Eventually.of_forall hZ_bound_all
    exact ⟨hZ_int, hcenter, hbound_ae⟩
  · refine ⟨0, ?_⟩
    intro n _hn
    have hbase : ProbabilityTheory.iIndepFun
        (fun j : Fin n => X (j : ℕ)) μ :=
      ProbabilityTheory.iIndepFun.precomp
        (g := fun j : Fin n => (j : ℕ)) (fun a b h => Fin.ext h) hX_indep
    let G : ℝ → ℝ := fun z => ⟪WithLp.toLp 2 (q n), H0 n z⟫_ℝ
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (p + 1)) =>
        ⟪WithLp.toLp 2 (q n), v⟫_ℝ) := by fun_prop
    have hG : Measurable G := hcont.measurable.comp (hH0_meas n)
    have hcomp := hbase.comp (fun _ : Fin n => G) (fun _ => hG)
    have hfun : (fun j : Fin n => G ∘ X (j : ℕ)) =
        fun j : Fin n => Z n (j : ℕ) := by
      funext j ω
      exact (hZ_eq_inner n (j : ℕ) ω).symm
    refine ⟨?_, ?_⟩
    · simpa [hfun] using hcomp
    · intro i j
      exact (hID_all n (i : ℕ)).trans (hID_all n (j : ℕ)).symm
  · have hchild := projection_second_moment_expansion_euclidean_04d73484
      (μ := μ) (ν := ν) (X := X) hX_meas (hX_law 0) p hp x hx_support
      hF_cont h_support_smooth hf_pos K hK_nonneg hK_cont hK_support h
      hh_pos hh_zero hA_inv
    rcases hchild with ⟨N_mom, C_mom, hC_mom, hNmom⟩
    have hZc_eq : ∀ (n : ℕ) (ω : Ω),
        (∑ i : Fin (p + 1),
          ((asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)) i *
            (∫ y : ℝ,
              (((if X 0 ω ≤ y then (1 : ℝ) else 0) -
                  Statlib.StatFoundation.Convergence.populationCDF ν y) *
                K ((y - x) / h n) *
                polyBasis p ((y - x) / h n) i) ∂ν))
        = Z n 0 ω := by
      intro n ω
      dsimp [Z]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [← hq_def n, ← hH_eq n (X 0 ω) i]
    refine ⟨N_mom, C_mom, hC_mom, ?_⟩
    intro n hn
    have hn' := hNmom n hn
    have hZeq := hZc_eq n
    have hIntZ2 : Integrable (fun ω : Ω => (Z n 0 ω) ^ 2) μ := by
      simpa [hZeq] using hn'.1
    have habs_int :
        |(∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) - (h n) ^ 3 * V n| ≤
          C_mom * (h n) ^ 4 := by
      simpa [hZeq, hV_eq_var n] using hn'.2
    have hvar_eq :
        (∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) =
          ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ := by
      have hv := ProbabilityTheory.variance_eq_integral
        (μ := μ) (X := fun ω : Ω => Z n 0 ω)
        (hZ_meas_all n 0).aemeasurable
      rw [hZ0_center0 n] at hv
      rw [hv]
      simp
    refine ⟨hIntZ2, hvar_eq, ?_⟩
    simpa [hvar_eq] using habs_int
  · have hchild := projection_second_moment_expansion_euclidean_04d73484
      (μ := μ) (ν := ν) (X := X) hX_meas (hX_law 0) p hp x hx_support
      hF_cont h_support_smooth hf_pos K hK_nonneg hK_cont hK_support h
      hh_pos hh_zero hA_inv
    rcases hchild with ⟨N_mom, C_mom, hC_mom, hNmom⟩
    have hZc_eq : ∀ (n : ℕ) (ω : Ω),
        (∑ i : Fin (p + 1),
          ((asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)) i *
            (∫ y : ℝ,
              (((if X 0 ω ≤ y then (1 : ℝ) else 0) -
                  Statlib.StatFoundation.Convergence.populationCDF ν y) *
                K ((y - x) / h n) *
                polyBasis p ((y - x) / h n) i) ∂ν))
        = Z n 0 ω := by
      intro n ω
      dsimp [Z]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [← hq_def n, ← hH_eq n (X 0 ω) i]
    rcases hV_bounds with ⟨c_V, C_V, n_V, hc_V, _hcCV, hVbc⟩
    let N0 : ℕ := max N_mom n_V
    have hratio_abs_le : ∀ n : ℕ, N0 ≤ n →
        |ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ /
            ((h n) ^ 3 * V n) - 1| ≤ (C_mom / c_V) * h n := by
      intro n hn
      have hn_mom : N_mom ≤ n := le_trans (le_max_left _ _) hn
      have hn_V : n_V ≤ n := le_trans (le_max_right _ _) hn
      have hn' := hNmom n hn_mom
      have hZeq := hZc_eq n
      have hvar_eq :
          (∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) =
            ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ := by
        have hv := ProbabilityTheory.variance_eq_integral
          (μ := μ) (X := fun ω : Ω => Z n 0 ω)
          (hZ_meas_all n 0).aemeasurable
        rw [hZ0_center0 n] at hv
        rw [hv]
        simp
      have habs_var :
          |ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ -
              (h n) ^ 3 * V n| ≤ C_mom * (h n) ^ 4 := by
        simpa [hvar_eq, hZeq, hV_eq_var n] using hn'.2
      have hV_ge : c_V ≤ V n := (hVbc n hn_V).1
      have hV_pos : 0 < V n := lt_of_lt_of_le hc_V hV_ge
      have hh_n : 0 < h n := hh_pos n
      have hden_pos : 0 < (h n) ^ 3 * V n := by positivity
      have hden_ge : (h n) ^ 3 * c_V ≤ (h n) ^ 3 * V n := by
        exact mul_le_mul_of_nonneg_left hV_ge (by positivity)
      have hsub :
          ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ /
              ((h n) ^ 3 * V n) - 1 =
            (ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ -
                (h n) ^ 3 * V n) / ((h n) ^ 3 * V n) := by
        field_simp [ne_of_gt hden_pos]
      rw [hsub, abs_div, abs_of_pos hden_pos]
      calc
        |ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ -
            (h n) ^ 3 * V n| / ((h n) ^ 3 * V n)
            ≤ |ProbabilityTheory.variance (fun ω : Ω => Z n 0 ω) μ -
                (h n) ^ 3 * V n| / ((h n) ^ 3 * c_V) := by
              exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
        _ ≤ (C_mom * (h n) ^ 4) / ((h n) ^ 3 * c_V) := by
              exact div_le_div_of_nonneg_right habs_var (by positivity)
        _ = (C_mom / c_V) * h n := by
              field_simp [ne_of_gt hh_n, ne_of_gt hc_V]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero'
    · filter_upwards with n
      exact norm_nonneg _
    · filter_upwards [Filter.eventually_atTop.mpr ⟨N0, hratio_abs_le⟩] with n hn
      simpa [Real.norm_eq_abs] using hn
    · have hlim := hh_zero.const_mul (C_mom / c_V)
      simpa using hlim
  · have hA_inv_saved := hA_inv
    rcases hV_bounds with ⟨c_V, C_V, n_V, hc_V, hcCV, hVbc⟩
    rcases hA_inv with ⟨M_A, hMA, n_A, hA_bound⟩
    rcases hH_bound with ⟨C_H, hC_H, hH_ev⟩
    rcases Filter.eventually_atTop.mp hH_ev with ⟨n_H, hnH⟩
    have hchild := projection_second_moment_expansion_euclidean_04d73484
      (μ := μ) (ν := ν) (X := X) hX_meas (hX_law 0) p hp x hx_support
      hF_cont h_support_smooth hf_pos K hK_nonneg hK_cont hK_support h
      hh_pos hh_zero hA_inv_saved
    rcases hchild with ⟨N_mom, C_mom, hC_mom, hNmom⟩
    have hZc_eq : ∀ (n : ℕ) (ω : Ω),
        (∑ i : Fin (p + 1),
          ((asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)) i *
            (∫ y : ℝ,
              (((if X 0 ω ≤ y then (1 : ℝ) else 0) -
                  Statlib.StatFoundation.Convergence.populationCDF ν y) *
                K ((y - x) / h n) *
                polyBasis p ((y - x) / h n) i) ∂ν))
        = Z n 0 ω := by
      intro n ω
      dsimp [Z]
      apply Finset.sum_congr rfl
      intro i _hi
      rw [← hq_def n, ← hH_eq n (X 0 ω) i]
    have hsmall_ev : ∀ᶠ n : ℕ in Filter.atTop, h n < 1 :=
      hh_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    rcases Filter.eventually_atTop.mp hsmall_ev with ⟨n_small, hn_small⟩
    let C_Z : ℝ := ((p + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) * M_A) * C_H
    have hC_Z : 0 ≤ C_Z := by
      dsimp [C_Z]
      positivity
    have hZ_bd : ∀ n : ℕ, max n_A n_H ≤ n → ∀ (j : ℕ) (ω : Ω),
        |Z n j ω| ≤ C_Z * h n := by
      intro n hn j ω
      have hnA : n_A ≤ n := le_trans (le_max_left _ _) hn
      have hnH' : n_H ≤ n := le_trans (le_max_right _ _) hn
      have hA_n := hA_bound n hnA
      have hqn_bound : ∀ i : Fin (p + 1),
          |q n i| ≤ ((p + 1 : ℕ) : ℝ) * M_A := by
        intro i
        rw [hq_def n]
        change |∑ l : Fin (p + 1),
            (asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l| ≤
          ((p + 1 : ℕ) : ℝ) * M_A
        calc
          |∑ l : Fin (p + 1),
              (asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l|
              ≤ ∑ l : Fin (p + 1),
                  |(asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin (p + 1), M_A := by
                apply Finset.sum_le_sum
                intro l _hl
                have hentry :
                    |(asymptoticA ν p K x (h n))⁻¹ i l| ≤ M_A := by
                  calc
                    |(asymptoticA ν p K x (h n))⁻¹ i l|
                        ≤ ‖(asymptoticA ν p K x (h n))⁻¹‖ :=
                          Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm
                            ((asymptoticA ν p K x (h n))⁻¹) i l
                    _ ≤ M_A := hA_n.2
                have hsel : |slopeSelector p l| ≤ 1 := by
                  dsimp [slopeSelector]
                  split_ifs <;> norm_num
                calc
                  |(asymptoticA ν p K x (h n))⁻¹ i l * slopeSelector p l|
                      = |(asymptoticA ν p K x (h n))⁻¹ i l| *
                          |slopeSelector p l| := abs_mul _ _
                  _ ≤ M_A * 1 := by
                    exact mul_le_mul hentry hsel (abs_nonneg _) hMA
                  _ = M_A := mul_one _
          _ = ((p + 1 : ℕ) : ℝ) * M_A := by simp
      have hH_coord : ∀ (z : ℝ) (i : Fin (p + 1)),
          |H n z i| ≤ C_H * h n := by
        intro z i
        calc
          |H n z i| = ‖H n z i‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖H n z‖ := norm_le_pi_norm (H n z) i
          _ ≤ C_H * h n := hnH n hnH' z
      calc
        |Z n j ω| =
            |∑ i : Fin (p + 1), q n i * H n (X j ω) i| := rfl
        _ ≤ ∑ i : Fin (p + 1), |q n i * H n (X j ω) i| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (p + 1),
              (((p + 1 : ℕ) : ℝ) * M_A) * (C_H * h n) := by
              apply Finset.sum_le_sum
              intro i _hi
              rw [abs_mul]
              exact mul_le_mul (hqn_bound i) (hH_coord (X j ω) i)
                (abs_nonneg _) (by positivity)
        _ = C_Z * h n := by
              dsimp [C_Z]
              simp [Finset.sum_const]
              ring
    let C_2 : ℝ := C_V + C_mom
    have hCV_nonneg : 0 ≤ C_V := le_trans (le_of_lt hc_V) hcCV
    have hC_2_pos : 0 < C_2 := by
      dsimp [C_2]
      linarith
    have hC_2_nonneg : 0 ≤ C_2 := le_of_lt hC_2_pos
    let N_sec : ℕ := max (max (max n_A n_H) (max N_mom n_V)) (max 1 n_small)
    have hsecond_bound : ∀ n : ℕ, N_sec ≤ n →
        Integrable (fun ω : Ω => (∑ j : Fin n, Z n (j : ℕ) ω) ^ 2) μ ∧
        (∫ ω : Ω, (∑ j : Fin n, Z n (j : ℕ) ω) ^ 2 ∂μ) ≤
          C_2 * (Real.sqrt (n : ℝ) * Real.sqrt ((h n) ^ (3 : ℕ))) ^ 2 := by
      intro n hn
      have hnN : max (max (max n_A n_H) (max N_mom n_V)) (max 1 n_small) ≤ n :=
        by simpa [N_sec] using hn
      have hn1 : 1 ≤ n := by
        exact le_trans (le_max_left 1 n_small)
          (le_trans (le_max_right (max (max n_A n_H) (max N_mom n_V))
            (max 1 n_small)) hnN)
      have hnZ : max n_A n_H ≤ n := by
        exact le_trans (le_max_left (max n_A n_H) (max N_mom n_V))
          (le_trans (le_max_left (max (max n_A n_H) (max N_mom n_V))
            (max 1 n_small)) hnN)
      have hnM : N_mom ≤ n := by
        exact le_trans (le_max_left N_mom n_V)
          (le_trans (le_max_right (max n_A n_H) (max N_mom n_V))
            (le_trans (le_max_left (max (max n_A n_H) (max N_mom n_V))
              (max 1 n_small)) hnN))
      have hnV : n_V ≤ n := by
        exact le_trans (le_max_right N_mom n_V)
          (le_trans (le_max_right (max n_A n_H) (max N_mom n_V))
            (le_trans (le_max_left (max (max n_A n_H) (max N_mom n_V))
              (max 1 n_small)) hnN))
      have hnsmall : n_small ≤ n := by
        exact le_trans (le_max_right 1 n_small)
          (le_trans (le_max_right (max (max n_A n_H) (max N_mom n_V))
            (max 1 n_small)) hnN)
      have hh1 : h n < 1 := hn_small n hnsmall
      have hhpos_n : 0 < h n := hh_pos n
      have hZbd_n : ∀ (j : Fin n) (ω : Ω),
          |Z n (j : ℕ) ω| ≤ C_Z * h n := by
        intro j ω
        exact hZ_bd n hnZ (j : ℕ) ω
      have hCZh_nonneg : 0 ≤ C_Z * h n := mul_nonneg hC_Z (le_of_lt hhpos_n)
      have hprod_int : ∀ i j : Fin n,
          Integrable (fun ω : Ω => Z n (i : ℕ) ω * Z n (j : ℕ) ω) μ := by
        intro i j
        refine MeasureTheory.Integrable.of_bound
          ((hZ_meas_all n (i : ℕ)).mul (hZ_meas_all n (j : ℕ))).aestronglyMeasurable
          ((C_Z * h n) ^ 2) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |Z n (i : ℕ) ω| * |Z n (j : ℕ) ω|
              ≤ (C_Z * h n) * (C_Z * h n) :=
                mul_le_mul (hZbd_n i ω) (hZbd_n j ω) (abs_nonneg _) hCZh_nonneg
          _ = (C_Z * h n) ^ 2 := by ring
      have hinner_int : ∀ j : Fin n,
          Integrable (fun ω : Ω =>
            ∑ i : Fin n, Z n (j : ℕ) ω * Z n (i : ℕ) ω) μ := by
        intro j
        exact MeasureTheory.integrable_finset_sum Finset.univ
          (fun i _hi => hprod_int j i)
      have hS_meas : Measurable
          (fun ω : Ω => ∑ j : Fin n, Z n (j : ℕ) ω) := by
        exact Finset.measurable_sum Finset.univ
          (fun j _hj => hZ_meas_all n (j : ℕ))
      have hS_bound : ∀ ω : Ω,
          |∑ j : Fin n, Z n (j : ℕ) ω| ≤ (n : ℝ) * (C_Z * h n) := by
        intro ω
        calc
          |∑ j : Fin n, Z n (j : ℕ) ω|
              ≤ ∑ j : Fin n, |Z n (j : ℕ) ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, C_Z * h n := by
                apply Finset.sum_le_sum
                intro j _hj
                exact hZbd_n j ω
          _ = (n : ℝ) * (C_Z * h n) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hSsq_int :
          Integrable (fun ω : Ω => (∑ j : Fin n, Z n (j : ℕ) ω) ^ 2) μ := by
        have hSsq_meas : Measurable
            (fun ω : Ω => (∑ j : Fin n, Z n (j : ℕ) ω) ^ 2) := by
          simpa [sq] using hS_meas.mul hS_meas
        refine MeasureTheory.Integrable.of_bound hSsq_meas.aestronglyMeasurable
          (((n : ℝ) * (C_Z * h n)) ^ 2) ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_bound ω) 2
      have hS_sq_eq :
          (∫ ω : Ω, (∑ j : Fin n, Z n (j : ℕ) ω) ^ 2 ∂μ) =
            (n : ℝ) * ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ := by
        have hpoint : ∀ ω : Ω,
            (∑ j : Fin n, Z n (j : ℕ) ω) ^ 2 =
              ∑ j : Fin n, ∑ i : Fin n,
                Z n (j : ℕ) ω * Z n (i : ℕ) ω := by
          intro ω
          rw [sq, Finset.sum_mul_sum]
        calc
          (∫ ω : Ω, (∑ j : Fin n, Z n (j : ℕ) ω) ^ 2 ∂μ) =
              ∫ ω : Ω, ∑ j : Fin n, ∑ i : Fin n,
                Z n (j : ℕ) ω * Z n (i : ℕ) ω ∂μ := by
                simp_rw [hpoint]
          _ = ∑ j : Fin n, ∫ ω : Ω,
                ∑ i : Fin n, Z n (j : ℕ) ω * Z n (i : ℕ) ω ∂μ := by
                exact MeasureTheory.integral_finset_sum Finset.univ
                  (fun j _hj => hinner_int j)
          _ = ∑ j : Fin n, ∑ i : Fin n,
                ∫ ω : Ω, Z n (j : ℕ) ω * Z n (i : ℕ) ω ∂μ := by
                apply Finset.sum_congr rfl
                intro j _hj
                exact MeasureTheory.integral_finset_sum Finset.univ
                  (fun i _hi => hprod_int j i)
          _ = ∑ j : Fin n, ∫ ω : Ω, Z n (j : ℕ) ω * Z n (j : ℕ) ω ∂μ := by
                apply Finset.sum_congr rfl
                intro j _hj
                apply Finset.sum_eq_single j
                · intro i _hi hij
                  have hind := (hZ_indep_all n).indepFun
                    (i := j) (j := i) (Ne.symm hij)
                  have hzero :
                      (∫ ω : Ω,
                        ((fun ω : Ω => Z n (j : ℕ) ω) *
                          (fun ω : Ω => Z n (i : ℕ) ω)) ω ∂μ) = 0 := by
                    rw [hind.integral_mul_eq_mul_integral
                      (hZ_meas_all n (j : ℕ)).aestronglyMeasurable
                      (hZ_meas_all n (i : ℕ)).aestronglyMeasurable]
                    rw [hZ_center_all n (j : ℕ), hZ_center_all n (i : ℕ), mul_zero]
                  simpa [Pi.mul_apply] using hzero
                · intro hnot
                  exact absurd (Finset.mem_univ j) hnot
          _ = ∑ j : Fin n, ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ := by
                apply Finset.sum_congr rfl
                intro j _hj
                have hsqID : ProbabilityTheory.IdentDistrib
                    (fun ω : Ω => (Z n (j : ℕ) ω) ^ 2)
                    (fun ω : Ω => (Z n 0 ω) ^ 2) μ μ := by
                  have hsq_meas : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
                  simpa [Function.comp_def, sq] using
                    (hID_all n (j : ℕ)).comp hsq_meas
                have hjj : (∫ ω : Ω,
                    Z n (j : ℕ) ω * Z n (j : ℕ) ω ∂μ) =
                    ∫ ω : Ω, (Z n (j : ℕ) ω) ^ 2 ∂μ := by
                  simp [sq]
                rw [hjj, hsqID.integral_eq]
          _ = (n : ℝ) * ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hn' := hNmom n hnM
      have hZeq := hZc_eq n
      have habs0 :
          |(∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) - (h n) ^ 3 * V n| ≤
            C_mom * (h n) ^ 4 := by
        simpa [hZeq, hV_eq_var n] using hn'.2
      have hVle : V n ≤ C_V := (hVbc n hnV).2
      have hZ0_sq_le :
          (∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ) ≤ C_2 * (h n) ^ 3 := by
        have habs := abs_le.mp habs0
        have hpower : (h n) ^ 4 ≤ (h n) ^ 3 := by
          calc
            (h n) ^ 4 = (h n) ^ 3 * h n := by ring
            _ ≤ (h n) ^ 3 * 1 :=
                  mul_le_mul_of_nonneg_left (le_of_lt hh1) (by positivity)
            _ = (h n) ^ 3 := mul_one _
        calc
          (∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ)
              ≤ (h n) ^ 3 * V n + C_mom * (h n) ^ 4 := by linarith
          _ ≤ (h n) ^ 3 * C_V + C_mom * (h n) ^ 3 := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hVle (by positivity))
                  (mul_le_mul_of_nonneg_left hpower hC_mom)
          _ = C_2 * (h n) ^ 3 := by
                dsimp [C_2]
                ring
      have hr_sq :
          (Real.sqrt (n : ℝ) * Real.sqrt ((h n) ^ (3 : ℕ))) ^ 2 =
            (n : ℝ) * (h n) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      refine ⟨hSsq_int, ?_⟩
      rw [hS_sq_eq, hr_sq]
      calc
        (n : ℝ) * ∫ ω : Ω, (Z n 0 ω) ^ 2 ∂μ
            ≤ (n : ℝ) * (C_2 * (h n) ^ 3) :=
              mul_le_mul_of_nonneg_left hZ0_sq_le (by positivity)
        _ = C_2 * ((n : ℝ) * (h n) ^ 3) := by ring
    unfold Statlib.StatFoundation.Vocabulary.IsBigOInProbability
    intro ε hε
    let C_prob : ℝ := Real.sqrt ((2 * C_2) / ε)
    have hC_prob_pos : 0 < C_prob := by
      dsimp [C_prob]
      apply Real.sqrt_pos.mpr
      positivity
    refine ⟨C_prob, hC_prob_pos, ?_⟩
    filter_upwards [Filter.eventually_atTop.mpr ⟨N_sec, fun n hn => hn⟩] with n hnN
    have hnsec := hsecond_bound n hnN
    let S : Ω → ℝ := fun ω => ∑ j : Fin n, Z n (j : ℕ) ω
    let r : ℝ := Real.sqrt (n : ℝ) * Real.sqrt ((h n) ^ (3 : ℕ))
    have hSsq_int : Integrable (fun ω : Ω => (S ω) ^ 2) μ := by
      simpa [S] using hnsec.1
    have hSsq_le :
        (∫ ω : Ω, (S ω) ^ 2 ∂μ) ≤ C_2 * r ^ 2 := by
      simpa [S, r] using hnsec.2
    have hn1 : 1 ≤ n := by
      have hnmax : max (max (max n_A n_H) (max N_mom n_V)) (max 1 n_small) ≤ n :=
        by simpa [N_sec] using hnN
      exact le_trans (le_max_left 1 n_small)
        (le_trans (le_max_right (max (max n_A n_H) (max N_mom n_V))
          (max 1 n_small)) hnmax)
    have hn_nat_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hn_real_pos : 0 < (n : ℝ) := by exact_mod_cast hn_nat_pos
    have hcube_pos : 0 < (h n) ^ (3 : ℕ) := pow_pos (hh_pos n) 3
    have hr_pos : 0 < r := by
      dsimp [r]
      exact mul_pos (Real.sqrt_pos.mpr hn_real_pos)
        (Real.sqrt_pos.mpr hcube_pos)
    let t : ℝ := C_prob * r
    have ht_pos : 0 < t := mul_pos hC_prob_pos hr_pos
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    let A : Set Ω := {ω : Ω | t < |S ω|}
    let B : Set Ω := {ω : Ω | t ^ 2 ≤ (S ω) ^ 2}
    have htarget :
        {ω : Ω |
          C_prob * |Real.sqrt (n : ℝ) * Real.sqrt ((h n) ^ (3 : ℕ))| <
            ‖∑ j : Fin n, Z n (j : ℕ) ω‖} = A := by
      ext ω
      have hrabs : |Real.sqrt (n : ℝ) * Real.sqrt ((h n) ^ (3 : ℕ))| = r := by
        dsimp [r]
        exact abs_of_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      simp [A, S, t, Real.norm_eq_abs, hrabs]
    have hsub : A ⊆ B := by
      intro ω hω
      have hω' : t < |S ω| := hω
      have habs_sq : |S ω| ^ 2 = (S ω) ^ 2 := sq_abs (S ω)
      dsimp [B]
      nlinarith [abs_nonneg (S ω), habs_sq]
    have hmarkov :
        t ^ 2 * μ.real B ≤ ∫ ω : Ω, (S ω) ^ 2 ∂μ := by
      have hnonneg : (0 : Ω → ℝ) ≤ᶠ[ae μ] fun ω => (S ω) ^ 2 := by
        filter_upwards with ω
        exact sq_nonneg _
      simpa [B] using
        MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (f := fun ω : Ω => (S ω) ^ 2) hnonneg hSsq_int (t ^ 2)
    have hA_le_B : μ.real A ≤ μ.real B :=
      MeasureTheory.measureReal_mono hsub
    have hprod_le : t ^ 2 * μ.real A ≤ t ^ 2 * μ.real B :=
      mul_le_mul_of_nonneg_left hA_le_B (le_of_lt ht2_pos)
    have hmarked : t ^ 2 * μ.real A ≤ ∫ ω : Ω, (S ω) ^ 2 ∂μ :=
      le_trans hprod_le hmarkov
    have hrealA_le_div :
        μ.real A ≤ (∫ ω : Ω, (S ω) ^ 2 ∂μ) / t ^ 2 :=
      (le_div_iff₀ ht2_pos).2 (by simpa [mul_comm] using hmarked)
    have ht_sq : t ^ 2 = C_prob ^ 2 * r ^ 2 := by
      dsimp [t]
      ring
    have hratio : (C_2 * r ^ 2) / t ^ 2 = C_2 / C_prob ^ 2 := by
      rw [ht_sq]
      have hr2_ne : r ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hr_pos)
      have hCprob2_ne : C_prob ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hC_prob_pos)
      field_simp [hr2_ne, hCprob2_ne]
    have hC_prob_sq : C_prob ^ 2 = (2 * C_2) / ε := by
      dsimp [C_prob]
      rw [Real.sq_sqrt]
      positivity
    have hratio_eps : C_2 / C_prob ^ 2 = ε / 2 := by
      rw [hC_prob_sq]
      field_simp [ne_of_gt hC_2_pos, ne_of_gt hε]
    have hrealA_le_half : μ.real A ≤ ε / 2 := by
      calc
        μ.real A ≤ (∫ ω : Ω, (S ω) ^ 2 ∂μ) / t ^ 2 :=
          hrealA_le_div
        _ ≤ (C_2 * r ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_right hSsq_le (le_of_lt ht2_pos)
        _ = C_2 / C_prob ^ 2 := hratio
        _ = ε / 2 := hratio_eps
    rw [htarget]
    have hμle : μ A ≤ ENNReal.ofReal (ε / 2) :=
      Statlib.StatFoundation.BasicAnalysis.measure_le_ofReal_of_measureReal_le
        μ A hrealA_le_half
    have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
      (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
    exact lt_of_le_of_lt hμle hlt
  /- @proof-region region.target-node.session.50b8726ae989b036 end -/

end Statlib.Imported

