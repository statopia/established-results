import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3229132710_f66b8a4d_d0aa4abf
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_434943170_d537f9dd_af166dab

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
theorem smoothing_bias_rate_c07b4881 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (K : ℝ → ℝ) (h : ℕ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_nh : Filter.Tendsto (fun n : ℕ => (n : ℝ) * h n) Filter.atTop Filter.atTop)
    (hh_rate : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) * (h n) ^ (2 * p + 1))
      (fun _ : ℕ => (1 : ℝ))),
    let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
    let gamma : ℕ → ℕ → ℝ := fun n ℓ =>
      (h n) ^ ℓ * iteratedDerivWithin ℓ F (MeasureTheory.Measure.support ν) x /
        (Nat.factorial ℓ : ℝ)
    let u : ℕ → ℕ → Ω → ℝ := fun n k ω => (X k ω - x) / h n
    let B : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω j =>
      Finset.univ.sum fun k : Fin n =>
        (u n (k : ℕ) ω) ^ (j : ℕ) *
          (F (X (k : ℕ) ω) -
            Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
              (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
          K (u n (k : ℕ) ω)
    let a : ℕ → Fin (p + 1) → ℝ := fun n => asymptoticVecA ν p K x (h n)
    (∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun n : ℕ => μ.real {ω : Ω |
          ε * (Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)) <
            ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖})
        Filter.atTop (nhds (0 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      μ.real {ω : Ω |
        C * ((n : ℝ) * (h n) ^ (p + 2)) < ‖B n ω‖} < ε) := by
  /- @proof-region region.target-node.session.509f62fcdac196c0 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident hX_law
    hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero hh_nh hh_rate
  dsimp only
  let F : ℝ → ℝ := Statlib.StatFoundation.Convergence.populationCDF ν
  let gamma : ℕ → ℕ → ℝ := fun n ℓ =>
    (h n) ^ ℓ * iteratedDerivWithin ℓ F (MeasureTheory.Measure.support ν) x /
      (Nat.factorial ℓ : ℝ)
  let u : ℕ → ℕ → Ω → ℝ := fun n k ω => (X k ω - x) / h n
  let B : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω j =>
    Finset.univ.sum fun k : Fin n =>
      (u n (k : ℕ) ω) ^ (j : ℕ) *
        (F (X (k : ℕ) ω) -
          Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
            (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
        K (u n (k : ℕ) ω)
  let a : ℕ → Fin (p + 1) → ℝ := fun n => asymptoticVecA ν p K x (h n)
  let T : ℕ → ℕ → Ω → Fin (p + 1) → ℝ := fun n k ω j =>
    (u n k ω) ^ (j : ℕ) *
      (F (X k ω) -
        Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
          (u n k ω) ^ ℓ * gamma n ℓ)) *
      K (u n k ω)
  let Z : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω =>
    Finset.univ.sum fun k : Fin n => T n (k : ℕ) ω
  let M : ℕ → Fin (p + 1) → ℝ := fun n => ∫ ω, B n ω ∂μ
  let MZ : ℕ → Fin (p + 1) → ℝ := fun n => ∫ ω, Z n ω ∂μ
  have hBZ : ∀ n ω, B n ω = Z n ω := by
    intro n ω
    ext j
    simp [B, T, Z, Finset.sum_apply]
  have hMM : ∀ n, M n = MZ n := by
    intro n
    simpa only [M, MZ, hBZ n]
  have hK_zero_out : ∀ y : ℝ, y ∉ Set.Icc (-1 : ℝ) 1 → K y = 0 := by
    intro y hy
    have hsub : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [← hK_support]
      exact subset_closure
    by_contra hKne
    exact hy (hsub hKne)
  have hK_meas : Measurable K := by
    have hsub_meas : Measurable (fun y : Set.Icc (-1 : ℝ) 1 => K y) :=
      (continuousOn_iff_continuous_restrict.mp hK_cont).measurable
    have hd : Measurable (fun y : ℝ =>
        if hy : y ∈ Set.Icc (-1 : ℝ) 1 then K y else (0 : ℝ)) :=
      Measurable.dite (s := Set.Icc (-1 : ℝ) 1)
        (f := fun y : Set.Icc (-1 : ℝ) 1 => K y)
        (g := fun _ : {y : ℝ // y ∉ Set.Icc (-1 : ℝ) 1} => (0 : ℝ))
        hsub_meas measurable_const measurableSet_Icc
    convert hd using 1
    funext y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · simp [hy]
    · simp [hy, hK_zero_out y hy]
  obtain ⟨CK0, hCK0⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_cont
  let CK : ℝ := max CK0 0
  have hCK_nonneg : 0 ≤ CK := le_max_right _ _
  have hK_bound : ∀ u : ℝ, ‖K u‖ ≤ CK := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact (hCK0 u hu).trans (le_max_left _ _)
    · rw [hK_zero_out u hu, norm_zero]
      exact hCK_nonneg
  have hF_meas : Measurable F := hF_cont.measurable
  have hF_nonneg : ∀ y : ℝ, 0 ≤ F y := by
    intro y
    dsimp [F, Statlib.StatFoundation.Convergence.populationCDF]
    exact ENNReal.toReal_nonneg
  have hF_le_one : ∀ y : ℝ, F y ≤ 1 := by
    intro y
    dsimp [F, Statlib.StatFoundation.Convergence.populationCDF]
    have hsubset : Set.Iic y ⊆ (Set.univ : Set ℝ) := Set.subset_univ _
    have h1 : ν (Set.Iic y) ≤ (1 : ENNReal) := by
      simpa using (measure_mono hsubset : ν (Set.Iic y) ≤ ν Set.univ)
    simpa using ENNReal.toReal_mono (by simp) h1
  have hF_bound : ∀ y : ℝ, ‖F y‖ ≤ 1 := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg y)]
    exact hF_le_one y
  let G : ℕ → Fin (p + 1) → ℝ → ℝ := fun n j y =>
    ((y - x) / h n) ^ (j : ℕ) *
      (F y - Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
        ((y - x) / h n) ^ ℓ * gamma n ℓ)) *
      K ((y - x) / h n)
  have hG_meas : ∀ n j, Measurable (G n j) := by
    intro n j
    unfold G
    measurability
  have hG_bound : ∀ n j y, ‖G n j y‖ ≤
      CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|)) := by
    intro n j y
    let Bn : ℝ := CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|))
    have hBn_nonneg : 0 ≤ Bn := by
      dsimp [Bn]
      positivity
    by_cases hu : (y - x) / h n ∈ Set.Icc (-1 : ℝ) 1
    · have hu_norm : ‖(y - x) / h n‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨hu.1, hu.2⟩
      have hpow_le : ∀ m : ℕ, ‖((y - x) / h n) ^ m‖ ≤ 1 := by
        intro m
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hu_norm
      have hsum_norm :
          ‖Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
              ((y - x) / h n) ^ ℓ * gamma n ℓ)‖ ≤
            Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|) := by
        refine (norm_sum_le _ _).trans ?_
        gcongr with ℓ hℓ
        rw [norm_mul, Real.norm_eq_abs]
        calc
          ‖((y - x) / h n) ^ ℓ‖ * |gamma n ℓ| ≤ 1 * |gamma n ℓ| := by
            exact mul_le_mul_of_nonneg_right (hpow_le ℓ) (abs_nonneg _)
          _ = |gamma n ℓ| := one_mul _
      have hinner : ‖F y - Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
              ((y - x) / h n) ^ ℓ * gamma n ℓ)‖ ≤
            1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|) := by
        calc
          ‖F y - Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                  ((y - x) / h n) ^ ℓ * gamma n ℓ)‖
              ≤ ‖F y‖ + ‖Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                  ((y - x) / h n) ^ ℓ * gamma n ℓ)‖ := norm_sub_le _ _
          _ ≤ 1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|) := by
            gcongr
            exact hF_bound y
          _ = _ := rfl
      let A : ℝ := ((y - x) / h n) ^ (j : ℕ)
      let D : ℝ := F y - Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
        ((y - x) / h n) ^ ℓ * gamma n ℓ)
      let E : ℝ := K ((y - x) / h n)
      have hAD : |A * D * E| = |A| * |D| * |E| := by
        rw [abs_mul, abs_mul]
      have hprod : ‖G n j y‖ ≤ |A| * |D| * |E| := by
        dsimp [G]
        change |A * D * E| ≤ |A| * |D| * |E|
        exact hAD.le
      calc
        ‖G n j y‖ ≤ |A| * |D| * |E| := hprod
        _ ≤ 1 * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|)) *
            CK := by
          calc
            |A| * |D| * |E| ≤ 1 * |D| * |E| := by
              gcongr
              exact hpow_le (j : ℕ)
            _ ≤ 1 * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|)) *
                |E| := by
              gcongr
              exact hinner
            _ ≤ 1 * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|)) *
                CK := by
              gcongr
              exact hK_bound _
        _ = Bn := by ring
    · have hKu : K ((y - x) / h n) = 0 := hK_zero_out _ hu
      have : G n j y = 0 := by
        dsimp [G]
        rw [hKu, mul_zero]
      rw [this, norm_zero]
      exact hBn_nonneg
  have hexp_source :=
    smoothing_bias_expectand_asymptotic_f66b8a4d ν p hp x hx_support hF_cont
      h_support_smooth hf_pos K hK_cont hK_support
  have hvar_source :=
    smoothing_bias_l2_variance_bound_d537f9dd μ ν X p hp x hx_support h_support_smooth
      K h hX_meas hX_indep hX_law hF_cont hf_pos hK_cont hK_support hh_pos hh_zero
  dsimp only at hvar_source
  rcases hvar_source with ⟨Cvar, hCvar_pos, Nvar, hvar_bound⟩
  have hvar_bound_B : ∀ n : ℕ, Nvar ≤ n →
      ∫ ω, ‖B n ω - M n‖ ^ 2 ∂μ ≤ Cvar * (n : ℝ) * (h n) ^ (2 * p + 3) := by
    intro n hn
    have hEq : (∫ ω, ‖B n ω - M n‖ ^ 2 ∂μ) =
        ∫ ω, ‖Z n ω - MZ n‖ ^ 2 ∂μ := by
      rw [hMM n]
      congr 1
      ext ω
      rw [hBZ n ω]
    rw [hEq]
    simpa [F, gamma, u, T, Z, MZ] using hvar_bound n hn
  have hT_meas : ∀ (n k : ℕ) (j : Fin (p + 1)),
      Measurable (fun ω : Ω => T n k ω j) := by
    intro n k j
    have hcomp : Measurable (fun ω : Ω => G n j (X k ω)) :=
      (hG_meas n j).comp (hX_meas k)
    simpa [T, G, u] using hcomp
  have hT_integrable : ∀ (n k : ℕ) (j : Fin (p + 1)),
      Integrable (fun ω : Ω => T n k ω j) μ := by
    intro n k j
    refine Integrable.of_bound (hT_meas n k j).aestronglyMeasurable
      (CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|))) ?_
    filter_upwards with ω
    simpa [T, G, u] using hG_bound n j (X k ω)
  have hT_integral : ∀ (n k : ℕ) (j : Fin (p + 1)),
      ∫ ω : Ω, T n k ω j ∂μ = ∫ y : ℝ, G n j y ∂ν := by
    intro n k j
    have hcomp : (fun ω : Ω => T n k ω j) = (G n j ∘ X k) := by
      funext ω
      simp [T, G, u]
    rw [hcomp]
    exact (hX_law k).integral_comp (f := G n j) (hG_meas n j).aestronglyMeasurable
  have hB_coord_integral : ∀ (n : ℕ) (j : Fin (p + 1)),
      ∫ ω : Ω, B n ω j ∂μ = (n : ℝ) * ∫ y : ℝ, G n j y ∂ν := by
    intro n j
    have hB_as_sum : (fun ω : Ω => B n ω j) =
        fun ω : Ω => ∑ k : Fin n, T n (k : ℕ) ω j := by
      funext ω
      simp [B, T]
    rw [hB_as_sum]
    have hsum : (∫ ω : Ω, (∑ k : Fin n, T n (k : ℕ) ω j) ∂μ) =
        ∑ k : Fin n, ∫ ω : Ω, T n (k : ℕ) ω j ∂μ := by
      exact integral_finset_sum Finset.univ (fun k _ => hT_integrable n (k : ℕ) j)
    rw [hsum]
    simp only [hT_integral]
    simp [Finset.sum_const]
  have hB_coord_bound : ∀ (n : ℕ) (j : Fin (p + 1)) (ω : Ω),
      |B n ω j| ≤ (n : ℝ) *
        (CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|))) := by
    intro n j ω
    let Cn : ℝ :=
      CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|))
    have hsum_abs : |B n ω j| ≤ ∑ k : Fin n, |T n (k : ℕ) ω j| := by
      simpa [B, T] using
        (norm_sum_le Finset.univ (fun k : Fin n => T n (k : ℕ) ω j))
    refine hsum_abs.trans ?_
    calc
      (∑ k : Fin n, |T n (k : ℕ) ω j|) ≤ ∑ _k : Fin n, Cn := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [T, G, u, Cn, abs_div] using hG_bound n j (X (k : ℕ) ω)
      _ = (n : ℝ) * Cn := by
        simp [Finset.sum_const]
  have hB_vec_bound : ∀ (n : ℕ) (ω : Ω),
      ‖B n ω‖ ≤ (p + 1 : ℝ) * ((n : ℝ) *
        (CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|)))) := by
    intro n ω
    refine (Statlib.StatFoundation.RandomVariable.Gaussian.pi_norm_le_sum_abs (p + 1) (B n ω)).trans ?_
    calc
      (∑ j : Fin (p + 1), |B n ω j|) ≤
          ∑ _j : Fin (p + 1), ((n : ℝ) *
            (CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|)))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact hB_coord_bound n j ω
      _ = (p + 1 : ℝ) * ((n : ℝ) *
          (CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|)))) := by
        simp [Finset.sum_const]
  have hB_vec_meas : ∀ n : ℕ, Measurable (B n) := by
    intro n
    rw [measurable_pi_iff]
    intro j
    have hcoord : (fun ω : Ω => B n ω j) =
        fun ω : Ω => ∑ k : Fin n, T n (k : ℕ) ω j := by
      funext ω
      simp [B, T]
    rw [hcoord]
    exact Finset.measurable_sum _ (fun k _ => hT_meas n (k : ℕ) j)
  have hB_vec_integrable : ∀ n : ℕ, Integrable (fun ω : Ω => B n ω) μ := by
    intro n
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (hB_vec_meas n))
      ((p + 1 : ℝ) * ((n : ℝ) *
        (CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|))))) ?_
    filter_upwards with ω
    exact hB_vec_bound n ω
  have hM_coord : ∀ (n : ℕ) (j : Fin (p + 1)),
      M n j = ∫ ω : Ω, B n ω j ∂μ := by
    intro n j
    let Lj : (Fin (p + 1) → ℝ) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun v => v j
          map_add' := by intro v w; rfl
          map_smul' := by intro c v; rfl }
        1 (by intro v; simpa using norm_le_pi_norm v j)
    have h := ContinuousLinearMap.integral_comp_comm Lj (hB_vec_integrable n)
    have hLeft : (∫ ω : Ω, Lj (B n ω) ∂μ) = ∫ ω : Ω, B n ω j ∂μ := rfl
    have hRight : Lj (∫ ω : Ω, B n ω ∂μ) = M n j := rfl
    rw [hLeft, hRight] at h
    exact h.symm
  have hint_bound : ∀ (h0 : ℝ) (j : Fin (p + 1)),
      |∫ u in scaledSupport ν x h0, u ^ (p + 1 + (j : ℕ)) * K u| ≤ 2 * CK := by
    intro h0 j
    let s : Set ℝ := scaledSupport ν x h0
    let t : Set ℝ := Set.Icc (-1 : ℝ) 1
    let f : ℝ → ℝ := fun u => u ^ (p + 1 + (j : ℕ)) * K u
    have hs_meas : MeasurableSet s := by
      have hclosed : IsClosed (MeasureTheory.Measure.support ν) :=
        MeasureTheory.Measure.isClosed_support (μ := ν)
      exact (hclosed.preimage (by fun_prop : Continuous fun u : ℝ => x + h0 * u)).measurableSet
    have hcongr : (∫ u in s, f u) = ∫ u in s ∩ t, f u := by
      calc
        (∫ u in s, f u) = ∫ u in s, t.indicator f u := by
          refine MeasureTheory.setIntegral_congr_fun hs_meas ?_
          intro u hu
          by_cases hut : u ∈ t
          · simp [Set.indicator, hut]
          · have hKu : K u = 0 := hK_zero_out u hut
            simp [Set.indicator, hut, f, hKu]
        _ = ∫ u in s ∩ t, f u :=
          MeasureTheory.setIntegral_indicator (f := f) (s := s) (t := t) measurableSet_Icc
    rw [hcongr]
    have hvol_t : volume t = ENNReal.ofReal 2 := by
      change volume (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2
      rw [Real.volume_Icc]
      norm_num
    have hvol_le : volume (s ∩ t) ≤ ENNReal.ofReal 2 := by
      calc
        volume (s ∩ t) ≤ volume t := measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal 2 := hvol_t
    have hfinite : volume (s ∩ t) < ⊤ := by
      have : (ENNReal.ofReal (2 : ℝ)) < ⊤ := ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt hvol_le this
    have hbound_on : ∀ u ∈ s ∩ t, ‖f u‖ ≤ CK := by
      intro u hu
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.2.1, hu.2.2⟩
      have hpow : |u ^ (p + 1 + (j : ℕ))| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg u) hu_abs
      have hKabs : |K u| ≤ CK := by
        simpa [Real.norm_eq_abs] using hK_bound u
      rw [Real.norm_eq_abs]
      dsimp [f]
      rw [abs_mul]
      calc
        |u ^ (p + 1 + (j : ℕ))| * |K u| ≤ 1 * CK :=
          mul_le_mul hpow hKabs (abs_nonneg _) zero_le_one
        _ = CK := one_mul _
    have hnorm_le := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := (volume : Measure ℝ)) (f := f) (s := s ∩ t) (C := CK) hfinite hbound_on
    have hreal_le : volume.real (s ∩ t) ≤ 2 := by
      change (volume (s ∩ t)).toReal ≤ 2
      have hto := ENNReal.toReal_mono (by simp : (ENNReal.ofReal (2 : ℝ)) ≠ ⊤) hvol_le
      simpa using hto
    calc
      |∫ u in s ∩ t, f u| = ‖∫ u in s ∩ t, f u‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ CK * volume.real (s ∩ t) := hnorm_le
      _ ≤ CK * 2 := mul_le_mul_of_nonneg_left hreal_le hCK_nonneg
      _ = 2 * CK := by ring
  have ha_coord : ∀ (h0 : ℝ) (j : Fin (p + 1)),
      densityAt ν x * (cdfHigherDeriv ν p x / (Nat.factorial (p + 1) : ℝ)) *
        (∫ u in scaledSupport ν x h0, u ^ (p + 1 + (j : ℕ)) * K u) =
        (asymptoticVecA ν p K x h0) j := by
    intro h0 j
    simp [asymptoticVecA, densityAt, cdfHigherDeriv, polyBasis, pow_add]
  let Ca : ℝ := |densityAt ν x| *
    |cdfHigherDeriv ν p x / (Nat.factorial (p + 1) : ℝ)| * (2 * CK)
  have hCa_nonneg : 0 ≤ Ca := by
    dsimp [Ca]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (by norm_num) hCK_nonneg)
  have ha_bound_coord : ∀ (n : ℕ) (j : Fin (p + 1)), |a n j| ≤ Ca := by
    intro n j
    rw [show a n j = densityAt ν x *
        (cdfHigherDeriv ν p x / (Nat.factorial (p + 1) : ℝ)) *
        (∫ u in scaledSupport ν x (h n), u ^ (p + 1 + (j : ℕ)) * K u) from
      (ha_coord (h n) j).symm]
    rw [abs_mul, abs_mul]
    calc
      |densityAt ν x| * |cdfHigherDeriv ν p x / (Nat.factorial (p + 1) : ℝ)| *
          |∫ u in scaledSupport ν x (h n), u ^ (p + 1 + (j : ℕ)) * K u| ≤
        |densityAt ν x| * |cdfHigherDeriv ν p x / (Nat.factorial (p + 1) : ℝ)| * (2 * CK) := by
        gcongr
        exact hint_bound (h n) j
      _ = Ca := rfl
  have hA_vec_bound : ∀ n : ℕ, ‖a n‖ ≤ (p + 1 : ℝ) * Ca := by
    intro n
    refine (Statlib.StatFoundation.RandomVariable.Gaussian.pi_norm_le_sum_abs (p + 1) (a n)).trans ?_
    calc
      (∑ j : Fin (p + 1), |a n j|) ≤ ∑ _j : Fin (p + 1), Ca := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact ha_bound_coord n j
      _ = (p + 1 : ℝ) * Ca := by
        simp [Finset.sum_const]
  have hh_tendstoWithin : Filter.Tendsto h Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh_zero
      (Filter.Eventually.of_forall fun n => hh_pos n)
  have h_exp_tend_coord : ∀ j : Fin (p + 1),
      Filter.Tendsto
        (fun n : ℕ => ((∫ y : ℝ, G n j y ∂ν) - (h n) ^ (p + 2) * a n j) /
          (h n) ^ (p + 2))
        Filter.atTop (nhds (0 : ℝ)) := by
    intro j
    have hcomp := (hexp_source j).comp hh_tendstoWithin
    simpa [Function.comp, G, a, gamma, F, ha_coord] using hcomp
  let delta : ℕ → Fin (p + 1) → ℝ := fun n j =>
    ((∫ y : ℝ, G n j y ∂ν) - (h n) ^ (p + 2) * a n j) / (h n) ^ (p + 2)
  have hdelta_coord : ∀ j : Fin (p + 1),
      Filter.Tendsto (fun n : ℕ => |delta n j|) Filter.atTop (nhds (0 : ℝ)) := by
    intro j
    have h := (continuous_abs.tendsto (0 : ℝ)).comp (h_exp_tend_coord j)
    simpa [Function.comp, delta, abs_zero] using h
  have hdelta_sum : Filter.Tendsto
      (fun n : ℕ => ∑ j : Fin (p + 1), |delta n j|)
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := tendsto_finset_sum Finset.univ (fun j _ => hdelta_coord j)
    simpa using h
  have hmean_norm_bound : ∀ n : ℕ,
      ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤
        (n : ℝ) * (h n) ^ (p + 2) * ∑ j : Fin (p + 1), |delta n j| := by
    intro n
    let c : ℝ := (n : ℝ) * (h n) ^ (p + 2)
    have hc_nonneg : 0 ≤ c := by
      dsimp [c]
      exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_of_lt (hh_pos n)) (p + 2))
    change ‖M n - c • a n‖ ≤ c * ∑ j : Fin (p + 1), |delta n j|
    have hcoord : ∀ j : Fin (p + 1), (M n - c • a n) j = c * delta n j := by
      intro j
      have hc_ne : (h n) ^ (p + 2) ≠ 0 := pow_ne_zero _ (ne_of_gt (hh_pos n))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hM_coord n j, hB_coord_integral n j]
      dsimp [c, delta]
      field_simp [hc_ne]
    have hsum_eq : (∑ j : Fin (p + 1), |(M n - c • a n) j|) =
        c * ∑ j : Fin (p + 1), |delta n j| := by
      calc
        (∑ j : Fin (p + 1), |(M n - c • a n) j|) =
            ∑ j : Fin (p + 1), c * |delta n j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcoord j, abs_mul, abs_of_nonneg hc_nonneg]
        _ = c * ∑ j : Fin (p + 1), |delta n j| := by
          simpa using (Finset.mul_sum (Finset.univ : Finset (Fin (p + 1)))
            (fun j : Fin (p + 1) => |delta n j|) c).symm
    exact (Statlib.StatFoundation.RandomVariable.Gaussian.pi_norm_le_sum_abs (p + 1)
      (M n - c • a n)).trans (le_of_eq hsum_eq)
  have hInt_sq : ∀ n : ℕ,
      Integrable (fun ω : Ω => ‖B n ω - M n‖ ^ 2) μ := by
    intro n
    let CB : ℝ := (p + 1 : ℝ) * ((n : ℝ) *
      (CK * (1 + Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ => |gamma n ℓ|))))
    have hmeas_center : Measurable (fun ω : Ω => B n ω - M n) :=
      (hB_vec_meas n).sub measurable_const
    have hmeas_sq : Measurable (fun ω : Ω => ‖B n ω - M n‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp hmeas_center
    refine Integrable.of_bound (Measurable.aestronglyMeasurable hmeas_sq)
      ((CB + ‖M n‖) ^ 2) ?_
    filter_upwards with ω
    have hcenter : ‖B n ω - M n‖ ≤ CB + ‖M n‖ := by
      have h1 : ‖B n ω - M n‖ ≤ ‖B n ω‖ + ‖M n‖ := norm_sub_le _ _
      have h2 : ‖B n ω‖ ≤ CB := hB_vec_bound n ω
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hcenter 2
  have hCheb : ∀ (n : ℕ) {T : ℝ}, 0 < T →
      μ.real {ω : Ω | T < ‖B n ω - M n‖} ≤
        (∫ ω : Ω, ‖B n ω - M n‖ ^ 2 ∂μ) / T ^ 2 := by
    intro n T hT
    let q : ℝ := 1 / T ^ 2
    let g : Ω → ℝ := fun ω => q * ‖B n ω - M n‖ ^ 2
    have hq_nonneg : 0 ≤ q := by
      dsimp [q]
      exact div_nonneg zero_le_one (sq_nonneg T)
    have hg_int : Integrable g μ := by
      have h := (hInt_sq n).const_mul q
      simpa [g] using h
    have hg_nonneg : ∀ ω : Ω, 0 ≤ g ω := by
      intro ω
      dsimp [g]
      exact mul_nonneg hq_nonneg (sq_nonneg _)
    have hmeasure : μ {ω : Ω | T < ‖B n ω - M n‖} ≤
        ENNReal.ofReal (∫ ω : Ω, g ω ∂μ) := by
      refine Integrable.measure_le_integral hg_int ?_ ?_
      · filter_upwards with ω
        exact hg_nonneg ω
      · intro ω hω
        dsimp [g, q]
        have hZ_nonneg : 0 ≤ ‖B n ω - M n‖ := norm_nonneg _
        have hsq : T ^ 2 < ‖B n ω - M n‖ ^ 2 := by
          have hzpos : 0 < ‖B n ω - M n‖ := lt_trans hT hω
          have hpos : 0 < (‖B n ω - M n‖ - T) * (‖B n ω - M n‖ + T) :=
            mul_pos (sub_pos.mpr hω) (add_pos hzpos hT)
          have hdiff : ‖B n ω - M n‖ ^ 2 - T ^ 2 =
              (‖B n ω - M n‖ - T) * (‖B n ω - M n‖ + T) := by ring
          linarith
        have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT
        have hdiv : 1 < ‖B n ω - M n‖ ^ 2 / T ^ 2 :=
          (one_lt_div hT2_pos).mpr hsq
        have hmul : (1 / T ^ 2) * ‖B n ω - M n‖ ^ 2 =
            ‖B n ω - M n‖ ^ 2 / T ^ 2 := by ring
        linarith
    have hintg : (∫ ω : Ω, g ω ∂μ) =
        (∫ ω : Ω, ‖B n ω - M n‖ ^ 2 ∂μ) / T ^ 2 := by
      dsimp [g, q]
      rw [integral_const_mul]
      ring
    have hI_nonneg : 0 ≤ ∫ ω : Ω, g ω ∂μ :=
      integral_nonneg (fun ω => hg_nonneg ω)
    have hreal : (μ {ω : Ω | T < ‖B n ω - M n‖}).toReal ≤
        (ENNReal.ofReal (∫ ω : Ω, g ω ∂μ)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
    change (μ {ω : Ω | T < ‖B n ω - M n‖}).toReal ≤
      (∫ ω : Ω, ‖B n ω - M n‖ ^ 2 ∂μ) / T ^ 2
    rw [ENNReal.toReal_ofReal hI_nonneg, hintg] at hreal
    exact hreal
  have hr_sq : ∀ n : ℕ,
      (Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) * (h n) ^ 3 := by
    intro n
    have hh32 : ((h n) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (h n) ^ 3 := by
      calc
        ((h n) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) =
            ((h n) ^ ((3 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
        _ = (h n) ^ (((3 : ℝ) / 2) * ((2 : ℕ) : ℝ)) := by
          rw [Real.rpow_mul (le_of_lt (hh_pos n))]
        _ = (h n) ^ 3 := by norm_num
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hh32]
  obtain ⟨C0, hC0⟩ := hh_rate.bound
  let Mrate : ℝ := max C0 0 + 1
  have hMrate_pos : 0 < Mrate := by
    dsimp [Mrate]
    linarith [le_max_right C0 0]
  have hrate_eventually : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Mrate := by
    filter_upwards [hC0] with n hn
    have hnonneg : 0 ≤ (n : ℝ) * (h n) ^ (2 * p + 1) := by
      exact mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (le_of_lt (hh_pos n)) (2 * p + 1))
    have hnorm : ‖(n : ℝ) * (h n) ^ (2 * p + 1)‖ =
        (n : ℝ) * (h n) ^ (2 * p + 1) := Real.norm_of_nonneg hnonneg
    have h1 : ‖(n : ℝ) * (h n) ^ (2 * p + 1)‖ ≤ C0 * ‖(1 : ℝ)‖ := hn
    simp only [norm_one, mul_one, hnorm] at h1
    have hC0le : C0 ≤ Mrate := by
      dsimp [Mrate]
      linarith [le_max_left C0 0]
    exact h1.trans hC0le
  have hrate_factor : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (h n) ^ (p + 2) /
          (Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)) ≤ Real.sqrt Mrate := by
    filter_upwards [hrate_eventually, Filter.eventually_ge_atTop (1 : ℕ)] with n hM hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hhpos : 0 < h n := hh_pos n
    let c : ℝ := (n : ℝ) * (h n) ^ (p + 2)
    let r : ℝ := Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)
    have hc_nonneg : 0 ≤ c := by
      dsimp [c]
      exact mul_nonneg (le_of_lt hn_pos) (pow_nonneg (le_of_lt hhpos) _)
    have hr_pos : 0 < r := by
      dsimp [r]
      exact mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hhpos _)
    have hnum : c ^ 2 = (n : ℝ) ^ 2 * ((h n) ^ 3 * (h n) ^ (2 * p + 1)) := by
      dsimp [c]
      rw [mul_pow]
      have hp2 : ((h n) ^ (p + 2)) ^ (2 : ℕ) = (h n) ^ (2 * p + 4) := by
        rw [← pow_mul]
        have he : (p + 2) * 2 = 2 * p + 4 := by omega
        rw [he]
      rw [hp2]
      have he2 : 2 * p + 4 = 3 + (2 * p + 1) := by omega
      rw [he2, pow_add]
    have hden : r ^ 2 = (n : ℝ) * (h n) ^ 3 := by
      dsimp [r]
      exact hr_sq n
    have hsquare : (c / r) ^ 2 = (n : ℝ) * (h n) ^ (2 * p + 1) := by
      rw [div_pow, hnum, hden]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hh3_ne : (h n) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hhpos)
      field_simp [hn_ne, hh3_ne]
    have hle_sq : (c / r) ^ 2 ≤ Mrate := by
      rw [hsquare]
      exact hM
    have hle := (Real.le_sqrt (div_nonneg hc_nonneg (le_of_lt hr_pos))
      (le_of_lt hMrate_pos)).mpr hle_sq
    simpa [c, r] using hle
  constructor
  · intro ε hε
    have hsqrtM_pos : 0 < Real.sqrt Mrate := Real.sqrt_pos.mpr hMrate_pos
    let δ : ℝ := ε / (2 * Real.sqrt Mrate)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact div_pos hε (mul_pos (by norm_num) hsqrtM_pos)
    have hdelta_lt : ∀ᶠ n : ℕ in Filter.atTop,
        (∑ j : Fin (p + 1), |delta n j|) < δ :=
      hdelta_sum.eventually (Iio_mem_nhds hδ_pos)
    have hmean_small : ∀ᶠ n : ℕ in Filter.atTop,
        ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤
          (ε / 2) * (Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)) := by
      filter_upwards [hdelta_lt, hrate_factor, Filter.eventually_ge_atTop (1 : ℕ)] with
        n hdelt hrate hn1
      let r : ℝ := Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)
      let c : ℝ := (n : ℝ) * (h n) ^ (p + 2)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hhpos : 0 < h n := hh_pos n
      have hr_pos : 0 < r := by
        dsimp [r]
        exact mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hhpos _)
      have hc_nonneg : 0 ≤ c := by
        dsimp [c]
        exact mul_nonneg (le_of_lt hn_pos) (pow_nonneg (le_of_lt hhpos) _)
      have hsum_nonneg : 0 ≤ ∑ j : Fin (p + 1), |delta n j| :=
        Finset.sum_nonneg (fun j _ => abs_nonneg _)
      have hc_le : c ≤ Real.sqrt Mrate * r := by
        have hquot : c / r ≤ Real.sqrt Mrate := by simpa [c, r] using hrate
        exact (div_le_iff₀ hr_pos).mp hquot
      have hsqrt_small : Real.sqrt Mrate * (∑ j : Fin (p + 1), |delta n j|) < ε / 2 := by
        have hmul := mul_lt_mul_of_pos_left hdelt hsqrtM_pos
        have hval : Real.sqrt Mrate * δ = ε / 2 := by
          dsimp [δ]
          field_simp [ne_of_gt hsqrtM_pos]
        linarith
      have hprod_le : c * (∑ j : Fin (p + 1), |delta n j|) ≤
          r * (Real.sqrt Mrate * (∑ j : Fin (p + 1), |delta n j|)) := by
        have hmul := mul_le_mul_of_nonneg_right hc_le hsum_nonneg
        linarith
      have hprod_le2 : r * (Real.sqrt Mrate * (∑ j : Fin (p + 1), |delta n j|)) ≤
          r * (ε / 2) := by
        exact mul_le_mul_of_nonneg_left (le_of_lt hsqrt_small) (le_of_lt hr_pos)
      calc
        ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖
            = ‖M n - c • a n‖ := by rfl
        _ ≤ c * ∑ j : Fin (p + 1), |delta n j| := hmean_norm_bound n
        _ ≤ r * (Real.sqrt Mrate * (∑ j : Fin (p + 1), |delta n j|)) := hprod_le
        _ ≤ r * (ε / 2) := hprod_le2
        _ = (ε / 2) * (Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)) := by
          dsimp [r]
          ring
    have hall : ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ Nvar ≤ n ∧
          ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤
            (ε / 2) * (Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)) := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 Nvar), hmean_small] with n hn hmean
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 Nvar) hn
      have hnN : Nvar ≤ n := le_trans (le_max_right 1 Nvar) hn
      exact ⟨hn1, hnN, hmean⟩
    rcases Filter.eventually_atTop.mp hall with ⟨N0, hN0⟩
    let Pfun : ℕ → ℝ := fun n => μ.real {ω : Ω |
      ε * (Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)) <
        ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖}
    let bnd : ℕ → ℝ := fun n => (Cvar * 4 / ε ^ 2) * (h n) ^ (2 * p)
    have hbnd_nonneg : ∀ n : ℕ, 0 ≤ bnd n := by
      intro n
      dsimp [bnd]
      have hCε : 0 ≤ Cvar * 4 / ε ^ 2 := by
        exact div_nonneg (mul_nonneg (le_of_lt hCvar_pos) (by norm_num)) (sq_nonneg ε)
      exact mul_nonneg hCε (pow_nonneg (le_of_lt (hh_pos n)) _)
    let P' : ℕ → ℝ := fun n => if n < N0 then 0 else Pfun n
    have hP'_nonneg : ∀ n : ℕ, 0 ≤ P' n := by
      intro n
      dsimp [P']
      by_cases hn : n < N0
      · simp [hn]
      · simp only [hn, if_false]
        change 0 ≤ (μ {ω : Ω | _}).toReal
        exact ENNReal.toReal_nonneg
    have hP'_le : ∀ n : ℕ, P' n ≤ bnd n := by
      intro n
      by_cases hnN0 : n < N0
      · dsimp [P']
        simp [hnN0, hbnd_nonneg n]
      · have hN0_n := hN0 n (le_of_not_gt hnN0)
        rcases hN0_n with ⟨hn1, hnNvar, hmeanle⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hhpos : 0 < h n := hh_pos n
        let r : ℝ := Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)
        have hr_pos : 0 < r := by
          dsimp [r]
          exact mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos hhpos _)
        have hT_pos : 0 < (ε / 2) * r := mul_pos (half_pos hε) hr_pos
        have hsubset : {ω : Ω |
            ε * r < ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖} ⊆
            {ω : Ω | (ε / 2) * r < ‖B n ω - M n‖} := by
          intro ω hω
          have htri : ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤
              ‖B n ω - M n‖ +
                ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ := by
            have hsum := norm_add_le (B n ω - M n)
              (M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n)
            have hid : (B n ω - M n) +
                (M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n) =
                B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n := by abel
            simpa [hid] using hsum
          have hmeanr : ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤ (ε / 2) * r := by
            simpa [r] using hmeanle
          have hω' : 2 * ((ε / 2) * r) <
              ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ := by
            have he : 2 * ((ε / 2) * r) = ε * r := by ring
            rw [he]
            exact hω
          have hle1 : ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤
              ‖B n ω - M n‖ + (ε / 2) * r :=
            htri.trans (add_le_add_right hmeanr _)
          have hlin : 2 * ((ε / 2) * r) < ‖B n ω - M n‖ + (ε / 2) * r :=
            lt_of_lt_of_le hω' hle1
          exact (add_lt_add_iff_right ((ε / 2) * r)).mp (by
            simpa [two_mul] using hlin)
        have hmono : μ.real {ω : Ω |
            ε * r < ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖} ≤
            μ.real {ω : Ω | (ε / 2) * r < ‖B n ω - M n‖} := by
          change (μ {ω : Ω |
            ε * r < ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖}).toReal ≤
            (μ {ω : Ω | (ε / 2) * r < ‖B n ω - M n‖}).toReal
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
        have hcheb := hCheb n hT_pos
        have hvar := hvar_bound_B n hnNvar
        have hdivle : (∫ ω : Ω, ‖B n ω - M n‖ ^ 2 ∂μ) / ((ε / 2) * r) ^ 2 ≤
            (Cvar * (n : ℝ) * (h n) ^ (2 * p + 3)) / ((ε / 2) * r) ^ 2 := by
          exact div_le_div_of_nonneg_right hvar (sq_nonneg _)
        have hden_sq : ((ε / 2) * r) ^ 2 =
            (ε / 2) ^ 2 * ((n : ℝ) * (h n) ^ 3) := by
          rw [mul_pow]
          dsimp [r]
          rw [hr_sq n]
        have hfrac : (Cvar * (n : ℝ) * (h n) ^ (2 * p + 3)) /
            ((ε / 2) * r) ^ 2 = bnd n := by
          rw [hden_sq]
          have hhpow : (h n) ^ (2 * p + 3) = (h n) ^ 3 * (h n) ^ (2 * p) := by
            have he : 2 * p + 3 = 3 + 2 * p := by omega
            rw [he, pow_add]
          rw [hhpow]
          have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
          have hh_ne : h n ≠ 0 := ne_of_gt hhpos
          dsimp [bnd]
          field_simp [hn_ne, hh_ne, ne_of_gt hε]
          ring
        have hPbound : Pfun n ≤ bnd n := by
          dsimp [Pfun]
          calc
            μ.real {ω : Ω | ε * r <
                ‖B n ω - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖}
                ≤ μ.real {ω : Ω | (ε / 2) * r < ‖B n ω - M n‖} := hmono
            _ ≤ (∫ ω : Ω, ‖B n ω - M n‖ ^ 2 ∂μ) / ((ε / 2) * r) ^ 2 := hcheb
            _ ≤ (Cvar * (n : ℝ) * (h n) ^ (2 * p + 3)) /
                ((ε / 2) * r) ^ 2 := hdivle
            _ = bnd n := hfrac
        dsimp [P']
        simp only [hnN0, if_false]
        have hr_def : r = Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2) := rfl
        simpa [Pfun, r, hr_def] using hPbound
    have hpow_tend : Filter.Tendsto (fun n : ℕ => (h n) ^ (2 * p))
        Filter.atTop (nhds (0 : ℝ)) := by
      have hpow := hh_zero.pow (2 * p)
      simpa [zero_pow (by positivity : 2 * p ≠ 0)] using hpow
    have hbnd_tend : Filter.Tendsto bnd Filter.atTop (nhds (0 : ℝ)) := by
      have h := hpow_tend.const_mul (Cvar * 4 / ε ^ 2)
      simpa [bnd] using h
    have hP'_tend : Filter.Tendsto P' Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbnd_tend
        hP'_nonneg hP'_le
    have hPeq : ∀ᶠ n : ℕ in Filter.atTop, P' n = Pfun n := by
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      dsimp [P']
      simp [not_lt.mpr hn]
    exact hP'_tend.congr' (hPeq.mono fun n hn => by simpa [Pfun] using hn)
  · intro ε hε
    let Md : ℝ := 1 + (p + 1 : ℝ) * Ca
    have hMd_nonneg : 0 ≤ Md := by
      dsimp [Md]
      have hmul : 0 ≤ (p + 1 : ℝ) * Ca :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg p) zero_le_one) hCa_nonneg
      linarith
    let Cbig : ℝ := Md + 1
    have hCbig_pos : 0 < Cbig := by
      dsimp [Cbig]
      linarith
    have hdelta_le_one : ∀ᶠ n : ℕ in Filter.atTop,
        (∑ j : Fin (p + 1), |delta n j|) ≤ 1 := by
      have hlt := hdelta_sum.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hlt] with n hn
      linarith
    have hmean_bound_eventually : ∀ᶠ n : ℕ in Filter.atTop,
        ‖M n‖ ≤ Md * ((n : ℝ) * (h n) ^ (p + 2)) := by
      filter_upwards [hdelta_le_one, Filter.eventually_ge_atTop (1 : ℕ)] with n hsd hn1
      let c : ℝ := (n : ℝ) * (h n) ^ (p + 2)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hhpos : 0 < h n := hh_pos n
      have hc_nonneg : 0 ≤ c := by
        dsimp [c]
        exact mul_nonneg (le_of_lt hn_pos) (pow_nonneg (le_of_lt hhpos) _)
      have h1 : ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤ c := by
        have hmul : c * (∑ j : Fin (p + 1), |delta n j|) ≤ c * 1 :=
          mul_le_mul_of_nonneg_left hsd hc_nonneg
        exact (hmean_norm_bound n).trans (by simpa [c] using hmul)
      have h2 : ‖((n : ℝ) * (h n) ^ (p + 2)) • a n‖ ≤
          c * ((p + 1 : ℝ) * Ca) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
        exact mul_le_mul_of_nonneg_left (hA_vec_bound n) hc_nonneg
      have htri : ‖M n‖ ≤
          ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ +
            ‖((n : ℝ) * (h n) ^ (p + 2)) • a n‖ := by
        have hsum := norm_add_le (M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n)
          (((n : ℝ) * (h n) ^ (p + 2)) • a n)
        have hid : (M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n) +
            (((n : ℝ) * (h n) ^ (p + 2)) • a n) = M n := by abel
        simpa [hid] using hsum
      calc
        ‖M n‖ ≤ ‖M n - ((n : ℝ) * (h n) ^ (p + 2)) • a n‖ +
            ‖((n : ℝ) * (h n) ^ (p + 2)) • a n‖ := htri
        _ ≤ c + c * ((p + 1 : ℝ) * Ca) := add_le_add h1 h2
        _ = Md * c := by dsimp [Md, c]; ring
    have hbound_tend : Filter.Tendsto (fun n : ℕ => Cvar / ((n : ℝ) * h n))
        Filter.atTop (nhds (0 : ℝ)) := by
      have hinv := hh_nh.inv_tendsto_atTop
      have hmul := hinv.const_mul Cvar
      simpa [div_eq_mul_inv] using hmul
    have hbound_lt : ∀ᶠ n : ℕ in Filter.atTop, Cvar / ((n : ℝ) * h n) < ε :=
      hbound_tend.eventually (Iio_mem_nhds hε)
    have hall : ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ Nvar ≤ n ∧
          ‖M n‖ ≤ Md * ((n : ℝ) * (h n) ^ (p + 2)) ∧
          Cvar / ((n : ℝ) * h n) < ε := by
      filter_upwards [Filter.eventually_ge_atTop (max 1 Nvar), hmean_bound_eventually,
        hbound_lt] with n hn hmean hbound
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 Nvar) hn
      have hnN : Nvar ≤ n := le_trans (le_max_right 1 Nvar) hn
      exact ⟨hn1, hnN, hmean, hbound⟩
    rcases Filter.eventually_atTop.mp hall with ⟨N, hN⟩
    refine ⟨Cbig, hCbig_pos, N, ?_⟩
    intro n hnN
    rcases hN n hnN with ⟨hn1, hnNvar, hMbound, hboundlt⟩
    let c : ℝ := (n : ℝ) * (h n) ^ (p + 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hhpos : 0 < h n := hh_pos n
    have hc_pos : 0 < c := by
      dsimp [c]
      exact mul_pos hn_pos (pow_pos hhpos _)
    have hsubset : {ω : Ω | Cbig * c < ‖B n ω‖} ⊆
        {ω : Ω | c < ‖B n ω - M n‖} := by
      intro ω hω
      by_contra hnot
      have hfluct : ‖B n ω - M n‖ ≤ c := le_of_not_gt hnot
      have hMbound' : ‖M n‖ ≤ Md * c := by simpa [c] using hMbound
      have htri : ‖B n ω‖ ≤ ‖B n ω - M n‖ + ‖M n‖ := by
        have hsum := norm_add_le (B n ω - M n) (M n)
        have hid : (B n ω - M n) + M n = B n ω := by abel
        simpa [hid] using hsum
      have hle : ‖B n ω‖ ≤ Cbig * c := by
        calc
          ‖B n ω‖ ≤ ‖B n ω - M n‖ + ‖M n‖ := htri
          _ ≤ c + Md * c := add_le_add hfluct hMbound'
          _ = Cbig * c := by dsimp [Cbig]; ring
      exact (not_lt.mpr hle) hω
    have hmono : μ.real {ω : Ω | Cbig * c < ‖B n ω‖} ≤
        μ.real {ω : Ω | c < ‖B n ω - M n‖} := by
      change (μ {ω : Ω | Cbig * c < ‖B n ω‖}).toReal ≤
        (μ {ω : Ω | c < ‖B n ω - M n‖}).toReal
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
    have hcheb := hCheb n hc_pos
    have hvar := hvar_bound_B n hnNvar
    have hdivle : (∫ ω : Ω, ‖B n ω - M n‖ ^ 2 ∂μ) / c ^ 2 ≤
        (Cvar * (n : ℝ) * (h n) ^ (2 * p + 3)) / c ^ 2 := by
      exact div_le_div_of_nonneg_right hvar (sq_nonneg _)
    have hratio : (Cvar * (n : ℝ) * (h n) ^ (2 * p + 3)) / c ^ 2 =
        Cvar / ((n : ℝ) * h n) := by
      dsimp [c]
      rw [mul_pow]
      have hpow2 : ((h n) ^ (p + 2)) ^ (2 : ℕ) = (h n) ^ (2 * p + 4) := by
        rw [← pow_mul]
        have he : (p + 2) * 2 = 2 * p + 4 := by omega
        rw [he]
      rw [hpow2]
      have hpowadd : (h n) ^ (2 * p + 4) =
          (h n) * (h n) ^ (2 * p + 3) := by
        have he : 2 * p + 4 = 1 + (2 * p + 3) := by omega
        rw [he, pow_add, pow_one]
      rw [hpowadd]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hh_ne : h n ≠ 0 := ne_of_gt hhpos
      field_simp [hn_ne, hh_ne]
    calc
      μ.real {ω : Ω | Cbig * c < ‖B n ω‖}
          ≤ μ.real {ω : Ω | c < ‖B n ω - M n‖} := hmono
      _ ≤ (∫ ω : Ω, ‖B n ω - M n‖ ^ 2 ∂μ) / c ^ 2 := hcheb
      _ ≤ (Cvar * (n : ℝ) * (h n) ^ (2 * p + 3)) / c ^ 2 := hdivle
      _ = Cvar / ((n : ℝ) * h n) := hratio
      _ < ε := hboundlt
  /- @proof-region region.target-node.session.509f62fcdac196c0 end -/

end Statlib.Imported

