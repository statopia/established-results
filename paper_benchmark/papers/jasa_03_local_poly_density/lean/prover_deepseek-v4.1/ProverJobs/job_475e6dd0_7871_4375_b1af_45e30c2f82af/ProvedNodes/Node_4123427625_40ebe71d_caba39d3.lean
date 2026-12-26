import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_133961620_74f84ef8_658d0d80
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1595561631_c07b4881_4c8e9f47
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3824961346_2f433c89_7e233fef
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_688060477_4ecee895_fa1e347b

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
theorem standardized_estimator_projection_comparison_40ebe71d : ∀ {Ω : Type*} [MeasurableSpace Ω]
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
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) ν μ)
    (hX_support : ∀ i : ℕ, ∀ᵐ ω ∂μ, X i ω ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_zero : ∀ u : ℝ, 1 < |u| → K u = 0)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hh_bal : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) Filter.atTop Filter.atTop)
    (hh_rate : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) * (h n) ^ (2 * p + 1))
      (fun _ : ℕ => (1 : ℝ)))
    (H : ℕ → ℝ → Fin (p + 1) → ℝ)
    (hH_eq : ∀ (n : ℕ) (z : ℝ) (i : Fin (p + 1)),
      H n z i =
        ∫ y : ℝ,
          (((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n) *
            polyBasis p ((y - x) / h n) i) ∂ν)
    (hH_bound : ∃ C_H : ℝ, 0 ≤ C_H ∧ ∃ n_H : ℕ, ∀ n : ℕ, n_H ≤ n →
      ∀ z : ℝ, ‖H n z‖ ≤ C_H * h n)
    (q : ℕ → Fin (p + 1) → ℝ)
    (hq_def : ∀ n : ℕ,
      q n = (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p))
    (V : ℕ → ℝ)
    (hV_def : ∀ n : ℕ,
      V n = ∑ i : Fin (p + 1),
        q n i * ((asymptoticB ν p K x (h n)).mulVec (q n)) i)
    (hA_inv : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∃ n_A : ℕ,
      ∀ n : ℕ, n_A ≤ n →
        IsUnit (asymptoticA ν p K x (h n)) ∧
          ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A)
    (hV_bounds : ∃ c_V C_V : ℝ, ∃ n_V : ℕ,
      0 < c_V ∧ c_V ≤ C_V ∧
        ∀ n : ℕ, n_V ≤ n → c_V ≤ V n ∧ V n ≤ C_V)
    (hZ_meas : ∀ n : ℕ,
      AEMeasurable (standardizedEstimator ν X p K x h n) μ),
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun n : ℕ => μ.real {ω : Ω |
          ε < |standardizedEstimator ν X p K x h n ω -
            (∑ j : Fin n, ∑ i : Fin (p + 1),
              q n i * H n (X (j : ℕ) ω) i) /
            Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n)|})
        Filter.atTop (nhds (0 : ℝ)) := by
  /- @proof-region region.target-node.session.f3e8b88003c97210 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident
    hX_law hX_support hF_cont hf_pos hK_nonneg hK_zero hK_cont hK_support hh_pos hh_zero
    hh_bal hh_rate H hH_eq hH_bound q hq_def V hV_def hA_inv hV_bounds hZ_meas ε hε
  have hh_le_one : ∀ᶠ n : ℕ in Filter.atTop, h n ≤ 1 := by
    filter_upwards [hh_zero.eventually (Iio_mem_nhds one_pos)] with n hn
    exact le_of_lt hn
  have hh_mono : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * (h n) ^ 2 ≤ (n : ℝ) * h n := by
    filter_upwards [hh_le_one] with n hn
    have hh_sq : (h n) ^ 2 ≤ h n := by
      nlinarith [hh_pos n, hn]
    exact mul_le_mul_of_nonneg_left hh_sq (Nat.cast_nonneg n)
  have hh_nh : Filter.Tendsto (fun n : ℕ => (n : ℝ) * h n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    rcases Filter.tendsto_atTop_atTop.mp hh_bal M with ⟨N0, hN0⟩
    rcases Filter.eventually_atTop.mp hh_mono with ⟨N1, hN1⟩
    refine ⟨max N0 N1, ?_⟩
    intro n hn
    exact le_trans (hN0 n (le_trans (le_max_left _ _) hn))
      (hN1 n (le_trans (le_max_right _ _) hn))
  let A : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun n => asymptoticA ν p K x (h n)
  let avec : ℕ → Fin (p + 1) → ℝ :=
    fun n => asymptoticVecA ν p K x (h n)
  let gamma : ℕ → ℕ → ℝ := fun n ℓ =>
    (h n) ^ ℓ * iteratedDerivWithin ℓ (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x / (Nat.factorial ℓ : ℝ)
  let u : ℕ → ℕ → Ω → ℝ := fun n k ω => (X k ω - x) / h n
  let Bs : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω j =>
    ∑ k : Fin n,
      (u n (k : ℕ) ω) ^ (j : ℕ) *
        (Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) -
          Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
            (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
        K (u n (k : ℕ) ω)
  let mR : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun n ω =>
    Matrix.of (fun a b : Fin (p + 1) =>
      ∑ i ∈ Finset.range n,
        (((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) * K ((X i ω - x) / h n))
  let mF : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun n ω =>
    Matrix.of (fun a b : Fin (p + 1) =>
      ∑ i : Fin n,
        (((X (i : ℕ) ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) *
          K ((X (i : ℕ) ω - x) / h n))
  have hGramRaw :=
    gram_matrix_concentration_inverse_4ecee895 μ ν X p hp x hx_support h_support_smooth
      K h hX_meas hX_indep hX_ident hX_law hX_support hF_cont hf_pos hK_nonneg
      hK_cont hK_support hh_pos hh_zero hh_nh
  dsimp only at hGramRaw
  obtain ⟨hE_bigO, hSingTend, Delta, hDelta_meas, hDelta_bigO, hDelta_inv⟩ := hGramRaw
  have hSmooth :=
    smoothing_bias_rate_c07b4881 μ ν X p hp x hx_support h_support_smooth K h
      hX_meas hX_indep hX_ident hX_law hF_cont hf_pos hK_nonneg hK_cont hK_support
      hh_pos hh_zero hh_nh hh_rate
  dsimp only at hSmooth
  obtain ⟨hSmoothQ_tend, hSmoothBigO⟩ := hSmooth
  have hH_bound_eventual :
      ∃ C_H : ℝ, 0 ≤ C_H ∧
        ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, ‖H n z‖ ≤ C_H * h n := by
    obtain ⟨C_H, hC_H, n_H, hnH⟩ := hH_bound
    exact ⟨C_H, hC_H, Filter.eventually_atTop.2 ⟨n_H, hnH⟩⟩
  have hProj :=
    projection_variance_expansion_74f84ef8 μ ν X p hp x hx_support h_support_smooth
      K h hX_meas hX_indep hX_ident hX_law hF_cont hf_pos hK_nonneg hK_cont hK_support
      hh_pos hh_zero H hH_eq hH_bound_eventual hA_inv q hq_def V hV_def hV_bounds
  dsimp only at hProj
  obtain ⟨hZ_info, hZ_indep, hZ_var, hZ_var_tend, hZ_bigO⟩ := hProj
  let C : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω i =>
    ∑ k : Fin n,
      polyBasis p (u n (k : ℕ) ω) i *
        (Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) -
          Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω)) *
        K (u n (k : ℕ) ω)
  let P : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω i =>
    ∑ r : Fin n, H n (X (r : ℕ) ω) i
  let Un : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω => C n ω - P n ω
  have hDegen :=
    degenerate_empirical_response_l2_bound_2f433c89 μ ν X p hp x hx_support
      h_support_smooth K h hX_meas hX_indep hX_ident hX_law hX_support hF_cont
      hf_pos hK_nonneg hK_zero hK_cont hK_support hh_pos hh_zero hh_bal
  dsimp only at hDegen
  have hDegen' :
      ∃ C_U : ℝ, 0 ≤ C_U ∧ ∃ N_U : ℕ, 1 ≤ N_U ∧
        ∀ n : ℕ, N_U ≤ n →
          Integrable (fun ω : Ω => ∑ i : Fin (p + 1), (Un n ω i) ^ 2) μ ∧
          (∫ ω : Ω, ∑ i : Fin (p + 1), (Un n ω i) ^ 2 ∂μ) ≤ C_U * h n := by
    simpa [Un, C, P, u, hH_eq] using hDegen
  obtain ⟨C_U, hC_U, N_U, hN_U_ge1, hU_bound⟩ := hDegen'
  let respU : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω i =>
    ∑ k : Fin n,
      polyBasis p (u n (k : ℕ) ω) i *
        Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) *
        K (u n (k : ℕ) ω)
  have hMF_eq : ∀ (n : ℕ) (ω : Ω), mF n ω = mR n ω := by
    intro n ω
    ext a b
    dsimp [mF, mR]
    exact Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (((X i ω - x) / h n) ^ ((a : ℕ) + (b : ℕ))) *
        K ((X i ω - x) / h n)) n
  have hgram_scale : ∀ (n : ℕ) (ω : Ω) (i j : Fin (p + 1)),
      gramMatrix X p K x (h n) n ω i j =
        (h n) ^ ((i : ℕ) + (j : ℕ)) * mF n ω i j := by
    intro n ω i j
    dsimp [gramMatrix, mF]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    let uu : ℝ := (X (k : ℕ) ω - x) / h n
    have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
    have hu : h n * uu = X (k : ℕ) ω - x := by
      dsimp [uu]
      field_simp [hh_ne]
    calc
      polyBasis p (X (k : ℕ) ω - x) i *
          polyBasis p (X (k : ℕ) ω - x) j *
          K ((X (k : ℕ) ω - x) / h n)
          = (X (k : ℕ) ω - x) ^ ((i : ℕ) + (j : ℕ)) * K uu := by
            dsimp [polyBasis, uu]
            rw [← pow_add]
      _ = (h n * uu) ^ ((i : ℕ) + (j : ℕ)) * K uu := by rw [hu]
      _ = ((h n) ^ ((i : ℕ) + (j : ℕ)) * uu ^ ((i : ℕ) + (j : ℕ))) * K uu := by
            rw [mul_pow]
      _ = (h n) ^ ((i : ℕ) + (j : ℕ)) * (uu ^ ((i : ℕ) + (j : ℕ)) * K uu) := by
            ring
  have hresp_scale : ∀ (n : ℕ) (ω : Ω) (i : Fin (p + 1)),
      responseVector X p K x (h n) n ω i = (h n) ^ (i : ℕ) * respU n ω i := by
    intro n ω i
    dsimp [responseVector, respU]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    let uu : ℝ := (X (k : ℕ) ω - x) / h n
    have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
    have hu : h n * uu = X (k : ℕ) ω - x := by
      dsimp [uu]
      field_simp [hh_ne]
    calc
      polyBasis p (X (k : ℕ) ω - x) i *
          Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) *
          K ((X (k : ℕ) ω - x) / h n)
          = (X (k : ℕ) ω - x) ^ (i : ℕ) *
              Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) *
              K uu := by dsimp [polyBasis, uu]
      _ = (h n * uu) ^ (i : ℕ) *
              Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) *
              K uu := by rw [hu]
      _ = (h n) ^ (i : ℕ) *
              (polyBasis p uu i *
                Statlib.StatFoundation.Convergence.empiricalCDF X n ω (X (k : ℕ) ω) *
                K uu) := by
            dsimp [polyBasis]
            rw [mul_pow]
            ring
  let gv : ℕ → Fin (p + 1) → ℝ := fun n i => gamma n (i : ℕ)
  have hresp_decomp : ∀ (n : ℕ) (ω : Ω),
      respU n ω = (mF n ω).mulVec (gv n) + Bs n ω + C n ω := by
    intro n ω
    ext i
    have hsplit :
        respU n ω i =
          (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) *
              K (u n (k : ℕ) ω)) + C n ω i := by
      dsimp [respU, C]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _hk
      dsimp [polyBasis]
      ring
    have hTaylor :
        (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) *
              K (u n (k : ℕ) ω)) =
          (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              (Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) -
                Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                  (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
              K (u n (k : ℕ) ω)) +
          (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              (Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
              K (u n (k : ℕ) ω)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _hk
      ring
    have hT :
        (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              (Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
              K (u n (k : ℕ) ω)) =
          ((mF n ω).mulVec (gv n)) i := by
      calc
        (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              (Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
              K (u n (k : ℕ) ω))
            = ∑ k : Fin n,
                (u n (k : ℕ) ω) ^ (i : ℕ) *
                  (∑ j : Fin (p + 1),
                    (u n (k : ℕ) ω) ^ (j : ℕ) * gamma n (j : ℕ)) *
                  K (u n (k : ℕ) ω) := by
              apply Finset.sum_congr rfl
              intro k _hk
              rw [Fin.sum_univ_eq_sum_range
                (fun ℓ : ℕ => (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ) (p + 1)]
        _ = ∑ k : Fin n,
              ∑ j : Fin (p + 1),
                (u n (k : ℕ) ω) ^ (i : ℕ) *
                  ((u n (k : ℕ) ω) ^ (j : ℕ) * gamma n (j : ℕ)) *
                  K (u n (k : ℕ) ω) := by
              apply Finset.sum_congr rfl
              intro k _hk
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ j : Fin (p + 1),
              ∑ k : Fin n,
                (u n (k : ℕ) ω) ^ (i : ℕ) *
                  ((u n (k : ℕ) ω) ^ (j : ℕ) * gamma n (j : ℕ)) *
                  K (u n (k : ℕ) ω) := by
              rw [Finset.sum_comm]
        _ = ∑ j : Fin (p + 1),
              (∑ k : Fin n,
                (u n (k : ℕ) ω) ^ ((i : ℕ) + (j : ℕ)) *
                  K (u n (k : ℕ) ω)) * gamma n (j : ℕ) := by
              apply Finset.sum_congr rfl
              intro j _hj
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro k _hk
              rw [pow_add]
              ring
        _ = ((mF n ω).mulVec (gv n)) i := by
              rfl
    calc
      respU n ω i =
          (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) *
              K (u n (k : ℕ) ω)) + C n ω i := hsplit
      _ = ((∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              (Statlib.StatFoundation.Convergence.populationCDF ν (X (k : ℕ) ω) -
                Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                  (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
              K (u n (k : ℕ) ω)) +
          (∑ k : Fin n,
            (u n (k : ℕ) ω) ^ (i : ℕ) *
              (Finset.sum (Finset.range (p + 1)) (fun ℓ : ℕ =>
                (u n (k : ℕ) ω) ^ ℓ * gamma n ℓ)) *
              K (u n (k : ℕ) ω))) + C n ω i := by rw [hTaylor]
      _ = Bs n ω i + ((mF n ω).mulVec (gv n)) i + C n ω i := by
            rw [hT]
      _ = ((mF n ω).mulVec (gv n)) i + Bs n ω i + C n ω i := by ring
  let i1 : Fin (p + 1) := ⟨1, Nat.lt_succ_of_le hp⟩
  have hslope_sum : ∀ (v : Fin (p + 1) → ℝ),
      (∑ j : Fin (p + 1), slopeSelector p j * v j) = v i1 := by
    intro v
    dsimp [i1]
    rw [Finset.sum_eq_single (⟨1, Nat.lt_succ_of_le hp⟩ : Fin (p + 1))]
    · simp [slopeSelector]
    · intro b _hb hb
      have hne : (b : ℕ) ≠ 1 := by
        intro h
        apply hb
        ext
        exact h
      simp [slopeSelector, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let D : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun n => Matrix.diagonal (fun i : Fin (p + 1) => (h n) ^ (i : ℕ))
  have hgram_mat : ∀ (n : ℕ) (ω : Ω),
      gramMatrix X p K x (h n) n ω = D n * mF n ω * D n := by
    intro n ω
    ext i j
    rw [hgram_scale n ω i j]
    dsimp [D]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, pow_add, mul_assoc, mul_left_comm, mul_comm]
  have hdetD : ∀ n : ℕ, Matrix.det (D n) ≠ 0 := by
    intro n
    dsimp [D]
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _hi
    exact pow_ne_zero _ (ne_of_gt (hh_pos n))
  have hdet_gram : ∀ (n : ℕ) (ω : Ω), Matrix.det (mF n ω) ≠ 0 →
      Matrix.det (gramMatrix X p K x (h n) n ω) ≠ 0 := by
    intro n ω hm
    rw [hgram_mat n ω, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (hdetD n) hm) (hdetD n)
  have hlocal_eq : ∀ (n : ℕ) (ω : Ω), Matrix.det (mF n ω) ≠ 0 →
      localPolyDensityHat X p K x (h n) n ω =
        (h n)⁻¹ * (((mF n ω)⁻¹.mulVec (respU n ω)) i1) := by
    intro n ω hm
    let z : Fin (p + 1) → ℝ := (mF n ω)⁻¹.mulVec (respU n ω)
    let y : Fin (p + 1) → ℝ :=
      fun j : Fin (p + 1) => ((h n)⁻¹) ^ (j : ℕ) * z j
    have hm_unit : IsUnit (Matrix.det (mF n ω)) := isUnit_iff_ne_zero.mpr hm
    have hm_mul_inv : mF n ω * (mF n ω)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (mF n ω) hm_unit
    have hm_inv_mulVec : (mF n ω).mulVec z = respU n ω := by
      have h1 : (mF n ω).mulVec ((mF n ω)⁻¹.mulVec (respU n ω)) =
          (mF n ω * (mF n ω)⁻¹).mulVec (respU n ω) := by
        rw [Matrix.mulVec_mulVec]
      rw [h1, hm_mul_inv]
      simp [z]
    have hgy : (gramMatrix X p K x (h n) n ω).mulVec y =
        responseVector X p K x (h n) n ω := by
      ext i
      have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
      calc
        ((gramMatrix X p K x (h n) n ω).mulVec y) i
            = ∑ j : Fin (p + 1),
                ((h n) ^ ((i : ℕ) + (j : ℕ)) * mF n ω i j) *
                  (((h n)⁻¹) ^ (j : ℕ) * z j) := by
              dsimp [Matrix.mulVec, y]
              apply Finset.sum_congr rfl
              intro j _hj
              dsimp only
              rw [hgram_scale n ω i j]
        _ = ∑ j : Fin (p + 1),
              (h n) ^ (i : ℕ) * (mF n ω i j * z j) := by
              apply Finset.sum_congr rfl
              intro j _hj
              have hpj : (h n) ^ (j : ℕ) * ((h n)⁻¹) ^ (j : ℕ) = 1 := by
                rw [inv_pow]
                exact mul_inv_cancel₀ (pow_ne_zero _ hh_ne)
              rw [pow_add]
              calc
                (h n) ^ (i : ℕ) * (h n) ^ (j : ℕ) * mF n ω i j *
                    (((h n)⁻¹) ^ (j : ℕ) * z j)
                    = (h n) ^ (i : ℕ) *
                        ((h n) ^ (j : ℕ) * ((h n)⁻¹) ^ (j : ℕ)) *
                        (mF n ω i j * z j) := by ring
                _ = (h n) ^ (i : ℕ) * (mF n ω i j * z j) := by rw [hpj]; ring
        _ = (h n) ^ (i : ℕ) * ∑ j : Fin (p + 1), mF n ω i j * z j := by
              rw [Finset.mul_sum]
        _ = (h n) ^ (i : ℕ) * ((mF n ω).mulVec z) i := by rfl
        _ = (h n) ^ (i : ℕ) * respU n ω i := by rw [hm_inv_mulVec]
        _ = responseVector X p K x (h n) n ω i := (hresp_scale n ω i).symm
    let gram := gramMatrix X p K x (h n) n ω
    have hdetG : Matrix.det gram ≠ 0 := hdet_gram n ω hm
    have hG_unit : IsUnit (Matrix.det gram) := isUnit_iff_ne_zero.mpr hdetG
    have hinv_mul : gram⁻¹ * gram = 1 := Matrix.nonsing_inv_mul gram hG_unit
    have hbeta : (gramMatrix X p K x (h n) n ω)⁻¹.mulVec
        (responseVector X p K x (h n) n ω) = y := by
      calc
        gram⁻¹.mulVec (responseVector X p K x (h n) n ω)
            = gram⁻¹.mulVec (gram.mulVec y) := by rw [hgy]
        _ = (gram⁻¹ * gram).mulVec y := by rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ).mulVec y := by rw [hinv_mul]
        _ = y := by simp
    calc
      localPolyDensityHat X p K x (h n) n ω =
          ∑ j : Fin (p + 1),
            slopeSelector p j *
              ((gramMatrix X p K x (h n) n ω)⁻¹.mulVec
                (responseVector X p K x (h n) n ω) j) := rfl
      _ = ((gramMatrix X p K x (h n) n ω)⁻¹.mulVec
            (responseVector X p K x (h n) n ω)) i1 := hslope_sum _
      _ = y i1 := by rw [hbeta]
      _ = (h n)⁻¹ * z i1 := by
            simp [y, i1]
  have hA_trans : ∀ n : ℕ,
      (asymptoticA ν p K x (h n)).transpose =
        asymptoticA ν p K x (h n) := by
    intro n
    ext i j
    dsimp [asymptoticA, Matrix.transpose]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    ring
  have hAinv_trans : ∀ n : ℕ,
      ((asymptoticA ν p K x (h n))⁻¹).transpose =
        (asymptoticA ν p K x (h n))⁻¹ := by
    intro n
    rw [Matrix.transpose_nonsing_inv, hA_trans n]
  have hV_eq_var : ∀ n : ℕ, varianceCoeff ν p K x (h n) = V n := by
    intro n
    let Amat : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      asymptoticA ν p K x (h n)
    let Bmat : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
      asymptoticB ν p K x (h n)
    let e : Fin (p + 1) → ℝ := slopeSelector p
    have hAT : Amat⁻¹.transpose = Amat⁻¹ := hAinv_trans n
    have hq : q n = Amat⁻¹.mulVec e := hq_def n
    have hmul : ((Amat⁻¹ * Bmat) * Amat⁻¹).mulVec e =
        Amat⁻¹.mulVec (Bmat.mulVec (Amat⁻¹.mulVec e)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hdot : e ⬝ᵥ (Amat⁻¹.mulVec (Bmat.mulVec (Amat⁻¹.mulVec e))) =
        (Amat⁻¹.mulVec e) ⬝ᵥ (Bmat.mulVec (Amat⁻¹.mulVec e)) := by
      rw [Matrix.dotProduct_mulVec]
      have hvec : Matrix.vecMul e Amat⁻¹ = Amat⁻¹.mulVec e := by
        calc
          Matrix.vecMul e Amat⁻¹ = Amat⁻¹.transpose.mulVec e :=
            (Matrix.mulVec_transpose Amat⁻¹ e).symm
          _ = Amat⁻¹.mulVec e := by rw [hAT]
      rw [hvec]
    calc
      varianceCoeff ν p K x (h n) =
          e ⬝ᵥ (((Amat⁻¹ * Bmat) * Amat⁻¹).mulVec e) := by
            simp [varianceCoeff, e, Amat, Bmat, dotProduct]
      _ = e ⬝ᵥ (Amat⁻¹.mulVec (Bmat.mulVec (Amat⁻¹.mulVec e))) := by rw [hmul]
      _ = (Amat⁻¹.mulVec e) ⬝ᵥ (Bmat.mulVec (Amat⁻¹.mulVec e)) := hdot
      _ = q n ⬝ᵥ (Bmat.mulVec (q n)) := by rw [hq]
      _ = V n := by
            rw [hV_def n]
            simp [dotProduct, Bmat]
  have hq_eq_entry : ∀ (n : ℕ) (j : Fin (p + 1)),
      q n j = (asymptoticA ν p K x (h n))⁻¹ j i1 := by
    intro n j
    calc
      q n j = ((asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)) j := by
            rw [hq_def n]
      _ = ∑ l : Fin (p + 1),
            (asymptoticA ν p K x (h n))⁻¹ j l * slopeSelector p l := rfl
      _ = ∑ l : Fin (p + 1),
            slopeSelector p l * (asymptoticA ν p K x (h n))⁻¹ j l := by
            apply Finset.sum_congr rfl
            intro l _hl
            ring
      _ = (asymptoticA ν p K x (h n))⁻¹ j i1 :=
            hslope_sum (fun l => (asymptoticA ν p K x (h n))⁻¹ j l)
  have hAinv_row : ∀ (n : ℕ) (v : Fin (p + 1) → ℝ),
      (((asymptoticA ν p K x (h n))⁻¹.mulVec v) i1) =
        ∑ j : Fin (p + 1), q n j * v j := by
    intro n v
    calc
      (((asymptoticA ν p K x (h n))⁻¹.mulVec v) i1)
          = ∑ j : Fin (p + 1),
              (asymptoticA ν p K x (h n))⁻¹ i1 j * v j := rfl
      _ = ∑ j : Fin (p + 1),
              (asymptoticA ν p K x (h n))⁻¹ j i1 * v j := by
            apply Finset.sum_congr rfl
            intro j _hj
            have hsym : (asymptoticA ν p K x (h n))⁻¹ i1 j =
                (asymptoticA ν p K x (h n))⁻¹ j i1 := by
              have h := congrFun (congrFun (hAinv_trans n) i1) j
              simpa [Matrix.transpose_apply] using h.symm
            rw [hsym]
      _ = ∑ j : Fin (p + 1), q n j * v j := by
            apply Finset.sum_congr rfl
            intro j _hj
            rw [← hq_eq_entry n j]
  have hgamma1 : ∀ n : ℕ, gv n i1 = h n * densityAt ν x := by
    intro n
    simp [gv, i1, gamma, densityAt]
  let SP : ℕ → Ω → ℝ := fun n ω =>
    ∑ j : Fin n, ∑ i : Fin (p + 1), q n i * H n (X (j : ℕ) ω) i
  let Qvec : ℕ → Ω → Fin (p + 1) → ℝ := fun n ω =>
    Bs n ω - ((n : ℝ) * (h n) ^ (p + 2)) • avec n
  let Rscalar : ℕ → Ω → ℝ := fun n ω =>
    ((((A n)⁻¹).mulVec (Qvec n ω)) i1) +
      (((Delta n ω).mulVec (Bs n ω)) i1) +
      (((Delta n ω).mulVec (P n ω)) i1) +
      (((Delta n ω).mulVec (Un n ω)) i1) +
      ((((A n)⁻¹).mulVec (Un n ω)) i1)
  have hproj_scalar : ∀ (n : ℕ) (ω : Ω),
      ((((A n)⁻¹).mulVec (P n ω)) i1) = SP n ω := by
    intro n ω
    change ((((asymptoticA ν p K x (h n))⁻¹).mulVec (P n ω)) i1) = SP n ω
    rw [hAinv_row n (P n ω)]
    dsimp [P, SP]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hbias_scalar : ∀ n : ℕ,
      ((((A n)⁻¹).mulVec (avec n)) i1) = biasCoeff ν p K x (h n) := by
    intro n
    dsimp [A, avec, biasCoeff]
    exact (hslope_sum
      (fun j : Fin (p + 1) =>
        ((asymptoticA ν p K x (h n))⁻¹.mulVec (asymptoticVecA ν p K x (h n))) j)).symm
  have hnum_eq : ∀ (n : ℕ) (ω : Ω), 1 ≤ n → Matrix.det (mF n ω) ≠ 0 →
      localPolyDensityHat X p K x (h n) n ω - densityAt ν x -
          (h n) ^ p * biasCoeff ν p K x (h n) =
        ((n : ℝ) * (h n) ^ 2)⁻¹ * (SP n ω + Rscalar n ω) := by
    intro n ω hn1 hm
    let z : Fin (p + 1) → ℝ := (mF n ω)⁻¹.mulVec (respU n ω)
    let vvec : Fin (p + 1) → ℝ := Bs n ω + P n ω + Un n ω
    let Ucoord : ℝ :=
      ((((A n)⁻¹ + Delta n ω).mulVec vvec) i1)
    have hPC : P n ω + Un n ω = C n ω := by
      dsimp [Un]
      abel
    have hresp2 :
        respU n ω = (mF n ω).mulVec (gv n) + vvec := by
      rw [hresp_decomp n ω, ← hPC]
      dsimp [vvec]
      abel
    have hm_unit : IsUnit (Matrix.det (mF n ω)) := isUnit_iff_ne_zero.mpr hm
    have hm_inv_mul : (mF n ω)⁻¹ * (mF n ω) = 1 :=
      Matrix.nonsing_inv_mul (mF n ω) hm_unit
    have hm1 : (mF n ω)⁻¹.mulVec ((mF n ω).mulVec (gv n)) = gv n := by
      calc
        (mF n ω)⁻¹.mulVec ((mF n ω).mulVec (gv n))
            = ((mF n ω)⁻¹ * (mF n ω)).mulVec (gv n) := by
              rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ).mulVec (gv n) := by
              rw [hm_inv_mul]
        _ = gv n := by simp
    have hz_eq :
        z = gv n + (mF n ω)⁻¹.mulVec vvec := by
      dsimp [z]
      rw [hresp2, Matrix.mulVec_add, hm1]
    have hdetR : Matrix.det (mR n ω) ≠ 0 := by
      simpa [hMF_eq n ω] using hm
    have hMF_inv :
        (mF n ω)⁻¹ =
          ((n : ℝ) * h n)⁻¹ • (((A n)⁻¹) + Delta n ω) := by
      rw [hMF_eq n ω]
      simpa [A] using hDelta_inv n ω hdetR
    have hz_coord :
        z i1 = gv n i1 +
          ((n : ℝ) * h n)⁻¹ *
            ((((A n)⁻¹ + Delta n ω).mulVec vvec) i1) := by
      rw [hz_eq, Pi.add_apply, hMF_inv, Matrix.smul_mulVec]
      simp [Pi.smul_apply, smul_eq_mul]
    have hlocal_z :
        localPolyDensityHat X p K x (h n) n ω =
          (h n)⁻¹ * (gv n i1 +
            ((n : ℝ) * h n)⁻¹ * Ucoord) := by
      rw [hlocal_eq n ω hm]
      change (h n)⁻¹ * (z i1) =
        (h n)⁻¹ * (gv n i1 + ((n : ℝ) * h n)⁻¹ * Ucoord)
      rw [hz_coord]
    have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    have hlocal_form :
        localPolyDensityHat X p K x (h n) n ω =
          densityAt ν x + ((n : ℝ) * (h n) ^ 2)⁻¹ * Ucoord := by
      calc
        localPolyDensityHat X p K x (h n) n ω =
            (h n)⁻¹ * (gv n i1 + ((n : ℝ) * h n)⁻¹ * Ucoord) := hlocal_z
        _ = (h n)⁻¹ * gv n i1 +
              (h n)⁻¹ * (((n : ℝ) * h n)⁻¹ * Ucoord) := by ring
        _ = densityAt ν x + ((n : ℝ) * (h n) ^ 2)⁻¹ * Ucoord := by
              rw [hgamma1 n]
              have h1 : (h n)⁻¹ * (h n * densityAt ν x) = densityAt ν x := by
                field_simp [hh_ne]
              have hfact :
                  (h n)⁻¹ * ((n : ℝ) * h n)⁻¹ =
                    ((n : ℝ) * (h n) ^ 2)⁻¹ := by
                field_simp [hh_ne, hn_ne]
              have h2 : (h n)⁻¹ * (((n : ℝ) * h n)⁻¹ * Ucoord) =
                  ((h n)⁻¹ * ((n : ℝ) * h n)⁻¹) * Ucoord := by
                rw [← mul_assoc]
              rw [h1, h2, hfact]
    have hUcoord :
        ((((A n)⁻¹ + Delta n ω).mulVec vvec) i1) =
          SP n ω + ((n : ℝ) * (h n) ^ (p + 2)) *
            biasCoeff ν p K x (h n) + Rscalar n ω := by
      have hABs : ((((A n)⁻¹).mulVec (Bs n ω)) i1) =
          ((((A n)⁻¹).mulVec (Qvec n ω)) i1) +
            ((n : ℝ) * (h n) ^ (p + 2)) *
              biasCoeff ν p K x (h n) := by
        have hQ : Bs n ω =
            Qvec n ω + ((n : ℝ) * (h n) ^ (p + 2)) • avec n := by
          dsimp [Qvec]
          abel
        calc
          ((((A n)⁻¹).mulVec (Bs n ω)) i1)
              = ((((A n)⁻¹).mulVec
                  (Qvec n ω + ((n : ℝ) * (h n) ^ (p + 2)) • avec n)) i1) := by
                    rw [hQ]
          _ = ((((A n)⁻¹).mulVec (Qvec n ω)) i1) +
                ((((A n)⁻¹).mulVec
                  (((n : ℝ) * (h n) ^ (p + 2)) • avec n)) i1) := by
                rw [Matrix.mulVec_add]
                rfl
          _ = ((((A n)⁻¹).mulVec (Qvec n ω)) i1) +
                ((n : ℝ) * (h n) ^ (p + 2)) *
                  ((((A n)⁻¹).mulVec (avec n)) i1) := by
                rw [Matrix.mulVec_smul]
                simp [Pi.smul_apply, smul_eq_mul]
          _ = ((((A n)⁻¹).mulVec (Qvec n ω)) i1) +
                ((n : ℝ) * (h n) ^ (p + 2)) *
                  biasCoeff ν p K x (h n) := by rw [hbias_scalar n]
      calc
        ((((A n)⁻¹ + Delta n ω).mulVec vvec) i1)
            = ((((A n)⁻¹).mulVec vvec) i1) +
                (((Delta n ω).mulVec vvec) i1) := by
              rw [Matrix.add_mulVec]
              rfl
        _ = ((((A n)⁻¹).mulVec (Bs n ω)) i1) +
              ((((A n)⁻¹).mulVec (P n ω)) i1) +
              ((((A n)⁻¹).mulVec (Un n ω)) i1) +
              (((Delta n ω).mulVec (Bs n ω)) i1) +
              (((Delta n ω).mulVec (P n ω)) i1) +
              (((Delta n ω).mulVec (Un n ω)) i1) := by
              dsimp [vvec]
              simp only [Matrix.mulVec_add, Pi.add_apply]
              abel
        _ = SP n ω + ((n : ℝ) * (h n) ^ (p + 2)) *
              biasCoeff ν p K x (h n) + Rscalar n ω := by
              rw [hABs, hproj_scalar n ω]
              dsimp [Rscalar]
              abel
    have hc_factor :
        ((n : ℝ) * (h n) ^ 2)⁻¹ * ((n : ℝ) * (h n) ^ (p + 2)) =
          (h n) ^ p := by
      have hpow : (h n) ^ (p + 2) = (h n) ^ p * (h n) ^ 2 := by
        rw [pow_add]
      rw [hpow]
      field_simp [hh_ne, hn_ne]
    calc
      localPolyDensityHat X p K x (h n) n ω - densityAt ν x -
          (h n) ^ p * biasCoeff ν p K x (h n)
          = ((n : ℝ) * (h n) ^ 2)⁻¹ * Ucoord -
              (h n) ^ p * biasCoeff ν p K x (h n) := by
            rw [hlocal_form]
            ring
      _ = ((n : ℝ) * (h n) ^ 2)⁻¹ * Ucoord -
            (((n : ℝ) * (h n) ^ 2)⁻¹ *
              (((n : ℝ) * (h n) ^ (p + 2)) *
                biasCoeff ν p K x (h n))) := by
            rw [← hc_factor]
            ring
      _ = ((n : ℝ) * (h n) ^ 2)⁻¹ *
            (Ucoord - ((n : ℝ) * (h n) ^ (p + 2)) *
              biasCoeff ν p K x (h n)) := by ring
      _ = ((n : ℝ) * (h n) ^ 2)⁻¹ * (SP n ω + Rscalar n ω) := by
            dsimp [Ucoord]
            rw [hUcoord]
            ring
  have hscalar_alg : ∀ (n : ℕ), 1 ≤ n → ∀ (X Vn : ℝ), 0 < Vn →
      (((n : ℝ) * (h n) ^ 2)⁻¹ * X) /
          Real.sqrt ((1 / ((n : ℝ) * h n)) * Vn) =
        X / Real.sqrt ((n : ℝ) * (h n) ^ 3 * Vn) := by
    intro n hn1 X Vn hVn
    let c : ℝ := (n : ℝ) * (h n) ^ 2
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hh_pos' : 0 < h n := hh_pos n
    have hc_pos : 0 < c := by
      dsimp [c]
      positivity
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hh_ne : h n ≠ 0 := ne_of_gt hh_pos'
    have hsq : c ^ 2 * ((1 / ((n : ℝ) * h n)) * Vn) =
        (n : ℝ) * (h n) ^ 3 * Vn := by
      dsimp [c]
      field_simp [hn_ne, hh_ne]
    have hden : Real.sqrt ((n : ℝ) * (h n) ^ 3 * Vn) =
        c * Real.sqrt ((1 / ((n : ℝ) * h n)) * Vn) := by
      calc
        Real.sqrt ((n : ℝ) * (h n) ^ 3 * Vn)
            = Real.sqrt (c ^ 2 * ((1 / ((n : ℝ) * h n)) * Vn)) := by
              rw [hsq]
        _ = Real.sqrt (c ^ 2) *
              Real.sqrt ((1 / ((n : ℝ) * h n)) * Vn) := by
              rw [Real.sqrt_mul (sq_nonneg c)]
        _ = c * Real.sqrt ((1 / ((n : ℝ) * h n)) * Vn) := by
              rw [Real.sqrt_sq_eq_abs, abs_of_pos hc_pos]
    have hy_eq : Real.sqrt ((1 / ((n : ℝ) * h n)) * Vn) =
        Real.sqrt ((n : ℝ) * (h n) ^ 3 * Vn) / c := by
      rw [hden]
      field_simp [ne_of_gt hc_pos]
    have hz_pos : 0 < (n : ℝ) * (h n) ^ 3 * Vn := by positivity
    have hs_ne : Real.sqrt ((n : ℝ) * (h n) ^ 3 * Vn) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hz_pos)
    rw [hy_eq]
    dsimp [c] at hc_pos ⊢
    field_simp [hz_pos, hs_ne]
  have hstd_eq : ∀ (n : ℕ) (ω : Ω), 1 ≤ n → Matrix.det (mF n ω) ≠ 0 →
      0 < V n →
      standardizedEstimator ν X p K x h n ω -
          SP n ω / Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) =
        Rscalar n ω / Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) := by
    intro n ω hn1 hm hVpos
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hh_pos' : 0 < h n := hh_pos n
    have hz_pos : 0 < (n : ℝ) * (h n) ^ 3 * V n := by positivity
    have hs_ne : Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hz_pos)
    dsimp [standardizedEstimator]
    rw [hV_eq_var n]
    rw [hnum_eq n ω hn1 hm]
    rw [hscalar_alg n hn1 (SP n ω + Rscalar n ω) (V n) hVpos]
    field_simp [hs_ne]
    ring
  let base : ℕ → ℝ := fun n => Real.sqrt (n : ℝ) * (h n) ^ ((3 : ℝ) / 2)
  let cBig : ℕ → ℝ := fun n => (n : ℝ) * (h n) ^ (p + 2)
  let rN : ℕ → ℝ := fun n => h n + Real.sqrt (1 / ((n : ℝ) * h n))
  have hbase_nonneg : ∀ n : ℕ, 0 ≤ base n := by
    intro n
    dsimp [base]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_of_lt (hh_pos n)) _)
  have hbase_pos : ∀ n : ℕ, 1 ≤ n → 0 < base n := by
    intro n hn1
    dsimp [base]
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (Real.sqrt_pos.mpr hn_pos) (Real.rpow_pos_of_pos (hh_pos n) _)
  have hbase_sq : ∀ n : ℕ, (base n) ^ 2 = (n : ℝ) * (h n) ^ 3 := by
    intro n
    dsimp [base]
    have hh32 : ((h n) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (h n) ^ 3 := by
      calc
        ((h n) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) =
            ((h n) ^ ((3 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
        _ = (h n) ^ (((3 : ℝ) / 2) * ((2 : ℕ) : ℝ)) := by
              rw [Real.rpow_mul (le_of_lt (hh_pos n))]
        _ = (h n) ^ 3 := by norm_num
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hh32]
  have hbase_eq_sqrt : ∀ n : ℕ, 1 ≤ n →
      Real.sqrt ((n : ℝ) * (h n) ^ 3) = base n := by
    intro n _hn
    calc
      Real.sqrt ((n : ℝ) * (h n) ^ 3) = Real.sqrt ((base n) ^ 2) := by
        rw [hbase_sq n]
      _ = base n := Real.sqrt_sq (hbase_nonneg n)
  have hrN_tendsto : Filter.Tendsto rN Filter.atTop (nhds (0 : ℝ)) := by
    have hInv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * h n)⁻¹)
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hh_nh
    have hSqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) * h n)⁻¹))
        Filter.atTop (nhds (Real.sqrt 0)) :=
      Filter.Tendsto.sqrt hInv
    have hSqrt0 : Filter.Tendsto (fun n : ℕ => Real.sqrt (((n : ℝ) * h n)⁻¹))
        Filter.atTop (nhds (0 : ℝ)) := by simpa using hSqrt
    have hAdd := hh_zero.add hSqrt0
    simpa [rN, one_div] using hAdd
  obtain ⟨C0_rate, hC0_rate⟩ := hh_rate.bound
  let Mrate : ℝ := max C0_rate 0 + 1
  have hMrate_pos : 0 < Mrate := by
    dsimp [Mrate]
    linarith [le_max_right C0_rate 0]
  have hrate_eventually : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (h n) ^ (2 * p + 1) ≤ Mrate := by
    filter_upwards [hC0_rate] with n hn
    have hnonneg : 0 ≤ (n : ℝ) * (h n) ^ (2 * p + 1) := by
      exact mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (le_of_lt (hh_pos n)) (2 * p + 1))
    have hnorm : ‖(n : ℝ) * (h n) ^ (2 * p + 1)‖ =
        (n : ℝ) * (h n) ^ (2 * p + 1) := Real.norm_of_nonneg hnonneg
    have h1 : ‖(n : ℝ) * (h n) ^ (2 * p + 1)‖ ≤ C0_rate * ‖(1 : ℝ)‖ := hn
    simp only [norm_one, mul_one, hnorm] at h1
    have hC0le : C0_rate ≤ Mrate := by
      dsimp [Mrate]
      linarith [le_max_left C0_rate 0]
    exact h1.trans hC0le
  have hrate_factor : ∀ᶠ n : ℕ in Filter.atTop,
      cBig n / base n ≤ Real.sqrt Mrate := by
    filter_upwards [hrate_eventually, Filter.eventually_ge_atTop (1 : ℕ)] with n hM hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hhpos : 0 < h n := hh_pos n
    have hc_nonneg : 0 ≤ cBig n := by
      dsimp [cBig]
      exact mul_nonneg (le_of_lt hn_pos) (pow_nonneg (le_of_lt hhpos) _)
    have hr_pos : 0 < base n := hbase_pos n hn1
    have hnum : (cBig n) ^ 2 =
        (n : ℝ) ^ 2 * ((h n) ^ 3 * (h n) ^ (2 * p + 1)) := by
      dsimp [cBig]
      rw [mul_pow]
      have hp2 : ((h n) ^ (p + 2)) ^ (2 : ℕ) = (h n) ^ (2 * p + 4) := by
        rw [← pow_mul]
        have he : (p + 2) * 2 = 2 * p + 4 := by omega
        rw [he]
      rw [hp2]
      have he2 : 2 * p + 4 = 3 + (2 * p + 1) := by omega
      rw [he2, pow_add]
    have hden : (base n) ^ 2 = (n : ℝ) * (h n) ^ 3 := hbase_sq n
    have hsquare : (cBig n / base n) ^ 2 =
        (n : ℝ) * (h n) ^ (2 * p + 1) := by
      rw [div_pow, hnum, hden]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hh3_ne : (h n) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hhpos)
      field_simp [hn_ne, hh3_ne]
    have hle_sq : (cBig n / base n) ^ 2 ≤ Mrate := by
      rw [hsquare]
      exact hM
    exact (Real.le_sqrt (div_nonneg hc_nonneg (le_of_lt hr_pos))
      (le_of_lt hMrate_pos)).mpr hle_sq
  have hr_c_ratio_tendsto :
      Filter.Tendsto (fun n : ℕ => rN n * (cBig n / base n))
        Filter.atTop (nhds (0 : ℝ)) := by
    have hbound_tend :
        Filter.Tendsto (fun n : ℕ => rN n * Real.sqrt Mrate)
          Filter.atTop (nhds (0 : ℝ)) := by
      have h := hrN_tendsto.mul_const (Real.sqrt Mrate)
      simpa only [zero_mul, rN] using h
    rw [Metric.tendsto_atTop]
    intro η hη
    rw [← Filter.eventually_atTop]
    have hev_small : ∀ᶠ n : ℕ in Filter.atTop, rN n * Real.sqrt Mrate < η :=
      hbound_tend.eventually (Iio_mem_nhds hη)
    filter_upwards [hev_small, hrate_factor, Filter.eventually_ge_atTop (1 : ℕ)]
      with n hsmall hc hn1
    have hr_nonneg : 0 ≤ rN n := by
      dsimp [rN]
      exact add_nonneg (le_of_lt (hh_pos n)) (Real.sqrt_nonneg _)
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hc_nonneg : 0 ≤ cBig n := by
      dsimp [cBig]
      exact mul_nonneg (le_of_lt hn_pos) (pow_nonneg (le_of_lt (hh_pos n)) _)
    have hprod_nonneg : 0 ≤ rN n * (cBig n / base n) :=
      mul_nonneg hr_nonneg (div_nonneg hc_nonneg (hbase_nonneg n))
    have hprod_le : rN n * (cBig n / base n) ≤ rN n * Real.sqrt Mrate :=
      mul_le_mul_of_nonneg_left hc hr_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nonneg]
    exact lt_of_le_of_lt hprod_le hsmall
  have hrow_bound : ∀ (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
      (v : Fin (p + 1) → ℝ),
      |(M.mulVec v) i1| ≤ ((p + 1 : ℕ) : ℝ) * ‖M‖ * ‖v‖ := by
    intro M v
    calc
      |(M.mulVec v) i1| = |∑ j : Fin (p + 1), M i1 j * v j| := rfl
      _ ≤ ∑ j : Fin (p + 1), |M i1 j * v j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (p + 1), ‖M‖ * ‖v‖ := by
            apply Finset.sum_le_sum
            intro j _hj
            rw [abs_mul]
            exact mul_le_mul
              (Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm M i1 j)
              (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg M)
      _ = ((p + 1 : ℕ) : ℝ) * ‖M‖ * ‖v‖ := by simp [mul_assoc]
  have hrow_bound_sq : ∀ (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
      (v : Fin (p + 1) → ℝ),
      |(M.mulVec v) i1| ≤
        ((p + 1 : ℕ) : ℝ) * ‖M‖ * Real.sqrt (∑ j : Fin (p + 1), (v j) ^ 2) := by
    intro M v
    let Y : ℝ := Real.sqrt (∑ j : Fin (p + 1), (v j) ^ 2)
    have hcoord : ∀ j : Fin (p + 1), |v j| ≤ Y := by
      intro j
      have hle : (v j) ^ 2 ≤ ∑ i : Fin (p + 1), (v i) ^ 2 := by
        exact Finset.single_le_sum (f := fun i : Fin (p + 1) => (v i) ^ 2)
          (fun i _hi => sq_nonneg (v i)) (Finset.mem_univ j)
      calc
        |v j| = Real.sqrt ((v j) ^ 2) := (Real.sqrt_sq_eq_abs (v j)).symm
        _ ≤ Y := Real.sqrt_le_sqrt hle
    calc
      |(M.mulVec v) i1| = |∑ j : Fin (p + 1), M i1 j * v j| := rfl
      _ ≤ ∑ j : Fin (p + 1), |M i1 j * v j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (p + 1), ‖M‖ * Y := by
            apply Finset.sum_le_sum
            intro j _hj
            rw [abs_mul]
            exact mul_le_mul
              (Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm M i1 j)
              (hcoord j) (abs_nonneg _) (norm_nonneg M)
      _ = ((p + 1 : ℕ) : ℝ) * ‖M‖ * Y := by simp [Y, mul_assoc]
  have hP_bound :
      ∃ C_P : ℝ, 0 ≤ C_P ∧ ∃ N_P : ℕ, ∀ n : ℕ, N_P ≤ n →
        Integrable (fun ω : Ω => ∑ i : Fin (p + 1), (P n ω i) ^ 2) μ ∧
        (∫ ω : Ω, ∑ i : Fin (p + 1), (P n ω i) ^ 2 ∂μ) ≤
          C_P * (n : ℝ) * (h n) ^ 2 := by
    obtain ⟨C_H, hC_H, n_H, hnH⟩ := hH_bound
    have hK_zero_out : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
      intro u hu
      apply hK_zero u
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      rcases hu with hu | hu
      · have hneg : u < 0 := by linarith
        rw [abs_of_neg hneg]
        linarith
      · have hpos : 0 < u := by linarith
        rw [abs_of_pos hpos]
        linarith
    have hK_meas : Measurable K := by
      intro U hU
      let g : Set.Icc (-1 : ℝ) 1 → ℝ := fun u => K u
      have hg_cont : Continuous g :=
        continuousOn_iff_continuous_restrict.mp hK_cont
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
              simp [hK_zero_out u (by simpa using hu), h0]
          rw [hset]
          exact measurableSet_Icc.compl
        · have hset : K ⁻¹' U ∩ (Set.Icc (-1 : ℝ) 1)ᶜ = ∅ := by
            ext u
            simp only [Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hu, huc⟩
            have hzero : K u = 0 := hK_zero_out u (by simpa using huc)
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
      · simp [hK_zero_out u hu]
    rcases hK_bdd with ⟨B_K, hB_K, hKB⟩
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
    have hKpoly_bound : ∀ (n : ℕ) (y : ℝ) (i : Fin (p + 1)),
        |K ((y - x) / h n) * polyBasis p ((y - x) / h n) i| ≤ B_K := by
      intro n y i
      set uu : ℝ := (y - x) / h n
      by_cases hu : uu ∈ Set.Icc (-1 : ℝ) 1
      · have hKle : |K uu| ≤ B_K := hKB uu
        have hpoly : |polyBasis p uu i| ≤ 1 := by
          rw [polyBasis, abs_pow]
          have hle : |uu| ≤ 1 := abs_le.mpr hu
          calc
            |uu| ^ (i : ℕ) ≤ 1 ^ (i : ℕ) :=
              pow_le_pow_left₀ (abs_nonneg _) hle _
            _ = 1 := one_pow _
        calc
          |K uu * polyBasis p uu i| = |K uu| * |polyBasis p uu i| := abs_mul _ _
          _ ≤ B_K * 1 := mul_le_mul hKle hpoly (abs_nonneg _) hB_K
          _ = B_K := mul_one _
      · have hzero : K uu = 0 := hK_zero_out uu hu
        simpa [hzero] using hB_K
    have hH_meas : ∀ (n : ℕ) (i : Fin (p + 1)),
        Measurable (fun z : ℝ => H n z i) := by
      intro n i
      let gfun : ℝ → ℝ → ℝ := fun z y =>
        (((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n) * polyBasis p ((y - x) / h n) i)
      let s : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ≤ q.2}
      have hs_meas : MeasurableSet s := by
        have hcont : Continuous (fun q : ℝ × ℝ => q.2 - q.1) := by fun_prop
        have hset : s = (fun q : ℝ × ℝ => q.2 - q.1) ⁻¹' Set.Ici (0 : ℝ) := by
          ext q
          simp only [s, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]
          constructor
          · intro h
            exact sub_nonneg.mpr h
          · intro h
            exact sub_nonneg.mp h
        rw [hset]
        exact measurableSet_Ici.preimage hcont.measurable
      have hind_meas : Measurable (fun q : ℝ × ℝ =>
          if q.1 ≤ q.2 then (1 : ℝ) else (0 : ℝ)) := by
        exact Measurable.ite hs_meas measurable_const measurable_const
      have hF_meas : Measurable (fun q : ℝ × ℝ =>
          Statlib.StatFoundation.Convergence.populationCDF ν q.2) :=
        hF_cont.measurable.comp measurable_snd
      have hK_meas_comp : Measurable (fun q : ℝ × ℝ => K ((q.2 - x) / h n)) := by
        have hcont : Continuous (fun q : ℝ × ℝ => (q.2 - x) / h n) := by fun_prop
        exact hK_meas.comp hcont.measurable
      have hpoly_meas_comp : Measurable (fun q : ℝ × ℝ =>
          polyBasis p ((q.2 - x) / h n) i) := by
        have hcont : Continuous (fun q : ℝ × ℝ =>
            polyBasis p ((q.2 - x) / h n) i) := by
          dsimp [polyBasis]
          fun_prop
        exact hcont.measurable
      have hjoint : Measurable (Function.uncurry gfun) := by
        dsimp [gfun, Function.uncurry]
        exact ((hind_meas.sub hF_meas).mul hK_meas_comp).mul hpoly_meas_comp
      have hstrong : StronglyMeasurable (fun z : ℝ => ∫ y : ℝ, gfun z y ∂ν) :=
        MeasureTheory.StronglyMeasurable.integral_prod_right hjoint.stronglyMeasurable
      have hfun : (fun z : ℝ => H n z i) =
          (fun z : ℝ => ∫ y : ℝ, gfun z y ∂ν) := by
        funext z
        exact hH_eq n z i
      rw [hfun]
      exact hstrong.measurable
    have hH_integral_center : ∀ (n : ℕ) (i : Fin (p + 1)),
        (∫ z : ℝ, H n z i ∂ν) = 0 := by
      intro n i
      let gfun : ℝ → ℝ → ℝ := fun z y =>
        (((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n) * polyBasis p ((y - x) / h n) i)
      let s : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ≤ q.2}
      have hs_meas : MeasurableSet s := by
        have hcont : Continuous (fun q : ℝ × ℝ => q.2 - q.1) := by fun_prop
        have hset : s = (fun q : ℝ × ℝ => q.2 - q.1) ⁻¹' Set.Ici (0 : ℝ) := by
          ext q
          simp only [s, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]
          constructor
          · intro h
            exact sub_nonneg.mpr h
          · intro h
            exact sub_nonneg.mp h
        rw [hset]
        exact measurableSet_Ici.preimage hcont.measurable
      have hind_meas : Measurable (fun q : ℝ × ℝ =>
          if q.1 ≤ q.2 then (1 : ℝ) else (0 : ℝ)) :=
        Measurable.ite hs_meas measurable_const measurable_const
      have hF_meas : Measurable (fun q : ℝ × ℝ =>
          Statlib.StatFoundation.Convergence.populationCDF ν q.2) :=
        hF_cont.measurable.comp measurable_snd
      have hK_meas_comp : Measurable (fun q : ℝ × ℝ => K ((q.2 - x) / h n)) := by
        have hcont : Continuous (fun q : ℝ × ℝ => (q.2 - x) / h n) := by fun_prop
        exact hK_meas.comp hcont.measurable
      have hpoly_meas_comp : Measurable (fun q : ℝ × ℝ =>
          polyBasis p ((q.2 - x) / h n) i) := by
        have hcont : Continuous (fun q : ℝ × ℝ =>
            polyBasis p ((q.2 - x) / h n) i) := by
          dsimp [polyBasis]
          fun_prop
        exact hcont.measurable
      have hjoint : Measurable (Function.uncurry gfun) := by
        dsimp [gfun, Function.uncurry]
        exact ((hind_meas.sub hF_meas).mul hK_meas_comp).mul hpoly_meas_comp
      have hjoint_int : Integrable (Function.uncurry gfun) (ν.prod ν) := by
        apply MeasureTheory.Integrable.of_bound hjoint.aestronglyMeasurable (2 * B_K)
        filter_upwards with q
        rw [Real.norm_eq_abs]
        have hdiff_abs :
            |(if q.1 ≤ q.2 then (1 : ℝ) else (0 : ℝ)) -
                Statlib.StatFoundation.Convergence.populationCDF ν q.2| ≤ 2 := by
          calc
            |(if q.1 ≤ q.2 then (1 : ℝ) else (0 : ℝ)) -
                Statlib.StatFoundation.Convergence.populationCDF ν q.2|
                ≤ |if q.1 ≤ q.2 then (1 : ℝ) else (0 : ℝ)| +
                    |Statlib.StatFoundation.Convergence.populationCDF ν q.2| :=
                  abs_sub _ _
            _ ≤ 1 + 1 := by
                  apply add_le_add
                  · split_ifs <;> norm_num
                  · exact hF_abs q.2
            _ = 2 := by norm_num
        calc
          |(((if q.1 ≤ q.2 then (1 : ℝ) else (0 : ℝ)) -
                Statlib.StatFoundation.Convergence.populationCDF ν q.2) *
              K ((q.2 - x) / h n) * polyBasis p ((q.2 - x) / h n) i)|
              = |(if q.1 ≤ q.2 then (1 : ℝ) else (0 : ℝ)) -
                    Statlib.StatFoundation.Convergence.populationCDF ν q.2| *
                  |K ((q.2 - x) / h n) * polyBasis p ((q.2 - x) / h n) i| := by
                    simp only [abs_mul]
                    ring
          _ ≤ 2 * B_K :=
                mul_le_mul hdiff_abs (hKpoly_bound n q.2 i)
                  (abs_nonneg _) (by norm_num)
      have hswap := MeasureTheory.integral_integral_swap hjoint_int
      have hleft : (∫ z : ℝ, ∫ y : ℝ, gfun z y ∂ν ∂ν) =
          (∫ z : ℝ, H n z i ∂ν) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with z
        exact (hH_eq n z i).symm
      have hinner_zero : ∀ y : ℝ, (∫ z : ℝ, gfun z y ∂ν) = 0 := by
        intro y
        let c : ℝ := K ((y - x) / h n) * polyBasis p ((y - x) / h n) i
        let ind : ℝ → ℝ := fun z => if z ≤ y then (1 : ℝ) else (0 : ℝ)
        have hind_meas_z : Measurable ind := by
          dsimp [ind]
          exact Measurable.ite (measurableSet_Iic (a := y))
            measurable_const measurable_const
        have hind_int : Integrable ind ν := by
          apply MeasureTheory.Integrable.of_bound hind_meas_z.aestronglyMeasurable 1
          filter_upwards with z
          dsimp [ind]
          split_ifs <;> norm_num
        have hconst_int : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const _
        have hInt_ind : (∫ z : ℝ, ind z ∂ν) =
            Statlib.StatFoundation.Convergence.populationCDF ν y := by
          have hset : ind = (Set.Iic y).indicator (fun _ : ℝ => (1 : ℝ)) := by
            funext z
            by_cases hz : z ≤ y <;> simp [ind, hz]
          rw [hset]
          have hI := MeasureTheory.integral_indicator_one (μ := ν) (s := Set.Iic y)
            measurableSet_Iic
          exact hI
        have hsub_int : Integrable (fun z : ℝ =>
            ind z - Statlib.StatFoundation.Convergence.populationCDF ν y) ν :=
          hind_int.sub (integrable_const _)
        have hInt_sub : (∫ z : ℝ,
            ind z - Statlib.StatFoundation.Convergence.populationCDF ν y ∂ν) = 0 := by
          rw [MeasureTheory.integral_sub hind_int (integrable_const _)]
          simp [hInt_ind]
        have hfun_g : (fun z : ℝ => gfun z y) =
            fun z : ℝ => (ind z -
              Statlib.StatFoundation.Convergence.populationCDF ν y) * c := by
          funext z
          dsimp [gfun, ind, c]
          ring
        calc
          (∫ z : ℝ, gfun z y ∂ν)
              = ∫ z : ℝ, (ind z -
                  Statlib.StatFoundation.Convergence.populationCDF ν y) * c ∂ν := by
                    rw [hfun_g]
          _ = (∫ z : ℝ, ind z -
                  Statlib.StatFoundation.Convergence.populationCDF ν y ∂ν) * c := by
                    rw [MeasureTheory.integral_mul_const]
          _ = 0 := by rw [hInt_sub]; ring
      calc
        (∫ z : ℝ, H n z i ∂ν)
            = (∫ z : ℝ, ∫ y : ℝ, gfun z y ∂ν ∂ν) := hleft.symm
        _ = (∫ y : ℝ, ∫ z : ℝ, gfun z y ∂ν ∂ν) := hswap
        _ = 0 := by simp [hinner_zero]
    refine ⟨((p + 1 : ℕ) : ℝ) * C_H ^ 2, ?_, max n_H 1, ?_⟩
    · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg C_H)
    intro n hn
    have hnHle : n_H ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    let B : ℝ := C_H * h n
    have hB_nonneg : 0 ≤ B := mul_nonneg hC_H (le_of_lt (hh_pos n))
    have hcoord : ∀ i : Fin (p + 1),
        Integrable (fun ω : Ω => (P n ω i) ^ 2) μ ∧
        (∫ ω : Ω, (P n ω i) ^ 2 ∂μ) ≤ (n : ℝ) * B ^ 2 := by
      intro i
      let gg : Fin n → Ω → ℝ := fun j ω => H n (X (j : ℕ) ω) i
      have hg_meas : ∀ j : Fin n, Measurable (gg j) := by
        intro j
        exact (hH_meas n i).comp (hX_meas (j : ℕ))
      have hg_bound : ∀ (j : Fin n) (ω : Ω), |gg j ω| ≤ B := by
        intro j ω
        calc
          |gg j ω| = ‖gg j ω‖ := by rw [Real.norm_eq_abs]
          _ ≤ ‖H n (X (j : ℕ) ω)‖ := norm_le_pi_norm (H n (X (j : ℕ) ω)) i
          _ ≤ C_H * h n := hnH n hnHle (X (j : ℕ) ω)
          _ = B := rfl
      have hg_center : ∀ j : Fin n, (∫ ω : Ω, gg j ω ∂μ) = 0 := by
        intro j
        have hcomp := (hX_law (j : ℕ)).integral_comp
          (f := fun z : ℝ => H n z i) (hH_meas n i).aestronglyMeasurable
        have h0 : (∫ z : ℝ, H n z i ∂ν) = 0 := hH_integral_center n i
        simpa [gg] using hcomp.trans h0
      have hbase : ProbabilityTheory.iIndepFun
          (fun j : Fin n => X (j : ℕ)) μ :=
        ProbabilityTheory.iIndepFun.precomp
          (g := fun j : Fin n => (j : ℕ)) (fun a b h => Fin.ext h) hX_indep
      let G : ℝ → ℝ := fun z => H n z i
      have hG : Measurable G := hH_meas n i
      have hcomp_ind := hbase.comp (fun _ : Fin n => G) (fun _ => hG)
      have hgg_indep : ProbabilityTheory.iIndepFun gg μ := by
        simpa [gg, G] using hcomp_ind
      have hprod_int : ∀ j l : Fin n,
          Integrable (fun ω : Ω => gg j ω * gg l ω) μ := by
        intro j l
        apply MeasureTheory.Integrable.of_bound
          ((hg_meas j).mul (hg_meas l)).aestronglyMeasurable (B ^ 2)
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_mul]
        have hh := mul_le_mul (hg_bound j ω) (hg_bound l ω)
          (abs_nonneg _) hB_nonneg
        simpa [sq] using hh
      have hoff : ∀ j l : Fin n, j ≠ l →
          (∫ ω : Ω, gg j ω * gg l ω ∂μ) = 0 := by
        intro j l hjl
        have hind := hgg_indep.indepFun hjl
        have hmul := hind.integral_mul_eq_mul_integral
          (hg_meas j).aestronglyMeasurable (hg_meas l).aestronglyMeasurable
        have hmul' : (∫ ω : Ω, gg j ω * gg l ω ∂μ) =
            (∫ ω : Ω, gg j ω ∂μ) * (∫ ω : Ω, gg l ω ∂μ) := by
          simpa [Pi.mul_apply] using hmul
        rw [hmul', hg_center j, hg_center l]
        ring
      have hdiag_le : ∀ j : Fin n,
          (∫ ω : Ω, gg j ω * gg j ω ∂μ) ≤ B ^ 2 := by
        intro j
        have hconst_int : Integrable (fun _ : Ω => B ^ 2) μ := integrable_const _
        have hae : (fun ω : Ω => gg j ω * gg j ω) ≤ᶠ[ae μ]
            fun _ : Ω => B ^ 2 := by
          filter_upwards with ω
          have hj := hg_bound j ω
          calc
            gg j ω * gg j ω = (gg j ω) ^ 2 := by ring
            _ = |gg j ω| ^ 2 := (sq_abs (gg j ω)).symm
            _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
        have hmono := MeasureTheory.integral_mono_ae (hprod_int j j) hconst_int hae
        simpa using hmono
      let Sfun : Ω → ℝ := fun ω => ∑ j : Fin n, gg j ω
      have hexp : (fun ω : Ω => (Sfun ω) ^ 2) =
          fun ω : Ω => ∑ j : Fin n, ∑ l : Fin n, gg j ω * gg l ω := by
        funext ω
        dsimp [Sfun]
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _hj
        rw [Finset.mul_sum]
      have hdouble_int : Integrable (fun ω : Ω =>
          ∑ j : Fin n, ∑ l : Fin n, gg j ω * gg l ω) μ := by
        apply MeasureTheory.integrable_finset_sum
        intro j _hj
        apply MeasureTheory.integrable_finset_sum
        intro l _hl
        exact hprod_int j l
      have hSsq_int : Integrable (fun ω : Ω => (Sfun ω) ^ 2) μ := by
        rw [hexp]
        exact hdouble_int
      have hInt_expand : (∫ ω : Ω, (Sfun ω) ^ 2 ∂μ) =
          ∑ j : Fin n, ∫ ω : Ω, gg j ω * gg j ω ∂μ := by
        rw [hexp]
        calc
          (∫ ω : Ω, ∑ j : Fin n, ∑ l : Fin n, gg j ω * gg l ω ∂μ)
              = ∑ j : Fin n,
                  ∫ ω : Ω, (∑ l : Fin n, gg j ω * gg l ω) ∂μ := by
                rw [MeasureTheory.integral_finset_sum]
                intro j _hj
                apply MeasureTheory.integrable_finset_sum
                intro l _hl
                exact hprod_int j l
          _ = ∑ j : Fin n, ∑ l : Fin n,
                ∫ ω : Ω, gg j ω * gg l ω ∂μ := by
                apply Finset.sum_congr rfl
                intro j _hj
                rw [MeasureTheory.integral_finset_sum]
                intro l _hl
                exact hprod_int j l
          _ = ∑ j : Fin n, ∫ ω : Ω, gg j ω * gg j ω ∂μ := by
                apply Finset.sum_congr rfl
                intro j _hj
                rw [Finset.sum_eq_single j]
                · intro l _hl hlj
                  exact hoff j l (Ne.symm hlj)
                · intro hj
                  exact absurd (Finset.mem_univ j) hj
      have hle : (∫ ω : Ω, (Sfun ω) ^ 2 ∂μ) ≤ (n : ℝ) * B ^ 2 := by
        rw [hInt_expand]
        calc
          (∑ j : Fin n, ∫ ω : Ω, gg j ω * gg j ω ∂μ)
              ≤ ∑ _j : Fin n, B ^ 2 := by
                apply Finset.sum_le_sum
                intro j _hj
                exact hdiag_le j
          _ = (n : ℝ) * B ^ 2 := by simp
      refine ⟨?_, ?_⟩
      · simpa [P, Sfun, gg] using hSsq_int
      · simpa [P, Sfun, gg] using hle
    have hint_all : Integrable (fun ω : Ω =>
        ∑ i : Fin (p + 1), (P n ω i) ^ 2) μ := by
      apply MeasureTheory.integrable_finset_sum
      intro i _hi
      exact (hcoord i).1
    refine ⟨hint_all, ?_⟩
    calc
      (∫ ω : Ω, ∑ i : Fin (p + 1), (P n ω i) ^ 2 ∂μ)
          = ∑ i : Fin (p + 1), ∫ ω : Ω, (P n ω i) ^ 2 ∂μ := by
            rw [MeasureTheory.integral_finset_sum]
            intro i _hi
            exact (hcoord i).1
      _ ≤ ∑ _i : Fin (p + 1), (n : ℝ) * B ^ 2 := by
            apply Finset.sum_le_sum
            intro i _hi
            exact (hcoord i).2
      _ = (((p + 1 : ℕ) : ℝ) * C_H ^ 2) * (n : ℝ) * (h n) ^ 2 := by
            dsimp [B]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp
            ring
  obtain ⟨M_A, hM_A, n_A, hA_bound⟩ := hA_inv
  obtain ⟨c_V, C_V, n_V, hcV_pos, hcV_le, hV_bound⟩ := hV_bounds
  let Kdim : ℝ := ((p + 1 : ℕ) : ℝ)
  have hKdim_pos : 0 < Kdim := by
    dsimp [Kdim]
    exact_mod_cast Nat.succ_pos p
  let Amax : ℝ := max M_A 1
  have hAmax_pos : 0 < Amax := by
    dsimp [Amax]
    linarith [le_max_right M_A 1]
  have hAmax_ge : M_A ≤ Amax := by
    dsimp [Amax]
    exact le_max_left M_A 1
  have hInvBalTend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * (h n) ^ 2)⁻¹)
      Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hh_bal
  have hSqrtInv_nh : Filter.Tendsto
      (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) * h n))) Filter.atTop (nhds (0 : ℝ)) := by
    have hInv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * h n)⁻¹)
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hh_nh
    have h := Filter.Tendsto.sqrt hInv
    simpa [one_div] using h
  have hEq_rN_sq_h : ∀ n : ℕ,
      (rN n) ^ 2 / h n =
        h n + 2 * Real.sqrt (1 / ((n : ℝ) * h n)) +
          1 / ((n : ℝ) * (h n) ^ 2) := by
    intro n
    have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
    have hsq1 : (Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 =
        1 / ((n : ℝ) * h n) := by
      apply Real.sq_sqrt
      exact div_nonneg zero_le_one
        (mul_nonneg (Nat.cast_nonneg n) (le_of_lt (hh_pos n)))
    dsimp [rN]
    rw [show (h n + Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 =
        (h n) ^ 2 + 2 * h n * Real.sqrt (1 / ((n : ℝ) * h n)) +
          (Real.sqrt (1 / ((n : ℝ) * h n))) ^ 2 by ring]
    rw [hsq1]
    field_simp [hh_ne]
  have hrN_sq_div_h_tend : Filter.Tendsto
      (fun n : ℕ => (rN n) ^ 2 / h n) Filter.atTop (nhds (0 : ℝ)) := by
    have hsum := hh_zero.add ((hSqrtInv_nh.const_mul 2).add hInvBalTend)
    have hsum0 : Filter.Tendsto
        (fun n : ℕ => h n + 2 * Real.sqrt (1 / ((n : ℝ) * h n)) +
          1 / ((n : ℝ) * (h n) ^ 2)) Filter.atTop (nhds (0 : ℝ)) := by
      simpa [one_div, add_assoc] using hsum
    simpa [hEq_rN_sq_h] using hsum0
  have hrN_sq_tend : Filter.Tendsto (fun n : ℕ => (rN n) ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa [pow_two] using hrN_tendsto.mul hrN_tendsto
  have hrN_sq_div_nh2_tend : Filter.Tendsto
      (fun n : ℕ => (rN n) ^ 2 / ((n : ℝ) * (h n) ^ 2))
        Filter.atTop (nhds (0 : ℝ)) := by
    have hprod := hrN_sq_tend.mul hInvBalTend
    simpa [div_eq_mul_inv] using hprod
  have hmarkov_sqrt : ∀ (Y : Ω → ℝ) (t : ℝ), 0 < t → Integrable Y μ →
      (∀ᵐ ω ∂μ, 0 ≤ Y ω) →
        μ.real {ω : Ω | t < Real.sqrt (Y ω)} ≤
          (∫ ω : Ω, Y ω ∂μ) / t ^ 2 := by
    intro Y t ht hYint hYnonneg
    let Bset : Set Ω := {ω : Ω | t ^ 2 ≤ Y ω}
    have hsub : {ω : Ω | t < Real.sqrt (Y ω)} ⊆ Bset := by
      intro ω hω
      have hYpos : 0 < Y ω := Real.sqrt_pos.mp (lt_trans ht hω)
      have hspos : 0 < Real.sqrt (Y ω) := lt_trans ht hω
      have hsq : t ^ 2 < (Real.sqrt (Y ω)) ^ 2 := by
        calc
          t ^ 2 = t * t := by ring
          _ < Real.sqrt (Y ω) * t := mul_lt_mul_of_pos_right hω ht
          _ < Real.sqrt (Y ω) * Real.sqrt (Y ω) := mul_lt_mul_of_pos_left hω hspos
          _ = (Real.sqrt (Y ω)) ^ 2 := by ring
      rw [Real.sq_sqrt (le_of_lt hYpos)] at hsq
      exact le_of_lt hsq
    have hmarked : t ^ 2 * μ.real Bset ≤ ∫ ω : Ω, Y ω ∂μ := by
      simpa [Bset] using
        MeasureTheory.mul_meas_ge_le_integral_of_nonneg
          (f := Y) hYnonneg hYint (t ^ 2)
    have ht2pos : 0 < t ^ 2 := sq_pos_of_pos ht
    have hrealB : μ.real Bset ≤ (∫ ω : Ω, Y ω ∂μ) / t ^ 2 :=
      (le_div_iff₀ ht2pos).2 (by simpa [mul_comm] using hmarked)
    exact le_trans (MeasureTheory.measureReal_mono hsub) hrealB
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [← Filter.eventually_atTop]
  let η7 : ℝ := η / 7
  have hη7_pos : 0 < η7 := by positivity
  let delta0 : ℝ := ε * Real.sqrt c_V / 5
  have hsqrtcV_pos : 0 < Real.sqrt c_V := Real.sqrt_pos.mpr hcV_pos
  have hdelta0_pos : 0 < delta0 := by
    dsimp [delta0]
    positivity
  let thetaQ : ℝ := delta0 / (Kdim * Amax)
  have hthetaQ_pos : 0 < thetaQ :=
    div_pos hdelta0_pos (mul_pos hKdim_pos hAmax_pos)
  obtain ⟨C_D0, hCD0_nonneg, n_D0, hD0⟩ := hDelta_bigO η7 hη7_pos
  let C_D : ℝ := max C_D0 1
  have hCD_pos : 0 < C_D := lt_of_lt_of_le zero_lt_one (le_max_right C_D0 1)
  have hCD_ge : C_D0 ≤ C_D := le_max_left C_D0 1
  have hDeltaEv : ∀ᶠ n : ℕ in Filter.atTop,
      μ.real {ω : Ω | C_D * rN n < ‖Delta n ω‖} < η7 := by
    filter_upwards [Filter.eventually_ge_atTop n_D0] with n hn
    have hrN_nonneg : 0 ≤ rN n := by
      dsimp [rN]
      exact add_nonneg (le_of_lt (hh_pos n)) (Real.sqrt_nonneg _)
    have hsub : {ω : Ω | C_D * rN n < ‖Delta n ω‖} ⊆
        {ω : Ω | C_D0 * (h n + Real.sqrt (1 / ((n : ℝ) * h n))) <
          ‖Delta n ω‖} := by
      intro ω hω
      have h1 : C_D0 * rN n ≤ C_D * rN n :=
        mul_le_mul_of_nonneg_right hCD_ge hrN_nonneg
      have h2 : C_D0 * rN n < ‖Delta n ω‖ := lt_of_le_of_lt h1 hω
      simpa [rN] using h2
    exact lt_of_le_of_lt (MeasureTheory.measureReal_mono hsub) (hD0 n hn)
  obtain ⟨C_B, hCB_pos, n_B0, hB0⟩ := hSmoothBigO η7 hη7_pos
  have hBsEv : ∀ᶠ n : ℕ in Filter.atTop,
      μ.real {ω : Ω | C_B * cBig n < ‖Bs n ω‖} < η7 := by
    filter_upwards [Filter.eventually_ge_atTop n_B0] with n hn
    have h := hB0 n hn
    simpa [cBig, Bs, gamma, u] using h
  have hDetEv : ∀ᶠ n : ℕ in Filter.atTop,
      μ.real {ω : Ω | Matrix.det (mR n ω) = 0} < η7 :=
    hSingTend.eventually (Iio_mem_nhds hη7_pos)
  have hQEv : ∀ᶠ n : ℕ in Filter.atTop,
      μ.real {ω : Ω | thetaQ * base n < ‖Qvec n ω‖} < η7 := by
    have hT := hSmoothQ_tend thetaQ hthetaQ_pos
    filter_upwards [hT.eventually (Iio_mem_nhds hη7_pos)] with n hn
    simpa [base, Qvec, Bs, gamma, u, cBig, thetaQ, avec] using hn
  obtain ⟨C_P, hC_P, N_P, hP_bound'⟩ := hP_bound
  let constP : ℝ := C_P * (Kdim * C_D) ^ 2 / delta0 ^ 2
  let constU4 : ℝ := C_U * (Kdim * C_D) ^ 2 / delta0 ^ 2
  let constU5 : ℝ := C_U * (Kdim * Amax) ^ 2 / delta0 ^ 2
  have hPEvSmall : ∀ᶠ n : ℕ in Filter.atTop,
      constP * ((rN n) ^ 2 / h n) < η7 :=
    (hrN_sq_div_h_tend.const_mul constP).eventually
      (Iio_mem_nhds (by simpa using hη7_pos))
  have hU4EvSmall : ∀ᶠ n : ℕ in Filter.atTop,
      constU4 * ((rN n) ^ 2 / ((n : ℝ) * (h n) ^ 2)) < η7 :=
    (hrN_sq_div_nh2_tend.const_mul constU4).eventually
      (Iio_mem_nhds (by simpa using hη7_pos))
  have hU5EvSmall : ∀ᶠ n : ℕ in Filter.atTop,
      constU5 * (1 / ((n : ℝ) * (h n) ^ 2)) < η7 := by
    have hT := hInvBalTend.const_mul constU5
    have hev := hT.eventually (Iio_mem_nhds (by simpa using hη7_pos))
    filter_upwards [hev] with n hn
    simpa [one_div] using hn
  let prodConst : ℝ := Kdim * C_D * C_B
  have hprodConst_pos : 0 < prodConst :=
    mul_pos (mul_pos hKdim_pos hCD_pos) hCB_pos
  have hProductEv : ∀ᶠ n : ℕ in Filter.atTop,
      prodConst * (rN n * (cBig n / base n)) < delta0 := by
    have hratio_small : ∀ᶠ n : ℕ in Filter.atTop,
        rN n * (cBig n / base n) < delta0 / prodConst :=
      hr_c_ratio_tendsto.eventually
        (Iio_mem_nhds (div_pos hdelta0_pos hprodConst_pos))
    filter_upwards [hratio_small] with n hn
    have h := mul_lt_mul_of_pos_left hn hprodConst_pos
    have hrhs : prodConst * (delta0 / prodConst) = delta0 := by
      field_simp [ne_of_gt hprodConst_pos]
    rwa [hrhs] at h
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), Filter.eventually_ge_atTop n_A,
    Filter.eventually_ge_atTop n_V, Filter.eventually_ge_atTop N_U,
    Filter.eventually_ge_atTop N_P, hDetEv, hDeltaEv, hBsEv, hQEv,
    hPEvSmall, hU4EvSmall, hU5EvSmall, hProductEv]
    with n hn1 hnA hnV hnU hnP hEvDet hEvDel hEvBs hEvQ hEvP hEvU4 hEvU5 hEvProd
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hbase_pos_n : 0 < base n := hbase_pos n hn1
  have hrN_pos : 0 < rN n := by
    dsimp [rN]
    exact add_pos_of_pos_of_nonneg (hh_pos n) (Real.sqrt_nonneg _)
  have hVlo : c_V ≤ V n := (hV_bound n hnV).1
  have hVhi : V n ≤ C_V := (hV_bound n hnV).2
  have hVpos : 0 < V n := lt_of_lt_of_le hcV_pos hVlo
  have hAinv_norm : ‖(A n)⁻¹‖ ≤ Amax := by
    have hA := (hA_bound n hnA).2
    exact le_trans hA hAmax_ge
  have hden_pos : 0 < Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) := by
    apply Real.sqrt_pos.mpr
    exact mul_pos (mul_pos hn_pos (pow_pos (hh_pos n) 3)) hVpos
  let t4 : ℝ := delta0 * base n / (Kdim * C_D * rN n)
  let t5 : ℝ := delta0 * base n / (Kdim * Amax)
  have ht4_pos : 0 < t4 := by
    dsimp [t4]
    exact div_pos (mul_pos hdelta0_pos hbase_pos_n)
      (mul_pos (mul_pos hKdim_pos hCD_pos) hrN_pos)
  have ht5_pos : 0 < t5 := by
    dsimp [t5]
    exact div_pos (mul_pos hdelta0_pos hbase_pos_n)
      (mul_pos hKdim_pos hAmax_pos)
  let YP : Ω → ℝ := fun ω => ∑ i : Fin (p + 1), (P n ω i) ^ 2
  let YU : Ω → ℝ := fun ω => ∑ i : Fin (p + 1), (Un n ω i) ^ 2
  let E0 : Set Ω := {ω : Ω | Matrix.det (mR n ω) = 0}
  let EQ : Set Ω := {ω : Ω | thetaQ * base n < ‖Qvec n ω‖}
  let ED : Set Ω := {ω : Ω | C_D * rN n < ‖Delta n ω‖}
  let EB : Set Ω := {ω : Ω | C_B * cBig n < ‖Bs n ω‖}
  let EP : Set Ω := {ω : Ω | t4 < Real.sqrt (YP ω)}
  let EU4 : Set Ω := {ω : Ω | t4 < Real.sqrt (YU ω)}
  let EU5 : Set Ω := {ω : Ω | t5 < Real.sqrt (YU ω)}
  let Eunion : Set Ω :=
    (((((E0 ∪ EQ) ∪ ED) ∪ EB) ∪ EP) ∪ EU4) ∪ EU5
  have hYP_nonneg : ∀ᵐ ω ∂μ, 0 ≤ YP ω := by
    filter_upwards with ω
    dsimp [YP]
    exact Finset.sum_nonneg (fun i _hi => sq_nonneg (P n ω i))
  have hYU_nonneg : ∀ᵐ ω ∂μ, 0 ≤ YU ω := by
    filter_upwards with ω
    dsimp [YU]
    exact Finset.sum_nonneg (fun i _hi => sq_nonneg (Un n ω i))
  have hYP_int : Integrable YP μ := by
    simpa [YP] using (hP_bound' n hnP).1
  have hYU_int : Integrable YU μ := by
    simpa [YU] using (hU_bound n hnU).1
  have hYP_le : (∫ ω : Ω, YP ω ∂μ) ≤ C_P * (n : ℝ) * (h n) ^ 2 := by
    simpa [YP] using (hP_bound' n hnP).2
  have hYU_le : (∫ ω : Ω, YU ω ∂μ) ≤ C_U * h n := by
    simpa [YU] using (hU_bound n hnU).2
  have hRatioP : (C_P * (n : ℝ) * (h n) ^ 2) / t4 ^ 2 =
      constP * ((rN n) ^ 2 / h n) := by
    dsimp [t4, constP]
    rw [div_pow, mul_pow, hbase_sq n]
    have hδ_ne : delta0 ≠ 0 := ne_of_gt hdelta0_pos
    have hK_ne : Kdim ≠ 0 := ne_of_gt hKdim_pos
    have hCD_ne : C_D ≠ 0 := ne_of_gt hCD_pos
    have hR_ne : rN n ≠ 0 := ne_of_gt hrN_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
    field_simp [hδ_ne, hK_ne, hCD_ne, hR_ne, hn_ne, hh_ne]
  have hRatioU4 : (C_U * h n) / t4 ^ 2 =
      constU4 * ((rN n) ^ 2 / ((n : ℝ) * (h n) ^ 2)) := by
    dsimp [t4, constU4]
    rw [div_pow, mul_pow, hbase_sq n]
    have hδ_ne : delta0 ≠ 0 := ne_of_gt hdelta0_pos
    have hK_ne : Kdim ≠ 0 := ne_of_gt hKdim_pos
    have hCD_ne : C_D ≠ 0 := ne_of_gt hCD_pos
    have hR_ne : rN n ≠ 0 := ne_of_gt hrN_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
    field_simp [hδ_ne, hK_ne, hCD_ne, hR_ne, hn_ne, hh_ne]
  have hRatioU5 : (C_U * h n) / t5 ^ 2 =
      constU5 * (1 / ((n : ℝ) * (h n) ^ 2)) := by
    dsimp [t5, constU5]
    rw [div_pow, mul_pow, hbase_sq n]
    have hδ_ne : delta0 ≠ 0 := ne_of_gt hdelta0_pos
    have hK_ne : Kdim ≠ 0 := ne_of_gt hKdim_pos
    have hA_ne : Amax ≠ 0 := ne_of_gt hAmax_pos
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hh_ne : h n ≠ 0 := ne_of_gt (hh_pos n)
    field_simp [hδ_ne, hK_ne, hA_ne, hn_ne, hh_ne]
  have mE0 : μ.real E0 < η7 := by simpa [E0] using hEvDet
  have mEQ : μ.real EQ < η7 := by simpa [EQ] using hEvQ
  have mED : μ.real ED < η7 := by simpa [ED] using hEvDel
  have mEB : μ.real EB < η7 := by simpa [EB] using hEvBs
  have mEP : μ.real EP < η7 := by
    have hmark := hmarkov_sqrt YP t4 ht4_pos hYP_int hYP_nonneg
    have hle1 : μ.real EP ≤ (∫ ω : Ω, YP ω ∂μ) / t4 ^ 2 := by
      simpa [EP] using hmark
    have hle2 : (∫ ω : Ω, YP ω ∂μ) / t4 ^ 2 ≤
        (C_P * (n : ℝ) * (h n) ^ 2) / t4 ^ 2 :=
      div_le_div_of_nonneg_right hYP_le (sq_nonneg t4)
    calc
      μ.real EP ≤ (∫ ω : Ω, YP ω ∂μ) / t4 ^ 2 := hle1
      _ ≤ (C_P * (n : ℝ) * (h n) ^ 2) / t4 ^ 2 := hle2
      _ = constP * ((rN n) ^ 2 / h n) := hRatioP
      _ < η7 := hEvP
  have mEU4 : μ.real EU4 < η7 := by
    have hmark := hmarkov_sqrt YU t4 ht4_pos hYU_int hYU_nonneg
    have hle1 : μ.real EU4 ≤ (∫ ω : Ω, YU ω ∂μ) / t4 ^ 2 := by
      simpa [EU4] using hmark
    have hle2 : (∫ ω : Ω, YU ω ∂μ) / t4 ^ 2 ≤ (C_U * h n) / t4 ^ 2 :=
      div_le_div_of_nonneg_right hYU_le (sq_nonneg t4)
    calc
      μ.real EU4 ≤ (∫ ω : Ω, YU ω ∂μ) / t4 ^ 2 := hle1
      _ ≤ (C_U * h n) / t4 ^ 2 := hle2
      _ = constU4 * ((rN n) ^ 2 / ((n : ℝ) * (h n) ^ 2)) := hRatioU4
      _ < η7 := hEvU4
  have mEU5 : μ.real EU5 < η7 := by
    have hmark := hmarkov_sqrt YU t5 ht5_pos hYU_int hYU_nonneg
    have hle1 : μ.real EU5 ≤ (∫ ω : Ω, YU ω ∂μ) / t5 ^ 2 := by
      simpa [EU5] using hmark
    have hle2 : (∫ ω : Ω, YU ω ∂μ) / t5 ^ 2 ≤ (C_U * h n) / t5 ^ 2 :=
      div_le_div_of_nonneg_right hYU_le (sq_nonneg t5)
    calc
      μ.real EU5 ≤ (∫ ω : Ω, YU ω ∂μ) / t5 ^ 2 := hle1
      _ ≤ (C_U * h n) / t5 ^ 2 := hle2
      _ = constU5 * (1 / ((n : ℝ) * (h n) ^ 2)) := hRatioU5
      _ < η7 := hEvU5
  let Sbad : Set Ω := {ω : Ω |
    ε < |standardizedEstimator ν X p K x h n ω -
      (∑ j : Fin n, ∑ i : Fin (p + 1), q n i * H n (X (j : ℕ) ω) i) /
        Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n)|}
  have hS_subset : Sbad ⊆ Eunion := by
    intro ω hω
    by_contra hnot
    have hnotE0 : ω ∉ E0 := by
      intro h
      exact hnot (by simp [Eunion, h])
    have hnotQ : ω ∉ EQ := by
      intro h
      exact hnot (by simp [Eunion, h])
    have hnotD : ω ∉ ED := by
      intro h
      exact hnot (by simp [Eunion, h])
    have hnotB : ω ∉ EB := by
      intro h
      exact hnot (by simp [Eunion, h])
    have hnotP : ω ∉ EP := by
      intro h
      exact hnot (by simp [Eunion, h])
    have hnotU4 : ω ∉ EU4 := by
      intro h
      exact hnot (by simp [Eunion, h])
    have hnotU5 : ω ∉ EU5 := by
      intro h
      exact hnot (by simp [Eunion, h])
    have hdetR : Matrix.det (mR n ω) ≠ 0 := by
      intro h0
      exact hnotE0 (by simpa [E0] using h0)
    have hdetMF : Matrix.det (mF n ω) ≠ 0 := by
      intro h0
      apply hdetR
      simpa [hMF_eq n ω] using h0
    have hω' :
        ε < |standardizedEstimator ν X p K x h n ω -
          SP n ω / Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n)| := by
      simpa [Sbad, SP] using hω
    have hstd := hstd_eq n ω hn1 hdetMF hVpos
    rw [hstd] at hω'
    have hRlarge :
        ε * Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) < |Rscalar n ω| := by
      have h1 := hω'
      rw [abs_div, abs_of_pos hden_pos] at h1
      exact (lt_div_iff₀ hden_pos).mp h1
    have hprod_nonneg : 0 ≤ (n : ℝ) * (h n) ^ 3 :=
      mul_nonneg (le_of_lt hn_pos) (pow_nonneg (le_of_lt (hh_pos n)) 3)
    have hs_lower : Real.sqrt c_V * base n ≤
        Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) := by
      calc
        Real.sqrt c_V * base n
            = Real.sqrt c_V * Real.sqrt ((n : ℝ) * (h n) ^ 3) := by
              rw [hbase_eq_sqrt n hn1]
        _ = Real.sqrt ((n : ℝ) * (h n) ^ 3) * Real.sqrt c_V := by ring
        _ ≤ Real.sqrt ((n : ℝ) * (h n) ^ 3) * Real.sqrt (V n) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVlo)
                (Real.sqrt_nonneg _)
        _ = Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) := by
              rw [Real.sqrt_mul hprod_nonneg]
    have hRlarge5 : 5 * delta0 * base n < |Rscalar n ω| := by
      have hεmul : ε * (Real.sqrt c_V * base n) ≤
          ε * Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) :=
        mul_le_mul_of_nonneg_left hs_lower (le_of_lt hε)
      have h5eq : ε * (Real.sqrt c_V * base n) = 5 * delta0 * base n := by
        dsimp [delta0]
        ring
      have hle : 5 * delta0 * base n ≤
          ε * Real.sqrt ((n : ℝ) * (h n) ^ 3 * V n) := by
        rw [← h5eq]
        exact hεmul
      exact lt_of_le_of_lt hle hRlarge
    let R1 : ℝ := (((A n)⁻¹).mulVec (Qvec n ω)) i1
    let R2 : ℝ := ((Delta n ω).mulVec (Bs n ω)) i1
    let R3 : ℝ := ((Delta n ω).mulVec (P n ω)) i1
    let R4 : ℝ := ((Delta n ω).mulVec (Un n ω)) i1
    let R5 : ℝ := (((A n)⁻¹).mulVec (Un n ω)) i1
    have hQle : ‖Qvec n ω‖ ≤ thetaQ * base n := by
      apply le_of_not_gt
      simpa [EQ] using hnotQ
    have hDle : ‖Delta n ω‖ ≤ C_D * rN n := by
      apply le_of_not_gt
      simpa [ED] using hnotD
    have hBle : ‖Bs n ω‖ ≤ C_B * cBig n := by
      apply le_of_not_gt
      simpa [EB] using hnotB
    have hPle : Real.sqrt (YP ω) ≤ t4 := by
      apply le_of_not_gt
      simpa [EP] using hnotP
    have hU4le : Real.sqrt (YU ω) ≤ t4 := by
      apply le_of_not_gt
      simpa [EU4] using hnotU4
    have hU5le : Real.sqrt (YU ω) ≤ t5 := by
      apply le_of_not_gt
      simpa [EU5] using hnotU5
    have hR1 : |R1| ≤ delta0 * base n := by
      dsimp [R1]
      calc
        |(((A n)⁻¹).mulVec (Qvec n ω)) i1|
            ≤ Kdim * ‖(A n)⁻¹‖ * ‖Qvec n ω‖ := by
              simpa [Kdim] using hrow_bound ((A n)⁻¹) (Qvec n ω)
        _ ≤ Kdim * Amax * ‖Qvec n ω‖ := by
              have h1 : Kdim * ‖(A n)⁻¹‖ ≤ Kdim * Amax :=
                mul_le_mul_of_nonneg_left hAinv_norm (le_of_lt hKdim_pos)
              exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ Kdim * Amax * (thetaQ * base n) := by
              apply mul_le_mul_of_nonneg_left hQle
              exact mul_nonneg (le_of_lt hKdim_pos) (le_of_lt hAmax_pos)
        _ = delta0 * base n := by
              dsimp [thetaQ]
              field_simp [ne_of_gt hKdim_pos, ne_of_gt hAmax_pos]
    have hProd_leK : Kdim * (C_D * rN n) * (C_B * cBig n) ≤
        delta0 * base n := by
      have hmul := mul_lt_mul_of_pos_right hEvProd hbase_pos_n
      have hleft : prodConst * (rN n * (cBig n / base n)) * base n =
          Kdim * (C_D * rN n) * (C_B * cBig n) := by
        dsimp [prodConst]
        field_simp [ne_of_gt hbase_pos_n]
      rw [hleft] at hmul
      exact le_of_lt hmul
    have hR2 : |R2| ≤ delta0 * base n := by
      dsimp [R2]
      calc
        |((Delta n ω).mulVec (Bs n ω)) i1|
            ≤ Kdim * ‖Delta n ω‖ * ‖Bs n ω‖ := by
              simpa [Kdim] using hrow_bound (Delta n ω) (Bs n ω)
        _ ≤ Kdim * (C_D * rN n) * (C_B * cBig n) := by
              have h1 : Kdim * ‖Delta n ω‖ ≤ Kdim * (C_D * rN n) :=
                mul_le_mul_of_nonneg_left hDle (le_of_lt hKdim_pos)
              have h1' : Kdim * ‖Delta n ω‖ * ‖Bs n ω‖ ≤
                  Kdim * (C_D * rN n) * ‖Bs n ω‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              have h2 : Kdim * (C_D * rN n) * ‖Bs n ω‖ ≤
                  Kdim * (C_D * rN n) * (C_B * cBig n) := by
                apply mul_le_mul_of_nonneg_left hBle
                exact mul_nonneg (le_of_lt hKdim_pos)
                  (mul_nonneg (le_of_lt hCD_pos) (le_of_lt hrN_pos))
              exact le_trans h1' h2
        _ ≤ delta0 * base n := hProd_leK
    have hR3 : |R3| ≤ delta0 * base n := by
      dsimp [R3]
      calc
        |((Delta n ω).mulVec (P n ω)) i1|
            ≤ Kdim * ‖Delta n ω‖ * Real.sqrt (YP ω) := by
              simpa [Kdim, YP] using hrow_bound_sq (Delta n ω) (P n ω)
        _ ≤ Kdim * (C_D * rN n) * t4 := by
              have h1 : Kdim * ‖Delta n ω‖ ≤ Kdim * (C_D * rN n) :=
                mul_le_mul_of_nonneg_left hDle (le_of_lt hKdim_pos)
              have h1' : Kdim * ‖Delta n ω‖ * Real.sqrt (YP ω) ≤
                  Kdim * (C_D * rN n) * Real.sqrt (YP ω) :=
                mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
              exact le_trans h1' (mul_le_mul_of_nonneg_left hPle
                (mul_nonneg (le_of_lt hKdim_pos)
                  (mul_nonneg (le_of_lt hCD_pos) (le_of_lt hrN_pos))))
        _ = delta0 * base n := by
              dsimp [t4]
              field_simp [ne_of_gt hKdim_pos, ne_of_gt hCD_pos, ne_of_gt hrN_pos]
    have hR4 : |R4| ≤ delta0 * base n := by
      dsimp [R4]
      calc
        |((Delta n ω).mulVec (Un n ω)) i1|
            ≤ Kdim * ‖Delta n ω‖ * Real.sqrt (YU ω) := by
              simpa [Kdim, YU] using hrow_bound_sq (Delta n ω) (Un n ω)
        _ ≤ Kdim * (C_D * rN n) * t4 := by
              have h1 : Kdim * ‖Delta n ω‖ ≤ Kdim * (C_D * rN n) :=
                mul_le_mul_of_nonneg_left hDle (le_of_lt hKdim_pos)
              have h1' : Kdim * ‖Delta n ω‖ * Real.sqrt (YU ω) ≤
                  Kdim * (C_D * rN n) * Real.sqrt (YU ω) :=
                mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
              exact le_trans h1' (mul_le_mul_of_nonneg_left hU4le
                (mul_nonneg (le_of_lt hKdim_pos)
                  (mul_nonneg (le_of_lt hCD_pos) (le_of_lt hrN_pos))))
        _ = delta0 * base n := by
              dsimp [t4]
              field_simp [ne_of_gt hKdim_pos, ne_of_gt hCD_pos, ne_of_gt hrN_pos]
    have hR5 : |R5| ≤ delta0 * base n := by
      dsimp [R5]
      calc
        |(((A n)⁻¹).mulVec (Un n ω)) i1|
            ≤ Kdim * ‖(A n)⁻¹‖ * Real.sqrt (YU ω) := by
              simpa [Kdim, YU] using hrow_bound_sq ((A n)⁻¹) (Un n ω)
        _ ≤ Kdim * Amax * t5 := by
              have h1 : Kdim * ‖(A n)⁻¹‖ ≤ Kdim * Amax :=
                mul_le_mul_of_nonneg_left hAinv_norm (le_of_lt hKdim_pos)
              have h1' : Kdim * ‖(A n)⁻¹‖ * Real.sqrt (YU ω) ≤
                  Kdim * Amax * Real.sqrt (YU ω) :=
                mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
              exact le_trans h1' (mul_le_mul_of_nonneg_left hU5le
                (mul_nonneg (le_of_lt hKdim_pos) (le_of_lt hAmax_pos)))
        _ = delta0 * base n := by
              dsimp [t5]
              field_simp [ne_of_gt hKdim_pos, ne_of_gt hAmax_pos]
    have hEqR : Rscalar n ω = R1 + R2 + R3 + R4 + R5 := rfl
    have htri :
        |R1 + R2 + R3 + R4 + R5| ≤ |R1| + |R2| + |R3| + |R4| + |R5| := by
      have h1 := abs_add_le R1 R2
      have h2 := abs_add_le (R1 + R2) R3
      have h3 := abs_add_le (R1 + R2 + R3) R4
      have h4 := abs_add_le (R1 + R2 + R3 + R4) R5
      linarith
    have hRbound : |Rscalar n ω| ≤ 5 * delta0 * base n := by
      calc
        |Rscalar n ω| = |R1 + R2 + R3 + R4 + R5| := by rw [hEqR]
        _ ≤ |R1| + |R2| + |R3| + |R4| + |R5| := htri
        _ ≤ (delta0 * base n) + (delta0 * base n) + (delta0 * base n) +
              (delta0 * base n) + (delta0 * base n) := by
            linarith [hR1, hR2, hR3, hR4, hR5]
        _ = 5 * delta0 * base n := by ring
    linarith [hRlarge5, hRbound]
  have hunion_le :
      μ.real Eunion ≤ μ.real E0 + μ.real EQ + μ.real ED + μ.real EB +
        μ.real EP + μ.real EU4 + μ.real EU5 := by
    have h1 := MeasureTheory.measureReal_union_le (μ := μ) E0 EQ
    have h2 := MeasureTheory.measureReal_union_le (μ := μ) (E0 ∪ EQ) ED
    have h3 := MeasureTheory.measureReal_union_le (μ := μ) ((E0 ∪ EQ) ∪ ED) EB
    have h4 := MeasureTheory.measureReal_union_le (μ := μ) (((E0 ∪ EQ) ∪ ED) ∪ EB) EP
    have h5 := MeasureTheory.measureReal_union_le (μ := μ)
      ((((E0 ∪ EQ) ∪ ED) ∪ EB) ∪ EP) EU4
    have h6 := MeasureTheory.measureReal_union_le (μ := μ)
      (((((E0 ∪ EQ) ∪ ED) ∪ EB) ∪ EP) ∪ EU4) EU5
    dsimp [Eunion]
    linarith
  have hS_le : μ.real Sbad ≤
      μ.real E0 + μ.real EQ + μ.real ED + μ.real EB +
        μ.real EP + μ.real EU4 + μ.real EU5 :=
    le_trans (MeasureTheory.measureReal_mono hS_subset) hunion_le
  have hS_lt : μ.real Sbad < η := by
    have hsum_lt : μ.real E0 + μ.real EQ + μ.real ED + μ.real EB +
        μ.real EP + μ.real EU4 + μ.real EU5 < η := by
      have hsum7 : μ.real E0 + μ.real EQ + μ.real ED + μ.real EB +
          μ.real EP + μ.real EU4 + μ.real EU5 < 7 * η7 := by
        linarith [mE0, mEQ, mED, mEB, mEP, mEU4, mEU5]
      have h7 : 7 * η7 = η := by
        dsimp [η7]
        ring
      rwa [h7] at hsum7
    exact lt_of_le_of_lt hS_le hsum_lt
  have hdist : dist (μ.real Sbad) (0 : ℝ) < η := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.measureReal_nonneg)]
    exact hS_lt
  simpa [Sbad] using hdist
  /- final placeholder removed -/
  /- @proof-region region.target-node.session.f3e8b88003c97210 end -/

end Statlib.Imported

