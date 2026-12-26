import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1358958808_eba17da5_2f98997e
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2374425895_57af4f65_b2c4aec7
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_4008076922_b4dc0a1d_f63de696
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ExternalNodes.Node_6541b493aae199e08410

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
theorem asymptotic_variance_positivity_13aec813 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hF_smooth : ContDiffWithinAt ℝ (p + 1)
      (Statlib.StatFoundation.Convergence.populationCDF ν)
      (MeasureTheory.Measure.support ν) x)
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hA_conv : Filter.Tendsto (fun n : ℕ => asymptoticA ν p K x (h n))
      Filter.atTop (nhds A))
    (hA_pos : A.PosDef),
    ∃ I : Set ℝ,
      (I = Set.Icc (-1 : ℝ) 1 ∨ I = Set.Icc (0 : ℝ) 1 ∨
        I = Set.Icc (-1 : ℝ) 0) ∧
      (let q : Fin (p + 1) → ℝ := A⁻¹.mulVec (slopeSelector p);
       let B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
         fun i j =>
           (densityAt ν x) ^ 3 *
             ∫ u in I, ∫ v in I,
               min u v * polyBasis p u i * polyBasis p v j * K u * K v;
       let V : ℝ :=
         Finset.univ.sum fun i : Fin (p + 1) => q i * (B.mulVec q) i;
       let Vn : ℕ → ℝ := fun n : ℕ =>
         let qn : Fin (p + 1) → ℝ :=
           (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p);
         Finset.univ.sum fun i : Fin (p + 1) =>
           qn i * ((asymptoticB ν p K x (h n)).mulVec qn) i;
       Filter.Tendsto
         (fun n : ℕ => (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p))
         Filter.atTop (nhds q) ∧
       Filter.Tendsto (fun n : ℕ => asymptoticB ν p K x (h n))
         Filter.atTop (nhds B) ∧
       Filter.Tendsto Vn Filter.atTop (nhds V) ∧
       0 < V ∧
       ∃ c_V C_V : ℝ, ∃ n_0 : ℕ,
         0 < c_V ∧ c_V ≤ C_V ∧
         ∀ n : ℕ, n_0 ≤ n → c_V ≤ Vn n ∧ Vn n ≤ C_V) := by
  /- @proof-region region.target-node.session.618633cf18fb918b begin -/
  classical
  intro ν hν p hp x hx_support hF_cont hF_smooth hf_pos K hK_nonneg hK_cont hK_support h hh_pos hh_zero A hA_conv hA_pos
  obtain ⟨I, hI_disj, hI_meas, hSymm, hRest, _, _, _⟩ :=
    support_design_matrix_limit_eba17da5 ν p hp x hx_support
      hF_cont hF_smooth hf_pos K hK_nonneg hK_cont hK_support h hh_pos hh_zero
  dsimp only at hRest
  rcases hRest with ⟨hA_conv0, hA_pos0, M_A, n0A, hAn0⟩
  have hA_eq_matrix : A = fun i j : Fin (p + 1) =>
      densityAt ν x *
        ∫ u in I, polyBasis p u i * polyBasis p u j * K u :=
    tendsto_nhds_unique hA_conv hA_conv0
  refine ⟨I, hI_disj, ?_⟩
  dsimp only
  set q : Fin (p + 1) → ℝ := A⁻¹.mulVec (slopeSelector p) with hq_def
  set B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun i j => (densityAt ν x) ^ 3 *
      ∫ u in I, ∫ v in I,
        min u v * polyBasis p u i * polyBasis p v j * K u * K v with hB_def
  set V : ℝ :=
    Finset.univ.sum fun i : Fin (p + 1) => q i * (B.mulVec q) i with hV_def
  set qn : ℕ → Fin (p + 1) → ℝ := fun n =>
    ((asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p) with hqn_def
  set Bn : ℕ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun n =>
    asymptoticB ν p K x (h n) with hBn_def
  set Vn : ℕ → ℝ := fun n =>
    ∑ i : Fin (p + 1), qn n i * ((Bn n).mulVec (qn n)) i with hVn_def
  have hdet_ne_zero : A.det ≠ 0 := ne_of_gt hA_pos.det_pos
  have hdet_cont : Continuous
      (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => M.det) :=
    Continuous.matrix_det continuous_id
  have hdet_tendsto : Filter.Tendsto
      (fun n : ℕ => (asymptoticA ν p K x (h n)).det) Filter.atTop (nhds A.det) :=
    (hdet_cont.tendsto A).comp hA_conv
  have hcramer_cont : Continuous
      (fun M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
        M.cramer (slopeSelector p)) :=
    Continuous.matrix_cramer continuous_id continuous_const
  have hcramer_tendsto : Filter.Tendsto
      (fun n : ℕ => (asymptoticA ν p K x (h n)).cramer (slopeSelector p))
        Filter.atTop (nhds (A.cramer (slopeSelector p))) :=
    (hcramer_cont.tendsto A).comp hA_conv
  have hA_cramer_coord : ∀ i : Fin (p + 1),
      q i = (A.cramer (slopeSelector p)) i / A.det := by
    intro i
    have hc := Matrix.det_smul_inv_mulVec_eq_cramer A (slopeSelector p)
      (isUnit_iff_ne_zero.mpr hdet_ne_zero)
    have hi : A.det * q i = (A.cramer (slopeSelector p)) i := by
      simpa [q] using congrFun hc i
    exact (eq_div_iff hdet_ne_zero).2 (by rw [mul_comm]; exact hi)
  have hAn_cramer_coord : ∀ n : ℕ, n0A ≤ n → ∀ i : Fin (p + 1),
      qn n i =
        ((asymptoticA ν p K x (h n)).cramer (slopeSelector p)) i /
          (asymptoticA ν p K x (h n)).det := by
    intro n hn i
    have hdetn : (asymptoticA ν p K x (h n)).det ≠ 0 := (hAn0 n hn).1
    have hc := Matrix.det_smul_inv_mulVec_eq_cramer
      (asymptoticA ν p K x (h n)) (slopeSelector p)
      (isUnit_iff_ne_zero.mpr hdetn)
    have hi : (asymptoticA ν p K x (h n)).det * qn n i =
        ((asymptoticA ν p K x (h n)).cramer (slopeSelector p)) i := by
      simpa [qn] using congrFun hc i
    exact (eq_div_iff hdetn).2 (by rw [mul_comm]; exact hi)
  have hquot_tendsto : ∀ i : Fin (p + 1), Filter.Tendsto
      (fun n : ℕ =>
        ((asymptoticA ν p K x (h n)).cramer (slopeSelector p)) i /
          (asymptoticA ν p K x (h n)).det)
      Filter.atTop
      (nhds ((A.cramer (slopeSelector p)) i / A.det)) := by
    intro i
    exact (((tendsto_pi_nhds.mp hcramer_tendsto) i).div hdet_tendsto hdet_ne_zero)
  have hqn_tendsto : Filter.Tendsto qn Filter.atTop (nhds q) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have heq : (fun n : ℕ => qn n i) =ᶠ[Filter.atTop]
        (fun n : ℕ =>
          ((asymptoticA ν p K x (h n)).cramer (slopeSelector p)) i /
            (asymptoticA ν p K x (h n)).det) := by
      filter_upwards [Filter.eventually_ge_atTop n0A] with n hn
      exact hAn_cramer_coord n hn i
    have h1 := Filter.Tendsto.congr' heq.symm (hquot_tendsto i)
    simpa [hA_cramer_coord i] using h1
  have hUmeas : ∀ n : ℕ, MeasurableSet (scaledSupport ν x (h n)) := by
    intro n
    unfold scaledSupport
    exact (MeasureTheory.Measure.isClosed_support (μ := ν)).preimage
      (continuous_const.add (continuous_const.mul continuous_id)) |>.measurableSet
  have hU_null : ∀ n : ℕ,
      NullMeasurableSet (scaledSupport ν x (h n)) (volume : Measure ℝ) :=
    fun n => (hUmeas n).nullMeasurableSet
  have hU_conv : Filter.Tendsto
      (fun n : ℕ => volume (symmDiff
        (scaledSupport ν x (h n) ∩ Set.Icc (-1 : ℝ) 1) I))
      Filter.atTop (nhds (0 : ENNReal)) := by
    simpa [symmDiff] using hSymm
  have hBchild := asymptotic_b_matrix_limit_b4dc0a1d
    (densityAt ν x) hf_pos p hp K hK_nonneg hK_cont hK_support
    I hI_disj (fun n : ℕ => scaledSupport ν x (h n)) hU_null hU_conv
  dsimp only at hBchild
  rcases hBchild with ⟨-, hBchild_matrix⟩
  have hBn_tendsto : Filter.Tendsto Bn Filter.atTop (nhds B) := by
    simpa only [hBn_def, hB_def, asymptoticB] using hBchild_matrix
  have hA_child : A = fun i j : Fin (p + 1) =>
      densityAt ν x * ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u := by
    rw [hA_eq_matrix]
    ext i j
    simp only [polyBasis, ← pow_add]
  have hB_child : B = fun i j : Fin (p + 1) =>
      (densityAt ν x) ^ 3 *
        ∫ u in I, ∫ v in I,
          min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v := by
    rw [hB_def]
    ext i j
    simp only [polyBasis]
  have hV_pair : V = (Finset.univ.sum fun i : Fin (p + 1) => q i * (B.mulVec q) i) ∧
      V = (Finset.univ.sum fun i : Fin (p + 1) =>
        Finset.univ.sum fun j : Fin (p + 1) => q i * B i j * q j) := by
    constructor
    · exact hV_def
    · rw [hV_def]
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hV_pos : 0 < V :=
    quadratic_variance_form_positivity_57af4f65
      (densityAt ν x) hf_pos p hp K hK_nonneg hK_cont hK_support
      I hI_disj A hA_child hA_pos q hq_def B hB_child V hV_pair
  have hVn_point : ∀ n : ℕ,
      Vn n =
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          qn n i * Bn n i j * qn n j := by
    intro n
    rw [hVn_def]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hpair_tendsto : Filter.Tendsto (fun n : ℕ => (qn n, Bn n)) Filter.atTop
      (nhds (q, B)) := by
    simpa only [nhds_prod_eq] using
      Filter.Tendsto.prodMk hqn_tendsto hBn_tendsto
  have hV_map_cont : Continuous
      (fun z : (Fin (p + 1) → ℝ) × Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ =>
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), z.1 i * z.2 i j * z.1 j) := by
    fun_prop
  have hVn_double : Filter.Tendsto
      (fun n : ℕ => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), qn n i * Bn n i j * qn n j)
      Filter.atTop (nhds V) := by
    have h := (hV_map_cont.tendsto (q, B)).comp hpair_tendsto
    simpa only [hV_pair.2] using h
  have hVn_tendsto : Filter.Tendsto Vn Filter.atTop (nhds V) := by
    have heq : (fun n : ℕ => Vn n) =ᶠ[Filter.atTop]
        (fun n : ℕ => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          qn n i * Bn n i j * qn n j) :=
      Filter.Eventually.of_forall hVn_point
    exact Filter.Tendsto.congr' heq.symm hVn_double
  have hVn_eps := (Metric.tendsto_atTop).mp hVn_tendsto
  obtain ⟨N, hN⟩ := hVn_eps (V / 2) (by linarith)
  have hbounds : ∃ cV CV : ℝ, ∃ n0 : ℕ, 0 < cV ∧ cV ≤ CV ∧
      ∀ n : ℕ, n0 ≤ n → cV ≤ Vn n ∧ Vn n ≤ CV := by
    refine ⟨V / 2, 2 * V, N, by linarith, by linarith, ?_⟩
    intro n hn
    have hd := hN n hn
    rw [Real.dist_eq] at hd
    have habs := abs_lt.mp hd
    constructor <;> linarith
  exact ⟨hqn_tendsto, hBn_tendsto, hVn_tendsto, hV_pos, hbounds⟩
  /- @proof-region region.target-node.session.618633cf18fb918b end -/

end Statlib.Imported

