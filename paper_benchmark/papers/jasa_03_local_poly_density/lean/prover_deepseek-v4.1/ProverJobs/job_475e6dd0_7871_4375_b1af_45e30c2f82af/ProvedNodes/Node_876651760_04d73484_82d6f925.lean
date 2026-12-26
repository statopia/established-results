import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_1764754801_8956dbcd_e513db06
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3181047593_876359cf_5e453083
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3224440790_8273b68e_d449080e
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3525112381_b31b3f97_d05d2cb8

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem projection_second_moment_expansion_euclidean_04d73484 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_law0 : HasLaw (X 0) ν μ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (h_support_smooth : ∃ delta : ℝ, 0 < delta ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - delta) (x + delta)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - delta) (x + delta)))
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hA_inv : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∃ n_A : ℕ, ∀ n : ℕ, n_A ≤ n →
      IsUnit (asymptoticA ν p K x (h n)) ∧
        ‖(asymptoticA ν p K x (h n))⁻¹‖ ≤ M_A),
    let q : ℕ → Fin (p + 1) → ℝ :=
      fun n => (asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)
    let H : ℕ → ℝ → Fin (p + 1) → ℝ :=
      fun n z i =>
        ∫ y : ℝ,
          ((if z ≤ y then (1 : ℝ) else (0 : ℝ)) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n) *
            polyBasis p ((y - x) / h n) i ∂ν
    let Z : ℕ → Ω → ℝ :=
      fun n ω => ∑ i : Fin (p + 1), q n i * H n (X 0 ω) i
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, N ≤ n →
      Integrable (fun ω : Ω => (Z n ω) ^ 2) μ ∧
        |∫ ω : Ω, (Z n ω) ^ 2 ∂μ -
            (h n) ^ 3 * varianceCoeff ν p K x (h n)| ≤ C * (h n) ^ 4 := by
  /- @proof-region region.target-node.session.b77ba0adeaa16618 begin -/
  intro Ω _ μ _ ν _ X hX_meas hX_law0 p hp x hx_support hF_cont h_support_smooth hf_pos
    K hK_nonneg hK_cont hK_support h hh_pos hh_zero hA_inv q H Z
  obtain ⟨δ', hδ'pos, C_loc, hC_loc_nonneg, hdens, htaylor⟩ :=
    local_support_density_and_taylor_8956dbcd ν p hp x hx_support h_support_smooth hF_cont hf_pos
  obtain ⟨M_A, hM_A_nonneg, n_A, hA_prop⟩ := hA_inv
  have hK_supp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    have hsub : Function.support K ⊆ closure (Function.support K) := subset_closure
    have hu' : u ∉ Function.support K := fun h => hu (hK_support ▸ hsub h)
    simpa [Function.mem_support] using hu'
  have hK_meas : Measurable K := by
    have hcont_compl : ContinuousOn K (({(-1 : ℝ), 1} : Set ℝ)ᶜ) := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
      obtain ⟨hx1, hx2⟩ := hx
      apply ContinuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne (show x ≠ (-1 : ℝ) from hx1) with hlt | hgt
      · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds x] K := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
          simp only [Set.mem_Iio] at hy
          have hy' : y ∉ Set.Icc (-1 : ℝ) 1 := by
            simp only [Set.mem_Icc]
            intro h
            linarith [hy, h.1]
          exact (hK_supp y hy').symm
        exact (continuousAt_const (x := x) (y := (0 : ℝ))).congr hev
      · rcases lt_or_gt_of_ne (show x ≠ (1 : ℝ) from hx2) with hmid | hgt2
        · have hmem : Set.Icc (-1 : ℝ) 1 ∈ nhds x := by
            have hopen : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds ⟨hgt, hmid⟩
            exact Filter.mem_of_superset hopen (by
              intro y hy
              exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
          exact hK_cont.continuousAt hmem
        · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds x] K := by
            filter_upwards [isOpen_Ioi.mem_nhds hgt2] with y hy
            simp only [Set.mem_Ioi] at hy
            have hy' : y ∉ Set.Icc (-1 : ℝ) 1 := by
              simp only [Set.mem_Icc]
              intro h
              linarith [hy, h.2]
            exact (hK_supp y hy').symm
          exact (continuousAt_const (x := x) (y := (0 : ℝ))).congr hev
    have hmeas_subset : Measurable ((({(-1 : ℝ), 1} : Set ℝ)ᶜ).restrict K) :=
      (continuousOn_iff_continuous_restrict.mp hcont_compl).measurable
    exact measurable_of_measurable_on_compl_finite ({(-1 : ℝ), 1} : Set ℝ) (by simp) hmeas_subset
  obtain ⟨C_K, hC_K⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1) hK_cont
  have hK_bound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |K u| ≤ C_K := by
    intro u hu
    simpa [Real.norm_eq_abs] using hC_K u hu
  have hC_K_nonneg : 0 ≤ C_K := by
    have h := hC_K (-1) (by simp)
    have h0 : 0 ≤ ‖K (-1)‖ := norm_nonneg _
    linarith
  let j1 : Fin (p + 1) := ⟨1, by omega⟩
  have hq_apply : ∀ (n : ℕ) (i : Fin (p + 1)),
      q n i = (asymptoticA ν p K x (h n))⁻¹ i j1 := by
    intro n i
    simp only [q]
    change ∑ j : Fin (p + 1), (asymptoticA ν p K x (h n))⁻¹ i j * slopeSelector p j =
      (asymptoticA ν p K x (h n))⁻¹ i j1
    rw [Finset.sum_eq_single j1]
    · simp [slopeSelector, j1]
    · intro b _ hne
      have hb1 : (b : ℕ) ≠ 1 := by
        intro hb1
        apply hne
        ext
        exact hb1
      simp [slopeSelector, hb1]
    · intro hnot
      exact absurd (Finset.mem_univ j1) hnot
  have hB0_nonneg : 0 ≤ ∑ m ∈ Finset.range n_A, ∑ i : Fin (p + 1), |q m i| :=
    Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  let M_q : ℝ := (∑ m ∈ Finset.range n_A, ∑ i : Fin (p + 1), |q m i|) + (p + 1 : ℝ) * M_A
  have hM_q_nonneg : 0 ≤ M_q := by
    dsimp [M_q]
    have h1 : 0 ≤ (p + 1 : ℝ) * M_A := mul_nonneg (by positivity) hM_A_nonneg
    linarith
  have hq_sum_bound : ∀ n : ℕ, ∑ i : Fin (p + 1), |q n i| ≤ M_q := by
    intro n
    by_cases hn : n_A ≤ n
    · have hterm : ∀ i : Fin (p + 1), |q n i| ≤ M_A := by
        intro i
        rw [hq_apply n i]
        calc |(asymptoticA ν p K x (h n))⁻¹ i j1|
            ≤ ‖(asymptoticA ν p K x (h n))⁻¹‖ :=
              Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm _ i j1
          _ ≤ M_A := (hA_prop n hn).2
      calc ∑ i : Fin (p + 1), |q n i| ≤ ∑ _i : Fin (p + 1), M_A :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = (p + 1 : ℝ) * M_A := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ M_q := by
            dsimp [M_q]
            linarith [hB0_nonneg]
    · have hlt : n < n_A := Nat.lt_of_not_ge hn
      have hmem : n ∈ Finset.range n_A := Finset.mem_range.mpr hlt
      calc ∑ i : Fin (p + 1), |q n i|
          ≤ ∑ m ∈ Finset.range n_A, ∑ i : Fin (p + 1), |q m i| := by
            exact Finset.single_le_sum (f := fun m => ∑ i : Fin (p + 1), |q m i|)
              (fun m _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) hmem
        _ ≤ M_q := by
            dsimp [M_q]
            have h1 : 0 ≤ (p + 1 : ℝ) * M_A := mul_nonneg (by positivity) hM_A_nonneg
            linarith
  let G : ℕ → ℝ → ℝ := fun n u => K u * ∑ i : Fin (p + 1), q n i * polyBasis p u i
  have hpoly_meas : ∀ (i : Fin (p + 1)), Measurable (fun u : ℝ => polyBasis p u i) := by
    intro i
    have hcont : Continuous (fun u : ℝ => polyBasis p u i) := by
      unfold polyBasis
      fun_prop
    exact hcont.measurable
  have hG_meas : ∀ n : ℕ, Measurable (G n) := by
    intro n
    have hsum_meas : Measurable (fun u : ℝ => ∑ i : Fin (p + 1), q n i * polyBasis p u i) := by
      refine Finset.measurable_sum (Finset.univ) ?_
      intro i _
      exact (measurable_const : Measurable (fun _ : ℝ => q n i)).mul (hpoly_meas i)
    exact hK_meas.mul hsum_meas
  have hG_support1 : ∀ (n : ℕ) (u : ℝ), u ∉ Set.Icc (-1 : ℝ) 1 → G n u = 0 := by
    intro n u hu
    simp only [G]
    rw [hK_supp u hu, zero_mul]
  have hG_support2 : ∀ (n : ℕ) (u : ℝ), 1 < |u| → G n u = 0 := by
    intro n u hu
    apply hG_support1 n u
    intro hmem
    have h2 : -1 ≤ u ∧ u ≤ 1 := by simpa using hmem
    have habs : |u| ≤ 1 := abs_le.mpr h2
    linarith
  have hG_bound : ∃ M_G : ℝ, ∀ (n : ℕ) (u : ℝ), |G n u| ≤ M_G := by
    refine ⟨C_K * M_q, ?_⟩
    intro n u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have huabs : |u| ≤ 1 := by
        have h2 : -1 ≤ u ∧ u ≤ 1 := by simpa using hu
        exact abs_le.mpr h2
      have hpoly_le : ∀ i : Fin (p + 1), |polyBasis p u i| ≤ 1 := by
        intro i
        rw [polyBasis, abs_pow]
        exact pow_le_one₀ (abs_nonneg u) huabs
      have hsum_bound :
          |∑ i : Fin (p + 1), q n i * polyBasis p u i| ≤ M_q := by
        calc |∑ i : Fin (p + 1), q n i * polyBasis p u i|
            ≤ ∑ i : Fin (p + 1), |q n i * polyBasis p u i| :=
                Finset.abs_sum_le_sum_abs (fun i => q n i * polyBasis p u i) Finset.univ
          _ = ∑ i : Fin (p + 1), |q n i| * |polyBasis p u i| := by
                apply Finset.sum_congr rfl
                intro i _
                rw [abs_mul]
          _ ≤ ∑ i : Fin (p + 1), |q n i| * 1 := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul_of_nonneg_left (hpoly_le i) (abs_nonneg (q n i))
          _ = ∑ i : Fin (p + 1), |q n i| := by simp
          _ ≤ M_q := hq_sum_bound n
      have hKle : |K u| ≤ C_K := hK_bound u hu
      calc |G n u| = |K u| * |∑ i : Fin (p + 1), q n i * polyBasis p u i| := by
              simp only [G, abs_mul]
        _ ≤ C_K * M_q := mul_le_mul hKle hsum_bound (abs_nonneg _) hC_K_nonneg
    · have hzero : G n u = 0 := hG_support1 n u hu
      rw [hzero, abs_zero]
      exact mul_nonneg hC_K_nonneg hM_q_nonneg
  have hG_zero_mean : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∫ u in scaledSupport ν x (h n), G n u ∂(volume : Measure ℝ) = 0 := by
    refine ⟨n_A, ?_⟩
    intro n hn
    have hphi_intOn : ∀ j : Fin (p + 1),
        IntegrableOn (fun u : ℝ => polyBasis p u j * K u) (scaledSupport ν x (h n))
          (volume : Measure ℝ) := by
      intro j
      have hcontOn : ContinuousOn (fun u : ℝ => polyBasis p u j * K u) (Set.Icc (-1 : ℝ) 1) := by
        have hpoly_cont : Continuous (fun u : ℝ => polyBasis p u j) := by
          unfold polyBasis
          fun_prop
        exact hpoly_cont.continuousOn.mul hK_cont
      have hIntOn : IntegrableOn (fun u : ℝ => polyBasis p u j * K u) (Set.Icc (-1 : ℝ) 1)
          (volume : Measure ℝ) := hcontOn.integrableOn_Icc
      have hind_eq : (Set.Icc (-1 : ℝ) 1).indicator (fun u : ℝ => polyBasis p u j * K u) =
          (fun u : ℝ => polyBasis p u j * K u) := by
        funext u
        by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
        · simp [hu]
        · have hzero : polyBasis p u j * K u = 0 := by
            rw [hK_supp u hu, mul_zero]
          simp [hu, hzero]
      have hInt_global : Integrable (fun u : ℝ => polyBasis p u j * K u) (volume : Measure ℝ) := by
        rw [← hind_eq]
        exact (MeasureTheory.integrable_indicator_iff (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))).mpr hIntOn
      exact hInt_global.integrableOn
    have hG_eq_sum : ∀ u : ℝ, G n u = ∑ j : Fin (p + 1), q n j * (polyBasis p u j * K u) := by
      intro u
      simp only [G]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hint_eq : ∫ u in scaledSupport ν x (h n), G n u ∂(volume : Measure ℝ)
        = ∑ j : Fin (p + 1), q n j *
            ∫ u in scaledSupport ν x (h n), polyBasis p u j * K u ∂(volume : Measure ℝ) := by
      simp_rw [hG_eq_sum]
      rw [MeasureTheory.integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [MeasureTheory.integral_const_mul]
      · intro j _
        exact (hphi_intOn j).const_mul (q n j)
    have hA_det : IsUnit (asymptoticA ν p K x (h n)).det :=
      (Matrix.isUnit_iff_isUnit_det (asymptoticA ν p K x (h n))).mp (hA_prop n hn).1
    have hmul : (asymptoticA ν p K x (h n)) * (asymptoticA ν p K x (h n))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (asymptoticA ν p K x (h n)) hA_det
    have hAq : (asymptoticA ν p K x (h n)).mulVec (q n) = slopeSelector p := by
      calc (asymptoticA ν p K x (h n)).mulVec (q n)
          = (asymptoticA ν p K x (h n)).mulVec
              ((asymptoticA ν p K x (h n))⁻¹.mulVec (slopeSelector p)) := by
              simp only [q]
        _ = ((asymptoticA ν p K x (h n)) * (asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p) := by
              rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ).mulVec (slopeSelector p) := by
              rw [hmul]
        _ = slopeSelector p := by rw [Matrix.one_mulVec]
    let j0 : Fin (p + 1) := ⟨0, Nat.succ_pos p⟩
    have hsum0 : ∑ j : Fin (p + 1), asymptoticA ν p K x (h n) j0 j * q n j = 0 := by
      have h1 : (asymptoticA ν p K x (h n)).mulVec (q n) j0 =
          ∑ j : Fin (p + 1), asymptoticA ν p K x (h n) j0 j * q n j := by
        simp only [Matrix.mulVec]
        change (∑ j : Fin (p + 1), asymptoticA ν p K x (h n) j0 j * q n j) =
          ∑ j : Fin (p + 1), asymptoticA ν p K x (h n) j0 j * q n j
        rfl
      have h2 : (asymptoticA ν p K x (h n)).mulVec (q n) j0 = 0 := by
        rw [hAq]
        simp [slopeSelector, j0]
      rw [h1] at h2
      exact h2
    have hA_entry : ∀ j : Fin (p + 1),
        asymptoticA ν p K x (h n) j0 j =
          densityAt ν x * ∫ u in scaledSupport ν x (h n), polyBasis p u j * K u ∂(volume : Measure ℝ) := by
      intro j
      simp only [asymptoticA]
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards with u
      simp [polyBasis, j0]
    have hsum0' : ∑ j : Fin (p + 1),
        (densityAt ν x * ∫ u in scaledSupport ν x (h n), polyBasis p u j * K u ∂(volume : Measure ℝ)) *
          q n j = 0 := by
      simpa only [hA_entry] using hsum0
    have hfactor : ∑ j : Fin (p + 1),
        (densityAt ν x * ∫ u in scaledSupport ν x (h n), polyBasis p u j * K u ∂(volume : Measure ℝ)) *
          q n j
        = densityAt ν x * ∫ u in scaledSupport ν x (h n), G n u ∂(volume : Measure ℝ) := by
      calc ∑ j : Fin (p + 1),
            (densityAt ν x * ∫ u in scaledSupport ν x (h n), polyBasis p u j * K u ∂(volume : Measure ℝ)) * q n j
          = ∑ j : Fin (p + 1), densityAt ν x *
              (q n j * ∫ u in scaledSupport ν x (h n), polyBasis p u j * K u ∂(volume : Measure ℝ)) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = densityAt ν x * ∑ j : Fin (p + 1), q n j *
              ∫ u in scaledSupport ν x (h n), polyBasis p u j * K u ∂(volume : Measure ℝ) := by
              rw [Finset.mul_sum]
        _ = densityAt ν x * ∫ u in scaledSupport ν x (h n), G n u ∂(volume : Measure ℝ) := by
              rw [hint_eq]
    have hmulzero : densityAt ν x * ∫ u in scaledSupport ν x (h n), G n u ∂(volume : Measure ℝ) = 0 := by
      rw [← hfactor]
      exact hsum0'
    exact (mul_eq_zero.mp hmulzero).resolve_left (ne_of_gt hf_pos)
  obtain ⟨M_G, hM_G⟩ := hG_bound
  let g : ℕ → ℝ → ℝ := fun n y => G n ((y - x) / h n)
  have hmap_aff : ∀ n : ℕ, Measurable (fun y : ℝ => (y - x) / h n) := by
    intro n
    exact (measurable_id.sub measurable_const).div_const (h n)
  have hg_meas : ∀ n : ℕ, Measurable (g n) := by
    intro n
    exact (hG_meas n).comp (hmap_aff n)
  have hg_bdd : ∀ (n : ℕ) (y : ℝ), |g n y| ≤ M_G := by
    intro n y
    exact hM_G n ((y - x) / h n)
  have hZ_eq_I : ∀ (n : ℕ) (ω : Ω),
      Z n ω = ∫ y : ℝ, ((if X 0 ω ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) * g n y ∂ν := by
    intro n ω
    let ψ : Fin (p + 1) → ℝ → ℝ := fun i y =>
      ((if X 0 ω ≤ y then (1 : ℝ) else 0) -
        Statlib.StatFoundation.Convergence.populationCDF ν y) *
        K ((y - x) / h n) * polyBasis p ((y - x) / h n) i
    have hψ_int : ∀ i : Fin (p + 1), Integrable (ψ i) ν := by
      intro i
      have hF_meas : Measurable (Statlib.StatFoundation.Convergence.populationCDF ν) :=
        hF_cont.measurable
      have hind_meas : Measurable (fun y : ℝ => if X 0 ω ≤ y then (1 : ℝ) else 0) := by
        have hs : MeasurableSet {y : ℝ | X 0 ω ≤ y} := measurableSet_Ici
        simpa [Set.indicator] using (measurable_const (a := (1 : ℝ))).indicator hs
      have hψ_meas : Measurable (ψ i) := by
        have h3 : Measurable (fun y : ℝ => K ((y - x) / h n)) :=
          hK_meas.comp (hmap_aff n)
        have h4 : Measurable (fun y : ℝ => polyBasis p ((y - x) / h n) i) :=
          (hpoly_meas i).comp (hmap_aff n)
        have h12 : Measurable (fun y : ℝ =>
            (if X 0 ω ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y) := hind_meas.sub hF_meas
        exact (h12.mul h3).mul h4
      obtain ⟨C_F, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Set.Icc (x - h n) (x + h n)) hF_cont.continuousOn
      have hCF_nonneg : 0 ≤ C_F := by
        have hxmem : x ∈ Set.Icc (x - h n) (x + h n) := by
          constructor <;> linarith [hh_pos n]
        have hle := hCF x hxmem
        have h0 : 0 ≤ ‖Statlib.StatFoundation.Convergence.populationCDF ν x‖ := norm_nonneg _
        linarith
      have hbound : ∀ y : ℝ, |ψ i y| ≤ (1 + C_F) * C_K := by
        intro y
        by_cases hy : y ∈ Set.Icc (x - h n) (x + h n)
        · have hpos : 0 < h n := hh_pos n
          have hy2 : x - h n ≤ y ∧ y ≤ x + h n := by simpa using hy
          have hratio : (y - x) / h n ∈ Set.Icc (-1 : ℝ) 1 := by
            constructor
            · rw [le_div_iff₀ hpos]; linarith [hy2.1]
            · rw [div_le_iff₀ hpos]; linarith [hy2.2]
          have hratio_abs : |(y - x) / h n| ≤ 1 := by
            have h2 : -1 ≤ (y - x) / h n ∧ (y - x) / h n ≤ 1 := by simpa using hratio
            exact abs_le.mpr h2
          have hKle : |K ((y - x) / h n)| ≤ C_K := hK_bound _ hratio
          have hpolyy : |polyBasis p ((y - x) / h n) i| ≤ 1 := by
            rw [polyBasis, abs_pow]
            exact pow_le_one₀ (abs_nonneg _) hratio_abs
          have hFle : |Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ C_F := by
            have := hCF y hy
            simpa [Real.norm_eq_abs] using this
          have hind_le : |(if X 0 ω ≤ y then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          have hdiff : |(if X 0 ω ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 1 + C_F := by
            calc |(if X 0 ω ≤ y then (1 : ℝ) else 0) -
                  Statlib.StatFoundation.Convergence.populationCDF ν y|
                ≤ |(if X 0 ω ≤ y then (1 : ℝ) else 0)| +
                    |Statlib.StatFoundation.Convergence.populationCDF ν y| := abs_sub _ _
              _ ≤ 1 + C_F := add_le_add hind_le hFle
          have hstep1 : |(if X 0 ω ≤ y then (1 : ℝ) else 0) -
                Statlib.StatFoundation.Convergence.populationCDF ν y| *
              |K ((y - x) / h n)| ≤ (1 + C_F) * C_K :=
            mul_le_mul hdiff hKle (abs_nonneg _) (by linarith)
          calc |ψ i y|
              = |((if X 0 ω ≤ y then (1 : ℝ) else 0) -
                    Statlib.StatFoundation.Convergence.populationCDF ν y) *
                  K ((y - x) / h n) * polyBasis p ((y - x) / h n) i| := rfl
            _ = |((if X 0 ω ≤ y then (1 : ℝ) else 0) -
                    Statlib.StatFoundation.Convergence.populationCDF ν y) *
                  K ((y - x) / h n)| * |polyBasis p ((y - x) / h n) i| := by rw [abs_mul]
            _ = (|(if X 0 ω ≤ y then (1 : ℝ) else 0) -
                    Statlib.StatFoundation.Convergence.populationCDF ν y| *
                  |K ((y - x) / h n)|) * |polyBasis p ((y - x) / h n) i| := by rw [abs_mul]
            _ ≤ (1 + C_F) * C_K := by
                have hB_nonneg : 0 ≤ (1 + C_F) * C_K := mul_nonneg (by linarith) hC_K_nonneg
                simpa using mul_le_mul hstep1 hpolyy (abs_nonneg _) hB_nonneg
        · have hpos : 0 < h n := hh_pos n
          have hKzero : K ((y - x) / h n) = 0 := by
            apply hK_supp
            intro hmem
            have h2 : -1 ≤ (y - x) / h n ∧ (y - x) / h n ≤ 1 := by simpa using hmem
            have hlow : x - h n ≤ y := by
              have := (le_div_iff₀ hpos).mp h2.1
              linarith
            have hhigh : y ≤ x + h n := by
              have := (div_le_iff₀ hpos).mp h2.2
              linarith
            exact hy ⟨hlow, hhigh⟩
          have hzero : ψ i y = 0 := by
            simp only [ψ]
            rw [hKzero, mul_zero, zero_mul]
          rw [hzero, abs_zero]
          exact mul_nonneg (by linarith) hC_K_nonneg
      have hbound' : ∀ᵐ y ∂ν, ‖ψ i y‖ ≤ (1 + C_F) * C_K :=
        Filter.Eventually.of_forall (fun y => by
          simpa [Real.norm_eq_abs] using hbound y)
      exact MeasureTheory.Integrable.of_bound hψ_meas.aestronglyMeasurable _ hbound'
    have hsum_eq : ∑ i : Fin (p + 1), q n i * H n (X 0 ω) i =
        ∫ y : ℝ, ∑ i : Fin (p + 1), q n i * ψ i y ∂ν := by
      calc ∑ i : Fin (p + 1), q n i * H n (X 0 ω) i
          = ∑ i : Fin (p + 1), ∫ y : ℝ, q n i * ψ i y ∂ν := by
              apply Finset.sum_congr rfl
              intro i _
              rw [MeasureTheory.integral_const_mul]
        _ = ∫ y : ℝ, ∑ i : Fin (p + 1), q n i * ψ i y ∂ν := by
              rw [MeasureTheory.integral_finset_sum]
              intro i _
              exact (hψ_int i).const_mul (q n i)
    have hpoint : ∀ y : ℝ, ∑ i : Fin (p + 1), q n i * ψ i y =
        ((if X 0 ω ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) * g n y := by
      intro y
      simp only [ψ, G, g, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc Z n ω = ∑ i : Fin (p + 1), q n i * H n (X 0 ω) i := rfl
      _ = ∫ y : ℝ, ∑ i : Fin (p + 1), q n i * ψ i y ∂ν := hsum_eq
      _ = ∫ y : ℝ, ((if X 0 ω ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) * g n y ∂ν := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with y
              exact hpoint y
  have hchild2 : ∀ n : ℕ,
      Integrable (fun ω : Ω => (∫ y : ℝ, ((if X 0 ω ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) * g n y ∂ν) ^ 2) μ ∧
      (∫ ω : Ω, (∫ y : ℝ, ((if X 0 ω ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) * g n y ∂ν) ^ 2 ∂μ)
        = ∫ y : ℝ, (∫ z : ℝ, g n y * g n z *
            (Statlib.StatFoundation.Convergence.populationCDF ν (min y z) -
              Statlib.StatFoundation.Convergence.populationCDF ν y *
                Statlib.StatFoundation.Convergence.populationCDF ν z) ∂ν) ∂ν := by
    intro n
    exact cdf_residual_second_moment_fubini_8273b68e μ ν (X 0) (hX_meas 0) hX_law0 hF_cont
      (g n) M_G (hg_meas n) (hg_bdd n)
  have hZ_sq_int : ∀ n : ℕ, Integrable (fun ω : Ω => (Z n ω) ^ 2) μ := by
    intro n
    simpa only [hZ_eq_I n] using (hchild2 n).1
  have hZ_sq_eq : ∀ n : ℕ,
      (∫ ω : Ω, (Z n ω) ^ 2 ∂μ)
        = ∫ y : ℝ, (∫ z : ℝ, g n y * g n z *
            (Statlib.StatFoundation.Convergence.populationCDF ν (min y z) -
              Statlib.StatFoundation.Convergence.populationCDF ν y *
                Statlib.StatFoundation.Convergence.populationCDF ν z) ∂ν) ∂ν := by
    intro n
    simpa only [hZ_eq_I n] using (hchild2 n).2
  obtain ⟨N3a, h3a⟩ := cdf_double_integral_scaled_density_change_876359cf
    ν p hp x hx_support h_support_smooth hF_cont hf_pos h hh_pos hh_zero G hG_meas
    ⟨M_G, hM_G⟩ hG_support1
  obtain ⟨N3b, C3b, hC3b_nonneg, h3b⟩ := scaled_second_moment_asymptotic_expansion_b31b3f97
    ν p hp x hx_support h_support_smooth hF_cont hf_pos h hh_pos hh_zero G hG_meas
    ⟨M_G, hM_G⟩ hG_support2 hG_zero_mean
  have hvar_identity : ∀ n : ℕ, n_A ≤ n →
      (densityAt ν x) ^ 3 *
        (∫ u in scaledSupport ν x (h n),
          (∫ v in scaledSupport ν x (h n),
            min u v * G n u * G n v ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ))
      = varianceCoeff ν p K x (h n) := by
    intro n hn
    let U : Set ℝ := scaledSupport ν x (h n)
    let μU : Measure ℝ := (volume : Measure ℝ).restrict U
    change (densityAt ν x) ^ 3 *
      (∫ u in U, (∫ v in U, min u v * G n u * G n v ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ))
      = varianceCoeff ν p K x (h n)
    have hA_symm : ∀ i j : Fin (p + 1),
        asymptoticA ν p K x (h n) i j = asymptoticA ν p K x (h n) j i := by
      intro i j
      simp only [asymptoticA]
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards with u
      ring
    have hA_t : (asymptoticA ν p K x (h n)).transpose =
        asymptoticA ν p K x (h n) := by
      ext i j
      simpa [Matrix.transpose_apply] using hA_symm j i
    have hA_transpose_inv :
        (asymptoticA ν p K x (h n))⁻¹.transpose =
          (asymptoticA ν p K x (h n))⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hA_t]
    have hAinv_symm : ∀ i j : Fin (p + 1),
        (asymptoticA ν p K x (h n))⁻¹ i j =
          (asymptoticA ν p K x (h n))⁻¹ j i := by
      intro i j
      have h := congr_fun (congr_fun hA_transpose_inv i) j
      simp only [Matrix.transpose_apply] at h
      exact h.symm
    have h_inv1 : ∀ i : Fin (p + 1),
        (asymptoticA ν p K x (h n))⁻¹ i j1 = q n i := by
      intro i
      exact (hq_apply n i).symm
    have h_inv2 : ∀ i : Fin (p + 1),
        (asymptoticA ν p K x (h n))⁻¹ j1 i = q n i := by
      intro i
      exact (hAinv_symm i j1).symm.trans (hq_apply n i).symm
    have hvarc_j1 : varianceCoeff ν p K x (h n) =
        (((asymptoticA ν p K x (h n))⁻¹ * asymptoticB ν p K x (h n) *
          (asymptoticA ν p K x (h n))⁻¹).mulVec (slopeSelector p)) j1 := by
      unfold varianceCoeff
      rw [Finset.sum_eq_single j1]
      · simp [slopeSelector, j1]
      · intro b _ hne
        have hb1 : (b : ℕ) ≠ 1 := by
          intro hb1
          apply hne
          ext
          exact hb1
        simp [slopeSelector, hb1]
      · intro hnot
        exact absurd (Finset.mem_univ j1) hnot
    have hvarc_entry : varianceCoeff ν p K x (h n) =
        ((asymptoticA ν p K x (h n))⁻¹ * asymptoticB ν p K x (h n) *
          (asymptoticA ν p K x (h n))⁻¹) j1 j1 := by
      rw [hvarc_j1]
      simp only [Matrix.mulVec]
      change ∑ j : Fin (p + 1),
          ((asymptoticA ν p K x (h n))⁻¹ * asymptoticB ν p K x (h n) *
            (asymptoticA ν p K x (h n))⁻¹) j1 j * slopeSelector p j =
        ((asymptoticA ν p K x (h n))⁻¹ * asymptoticB ν p K x (h n) *
          (asymptoticA ν p K x (h n))⁻¹) j1 j1
      rw [Finset.sum_eq_single j1]
      · simp [slopeSelector, j1]
      · intro b _ hne
        have hb1 : (b : ℕ) ≠ 1 := by
          intro hb1
          apply hne
          ext
          exact hb1
        simp [slopeSelector, hb1]
      · intro hnot
        exact absurd (Finset.mem_univ j1) hnot
    have hvarc_quad : varianceCoeff ν p K x (h n) =
        ∑ i : Fin (p + 1), q n i *
          (∑ j : Fin (p + 1), asymptoticB ν p K x (h n) i j * q n j) := by
      rw [hvarc_entry]
      simp only [Matrix.mul_apply]
      simp_rw [h_inv2, h_inv1]
      calc ∑ a : Fin (p + 1),
            (∑ b : Fin (p + 1), q n b * asymptoticB ν p K x (h n) b a) * q n a
          = ∑ a : Fin (p + 1), ∑ b : Fin (p + 1),
              q n b * asymptoticB ν p K x (h n) b a * q n a := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_mul]
        _ = ∑ b : Fin (p + 1), ∑ a : Fin (p + 1),
              q n b * asymptoticB ν p K x (h n) b a * q n a := Finset.sum_comm
        _ = ∑ b : Fin (p + 1), q n b *
              (∑ a : Fin (p + 1), asymptoticB ν p K x (h n) b a * q n a) := by
            apply Finset.sum_congr rfl
            intro b _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
    have hG_eq_sum : ∀ u : ℝ,
        G n u = ∑ i : Fin (p + 1), q n i * polyBasis p u i * K u := by
      intro u
      simp only [G]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    let f : ℝ × ℝ → ℝ := fun z => min z.1 z.2 * G n z.1 * G n z.2
    let T : Fin (p + 1) → Fin (p + 1) → ℝ × ℝ → ℝ :=
      fun i j z => min z.1 z.2 * polyBasis p z.1 i * polyBasis p z.2 j * K z.1 * K z.2
    let s : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
    have hs_meas : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
    have hM_G_nonneg : 0 ≤ M_G := le_trans (abs_nonneg _) (hM_G 0 0)
    have hmin_meas : Measurable (fun z : ℝ × ℝ => min z.1 z.2) := by
      have hcont : Continuous (fun z : ℝ × ℝ => min z.1 z.2) := by fun_prop
      exact hcont.measurable
    have hf_meas : Measurable f := by
      have h1 : Measurable (fun z : ℝ × ℝ => G n z.1) := (hG_meas n).comp measurable_fst
      have h2 : Measurable (fun z : ℝ × ℝ => G n z.2) := (hG_meas n).comp measurable_snd
      exact (hmin_meas.mul h1).mul h2
    have hT_meas : ∀ i j : Fin (p + 1), Measurable (T i j) := by
      intro i j
      have hp1 : Measurable (fun z : ℝ × ℝ => polyBasis p z.1 i) :=
        (hpoly_meas i).comp measurable_fst
      have hp2 : Measurable (fun z : ℝ × ℝ => polyBasis p z.2 j) :=
        (hpoly_meas j).comp measurable_snd
      have hK1 : Measurable (fun z : ℝ × ℝ => K z.1) := hK_meas.comp measurable_fst
      have hK2 : Measurable (fun z : ℝ × ℝ => K z.2) := hK_meas.comp measurable_snd
      exact (((hmin_meas.mul hp1).mul hp2).mul hK1).mul hK2
    have hf_zero_s : ∀ z : ℝ × ℝ, z ∉ s → f z = 0 := by
      intro z hz
      by_cases h1 : z.1 ∈ Set.Icc (-1 : ℝ) 1
      · have h2 : z.2 ∉ Set.Icc (-1 : ℝ) 1 := fun h2 => hz ⟨h1, h2⟩
        simp [f, hG_support1 n z.2 h2]
      · simp [f, hG_support1 n z.1 h1]
    have hT_zero_s : ∀ (i j : Fin (p + 1)) (z : ℝ × ℝ), z ∉ s → T i j z = 0 := by
      intro i j z hz
      by_cases h1 : z.1 ∈ Set.Icc (-1 : ℝ) 1
      · have h2 : z.2 ∉ Set.Icc (-1 : ℝ) 1 := fun h2 => hz ⟨h1, h2⟩
        simp [T, hK_supp z.2 h2]
      · simp [T, hK_supp z.1 h1]
    have hpoly_le_Icc : ∀ (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 →
        ∀ i : Fin (p + 1), |polyBasis p u i| ≤ 1 := by
      intro u hu i
      have huabs : |u| ≤ 1 := abs_le.mpr (by simpa using hu)
      rw [polyBasis, abs_pow]
      exact pow_le_one₀ (abs_nonneg u) huabs
    have hf_bound_all : ∀ z : ℝ × ℝ, |f z| ≤ M_G * M_G := by
      intro z
      by_cases hz : z ∈ s
      · have hz1 : z.1 ∈ Set.Icc (-1 : ℝ) 1 := hz.1
        have hz2 : z.2 ∈ Set.Icc (-1 : ℝ) 1 := hz.2
        have hmin1 : |min z.1 z.2| ≤ 1 := by
          have h1 : |z.1| ≤ 1 := abs_le.mpr (by simpa using hz1)
          have h2 : |z.2| ≤ 1 := abs_le.mpr (by simpa using hz2)
          rcases le_total z.1 z.2 with hle | hle
          · rw [min_eq_left hle]; exact h1
          · rw [min_eq_right hle]; exact h2
        have hG1 : |G n z.1| ≤ M_G := hM_G n z.1
        have hG2 : |G n z.2| ≤ M_G := hM_G n z.2
        calc |f z| = |min z.1 z.2| * |G n z.1| * |G n z.2| := by
              simp only [f, abs_mul]
          _ ≤ 1 * M_G * M_G := by
              apply mul_le_mul (mul_le_mul hmin1 hG1 (abs_nonneg _) (by norm_num)) hG2
                (abs_nonneg _)
              exact mul_nonneg (by norm_num) hM_G_nonneg
          _ = M_G * M_G := by ring
      · rw [hf_zero_s z hz, abs_zero]
        exact mul_nonneg hM_G_nonneg hM_G_nonneg
    have hT_bound_all : ∀ (i j : Fin (p + 1)) (z : ℝ × ℝ),
        |T i j z| ≤ C_K * C_K := by
      intro i j z
      by_cases hz : z ∈ s
      · have hz1 : z.1 ∈ Set.Icc (-1 : ℝ) 1 := hz.1
        have hz2 : z.2 ∈ Set.Icc (-1 : ℝ) 1 := hz.2
        have hmin1 : |min z.1 z.2| ≤ 1 := by
          have h1 : |z.1| ≤ 1 := abs_le.mpr (by simpa using hz1)
          have h2 : |z.2| ≤ 1 := abs_le.mpr (by simpa using hz2)
          rcases le_total z.1 z.2 with hle | hle
          · rw [min_eq_left hle]; exact h1
          · rw [min_eq_right hle]; exact h2
        have hp1 := hpoly_le_Icc z.1 hz1 i
        have hp2 := hpoly_le_Icc z.2 hz2 j
        have hK1 := hK_bound z.1 hz1
        have hK2 := hK_bound z.2 hz2
        calc |T i j z|
            = |min z.1 z.2| * |polyBasis p z.1 i| * |polyBasis p z.2 j| *
                |K z.1| * |K z.2| := by simp only [T, abs_mul]
          _ ≤ 1 * 1 * 1 * C_K * C_K := by gcongr
          _ = C_K * C_K := by ring
      · rw [hT_zero_s i j z hz, abs_zero]
        exact mul_nonneg hC_K_nonneg hC_K_nonneg
    have hvolIcc_fin : μU (Set.Icc (-1 : ℝ) 1) < ⊤ := by
      dsimp [μU, U]
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Icc]
      calc (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1 ∩ scaledSupport ν x (h n))
          ≤ (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) :=
            measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal (1 - (-1)) := Real.volume_Icc
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hfin_s : (μU.prod μU) s < ⊤ := by
      rw [MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top hvolIcc_fin hvolIcc_fin
    have hf_intOn : IntegrableOn f s (μU.prod μU) := by
      refine MeasureTheory.IntegrableOn.of_bound hfin_s hf_meas.aestronglyMeasurable
        (M_G * M_G) ?_
      exact Filter.Eventually.of_forall (fun z => by
        simpa [Real.norm_eq_abs] using hf_bound_all z)
    have hf_zero_ind : s.indicator f = f := by
      funext z
      by_cases hz : z ∈ s
      · simp [hz]
      · simp [hz, hf_zero_s z hz]
    have hf_int : Integrable f (μU.prod μU) := by
      rw [← hf_zero_ind]
      exact hf_intOn.integrable_indicator hs_meas
    have hT_int : ∀ i j : Fin (p + 1), Integrable (T i j) (μU.prod μU) := by
      intro i j
      have hT_intOn : IntegrableOn (T i j) s (μU.prod μU) := by
        refine MeasureTheory.IntegrableOn.of_bound hfin_s (hT_meas i j).aestronglyMeasurable
          (C_K * C_K) ?_
        exact Filter.Eventually.of_forall (fun z => by
          simpa [Real.norm_eq_abs] using hT_bound_all i j z)
      have hT_zero_ind : s.indicator (T i j) = T i j := by
        funext z
        by_cases hz : z ∈ s
        · simp [hz]
        · simp [hz, hT_zero_s i j z hz]
      rw [← hT_zero_ind]
      exact hT_intOn.integrable_indicator hs_meas
    have hf_point : ∀ z : ℝ × ℝ, f z =
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (q n i * q n j) * T i j z := by
      intro z
      dsimp only [f, T]
      calc min z.1 z.2 * G n z.1 * G n z.2
          = (min z.1 z.2 * (∑ i : Fin (p + 1),
                q n i * polyBasis p z.1 i * K z.1)) *
              (∑ j : Fin (p + 1),
                q n j * polyBasis p z.2 j * K z.2) := by
              rw [hG_eq_sum z.1, hG_eq_sum z.2]
        _ = (∑ i : Fin (p + 1),
                min z.1 z.2 * (q n i * polyBasis p z.1 i * K z.1)) *
              (∑ j : Fin (p + 1),
                q n j * polyBasis p z.2 j * K z.2) := by
              have hmul : min z.1 z.2 * (∑ i : Fin (p + 1),
                  q n i * polyBasis p z.1 i * K z.1) =
                ∑ i : Fin (p + 1),
                  min z.1 z.2 * (q n i * polyBasis p z.1 i * K z.1) :=
                Finset.mul_sum Finset.univ
                  (fun i => q n i * polyBasis p z.1 i * K z.1) (min z.1 z.2)
              rw [hmul]
        _ = ∑ i : Fin (p + 1),
                (min z.1 z.2 * (q n i * polyBasis p z.1 i * K z.1)) *
                  (∑ j : Fin (p + 1),
                    q n j * polyBasis p z.2 j * K z.2) := by
              rw [Finset.sum_mul]
        _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
                (q n i * q n j) * (min z.1 z.2 * polyBasis p z.1 i *
                  polyBasis p z.2 j * K z.1 * K z.2) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
    have hprod_expand :
        ∫ z : ℝ × ℝ, f z ∂(μU.prod μU)
          = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              (q n i * q n j) * ∫ z : ℝ × ℝ, T i j z ∂(μU.prod μU) := by
      calc ∫ z : ℝ × ℝ, f z ∂(μU.prod μU)
          = ∫ z : ℝ × ℝ, (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              (q n i * q n j) * T i j z) ∂(μU.prod μU) := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with z
              exact hf_point z
        _ = ∑ i : Fin (p + 1),
              ∫ z : ℝ × ℝ, (∑ j : Fin (p + 1), (q n i * q n j) * T i j z)
                ∂(μU.prod μU) := by
              rw [MeasureTheory.integral_finset_sum]
              intro i _
              exact MeasureTheory.integrable_finset_sum (s := Finset.univ)
                (f := fun j z => (q n i * q n j) * T i j z)
                (fun j _ => (hT_int i j).const_mul (q n i * q n j))
        _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              (q n i * q n j) * ∫ z : ℝ × ℝ, T i j z ∂(μU.prod μU) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [MeasureTheory.integral_finset_sum]
              · apply Finset.sum_congr rfl
                intro j _
                rw [MeasureTheory.integral_const_mul]
              · intro j _
                exact (hT_int i j).const_mul (q n i * q n j)
    have hT_prod_eq : ∀ i j : Fin (p + 1),
        ∫ z : ℝ × ℝ, T i j z ∂(μU.prod μU)
          = ∫ u in U, (∫ v in U,
              min u v * polyBasis p u i * polyBasis p v j * K u * K v
                ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ) := by
      intro i j
      have h := MeasureTheory.integral_prod (T i j) (hT_int i j)
      simpa [T, μU] using h
    have hB_eq : ∀ i j : Fin (p + 1),
        asymptoticB ν p K x (h n) i j =
          (densityAt ν x) ^ 3 * ∫ z : ℝ × ℝ, T i j z ∂(μU.prod μU) := by
      intro i j
      simp only [asymptoticB]
      change (densityAt ν x) ^ 3 *
        (∫ u in U, (∫ v in U,
          min u v * polyBasis p u i * polyBasis p v j * K u * K v
            ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ))
        = (densityAt ν x) ^ 3 * ∫ z : ℝ × ℝ, T i j z ∂(μU.prod μU)
      rw [← hT_prod_eq i j]
    have hD : ∫ u in U, (∫ v in U, min u v * G n u * G n v ∂(volume : Measure ℝ))
        ∂(volume : Measure ℝ) = ∫ z : ℝ × ℝ, f z ∂(μU.prod μU) := by
      have h := MeasureTheory.integral_prod f hf_int
      simpa [f, μU] using h.symm
    calc (densityAt ν x) ^ 3 *
          (∫ u in U, (∫ v in U, min u v * G n u * G n v ∂(volume : Measure ℝ))
            ∂(volume : Measure ℝ))
        = (densityAt ν x) ^ 3 * ∫ z : ℝ × ℝ, f z ∂(μU.prod μU) := by rw [hD]
      _ = (densityAt ν x) ^ 3 *
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              (q n i * q n j) * ∫ z : ℝ × ℝ, T i j z ∂(μU.prod μU) := by
            rw [hprod_expand]
      _ = varianceCoeff ν p K x (h n) := by
            rw [hvarc_quad]
            simp_rw [hB_eq]
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
  refine ⟨max (max n_A N3a) N3b, C3b, hC3b_nonneg, ?_⟩
  intro n hn
  have hna : max n_A N3a ≤ n := le_trans (le_max_left _ _) hn
  have hnb : N3b ≤ n := le_trans (le_max_right _ _) hn
  have hnA : n_A ≤ n := le_trans (le_max_left _ _) hna
  have hn3a : N3a ≤ n := le_trans (le_max_right _ _) hna
  refine ⟨hZ_sq_int n, ?_⟩
  have hEq1 : (∫ ω : Ω, (Z n ω) ^ 2 ∂μ)
      = (h n) ^ 2 * (∫ u in scaledSupport ν x (h n),
          (∫ v in scaledSupport ν x (h n),
            G n u * G n v *
              (Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * min u v) -
                Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * u) *
                Statlib.StatFoundation.Convergence.populationCDF ν (x + h n * v)) *
              densityAt ν (x + h n * u) * densityAt ν (x + h n * v) ∂(volume : Measure ℝ))
          ∂(volume : Measure ℝ)) := by
    rw [hZ_sq_eq n, (h3a n hn3a).2.2]
  have hvar_scaled : (h n) ^ 3 * varianceCoeff ν p K x (h n)
      = (h n) ^ 3 * (densityAt ν x) ^ 3 *
          (∫ u in scaledSupport ν x (h n),
            (∫ v in scaledSupport ν x (h n),
              min u v * G n u * G n v ∂(volume : Measure ℝ)) ∂(volume : Measure ℝ)) := by
    rw [← hvar_identity n hnA]
    ring
  rw [hEq1, hvar_scaled]
  exact h3b n hnb
  /- @proof-region region.target-node.session.b77ba0adeaa16618 end -/

end Statlib.Imported

