import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2478007008_86499d5d_5f59f09b
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2931788822_37394d21_64e487dc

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
theorem hoeffding_projection_degenerate_remainder_260c489a : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ) (hp : 1 ≤ p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1) (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)))
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν)),
    let g : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin (p + 1)) :=
      fun n y z =>
        (((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
            K ((y - x) / h n)) •
          WithLp.toLp 2 (polyBasis p ((y - x) / h n))
    let H : ℕ → ℝ → EuclideanSpace ℝ (Fin (p + 1)) :=
      fun n z => ∫ y : ℝ, g n y z ∂ν
    let psi : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin (p + 1)) :=
      fun n y z => g n y z + g n z y - H n y - H n z
    let U : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1)) :=
      fun n ω => if n = 0 then 0 else
        ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) ≠ (j : ℕ) then
            g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else 0
    let R : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1)) :=
      fun n ω => if n = 0 then 0 else
        ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then
            psi n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else 0
    (∀ n : ℕ, Measurable (H n)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, ‖H n z‖ ≤ C * h n) ∧
    (∀ n : ℕ, Integrable (fun ω : Ω => H n (X 0 ω)) μ ∧
      (∫ ω : Ω, H n (X 0 ω) ∂μ) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
      U n ω = (((n : ℝ) - 1) / (n : ℝ)) • (∑ j : Fin n, H n (X (j : ℕ) ω)) + R n ω) ∧
    (∀ n : ℕ, Integrable (fun ω : Ω => ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ)) μ) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ) ∂μ)
      h ∧
    (∀ n : ℕ, Integrable (fun ω : Ω => ‖R n ω‖ ^ (2 : ℕ)) μ) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ)
      h ∧
    Statlib.StatFoundation.Vocabulary.IsBigOInProbability μ R
      (fun n : ℕ => Real.sqrt (h n)) Filter.atTop := by
  /- @proof-region region.target-node.session.cb5d67d8668bea4c begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth hf_pos K hK_nonneg hK_cont hK_support
    h hh_pos hh_zero hX_meas hX_indep hX_ident hX_law hF_cont
  dsimp only
  let g : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun n y z =>
      (((if z ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) •
        WithLp.toLp 2 (polyBasis p ((y - x) / h n))
  let H : ℕ → ℝ → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun n z => ∫ y : ℝ, g n y z ∂ν
  let psi : ℕ → ℝ → ℝ → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun n y z => g n y z + g n z y - H n y - H n z
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun n ω => if n = 0 then 0 else
      ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n,
        if (i : ℕ) ≠ (j : ℕ) then
          g n (X (i : ℕ) ω) (X (j : ℕ) ω)
        else 0
  let R : ℕ → Ω → EuclideanSpace ℝ (Fin (p + 1)) :=
    fun n ω => if n = 0 then 0 else
      ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n,
        if (i : ℕ) < (j : ℕ) then
          psi n (X (i : ℕ) ω) (X (j : ℕ) ω)
        else 0
  change (∀ n : ℕ, Measurable (H n)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, ‖H n z‖ ≤ C * h n) ∧
    (∀ n : ℕ, Integrable (fun ω : Ω => H n (X 0 ω)) μ ∧
      (∫ ω : Ω, H n (X 0 ω) ∂μ) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
      U n ω = (((n : ℝ) - 1) / (n : ℝ)) • (∑ j : Fin n, H n (X (j : ℕ) ω)) + R n ω) ∧
    (∀ n : ℕ, Integrable (fun ω : Ω => ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ)) μ) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ) ∂μ)
      h ∧
    (∀ n : ℕ, Integrable (fun ω : Ω => ‖R n ω‖ ^ (2 : ℕ)) μ) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ)
      h ∧
    Statlib.StatFoundation.Vocabulary.IsBigOInProbability μ R
      (fun n : ℕ => Real.sqrt (h n)) Filter.atTop
  let toF : EuclideanSpace ℝ (Fin (p + 1)) ≃L[ℝ] (Fin (p + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (p + 1)) ℝ
  let eucNorm : (Fin (p + 1) → ℝ) → ℝ :=
    fun v => Real.sqrt (∑ j : Fin (p + 1), (v j) ^ 2)
  let gF : ℕ → ℝ → ℝ → (Fin (p + 1) → ℝ) :=
    fun n y z j =>
      (((if z ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) *
        K ((y - x) / h n)) *
        polyBasis p ((y - x) / h n) j
  let HF : ℕ → ℝ → (Fin (p + 1) → ℝ) :=
    fun n z => ∫ y : ℝ, gF n y z ∂ν
  let psiF : ℕ → ℝ → ℝ → (Fin (p + 1) → ℝ) :=
    fun n y z => gF n y z + gF n z y - HF n y - HF n z
  have hProjF := rebased_projection_and_psi_estimates_37394d21
    (Ω := Ω) (μ := μ) (ν := ν) (X := X) p hp x hx_support h_support_smooth K h
    hX_meas hX_indep hX_ident hX_law hF_cont hf_pos hK_nonneg hK_cont hK_support
    hh_pos hh_zero
  dsimp only at hProjF
  rcases hProjF with ⟨hHF_meas, hHF_bound, hHintMeanF, hpsiF_int, hpsiF_bigO⟩
  have hHF_meas' : ∀ n : ℕ, Measurable (HF n) := hHF_meas
  have hHF_bound' : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, eucNorm (HF n z) ≤ C * h n :=
    hHF_bound
  have hHintF' : ∀ n : ℕ, Integrable (fun ω : Ω => HF n (X 0 ω)) μ :=
    fun n => (hHintMeanF n).1
  have hHmeanF' : ∀ n : ℕ, (∫ ω : Ω, HF n (X 0 ω) ∂μ) = 0 :=
    fun n => (hHintMeanF n).2
  have hpsiF_int' : ∀ n : ℕ,
      Integrable (fun ω : Ω => (eucNorm (psiF n (X 0 ω) (X 1 ω))) ^ 2) μ :=
    hpsiF_int
  have hpsiF_bigO' : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, (eucNorm (psiF n (X 0 ω) (X 1 ω))) ^ 2 ∂μ)
      h := hpsiF_bigO
  have eucNorm_eq : ∀ v : Fin (p + 1) → ℝ, eucNorm v = ‖toF.symm v‖ := by
    intro v
    rw [EuclideanSpace.norm_eq]
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro j _
    have hcoord : (toF.symm v).ofLp j = v j := by
      simp [toF]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  have hgF_map : ∀ (n : ℕ) (y z : ℝ), toF (g n y z) = gF n y z := by
    intro n y z
    funext j
    simp [toF, g, gF, WithLp.ofLp_toLp, Pi.smul_apply]
  have hH_map : ∀ (n : ℕ) (z : ℝ), toF (H n z) = HF n z := by
    intro n z
    have hcomm := ContinuousLinearEquiv.integral_comp_comm (μ := ν) toF
      (fun y : ℝ => g n y z)
    have hleft : (∫ y : ℝ, toF (g n y z) ∂ν) = HF n z := by
      simp_rw [hgF_map]
      rfl
    rw [hleft] at hcomm
    exact hcomm.symm
  have hH_eq : ∀ (n : ℕ) (z : ℝ), H n z = toF.symm (HF n z) := by
    intro n z
    rw [← hH_map n z]
    simp
  have hpsiF_map : ∀ (n : ℕ) (y z : ℝ), toF (psi n y z) = psiF n y z := by
    intro n y z
    simp [psi, psiF, hgF_map, hH_map]
  have hpsi_norm_eq : ∀ (n : ℕ) (y z : ℝ),
      ‖psi n y z‖ = eucNorm (psiF n y z) := by
    intro n y z
    have h := hpsiF_map n y z
    have hpsi : psi n y z = toF.symm (psiF n y z) := by
      rw [← h]
      simp
    rw [hpsi, ← eucNorm_eq]
  have hH_meas : ∀ n : ℕ, Measurable (H n) := by
    intro n
    have hfun : H n = fun z : ℝ => toF.symm (HF n z) := by
      funext z
      exact hH_eq n z
    rw [hfun]
    exact toF.symm.continuous.measurable.comp (hHF_meas' n)
  have hH_bound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, ‖H n z‖ ≤ C * h n := by
    rcases hHF_bound' with ⟨C, hC0, hC⟩
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with n hn z
    rw [hH_eq n z, ← eucNorm_eq (HF n z)]
    exact hn z
  have hH_int_and_mean : ∀ n : ℕ,
      Integrable (fun ω : Ω => H n (X 0 ω)) μ ∧
        (∫ ω : Ω, H n (X 0 ω) ∂μ) = 0 := by
    intro n
    have hfun : (fun ω : Ω => H n (X 0 ω)) =
        fun ω => toF.symm (HF n (X 0 ω)) := by
      funext ω
      exact hH_eq n (X 0 ω)
    constructor
    · rw [hfun]
      exact toF.symm.toContinuousLinearMap.integrable_comp (hHintF' n)
    · rw [hfun]
      rw [ContinuousLinearEquiv.integral_comp_comm (μ := μ) toF.symm
        (fun ω : Ω => HF n (X 0 ω)), hHmeanF' n]
      simp
  have hpsi_int : ∀ n : ℕ,
      Integrable (fun ω : Ω => ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ)) μ := by
    intro n
    have hfun : (fun ω : Ω => ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ)) =
        fun ω => (eucNorm (psiF n (X 0 ω) (X 1 ω))) ^ 2 := by
      funext ω
      rw [hpsi_norm_eq]
    rw [hfun]
    exact hpsiF_int' n
  have hpsi_bigO : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ) ∂μ) h := by
    have hfun : (fun n : ℕ => ∫ ω : Ω, ‖psi n (X 0 ω) (X 1 ω)‖ ^ (2 : ℕ) ∂μ) =
        fun n : ℕ => ∫ ω : Ω, (eucNorm (psiF n (X 0 ω) (X 1 ω))) ^ 2 ∂μ := by
      funext n
      congr 1
      funext ω
      rw [hpsi_norm_eq]
    rw [hfun]
    exact hpsiF_bigO'
  have hK_zero_out : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    have hnot : u ∉ Function.support K := by
      intro hus
      have hmem : u ∈ closure (Function.support K) := subset_closure hus
      rw [hK_support] at hmem
      exact hu hmem
    simpa [Function.support] using hnot
  have hK_meas : Measurable K := by
    have hpw : Measurable ((Set.Icc (-1 : ℝ) 1).piecewise K (fun _ : ℝ => 0)) := by
      exact ContinuousOn.measurable_piecewise hK_cont continuousOn_const measurableSet_Icc
    convert hpw using 1
    funext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.piecewise, hu]
    · simp [Set.piecewise, hu, hK_zero_out u hu]
  have hFmem : ∀ y : ℝ,
      0 ≤ Statlib.StatFoundation.Convergence.populationCDF ν y ∧
        Statlib.StatFoundation.Convergence.populationCDF ν y ≤ 1 := by
    intro y
    unfold Statlib.StatFoundation.Convergence.populationCDF
    constructor
    · exact MeasureTheory.measureReal_nonneg
    · calc
        ν.real (Set.Iic y) ≤ ν.real Set.univ :=
          MeasureTheory.measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [MeasureTheory.measureReal_def]
  have hIcc_compact : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  rcases hIcc_compact.exists_bound_of_continuousOn hK_cont with ⟨MK0, hMK0⟩
  let MK : ℝ := max MK0 0
  have hMK_nonneg : 0 ≤ MK := le_max_right _ _
  have hK_bound : ∀ u : ℝ, ‖K u‖ ≤ MK := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact le_trans (hMK0 u hu) (le_max_left _ _)
    · rw [hK_zero_out u hu]
      simp [hMK_nonneg]
  have hpolyE_cont : Continuous (fun u : ℝ =>
      WithLp.toLp 2 (polyBasis p u)) := by
    have hpoly_pi_cont : Continuous (fun u : ℝ => polyBasis p u) := by
      rw [continuous_pi_iff]
      intro j
      simpa [polyBasis] using
        (continuous_pow (M := ℝ) (n := (j : ℕ)) : Continuous fun u : ℝ => u ^ (j : ℕ))
    have hcomp := toF.symm.continuous.comp hpoly_pi_cont
    simpa [toF] using hcomp
  let MP : ℝ := ((p + 1 : ℕ) : ℝ)
  have hMP_nonneg : 0 ≤ MP := by positivity
  have hpolyE_bound : ∀ u : ℝ, |u| ≤ 1 →
      ‖WithLp.toLp 2 (polyBasis p u)‖ ≤ MP := by
    intro u hu
    have htoLp : WithLp.toLp 2 (polyBasis p u) = toF.symm (polyBasis p u) := by
      simp [toF]
    rw [htoLp, ← eucNorm_eq]
    have hsum_le_sum : (∑ j : Fin (p + 1), (polyBasis p u j) ^ 2) ≤
        ∑ _j : Fin (p + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have habs : |polyBasis p u j| ≤ 1 := by
        simp only [polyBasis]
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg u) hu
      have hsq : |polyBasis p u j| ^ 2 ≤ (1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    have hsum_le_sq : (∑ j : Fin (p + 1), (polyBasis p u j) ^ 2) ≤ MP ^ 2 := by
      calc
        (∑ j : Fin (p + 1), (polyBasis p u j) ^ 2) ≤ ∑ _j : Fin (p + 1), (1 : ℝ) := hsum_le_sum
        _ = MP := by simp [MP]
        _ ≤ MP ^ 2 := by
          have hMP1 : (1 : ℝ) ≤ MP := by
            dsimp [MP]
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le p)
          nlinarith
    have hsqrt_le : Real.sqrt (∑ j : Fin (p + 1), (polyBasis p u j) ^ 2) ≤
        Real.sqrt (MP ^ 2) := Real.sqrt_le_sqrt hsum_le_sq
    have hsqrt_sq : Real.sqrt (MP ^ 2) = MP := Real.sqrt_sq hMP_nonneg
    simpa [eucNorm, hsqrt_sq] using hsqrt_le
  have hKpoly_bound : ∀ u : ℝ,
      ‖K u • WithLp.toLp 2 (polyBasis p u)‖ ≤ MK * MP := by
    intro u
    by_cases hu : |u| ≤ 1
    · calc
        ‖K u • WithLp.toLp 2 (polyBasis p u)‖ =
            ‖K u‖ * ‖WithLp.toLp 2 (polyBasis p u)‖ := norm_smul _ _
        _ ≤ MK * MP := mul_le_mul (hK_bound u) (hpolyE_bound u hu)
          (norm_nonneg _) hMK_nonneg
    · have hnot : u ∉ Set.Icc (-1 : ℝ) 1 := by
        intro huI
        exact hu (by rw [abs_le]; exact ⟨huI.1, huI.2⟩)
      rw [hK_zero_out u hnot]
      simp [mul_nonneg hMK_nonneg hMP_nonneg]
  have hscalar_abs : ∀ (y z : ℝ),
      |(if z ≤ y then (1 : ℝ) else 0) -
        Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 1 := by
    intro y z
    rcases hFmem y with ⟨hF0, hF1⟩
    by_cases h : z ≤ y
    · simp only [h, if_true]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp only [h, if_false]
      rw [show (0 : ℝ) - Statlib.StatFoundation.Convergence.populationCDF ν y =
        -Statlib.StatFoundation.Convergence.populationCDF ν y by ring]
      rw [abs_neg, abs_of_nonneg hF0]
      exact hF1
  have hg_bound : ∀ (n : ℕ) (y z : ℝ), ‖g n y z‖ ≤ MK * MP := by
    intro n y z
    have hdef : g n y z =
        ((if z ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) •
          (K ((y - x) / h n) • WithLp.toLp 2 (polyBasis p ((y - x) / h n))) := by
      simp [g, smul_smul]
    calc
      ‖g n y z‖ =
          ‖((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) •
            (K ((y - x) / h n) • WithLp.toLp 2 (polyBasis p ((y - x) / h n)))‖ := by
        rw [hdef]
      _ = ‖(if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y‖ *
            ‖K ((y - x) / h n) • WithLp.toLp 2 (polyBasis p ((y - x) / h n))‖ :=
        norm_smul _ _
      _ ≤ 1 * (MK * MP) := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul (hscalar_abs y z) (hKpoly_bound _) (norm_nonneg _) zero_le_one
      _ = MK * MP := one_mul _
  have hg_joint : ∀ n : ℕ, Measurable (fun q : ℝ × ℝ => g n q.1 q.2) := by
    intro n
    have hu_cont : Continuous (fun q : ℝ × ℝ => (q.1 - x) / h n) :=
      (continuous_fst.sub continuous_const).div_const (h n)
    have hind_meas : Measurable (fun q : ℝ × ℝ =>
        if q.2 ≤ q.1 then (1 : ℝ) else 0) := by
      have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
        (isClosed_le continuous_snd continuous_fst).measurableSet
      exact Measurable.ite hset measurable_const measurable_const
    have hFy_meas : Measurable (fun q : ℝ × ℝ =>
        Statlib.StatFoundation.Convergence.populationCDF ν q.1) :=
      hF_cont.measurable.comp measurable_fst
    have hKu_meas : Measurable (fun q : ℝ × ℝ => K ((q.1 - x) / h n)) :=
      hK_meas.comp hu_cont.measurable
    have hcoeff_meas : Measurable (fun q : ℝ × ℝ =>
        ((if q.2 ≤ q.1 then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν q.1) *
          K ((q.1 - x) / h n)) :=
      (hind_meas.sub hFy_meas).mul hKu_meas
    have hpoly_meas : Measurable (fun q : ℝ × ℝ =>
        WithLp.toLp 2 (polyBasis p ((q.1 - x) / h n))) :=
      (hpolyE_cont.comp hu_cont).measurable
    simpa [g] using hcoeff_meas.smul hpoly_meas
  have hpsi_meas : ∀ n : ℕ,
      Measurable (fun q : ℝ × ℝ => psi n q.1 q.2) := by
    intro n
    have hg := hg_joint n
    have hswap_meas : Measurable (fun q : ℝ × ℝ => (q.2, q.1)) :=
      Measurable.prod measurable_snd measurable_fst
    have hg_swap : Measurable (fun q : ℝ × ℝ => g n q.2 q.1) :=
      hg.comp hswap_meas
    have hHy_meas : Measurable (fun q : ℝ × ℝ => H n q.1) :=
      (hH_meas n).comp measurable_fst
    have hHz_meas : Measurable (fun q : ℝ × ℝ => H n q.2) :=
      (hH_meas n).comp measurable_snd
    have hpsi := ((hg.add hg_swap).sub hHy_meas).sub hHz_meas
    simpa [psi, Function.comp_def] using hpsi
  have hH_bound_fixed : ∀ (n : ℕ) (z : ℝ), ‖H n z‖ ≤ MK * MP := by
    intro n z
    have hpair : Measurable (fun y : ℝ => (y, z)) := by
      exact Measurable.prod (f := fun y : ℝ => (y, z)) measurable_id measurable_const
    have h_slice_meas : Measurable (fun y : ℝ => g n y z) :=
      (hg_joint n).comp hpair
    have h_slice_int : Integrable (fun y : ℝ => ‖g n y z‖) ν := by
      refine MeasureTheory.Integrable.of_bound
        (continuous_norm.measurable.comp h_slice_meas).aestronglyMeasurable (MK * MP) ?_
      filter_upwards with y
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hg_bound n y z
    calc
      ‖H n z‖ = ‖∫ y : ℝ, g n y z ∂ν‖ := rfl
      _ ≤ ∫ y : ℝ, ‖g n y z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _y : ℝ, (MK * MP) ∂ν := by
        exact MeasureTheory.integral_mono h_slice_int (integrable_const _)
          (fun y => hg_bound n y z)
      _ = MK * MP := by
        rw [MeasureTheory.integral_const]
        simp [MeasureTheory.measureReal_def]
  have hg_second_zero : ∀ (n : ℕ) (y : ℝ),
      (∫ w : ℝ, g n y w ∂ν) = 0 := by
    intro n y
    let v : EuclideanSpace ℝ (Fin (p + 1)) :=
      K ((y - x) / h n) • WithLp.toLp 2 (polyBasis p ((y - x) / h n))
    have hg_fun : (fun w : ℝ => g n y w) =
        fun w : ℝ => ((if w ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) • v := by
      funext w
      simp [g, v, smul_smul]
    have hind_int : Integrable (fun w : ℝ =>
        if w ≤ y then (1 : ℝ) else 0) ν := by
      have hmeas : Measurable (fun w : ℝ =>
          if w ≤ y then (1 : ℝ) else 0) :=
        Measurable.ite measurableSet_Iic measurable_const measurable_const
      refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
      filter_upwards with w
      by_cases hw : w ≤ y <;> simp [hw]
    have hind_integral : (∫ w : ℝ,
        (if w ≤ y then (1 : ℝ) else 0) ∂ν) =
        Statlib.StatFoundation.Convergence.populationCDF ν y := by
      have hindicator : (fun w : ℝ => if w ≤ y then (1 : ℝ) else 0) =
          (Set.Iic y).indicator (fun _ : ℝ => (1 : ℝ)) := by
        funext w
        simp [Set.indicator, Set.mem_Iic]
      rw [hindicator]
      have hInt : (∫ w : ℝ,
          (Set.Iic y).indicator (fun _ : ℝ => (1 : ℝ)) w ∂ν) = ν.real (Set.Iic y) := by
        simpa using MeasureTheory.integral_indicator_one
          (μ := ν) (s := Set.Iic y) measurableSet_Iic
      rw [hInt]
      unfold Statlib.StatFoundation.Convergence.populationCDF
      rfl
    have hscalar_zero : (∫ w : ℝ,
        ((if w ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) ∂ν) = 0 := by
      rw [MeasureTheory.integral_sub hind_int (integrable_const _), hind_integral]
      rw [MeasureTheory.integral_const]
      simp [MeasureTheory.measureReal_def]
    rw [hg_fun, integral_smul_const, hscalar_zero]
    simp
  have hH_ν_zero : ∀ n : ℕ, (∫ z : ℝ, H n z ∂ν) = 0 := by
    intro n
    have hint := (hX_law 0).integral_comp (f := H n) (hH_meas n).aestronglyMeasurable
    have hint' : (∫ ω : Ω, H n (X 0 ω) ∂μ) = ∫ z : ℝ, H n z ∂ν := by
      simpa [Function.comp_def] using hint
    rw [(hH_int_and_mean n).2] at hint'
    exact hint'.symm
  have hpsi_slice_left : ∀ (n : ℕ) (z : ℝ),
      Integrable (fun w : ℝ => psi n w z) ν ∧
        (∫ w : ℝ, psi n w z ∂ν) = 0 := by
    intro n z
    have hgy_int : Integrable (fun w : ℝ => g n w z) ν := by
      have hpair : Measurable (fun w : ℝ => (w, z)) :=
        Measurable.prod (f := fun w : ℝ => (w, z)) measurable_id measurable_const
      have hmeas : Measurable (fun w : ℝ => g n w z) := (hg_joint n).comp hpair
      exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (MK * MP)
        (Filter.Eventually.of_forall fun w => hg_bound n w z)
    have hgz_int : Integrable (fun w : ℝ => g n z w) ν := by
      have hpair : Measurable (fun w : ℝ => (z, w)) :=
        Measurable.prod (f := fun w : ℝ => (z, w)) measurable_const measurable_id
      have hmeas : Measurable (fun w : ℝ => g n z w) := (hg_joint n).comp hpair
      exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (MK * MP)
        (Filter.Eventually.of_forall fun w => hg_bound n z w)
    have hHν_int : Integrable (fun w : ℝ => H n w) ν :=
      MeasureTheory.Integrable.of_bound (hH_meas n).aestronglyMeasurable (MK * MP)
        (Filter.Eventually.of_forall fun w => hH_bound_fixed n w)
    have hconst_int : Integrable (fun _ : ℝ => H n z) ν := integrable_const _
    have hpsi_int : Integrable (fun w : ℝ => psi n w z) ν := by
      have h1 := (hgy_int.add hgz_int).sub hHν_int
      have h2 := h1.sub hconst_int
      simpa [psi] using h2
    have hpsi_zero : (∫ w : ℝ, psi n w z ∂ν) = 0 := by
      have h12_int : Integrable (fun w : ℝ => g n w z + g n z w) ν :=
        hgy_int.add hgz_int
      have h123_int : Integrable (fun w : ℝ =>
          (g n w z + g n z w) - H n w) ν := h12_int.sub hHν_int
      have hstep : (∫ w : ℝ, psi n w z ∂ν) =
          ∫ w : ℝ, (((g n w z + g n z w) - H n w) - H n z) ∂ν := by
        simp [psi]
      rw [hstep, MeasureTheory.integral_sub h123_int hconst_int,
        MeasureTheory.integral_sub h12_int hHν_int,
        MeasureTheory.integral_add hgy_int hgz_int]
      rw [hg_second_zero n z]
      have hfirst_eq_H : (∫ w : ℝ, g n w z ∂ν) = H n z := by
        simp [H]
      rw [hfirst_eq_H, hH_ν_zero n]
      have hconst_integral : (∫ w : ℝ, H n z ∂ν) = H n z := by
        rw [MeasureTheory.integral_const]
        simp [MeasureTheory.measureReal_def]
      rw [hconst_integral]
      simp
    exact ⟨hpsi_int, hpsi_zero⟩
  have hpsi_slice_right : ∀ (n : ℕ) (y : ℝ),
      Integrable (fun w : ℝ => psi n y w) ν ∧
        (∫ w : ℝ, psi n y w ∂ν) = 0 := by
    intro n y
    rw [show (fun w : ℝ => psi n y w) = fun w => psi n w y by
      funext w
      simp [psi]
      abel]
    exact hpsi_slice_left n y
  have hRE := degenerate_u_statistic_remainder_l2_86499d5d
    (Ω := Ω) (μ := μ) (ν := ν) (X := X) p h
    (fun (n : ℕ) (q : ℝ × ℝ) => psi n q.1 q.2)
    hX_meas hX_indep hX_law hpsi_meas hpsi_int hpsi_bigO hpsi_slice_left hpsi_slice_right
  dsimp only at hRE
  rcases hRE with ⟨hRE_int, hRE_bigO⟩
  have hR_int : ∀ n : ℕ, Integrable (fun ω : Ω => ‖R n ω‖ ^ (2 : ℕ)) μ := by
    intro n
    simpa [R] using hRE_int n
  have hR_bigO : Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ) h := by
    simpa [R] using hRE_bigO
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hH_meas
  · exact hH_bound
  · exact hH_int_and_mean
  · intro n hn1 ω
    have hn0 : n ≠ 0 := by omega
    simp only [U, R, if_neg hn0]
    have hdiag : ∀ i j : Fin n,
        (if (i : ℕ) ≠ (j : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (if (i : ℕ) < (j : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) +
        (if (j : ℕ) < (i : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
      intro i j
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hfin : i = j := Fin.ext hij
        subst hfin
        simp
      · have hijFin : i ≠ j := fun h => hij (congrArg Fin.val h)
        rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
        · have hnot : ¬ (j : ℕ) < (i : ℕ) := not_lt.mpr hlt.le
          simp [hij, hijFin, hlt, hnot]
        · have hnot : ¬ (i : ℕ) < (j : ℕ) := not_lt.mpr hgt.le
          simp [hij, hijFin, hgt, hnot]
    have hdecomp :
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) ≠ (j : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) +
        (∑ i : Fin n, ∑ j : Fin n,
          if (j : ℕ) < (i : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
      simp_rw [hdiag]
      simp_rw [Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n,
          if (j : ℕ) < (i : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then g n (X (j : ℕ) ω) (X (i : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
      rw [Finset.sum_comm]
    have hpairg :
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) +
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then g n (X (j : ℕ) ω) (X (i : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then
            (g n (X (i : ℕ) ω) (X (j : ℕ) ω) +
             g n (X (j : ℕ) ω) (X (i : ℕ) ω))
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (i : ℕ) < (j : ℕ) <;> simp [h]
    have hpsi_split :
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then
            (g n (X (i : ℕ) ω) (X (j : ℕ) ω) +
             g n (X (j : ℕ) ω) (X (i : ℕ) ω))
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then psi n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) +
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then
            (H n (X (i : ℕ) ω) + H n (X (j : ℕ) ω))
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (i : ℕ) < (j : ℕ)
      · simp [h, psi]
      · simp [h]
    have hswapH :
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then H n (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (j : ℕ) < (i : ℕ) then H n (X (i : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
      rw [Finset.sum_comm]
    have hcombineH :
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then H n (X (i : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) +
        (∑ i : Fin n, ∑ j : Fin n,
          if (j : ℕ) < (i : ℕ) then H n (X (i : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then H n (X (i : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp
      · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ (j : ℕ) < (i : ℕ) := not_lt.mpr hlt.le
          simp [hij, hlt, hnot]
        · have hnot : ¬ (i : ℕ) < (j : ℕ) := not_lt.mpr hgt.le
          simp [hij, hgt, hnot]
    have hHpair :
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then
            (H n (X (i : ℕ) ω) + H n (X (j : ℕ) ω))
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        ((n : ℝ) - 1) • (∑ k : Fin n, H n (X (k : ℕ) ω)) := by
      have hsplitH :
          (∑ i : Fin n, ∑ j : Fin n,
            if (i : ℕ) < (j : ℕ) then
              (H n (X (i : ℕ) ω) + H n (X (j : ℕ) ω))
            else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
          (∑ i : Fin n, ∑ j : Fin n,
            if (i : ℕ) < (j : ℕ) then H n (X (i : ℕ) ω)
            else (0 : EuclideanSpace ℝ (Fin (p + 1)))) +
          (∑ i : Fin n, ∑ j : Fin n,
            if (i : ℕ) < (j : ℕ) then H n (X (j : ℕ) ω)
            else (0 : EuclideanSpace ℝ (Fin (p + 1)))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : (i : ℕ) < (j : ℕ) <;> simp [h]
      have hdistinct : ∀ i : Fin n,
          (∑ j : Fin n,
            if i ≠ j then H n (X (i : ℕ) ω)
            else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
          ((n - 1 : ℕ) : ℝ) • H n (X (i : ℕ) ω) := by
        intro i
        have hfilt : Finset.univ.filter (fun j : Fin n => i ≠ j) =
            Finset.univ.erase i := by
          ext j
          simp [eq_comm]
        rw [← Finset.sum_filter]
        rw [hfilt]
        rw [Finset.sum_const]
        have hcard : (Finset.univ.erase i).card = n - 1 := by
          simp
        rw [hcard]
        rw [Nat.cast_smul_eq_nsmul]
      rw [hsplitH, hswapH, hcombineH]
      calc
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then H n (X (i : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
            (∑ i : Fin n, ((n - 1 : ℕ) : ℝ) • H n (X (i : ℕ) ω)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hdistinct i
        _ = ((n - 1 : ℕ) : ℝ) • (∑ i : Fin n, H n (X (i : ℕ) ω)) := by
          rw [Finset.smul_sum]
        _ = ((n : ℝ) - 1) • (∑ i : Fin n, H n (X (i : ℕ) ω)) := by
          rw [Nat.cast_sub hn1]
          simp
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) ≠ (j : ℕ) then g n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) =
        (∑ i : Fin n, ∑ j : Fin n,
          if (i : ℕ) < (j : ℕ) then psi n (X (i : ℕ) ω) (X (j : ℕ) ω)
          else (0 : EuclideanSpace ℝ (Fin (p + 1)))) +
        (((n : ℝ) - 1) • (∑ k : Fin n, H n (X (k : ℕ) ω))) := by
      rw [hdecomp, hswap, hpairg, hpsi_split, hHpair]
    rw [hsum, smul_add, smul_smul]
    have hcoeff : (n : ℝ)⁻¹ * ((n : ℝ) - 1) =
        ((n : ℝ) - 1) / (n : ℝ) := by ring
    rw [hcoeff]
    exact add_comm _ _
  · exact hpsi_int
  · exact hpsi_bigO
  · exact hR_int
  · exact hR_bigO
  · unfold Statlib.StatFoundation.Vocabulary.IsBigOInProbability
    intro ε hε
    rcases hR_bigO.exists_nonneg with ⟨A, hA0, hAW⟩
    have hAW' : ∀ᶠ n : ℕ in Filter.atTop,
        ‖(∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ)‖ ≤ A * ‖h n‖ := by
      simpa [Asymptotics.IsBigOWith] using hAW
    have hAevent : ∀ᶠ n : ℕ in Filter.atTop,
        (∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ) ≤ A * h n := by
      filter_upwards [hAW'] with n hn
      have hInt0 : 0 ≤ ∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ :=
        MeasureTheory.integral_nonneg (fun ω => by positivity)
      have hhn0 : 0 ≤ h n := (hh_pos n).le
      rw [Real.norm_eq_abs, abs_of_nonneg hInt0,
        Real.norm_eq_abs, abs_of_nonneg hhn0] at hn
      exact hn
    let B : ℝ := A + 1
    have hBpos : 0 < B := by dsimp [B]; linarith
    let C : ℝ := Real.sqrt (B / ε) + 1
    have hCpos : 0 < C := by
      dsimp [C]
      have hs : 0 ≤ Real.sqrt (B / ε) := Real.sqrt_nonneg _
      linarith
    refine ⟨C, hCpos, ?_⟩
    filter_upwards [hAevent] with n hAn
    let T : Set Ω := {ω : Ω | C * |Real.sqrt (h n)| < ‖R n ω‖}
    let δ : ℝ := (C * Real.sqrt (h n)) ^ 2
    let F : Set Ω := {ω : Ω | δ ≤ ‖R n ω‖ ^ (2 : ℕ)}
    have hsqrt_pos : 0 < Real.sqrt (h n) := Real.sqrt_pos.2 (hh_pos n)
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact sq_pos_of_pos (mul_pos hCpos hsqrt_pos)
    have hTF : T ⊆ F := by
      intro ω hT
      dsimp [T] at hT
      have hT' : C * Real.sqrt (h n) < ‖R n ω‖ := by
        simpa [abs_of_nonneg (Real.sqrt_nonneg (h n))] using hT
      have hle : C * Real.sqrt (h n) ≤ ‖R n ω‖ := hT'.le
      have hleft0 : 0 ≤ C * Real.sqrt (h n) :=
        mul_nonneg hCpos.le (Real.sqrt_nonneg _)
      have hright0 : 0 ≤ ‖R n ω‖ := norm_nonneg _
      have hprod0 : 0 ≤ (‖R n ω‖ - C * Real.sqrt (h n)) *
          (‖R n ω‖ + C * Real.sqrt (h n)) :=
        mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hright0 hleft0)
      dsimp [F, δ]
      nlinarith
    have hmeas_le : μ.real T ≤ μ.real F :=
      MeasureTheory.measureReal_mono hTF (MeasureTheory.measure_ne_top μ F)
    have hMarkov :
        δ * μ.real F ≤ ∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ :=
      MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (μ := μ) (f := fun ω : Ω => ‖R n ω‖ ^ (2 : ℕ))
        (by filter_upwards with ω; positivity)
        (hR_int n) δ
    have hIntBound :
        (∫ ω : Ω, ‖R n ω‖ ^ (2 : ℕ) ∂μ) ≤ B * h n := by
      have hAh : A * h n ≤ B * h n := by
        dsimp [B]
        nlinarith [hA0, hh_pos n]
      exact le_trans hAn hAh
    have hδT : δ * μ.real T ≤ B * h n :=
      le_trans (mul_le_mul_of_nonneg_left hmeas_le hδpos.le)
        (le_trans hMarkov hIntBound)
    have hδeq : δ = C ^ 2 * h n := by
      dsimp [δ]
      rw [mul_pow, Real.sq_sqrt (hh_pos n).le]
    rw [hδeq] at hδT
    have hδT' : (C ^ 2 * μ.real T) * h n ≤ B * h n := by
      rw [show (C ^ 2 * h n) * μ.real T = (C ^ 2 * μ.real T) * h n by ring] at hδT
      exact hδT
    have hCT : C ^ 2 * μ.real T ≤ B := by
      by_contra h
      have hlt : B < C ^ 2 * μ.real T := lt_of_not_ge h
      have hmul := mul_lt_mul_of_pos_right hlt (hh_pos n)
      linarith
    have hC2pos : 0 < C ^ 2 := sq_pos_of_pos hCpos
    have hratio : B / ε < C ^ 2 := by
      have hBεpos : 0 < B / ε := div_pos hBpos hε
      have hsq : (Real.sqrt (B / ε)) ^ 2 = B / ε :=
        Real.sq_sqrt hBεpos.le
      dsimp [C]
      nlinarith [Real.sqrt_nonneg (B / ε)]
    have hB_lt : B < C ^ 2 * ε := by
      have hmul := mul_lt_mul_of_pos_right hratio hε
      have hcancel : (B / ε) * ε = B := by
        field_simp [ne_of_gt hε]
      rw [hcancel] at hmul
      exact hmul
    have hT_lt : C ^ 2 * μ.real T < C ^ 2 * ε :=
      lt_of_le_of_lt hCT hB_lt
    have hreal_lt : μ.real T < ε := by
      by_contra h
      have hge : ε ≤ μ.real T := le_of_not_gt h
      have hmul := mul_le_mul_of_nonneg_left hge hC2pos.le
      linarith
    change μ T < ENNReal.ofReal ε
    have hTne : μ T ≠ ⊤ := MeasureTheory.measure_ne_top μ T
    exact (ENNReal.lt_ofReal_iff_toReal_lt hTne).2 (by
      simpa [MeasureTheory.measureReal_def] using hreal_lt)
  /- @proof-region region.target-node.session.cb5d67d8668bea4c end -/

end Statlib.Imported

