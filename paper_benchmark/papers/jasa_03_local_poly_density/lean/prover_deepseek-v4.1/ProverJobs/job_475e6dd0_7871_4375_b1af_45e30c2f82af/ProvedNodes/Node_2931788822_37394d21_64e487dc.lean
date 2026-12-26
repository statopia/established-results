import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_3187114479_c19911c8_ec54e208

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
theorem rebased_projection_and_psi_estimates_37394d21 : ∀ {Ω : Type*} [MeasurableSpace Ω]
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
    (K : ℝ → ℝ)
    (h : ℕ → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_ident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) μ μ)
    (hX_law : ∀ i, ProbabilityTheory.HasLaw (X i) ν μ)
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (hK_nonneg : ∀ u, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    let eucNorm : (Fin (p + 1) → ℝ) → ℝ :=
      fun v => Real.sqrt (∑ j : Fin (p + 1), (v j) ^ 2);
    let g : ℕ → ℝ → ℝ → (Fin (p + 1) → ℝ) :=
      fun n y z j =>
        (((if z ≤ y then (1 : ℝ) else 0) -
            Statlib.StatFoundation.Convergence.populationCDF ν y) *
          K ((y - x) / h n)) *
        polyBasis p ((y - x) / h n) j;
    let H : ℕ → ℝ → (Fin (p + 1) → ℝ) :=
      fun n z => ∫ y, g n y z ∂ν;
    let ψ : ℕ → ℝ → ℝ → (Fin (p + 1) → ℝ) :=
      fun n y z => g n y z + g n z y - H n y - H n z;
    (∀ n : ℕ, Measurable (H n)) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, eucNorm (H n z) ≤ C * h n) ∧
    (∀ n : ℕ,
      Integrable (fun ω : Ω => H n (X 0 ω)) μ ∧
      ∫ ω : Ω, H n (X 0 ω) ∂μ = 0) ∧
    (∀ n : ℕ,
      Integrable (fun ω : Ω => (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2) μ) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ∂μ)
      h := by
  /- @proof-region region.target-node.session.f0d23eec56fe18d6 begin -/
  intro Ω _ μ _ ν _ X p hp x hx_support h_support_smooth K h hX_meas hX_indep hX_ident hX_law
    hF_cont hf_pos hK_nonneg hK_cont hK_support hh_pos hh_zero
  let eucNorm : (Fin (p + 1) → ℝ) → ℝ :=
    fun v => Real.sqrt (∑ j : Fin (p + 1), (v j) ^ 2)
  let g : ℕ → ℝ → ℝ → (Fin (p + 1) → ℝ) :=
    fun n y z j =>
      (((if z ≤ y then (1 : ℝ) else 0) -
          Statlib.StatFoundation.Convergence.populationCDF ν y) *
        K ((y - x) / h n)) *
      polyBasis p ((y - x) / h n) j
  let H : ℕ → ℝ → (Fin (p + 1) → ℝ) :=
    fun n z => ∫ y, g n y z ∂ν
  let ψ : ℕ → ℝ → ℝ → (Fin (p + 1) → ℝ) :=
    fun n y z => g n y z + g n z y - H n y - H n z
  change (∀ n : ℕ, Measurable (H n)) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, eucNorm (H n z) ≤ C * h n) ∧
    (∀ n : ℕ,
      Integrable (fun ω : Ω => H n (X 0 ω)) μ ∧
      ∫ ω : Ω, H n (X 0 ω) ∂μ = 0) ∧
    (∀ n : ℕ,
      Integrable (fun ω : Ω => (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2) μ) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => ∫ ω : Ω, (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ∂μ)
      h
  obtain ⟨δ, hδ_pos, h_ord, h_smooth⟩ := h_support_smooth
  have hp2 : 2 ≤ p + 1 := by omega
  obtain ⟨ρ, M, hρ_pos, hρ_leδ, hM_nonneg, hderiv_bound, hν_restrict⟩ :=
    local_support_measure_with_density_deriv_within_c19911c8
      ν x δ (p + 1) hx_support hδ_pos hp2 hF_cont h_ord h_smooth
  have h_mass : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ C * h n := by
    classical
    refine ⟨2 * M, by positivity, ?_⟩
    have h_ball : ∀ᶠ n : ℕ in Filter.atTop, dist (h n) 0 < ρ :=
      hh_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ_pos)
    filter_upwards [h_ball] with n hn
    have hhn_pos : 0 < h n := hh_pos n
    have hhn_lt : h n < ρ := by
      have hball : dist (h n) 0 < ρ := hn
      rwa [Real.dist_eq, sub_zero, abs_of_pos hhn_pos] at hball
    let A : Set ℝ := Set.Icc (x - h n) (x + h n)
    let W : Set ℝ := MeasureTheory.Measure.support ν ∩ Set.Ioo (x - ρ) (x + ρ)
    have hA_meas : MeasurableSet A := measurableSet_Icc
    have hA_sub : A ⊆ Set.Ioo (x - ρ) (x + ρ) := by
      intro y hy
      constructor <;> linarith [hy.1, hy.2]
    have hAW : A ∩ W = A ∩ MeasureTheory.Measure.support ν := by
      ext y
      constructor
      · rintro ⟨hyA, hyS, -⟩
        exact ⟨hyA, hyS⟩
      · rintro ⟨hyA, hyS⟩
        exact ⟨hyA, hyS, hA_sub hyA⟩
    have hcompl : ν (MeasureTheory.Measure.support ν)ᶜ = 0 :=
      MeasureTheory.Measure.measure_compl_support
    have hA_support : ν A = ν (A ∩ MeasureTheory.Measure.support ν) := by
      apply le_antisymm
      · calc
          ν A ≤ ν ((A ∩ MeasureTheory.Measure.support ν) ∪
              (MeasureTheory.Measure.support ν)ᶜ) := by
            apply MeasureTheory.measure_mono
            intro y hy
            by_cases hys : y ∈ MeasureTheory.Measure.support ν
            · exact Or.inl ⟨hy, hys⟩
            · exact Or.inr hys
          _ ≤ ν (A ∩ MeasureTheory.Measure.support ν) +
              ν (MeasureTheory.Measure.support ν)ᶜ :=
            MeasureTheory.measure_union_le _ _
          _ = ν (A ∩ MeasureTheory.Measure.support ν) := by rw [hcompl, add_zero]
      · exact MeasureTheory.measure_mono Set.inter_subset_left
    have hA_restrict : ν A = (ν.restrict W) A := by
      rw [MeasureTheory.Measure.restrict_apply hA_meas, hAW, ← hA_support]
    rw [hA_restrict, hν_restrict, MeasureTheory.withDensity_apply _ hA_meas]
    have hIntegrand_le : ∀ y : ℝ,
        (if y ∈ W then
          ENNReal.ofReal
            (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) y)
        else 0) ≤ ENNReal.ofReal M := by
      intro y
      by_cases hy : y ∈ W
      · rw [if_pos hy]
        have hderivM : derivWithin
            (Statlib.StatFoundation.Convergence.populationCDF ν)
            (MeasureTheory.Measure.support ν) y ≤ M := by
          exact (le_abs_self _).trans (hderiv_bound y hy).2.2
        exact ENNReal.ofReal_le_ofReal hderivM
      · rw [if_neg hy]
        exact zero_le _
    have hlin_le : (∫⁻ y in A,
        (if y ∈ W then
          ENNReal.ofReal
            (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
              (MeasureTheory.Measure.support ν) y)
        else 0) ∂volume) ≤
        ∫⁻ _ in A, ENNReal.ofReal M ∂volume := by
      apply MeasureTheory.lintegral_mono
      intro y
      exact hIntegrand_le y
    have hvol : volume A = ENNReal.ofReal (2 * h n) := by
      rw [Real.volume_Icc]
      congr 1
      ring
    have hconst :
        (∫⁻ _ in A, ENNReal.ofReal M ∂volume) =
          ENNReal.ofReal ((2 * M) * h n) := by
      calc
        (∫⁻ _ in A, ENNReal.ofReal M ∂volume)
            = ENNReal.ofReal M * volume A := by
                rw [MeasureTheory.lintegral_const,
                  MeasureTheory.Measure.restrict_apply MeasurableSet.univ]
                simp
        _ = ENNReal.ofReal M * ENNReal.ofReal (2 * h n) := by rw [hvol]
        _ = ENNReal.ofReal (M * (2 * h n)) := by
              rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M)]
        _ = ENNReal.ofReal ((2 * M) * h n) := by
              congr 1
              ring
    have hbound :
        (∫⁻ y in A,
          (if y ∈ W then
            ENNReal.ofReal
              (derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
                (MeasureTheory.Measure.support ν) y)
          else 0) ∂volume) ≤ ENNReal.ofReal ((2 * M) * h n) :=
      hlin_le.trans hconst.le
    have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    simpa [A, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * M) * h n)] using hfin
  have hF_range : ∀ y : ℝ,
      0 ≤ Statlib.StatFoundation.Convergence.populationCDF ν y ∧
      Statlib.StatFoundation.Convergence.populationCDF ν y ≤ 1 := by
    intro y
    have hmeas_le : ν (Set.Iic y) ≤ 1 := by
      calc
        ν (Set.Iic y) ≤ ν Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hnonneg : 0 ≤ (ν (Set.Iic y)).toReal := ENNReal.toReal_nonneg
    have hle : (ν (Set.Iic y)).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hmeas_le
      simpa using this
    constructor
    · simpa [Statlib.StatFoundation.Convergence.populationCDF] using hnonneg
    · simpa [Statlib.StatFoundation.Convergence.populationCDF] using hle
  have hK_zero : ∀ u : ℝ, 1 < |u| → K u = 0 := by
    intro u hgt
    by_contra hne
    have hmem : u ∈ Function.support K := hne
    have hcl : u ∈ closure (Function.support K) := subset_closure hmem
    rw [hK_support] at hcl
    have habs : |u| ≤ 1 := abs_le.mpr hcl
    linarith
  have hK_bdd : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ u : ℝ, |K u| ≤ CK := by
    obtain ⟨C, hC⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hK_cont
    have hC_nonneg : 0 ≤ C := by
      have h0 := hC 0 (by norm_num)
      exact (norm_nonneg (K 0)).trans (by simpa [Real.norm_eq_abs] using h0)
    refine ⟨C, hC_nonneg, ?_⟩
    intro u
    by_cases hu : |u| ≤ 1
    · have huI : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu
      have h := hC u huI
      simpa [Real.norm_eq_abs] using h
    · have hgt : 1 < |u| := lt_of_not_ge hu
      rw [hK_zero u hgt, abs_zero]
      exact hC_nonneg
  obtain ⟨CK, hCK_nonneg, hCK_bound⟩ := hK_bdd
  have hpoly_bound : ∀ (u : ℝ), |u| ≤ 1 → ∀ j : Fin (p + 1),
      |polyBasis p u j| ≤ 1 := by
    intro u hu j
    unfold polyBasis
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg u) hu (j : ℕ)
  have h_g_coord : ∀ (n : ℕ) (y z : ℝ) (j : Fin (p + 1)),
      |g n y z j| ≤ CK * (if |y - x| ≤ h n then (1 : ℝ) else 0) := by
    intro n y z j
    by_cases hy : |y - x| ≤ h n
    · let u : ℝ := (y - x) / h n
      have hu_abs : |u| ≤ 1 := by
        rw [show |u| = |y - x| / h n by
          simp only [u, abs_div, abs_of_pos (hh_pos n)]]
        exact (div_le_one (hh_pos n)).mpr hy
      have hKle : |K u| ≤ CK := hCK_bound u
      have hpoly : |polyBasis p u j| ≤ 1 := hpoly_bound u hu_abs j
      have hFy := hF_range y
      have hscalar :
          |(if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y| ≤ 1 := by
        by_cases hzy : z ≤ y
        · rw [if_pos hzy]
          have hnonneg : 0 ≤ 1 - Statlib.StatFoundation.Convergence.populationCDF ν y := by
            linarith [hFy.2]
          rw [abs_of_nonneg hnonneg]
          linarith [hFy.1]
        · rw [if_neg hzy, zero_sub, abs_neg,
            abs_of_nonneg hFy.1]
          exact hFy.2
      rw [if_pos hy]
      have hcalcg :
          |g n y z j| =
            |(if z ≤ y then (1 : ℝ) else 0) -
                Statlib.StatFoundation.Convergence.populationCDF ν y| *
              |K u| * |polyBasis p u j| := by
        simp only [g, u, abs_mul]
      rw [hcalcg]
      calc
        |(if z ≤ y then (1 : ℝ) else 0) -
              Statlib.StatFoundation.Convergence.populationCDF ν y| *
            |K u| * |polyBasis p u j|
            ≤ 1 * |K u| * |polyBasis p u j| := by
              gcongr
        _ ≤ 1 * CK * |polyBasis p u j| := by
              gcongr
        _ ≤ 1 * CK * 1 := by
              gcongr
        _ = CK * 1 := by ring
    · let u : ℝ := (y - x) / h n
      have hu_gt : 1 < |u| := by
        have hlt : h n < |y - x| := lt_of_not_ge hy
        rw [show |u| = |y - x| / h n by
          simp only [u, abs_div, abs_of_pos (hh_pos n)]]
        exact (lt_div_iff₀ (hh_pos n)).mpr (by simpa using hlt)
      have hKz : K u = 0 := hK_zero u hu_gt
      rw [if_neg hy]
      have hgz : g n y z j = 0 := by
        simp [g, u, hKz]
      rw [hgz, abs_zero, mul_zero]
  have h_g_euc : ∀ (n : ℕ) (y z : ℝ),
      eucNorm (g n y z) ≤
        Real.sqrt ((p + 1 : ℕ) : ℝ) *
          (CK * (if |y - x| ≤ h n then (1 : ℝ) else 0)) := by
    intro n y z
    let B : ℝ := CK * (if |y - x| ≤ h n then (1 : ℝ) else 0)
    have hB_nonneg : 0 ≤ B := by
      dsimp only [B]
      apply mul_nonneg hCK_nonneg
      split_ifs <;> norm_num
    have hsum : (∑ j : Fin (p + 1), (g n y z j) ^ 2) ≤
        ∑ _j : Fin (p + 1), B ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h_g_coord n y z j) 2
    have hsum_eq : (∑ _j : Fin (p + 1), B ^ 2) =
        ((p + 1 : ℕ) : ℝ) * B ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsqrt := Real.sqrt_le_sqrt (hsum.trans_eq hsum_eq)
    calc
      eucNorm (g n y z) = Real.sqrt (∑ j : Fin (p + 1), (g n y z j) ^ 2) := rfl
      _ ≤ Real.sqrt (((p + 1 : ℕ) : ℝ) * B ^ 2) := hsqrt
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.sqrt (B ^ 2) := by
            rw [Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) * B := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hB_nonneg]
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) *
            (CK * (if |y - x| ≤ h n then (1 : ℝ) else 0)) := rfl
  have hK_meas : Measurable K := by
    classical
    apply measurable_of_Iic
    intro a
    let S : Set ℝ := Set.Icc (-1 : ℝ) 1
    have hpre_closed : IsClosed (S ∩ K ⁻¹' Set.Iic a) :=
      hK_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hpre_eq : K ⁻¹' Set.Iic a =
        (S ∩ K ⁻¹' Set.Iic a) ∪ (if 0 ≤ a then Sᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ S
      · by_cases hKa : K x ≤ a <;> simp [hx, hKa]
      · have hKx : K x = 0 := hK_zero x (by
          have hnot : ¬ |x| ≤ 1 := by
            intro habs
            exact hx (abs_le.mp habs)
          exact lt_of_not_ge hnot)
        by_cases ha : 0 ≤ a <;> simp [hx, hKx, ha]
    rw [hpre_eq]
    have hsec : MeasurableSet (if 0 ≤ a then Sᶜ else (∅ : Set ℝ)) := by
      split_ifs
      · exact isClosed_Icc.measurableSet.compl
      · exact MeasurableSet.empty
    exact hpre_closed.measurableSet.union hsec
  have h_g_meas : ∀ n : ℕ, Measurable (Function.uncurry (g n)) := by
    intro n
    have h_cond : Measurable
        (fun q : ℝ × ℝ => if q.2 ≤ q.1 then (1 : ℝ) else 0) := by
      have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} := by
        have hc : Continuous (fun q : ℝ × ℝ => q.2 - q.1) :=
          continuous_snd.sub continuous_fst
        have hpre := (isClosed_Iic (a := (0 : ℝ))).measurableSet.preimage hc.measurable
        convert hpre using 2
        ext q
        simp [sub_nonpos]
      have hind := Measurable.indicator
        (measurable_const : Measurable fun _ : ℝ × ℝ => (1 : ℝ)) hset
      simpa [Set.indicator] using hind
    have h_Fprod : Measurable
        (fun q : ℝ × ℝ => Statlib.StatFoundation.Convergence.populationCDF ν q.1) :=
      hF_cont.measurable.comp measurable_fst
    have h_scale_cont : Continuous (fun q : ℝ × ℝ => (q.1 - x) / h n) := by
      fun_prop
    have h_Kprod : Measurable (fun q : ℝ × ℝ => K ((q.1 - x) / h n)) :=
      hK_meas.comp h_scale_cont.measurable
    rw [measurable_pi_iff]
    intro j
    have hp_poly_cont : Continuous
        (fun q : ℝ × ℝ => polyBasis p ((q.1 - x) / h n) j) := by
      unfold polyBasis
      fun_prop
    have hmul := ((h_cond.sub h_Fprod).mul h_Kprod).mul hp_poly_cont.measurable
    simpa [Function.uncurry, g] using hmul
  have h_g_integrable : ∀ (n : ℕ) (z : ℝ),
      Integrable (fun y : ℝ => g n y z) ν := by
    intro n z
    rw [MeasureTheory.integrable_pi_iff]
    intro j
    have h_slice_meas : Measurable (fun y : ℝ => g n y z) := by
      have h_pair : Measurable (fun y : ℝ => (y, z)) := by measurability
      exact (h_g_meas n).comp h_pair
    have h_coord_meas : Measurable (fun y : ℝ => g n y z j) :=
      (measurable_pi_iff.mp h_slice_meas) j
    have h_bound_coord : ∀ y : ℝ, ‖g n y z j‖ ≤ CK := by
      intro y
      rw [Real.norm_eq_abs]
      calc
        |g n y z j| ≤ CK * (if |y - x| ≤ h n then (1 : ℝ) else 0) :=
          h_g_coord n y z j
        _ ≤ CK := by
              have hI : (if |y - x| ≤ h n then (1 : ℝ) else 0) ≤ 1 := by
                split_ifs <;> norm_num
              nlinarith [hCK_nonneg, hI]
    exact MeasureTheory.Integrable.of_bound h_coord_meas.aestronglyMeasurable CK
      (Filter.Eventually.of_forall h_bound_coord)
  have hH_apply : ∀ (n : ℕ) (z : ℝ) (j : Fin (p + 1)),
      (H n z) j = ∫ y : ℝ, g n y z j ∂ν := by
    intro n z j
    let L : (Fin (p + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (μ := ν) (L := L) (φ := fun y : ℝ => g n y z) (h_g_integrable n z)
    simpa [L, H] using hcomm.symm
  have hH_coord_bound : ∀ (n : ℕ) (z : ℝ) (j : Fin (p + 1)),
      |(H n z) j| ≤
        CK * (ν (Set.Icc (x - h n) (x + h n))).toReal := by
    intro n z j
    rw [hH_apply n z j]
    have habs_le : |∫ y : ℝ, g n y z j ∂ν| ≤
        ∫ y : ℝ, |g n y z j| ∂ν := by
      have hnorm := MeasureTheory.norm_integral_le_integral_norm
        (μ := ν) (fun y : ℝ => g n y z j)
      simpa [Real.norm_eq_abs] using hnorm
    refine habs_le.trans ?_
    let A : Set ℝ := Set.Icc (x - h n) (x + h n)
    have hA : MeasurableSet A := measurableSet_Icc
    have hj_int : Integrable (fun y : ℝ => g n y z j) ν :=
      (MeasureTheory.integrable_pi_iff.mp (h_g_integrable n z)) j
    have h_ind_meas : Measurable (A.indicator (fun _ : ℝ => CK)) :=
      Measurable.indicator measurable_const hA
    have h_ind_bound : ∀ y : ℝ, ‖A.indicator (fun _ : ℝ => CK) y‖ ≤ CK := by
      intro y
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy, abs_of_nonneg hCK_nonneg]
      · rw [Set.indicator, if_neg hy, abs_zero]
        exact hCK_nonneg
    have h_ind_int : Integrable (A.indicator (fun _ : ℝ => CK)) ν :=
      MeasureTheory.Integrable.of_bound h_ind_meas.aestronglyMeasurable CK
        (Filter.Eventually.of_forall h_ind_bound)
    have hpoint : ∀ y : ℝ, |g n y z j| ≤ A.indicator (fun _ : ℝ => CK) y := by
      intro y
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]
        have hay : |y - x| ≤ h n := by
          have hy' : x - h n ≤ y ∧ y ≤ x + h n := hy
          rw [abs_le]
          constructor <;> linarith [hy'.1, hy'.2]
        have h := h_g_coord n y z j
        rw [if_pos hay, mul_one] at h
        exact h
      · rw [Set.indicator, if_neg hy]
        have hnay : ¬ |y - x| ≤ h n := by
          intro hay
          have hb := abs_le.mp hay
          exact hy ⟨by linarith [hb.1], by linarith [hb.2]⟩
        have h := h_g_coord n y z j
        rw [if_neg hnay, mul_zero] at h
        exact h
    have hj_abs_int : Integrable (fun y : ℝ => |g n y z j|) ν := by
      simpa [Real.norm_eq_abs] using hj_int.norm
    have hint_le := MeasureTheory.integral_mono hj_abs_int h_ind_int hpoint
    have hcalc : ∫ y : ℝ, A.indicator (fun _ : ℝ => CK) y ∂ν =
        CK * (ν (Set.Icc (x - h n) (x + h n))).toReal := by
      have h := MeasureTheory.integral_indicator_const (μ := ν) CK hA
      simpa [A, MeasureTheory.Measure.real, smul_eq_mul, mul_comm] using h
    exact hint_le.trans_eq hcalc

  have hH_coord_euc : ∀ (n : ℕ) (z : ℝ),
      eucNorm (H n z) ≤
        Real.sqrt ((p + 1 : ℕ) : ℝ) *
          (CK * (ν (Set.Icc (x - h n) (x + h n))).toReal) := by
    intro n z
    let B : ℝ := CK * (ν (Set.Icc (x - h n) (x + h n))).toReal
    have hB_nonneg : 0 ≤ B := by
      dsimp only [B]
      exact mul_nonneg hCK_nonneg ENNReal.toReal_nonneg
    have hsum : (∑ j : Fin (p + 1), ((H n z) j) ^ 2) ≤
        ∑ _j : Fin (p + 1), B ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hH_coord_bound n z j) 2
    have hsum_eq : (∑ _j : Fin (p + 1), B ^ 2) =
        ((p + 1 : ℕ) : ℝ) * B ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsqrt := Real.sqrt_le_sqrt (hsum.trans_eq hsum_eq)
    calc
      eucNorm (H n z) = Real.sqrt (∑ j : Fin (p + 1), ((H n z) j) ^ 2) := rfl
      _ ≤ Real.sqrt (((p + 1 : ℕ) : ℝ) * B ^ 2) := hsqrt
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.sqrt (B ^ 2) := by
            rw [Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) * B := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hB_nonneg]
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) *
            (CK * (ν (Set.Icc (x - h n) (x + h n))).toReal) := rfl
  have hH_fixed_euc : ∀ (n : ℕ) (z : ℝ),
      eucNorm (H n z) ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) * CK := by
    intro n z
    have hmass_le_one : (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ 1 := by
      have hmeas : ν (Set.Icc (x - h n) (x + h n)) ≤ 1 := by
        calc
          ν (Set.Icc (x - h n) (x + h n)) ≤ ν Set.univ :=
            MeasureTheory.measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hmeas
      simpa using h
    have h1 := hH_coord_euc n z
    have hmul : CK * (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ CK := by
      have := mul_le_mul_of_nonneg_left hmass_le_one hCK_nonneg
      simpa using this
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hmul hsqrt_nonneg)
  have hH_uniform : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℝ, eucNorm (H n z) ≤ C * h n := by
    obtain ⟨Cm, hCm_nonneg, hCm_event⟩ := h_mass
    refine ⟨Real.sqrt ((p + 1 : ℕ) : ℝ) * CK * Cm, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCK_nonneg) hCm_nonneg
    · filter_upwards [hCm_event] with n hmn z
      have h1 := hH_coord_euc n z
      have hmul : CK * (ν (Set.Icc (x - h n) (x + h n))).toReal ≤
          CK * (Cm * h n) :=
        mul_le_mul_of_nonneg_left hmn hCK_nonneg
      have hsqrt_nonneg : 0 ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
      have h2 := mul_le_mul_of_nonneg_left hmul hsqrt_nonneg
      calc
        eucNorm (H n z) ≤
            Real.sqrt ((p + 1 : ℕ) : ℝ) *
              (CK * (ν (Set.Icc (x - h n) (x + h n))).toReal) := h1
        _ ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) * (CK * (Cm * h n)) := h2
        _ = (Real.sqrt ((p + 1 : ℕ) : ℝ) * CK * Cm) * h n := by ring
  have hH_meas : ∀ n : ℕ, Measurable (H n) := by
    intro n
    have hpair : Measurable (fun q : ℝ × ℝ => (q.2, q.1)) := by measurability
    have hswap : Measurable (Function.uncurry (fun z y : ℝ => g n y z)) :=
      (h_g_meas n).comp hpair
    have hstrong : StronglyMeasurable (fun z : ℝ => ∫ y : ℝ, g n y z ∂ν) :=
      MeasureTheory.StronglyMeasurable.integral_prod_right
        (ν := ν) (f := fun z y : ℝ => g n y z) hswap.stronglyMeasurable
    have hstrongH : StronglyMeasurable (H n) := by simpa [H] using hstrong
    exact hstrongH.measurable
  have h_mass_le_one : ∀ n : ℕ,
      (ν (Set.Icc (x - h n) (x + h n))).toReal ≤ 1 := by
    intro n
    have hmeas : ν (Set.Icc (x - h n) (x + h n)) ≤ 1 := by
      calc
        ν (Set.Icc (x - h n) (x + h n)) ≤ ν Set.univ :=
          MeasureTheory.measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hmeas
    simpa using h
  have hH_coord_CK : ∀ (n : ℕ) (z : ℝ) (j : Fin (p + 1)),
      |(H n z) j| ≤ CK := by
    intro n z j
    refine (hH_coord_bound n z j).trans ?_
    have hmul := mul_le_mul_of_nonneg_left (h_mass_le_one n) hCK_nonneg
    simpa using hmul
  have hH_integrable_nu : ∀ n : ℕ, Integrable (H n) ν := by
    intro n
    rw [MeasureTheory.integrable_pi_iff]
    intro j
    have hmeas_j : Measurable (fun z : ℝ => H n z j) :=
      (measurable_pi_iff.mp (hH_meas n)) j
    have hbound : ∀ z : ℝ, ‖H n z j‖ ≤ CK := by
      intro z
      rw [Real.norm_eq_abs]
      exact hH_coord_CK n z j
    exact MeasureTheory.Integrable.of_bound hmeas_j.aestronglyMeasurable CK
      (Filter.Eventually.of_forall hbound)
  have hH_integral_apply : ∀ (n : ℕ) (j : Fin (p + 1)),
      (∫ z : ℝ, H n z ∂ν) j = ∫ z : ℝ, H n z j ∂ν := by
    intro n j
    let L : (Fin (p + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (μ := ν) (L := L) (φ := H n) (hH_integrable_nu n)
    simpa [L] using hcomm.symm
  have heuc_cont : Continuous eucNorm := by
    dsimp only [eucNorm]
    fun_prop
  have hψ_meas : ∀ n : ℕ, Measurable (fun q : ℝ × ℝ => ψ n q.1 q.2) := by
    intro n
    have hpair : Measurable (fun q : ℝ × ℝ => (q.2, q.1)) := by measurability
    have hswap_g : Measurable (fun q : ℝ × ℝ => g n q.2 q.1) :=
      (h_g_meas n).comp hpair
    have hHy : Measurable (fun q : ℝ × ℝ => H n q.1) :=
      (hH_meas n).comp measurable_fst
    have hHz : Measurable (fun q : ℝ × ℝ => H n q.2) :=
      (hH_meas n).comp measurable_snd
    have hcomb : Measurable (fun q : ℝ × ℝ =>
        g n q.1 q.2 + g n q.2 q.1 - H n q.1 - H n q.2) :=
      (((h_g_meas n).add hswap_g).sub hHy).sub hHz
    simpa [ψ] using hcomb
  have hψ_coord_CK : ∀ (n : ℕ) (y z : ℝ) (j : Fin (p + 1)),
      |(ψ n y z) j| ≤ 4 * CK := by
    intro n y z j
    have hg1 := h_g_coord n y z j
    have hg2 := h_g_coord n z y j
    have hHy := hH_coord_CK n y j
    have hHz := hH_coord_CK n z j
    have hI1 : (if |y - x| ≤ h n then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hI2 : (if |z - x| ≤ h n then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hg1ck : |g n y z j| ≤ CK := by nlinarith [hCK_nonneg, hI1, hg1]
    have hg2ck : |g n z y j| ≤ CK := by nlinarith [hCK_nonneg, hI2, hg2]
    have hψj : (ψ n y z) j =
        g n y z j + g n z y j - H n y j - H n z j := by simp [ψ]
    rw [hψj]
    have hre : g n y z j + g n z y j - H n y j - H n z j =
        (g n y z j + g n z y j) - (H n y j + H n z j) := by ring
    rw [hre]
    have h1 := abs_sub (g n y z j + g n z y j) (H n y j + H n z j)
    have h2 := abs_add_le (g n y z j) (g n z y j)
    have h3 := abs_add_le (H n y j) (H n z j)
    linarith
  have hψ_euc_CK : ∀ (n : ℕ) (y z : ℝ),
      eucNorm (ψ n y z) ≤ Real.sqrt ((p + 1 : ℕ) : ℝ) * (4 * CK) := by
    intro n y z
    let B : ℝ := 4 * CK
    have hB_nonneg : 0 ≤ B := by positivity
    have hsum : (∑ j : Fin (p + 1), ((ψ n y z) j) ^ 2) ≤
        ∑ _j : Fin (p + 1), B ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ_coord_CK n y z j) 2
    have hsum_eq : (∑ _j : Fin (p + 1), B ^ 2) =
        ((p + 1 : ℕ) : ℝ) * B ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsqrt := Real.sqrt_le_sqrt (hsum.trans_eq hsum_eq)
    calc
      eucNorm (ψ n y z) = Real.sqrt (∑ j : Fin (p + 1), ((ψ n y z) j) ^ 2) := rfl
      _ ≤ Real.sqrt (((p + 1 : ℕ) : ℝ) * B ^ 2) := hsqrt
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) * Real.sqrt (B ^ 2) := by
            rw [Real.sqrt_mul (by positivity)]
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) * B := by
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hB_nonneg]
      _ = Real.sqrt ((p + 1 : ℕ) : ℝ) * (4 * CK) := rfl

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hH_meas
  · exact hH_uniform
  · classical
    intro n
    have hHX0_int : Integrable (fun ω : Ω => H n (X 0 ω)) μ := by
      rw [MeasureTheory.integrable_pi_iff]
      intro j
      have hcomp_meas : Measurable (fun ω : Ω => H n (X 0 ω)) :=
        (hH_meas n).comp (hX_meas 0)
      have hcoord_meas : Measurable (fun ω : Ω => H n (X 0 ω) j) :=
        (measurable_pi_iff.mp hcomp_meas) j
      have hbound : ∀ ω : Ω, ‖H n (X 0 ω) j‖ ≤ CK := by
        intro ω
        rw [Real.norm_eq_abs]
        exact hH_coord_CK n (X 0 ω) j
      exact MeasureTheory.Integrable.of_bound hcoord_meas.aestronglyMeasurable CK
        (Filter.Eventually.of_forall hbound)
    refine ⟨hHX0_int, ?_⟩
    apply funext
    intro j
    have hcoord1 : (∫ ω : Ω, H n (X 0 ω) ∂μ) j =
        ∫ ω : Ω, H n (X 0 ω) j ∂μ := by
      let L : (Fin (p + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hcomm := ContinuousLinearMap.integral_comp_comm
        (μ := μ) (L := L) (φ := fun ω : Ω => H n (X 0 ω)) hHX0_int
      simpa [L] using hcomm.symm
    have hmapint : ∫ z : ℝ, H n z j ∂ν =
        ∫ ω : Ω, H n (X 0 ω) j ∂μ := by
      have h_law_map := (hX_law 0).map_eq
      have hf_aemeas : AEStronglyMeasurable (fun z : ℝ => H n z j) ν :=
        ((measurable_pi_iff.mp (hH_meas n)) j).aestronglyMeasurable
      have hf_map : AEStronglyMeasurable (fun z : ℝ => H n z j)
          (Measure.map (X 0) μ) := by
        rwa [h_law_map]
      have hmap := MeasureTheory.integral_map (μ := μ) (φ := X 0)
        (hX_meas 0).aemeasurable (f := fun z : ℝ => H n z j) hf_map
      rw [h_law_map] at hmap
      exact hmap
    have hH_nu_int : ∫ z : ℝ, H n z j ∂ν =
        ∫ z : ℝ, (∫ y : ℝ, g n y z j ∂ν) ∂ν := by
      have hfun : (fun z : ℝ => H n z j) =
          fun z : ℝ => ∫ y : ℝ, g n y z j ∂ν := by
        funext z
        exact hH_apply n z j
      rw [hfun]
    have hf_meas : Measurable
        (Function.uncurry (fun z y : ℝ => g n y z j)) := by
      have hpair : Measurable (fun q : ℝ × ℝ => (q.2, q.1)) := by measurability
      exact (measurable_pi_iff.mp ((h_g_meas n).comp hpair)) j
    have hf_int : Integrable
        (Function.uncurry (fun z y : ℝ => g n y z j)) (ν.prod ν) := by
      apply MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable CK
      apply Filter.Eventually.of_forall
      intro q
      rw [Real.norm_eq_abs]
      have hgc := h_g_coord n q.2 q.1 j
      have hI : (if |q.2 - x| ≤ h n then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      calc
        |g n q.2 q.1 j| ≤ CK * (if |q.2 - x| ≤ h n then (1 : ℝ) else 0) := hgc
        _ ≤ CK := by nlinarith [hCK_nonneg, hI]
    have hswap_int := MeasureTheory.integral_integral_swap
      (μ := ν) (ν := ν) (f := fun z y : ℝ => g n y z j) hf_int
    have hinner : ∀ y : ℝ, ∫ z : ℝ, g n y z j ∂ν = 0 := by
      intro y
      let c : ℝ := K ((y - x) / h n) * polyBasis p ((y - x) / h n) j
      let Fy : ℝ := Statlib.StatFoundation.Convergence.populationCDF ν y
      have hif_meas : Measurable (fun z : ℝ => if z ≤ y then (1 : ℝ) else 0) := by
        have hbase : Measurable ((Set.Iic y).indicator (fun _ : ℝ => (1 : ℝ))) :=
          Measurable.indicator
            (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)) (measurableSet_Iic (a := y))
        simpa [Set.indicator, Set.mem_Iic] using hbase
      have h_if_int : Integrable (fun z : ℝ => if z ≤ y then (1 : ℝ) else 0) ν := by
        apply MeasureTheory.Integrable.of_bound hif_meas.aestronglyMeasurable 1
        apply Filter.Eventually.of_forall
        intro z
        by_cases hz : z ≤ y <;> simp [hz]
      have h_const_int : Integrable (fun _ : ℝ => Fy) ν := by
        apply MeasureTheory.Integrable.of_bound
          (measurable_const : Measurable fun _ : ℝ => Fy).aestronglyMeasurable |Fy|
        apply Filter.Eventually.of_forall
        intro z
        simpa [Real.norm_eq_abs] using le_abs_self Fy
      have hint_sub := MeasureTheory.integral_sub h_if_int h_const_int
      have hif_val : ∫ z : ℝ, (if z ≤ y then (1 : ℝ) else 0) ∂ν = Fy := by
        have hif_ind : (fun z : ℝ => if z ≤ y then (1 : ℝ) else 0) =
            (Set.Iic y).indicator (fun _ : ℝ => (1 : ℝ)) := by
          funext z
          by_cases hz : z ≤ y <;> simp [Set.indicator, Set.mem_Iic, hz]
        rw [hif_ind, MeasureTheory.integral_indicator_const (μ := ν) (1 : ℝ)
          (measurableSet_Iic (a := y))]
        simp [Fy, Statlib.StatFoundation.Convergence.populationCDF,
          MeasureTheory.Measure.real]
      have hconst_val : ∫ z : ℝ, Fy ∂ν = Fy := by
        rw [MeasureTheory.integral_const]
        simp [MeasureTheory.Measure.real]
      have hinner_eq : ∫ z : ℝ, g n y z j ∂ν =
          c * ∫ z : ℝ, ((if z ≤ y then (1 : ℝ) else 0) - Fy) ∂ν := by
        have hpt : (fun z : ℝ => g n y z j) =
            fun z : ℝ => c * ((if z ≤ y then (1 : ℝ) else 0) - Fy) := by
          funext z
          simp only [g, c, Fy]
          ring
        rw [hpt, MeasureTheory.integral_const_mul]
      rw [hinner_eq, hint_sub, hif_val, hconst_val, sub_self, mul_zero]
    calc
      (∫ ω : Ω, H n (X 0 ω) ∂μ) j =
          ∫ ω : Ω, H n (X 0 ω) j ∂μ := hcoord1
      _ = ∫ z : ℝ, H n z j ∂ν := hmapint.symm
      _ = ∫ z : ℝ, (∫ y : ℝ, g n y z j ∂ν) ∂ν := hH_nu_int
      _ = ∫ y : ℝ, (∫ z : ℝ, g n y z j ∂ν) ∂ν := hswap_int
      _ = 0 := by simp [hinner]
  · intro n
    let M : ℝ := Real.sqrt ((p + 1 : ℕ) : ℝ) * (4 * CK)
    have hM_nonneg : 0 ≤ M := by
      exact mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hpair : Measurable (fun ω : Ω => (X 0 ω, X 1 ω)) :=
      Measurable.prod (f := fun ω : Ω => (X 0 ω, X 1 ω)) (hX_meas 0) (hX_meas 1)
    have hpair10 : Measurable (fun ω : Ω => (X 1 ω, X 0 ω)) :=
      Measurable.prod (f := fun ω : Ω => (X 1 ω, X 0 ω)) (hX_meas 1) (hX_meas 0)
    have hg_vec : Measurable (fun ω : Ω => g n (X 0 ω) (X 1 ω)) :=
      (h_g_meas n).comp hpair
    have hg_vec10 : Measurable (fun ω : Ω => g n (X 1 ω) (X 0 ω)) :=
      (h_g_meas n).comp hpair10
    have hH_vec0 : Measurable (fun ω : Ω => H n (X 0 ω)) :=
      (hH_meas n).comp (hX_meas 0)
    have hH_vec1 : Measurable (fun ω : Ω => H n (X 1 ω)) :=
      (hH_meas n).comp (hX_meas 1)
    have hψ_coord_meas : ∀ j : Fin (p + 1),
        Measurable (fun ω : Ω => ψ n (X 0 ω) (X 1 ω) j) := by
      intro j
      have hg_j := (measurable_pi_iff.mp hg_vec) j
      have hg10_j := (measurable_pi_iff.mp hg_vec10) j
      have hH0_j := (measurable_pi_iff.mp hH_vec0) j
      have hH1_j := (measurable_pi_iff.mp hH_vec1) j
      have hcomb := ((hg_j.add hg10_j).sub hH0_j).sub hH1_j
      simpa [ψ] using hcomb
    have hsq_j_meas : ∀ j : Fin (p + 1),
        Measurable (fun ω : Ω => (ψ n (X 0 ω) (X 1 ω) j) ^ 2) := by
      intro j
      simpa [pow_two] using (hψ_coord_meas j).mul (hψ_coord_meas j)
    have hsum_meas : Measurable
        (fun ω : Ω => ∑ j : Fin (p + 1), (ψ n (X 0 ω) (X 1 ω) j) ^ 2) :=
      Finset.measurable_sum Finset.univ (fun j _ => hsq_j_meas j)
    have hreal_meas : Measurable
        (fun ω : Ω => eucNorm (ψ n (X 0 ω) (X 1 ω))) := by
      dsimp only [eucNorm]
      exact Real.continuous_sqrt.measurable.comp hsum_meas
    have hsq_meas : Measurable
        (fun ω : Ω => (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2) := by
      simpa [pow_two] using hreal_meas.mul hreal_meas
    have hpoint_bound : ∀ ω : Ω,
        ‖(eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2‖ ≤ M ^ 2 := by
      intro ω
      have heuc_nonneg : 0 ≤ eucNorm (ψ n (X 0 ω) (X 1 ω)) :=
        Real.sqrt_nonneg _
      have hle := hψ_euc_CK n (X 0 ω) (X 1 ω)
      have hsqle : (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ heuc_nonneg hle 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsqle
    exact MeasureTheory.Integrable.of_bound hsq_meas.aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall hpoint_bound)
  · classical
    obtain ⟨Cm, hCm_nonneg, hCm_event⟩ := h_mass
    let CH : ℝ := CK * Cm
    have hCH_nonneg : 0 ≤ CH := mul_nonneg hCK_nonneg hCm_nonneg
    let D : ℝ := CK ^ 2 + 4 * CH ^ 2
    let C0 : ℝ := 3 * ((p + 1 : ℕ) : ℝ) * D
    have hD_nonneg : 0 ≤ D := by dsimp only [D]; positivity
    have hC0_nonneg : 0 ≤ C0 := by dsimp only [C0]; positivity
    have h_small_one : ∀ᶠ n : ℕ in Filter.atTop, h n ≤ 1 := by
      have hball : ∀ᶠ n : ℕ in Filter.atTop, dist (h n) (0 : ℝ) < 1 :=
        hh_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      filter_upwards [hball] with n hn
      have hhpos := hh_pos n
      rw [Real.dist_eq, sub_zero, abs_of_pos hhpos] at hn
      linarith
    have hψ_sq_point_event : ∀ᶠ n : ℕ in Filter.atTop, ∀ y z : ℝ,
        (eucNorm (ψ n y z)) ^ 2 ≤
          C0 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) +
            (if |z - x| ≤ h n then (1 : ℝ) else 0) + (h n) ^ 2) := by
      filter_upwards [hCm_event] with n hmn y z
      have hHcoord : ∀ y : ℝ, ∀ j : Fin (p + 1),
          |(H n y) j| ≤ CH * h n := by
        intro y j
        refine (hH_coord_bound n y j).trans ?_
        have h1 := mul_le_mul_of_nonneg_left hmn hCK_nonneg
        calc
          CK * (ν (Set.Icc (x - h n) (x + h n))).toReal ≤
              CK * (Cm * h n) := h1
          _ = CH * h n := by dsimp only [CH]; ring
      let Iy : ℝ := if |y - x| ≤ h n then (1 : ℝ) else 0
      let Iz : ℝ := if |z - x| ≤ h n then (1 : ℝ) else 0
      let B : ℝ := CK * Iy + CK * Iz + 2 * CH * h n
      have hIy_nonneg : 0 ≤ Iy := by dsimp only [Iy]; split_ifs <;> norm_num
      have hIz_nonneg : 0 ≤ Iz := by dsimp only [Iz]; split_ifs <;> norm_num
      have hB_nonneg : 0 ≤ B := by
        dsimp only [B]
        refine add_nonneg (add_nonneg (mul_nonneg hCK_nonneg hIy_nonneg)
          (mul_nonneg hCK_nonneg hIz_nonneg)) ?_
        exact mul_nonneg (mul_nonneg (by norm_num) hCH_nonneg) (le_of_lt (hh_pos n))
      have hcoord : ∀ j : Fin (p + 1), |(ψ n y z) j| ≤ B := by
        intro j
        have hg1 : |g n y z j| ≤ CK * Iy := h_g_coord n y z j
        have hg2 : |g n z y j| ≤ CK * Iz := h_g_coord n z y j
        have hHy := hHcoord y j
        have hHz := hHcoord z j
        have hψj : (ψ n y z) j =
            g n y z j + g n z y j - H n y j - H n z j := by simp [ψ]
        rw [hψj]
        have hre : g n y z j + g n z y j - H n y j - H n z j =
            (g n y z j + g n z y j) - (H n y j + H n z j) := by ring
        rw [hre]
        have h1 := abs_sub (g n y z j + g n z y j) (H n y j + H n z j)
        have h2 := abs_add_le (g n y z j) (g n z y j)
        have h3 := abs_add_le (H n y j) (H n z j)
        change |(g n y z j + g n z y j) - (H n y j + H n z j)| ≤
          CK * Iy + CK * Iz + 2 * CH * h n
        linarith
      have hsum_sq_le : (∑ j : Fin (p + 1), ((ψ n y z) j) ^ 2) ≤
          ∑ _j : Fin (p + 1), B ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      have hsum_eq : (∑ _j : Fin (p + 1), B ^ 2) =
          ((p + 1 : ℕ) : ℝ) * B ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have heuc_sq : (eucNorm (ψ n y z)) ^ 2 =
          ∑ j : Fin (p + 1), ((ψ n y z) j) ^ 2 := by
        dsimp only [eucNorm]
        rw [Real.sq_sqrt]
        exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
      let a : ℝ := CK * Iy
      let b : ℝ := CK * Iz
      let c : ℝ := 2 * CH * h n
      have hsq3 : B ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        have hBeq : B = a + b + c := rfl
        rw [hBeq]
        nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
      have ha_sq : a ^ 2 ≤ CK ^ 2 * Iy := by
        dsimp only [a, Iy]
        split_ifs <;> simp
      have hb_sq : b ^ 2 ≤ CK ^ 2 * Iz := by
        dsimp only [b, Iz]
        split_ifs <;> simp
      have hc_sq : c ^ 2 = 4 * CH ^ 2 * (h n) ^ 2 := by
        dsimp only [c]
        ring
      have hD_ge_CK : CK ^ 2 ≤ D := by
        dsimp only [D]
        nlinarith [sq_nonneg CH]
      have hD_ge_CH : 4 * CH ^ 2 ≤ D := by
        dsimp only [D]
        nlinarith [sq_nonneg CK]
      have hterm1 : a ^ 2 ≤ D * Iy :=
        ha_sq.trans (mul_le_mul_of_nonneg_right hD_ge_CK hIy_nonneg)
      have hterm2 : b ^ 2 ≤ D * Iz :=
        hb_sq.trans (mul_le_mul_of_nonneg_right hD_ge_CK hIz_nonneg)
      have hterm3 : c ^ 2 ≤ D * (h n) ^ 2 := by
        rw [hc_sq]
        exact mul_le_mul_of_nonneg_right hD_ge_CH (sq_nonneg _)
      have hsum_terms : a ^ 2 + b ^ 2 + c ^ 2 ≤
          D * (Iy + Iz + (h n) ^ 2) := by
        calc
          a ^ 2 + b ^ 2 + c ^ 2 ≤ D * Iy + D * Iz + D * (h n) ^ 2 := by
            linarith
          _ = D * (Iy + Iz + (h n) ^ 2) := by ring
      have hp_nonneg : 0 ≤ ((p + 1 : ℕ) : ℝ) := by positivity
      have hbase : (eucNorm (ψ n y z)) ^ 2 ≤ ((p + 1 : ℕ) : ℝ) * B ^ 2 := by
        calc
          (eucNorm (ψ n y z)) ^ 2 =
              ∑ j : Fin (p + 1), ((ψ n y z) j) ^ 2 := heuc_sq
          _ ≤ ∑ _j : Fin (p + 1), B ^ 2 := hsum_sq_le
          _ = ((p + 1 : ℕ) : ℝ) * B ^ 2 := hsum_eq
      have hstep2 : ((p + 1 : ℕ) : ℝ) * B ^ 2 ≤
          ((p + 1 : ℕ) : ℝ) * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq3 hp_nonneg
      have hstep3 : ((p + 1 : ℕ) : ℝ) * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ≤
          ((p + 1 : ℕ) : ℝ) * (3 * (D * (Iy + Iz + (h n) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_terms (by norm_num)) hp_nonneg
      calc
        (eucNorm (ψ n y z)) ^ 2 ≤ ((p + 1 : ℕ) : ℝ) * B ^ 2 := hbase
        _ ≤ ((p + 1 : ℕ) : ℝ) * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) := hstep2
        _ ≤ ((p + 1 : ℕ) : ℝ) * (3 * (D * (Iy + Iz + (h n) ^ 2))) := hstep3
        _ = C0 * (Iy + Iz + (h n) ^ 2) := by dsimp only [C0]; ring
        _ = C0 * ((if |y - x| ≤ h n then (1 : ℝ) else 0) +
              (if |z - x| ≤ h n then (1 : ℝ) else 0) + (h n) ^ 2) := by
            rfl
    refine Asymptotics.IsBigO.of_bound (C0 * (2 * Cm + 1)) ?_
    filter_upwards [hψ_sq_point_event, hCm_event, h_small_one] with n hpoint hmn hsmall
    let An : Set ℝ := Set.Icc (x - h n) (x + h n)
    have hAn_meas : MeasurableSet An := measurableSet_Icc
    have h_ind_prop : ∀ i : ℕ,
        Integrable (fun ω : Ω => if |X i ω - x| ≤ h n then (1 : ℝ) else 0) μ ∧
        ∫ ω : Ω, (if |X i ω - x| ≤ h n then (1 : ℝ) else 0) ∂μ =
          (ν An).toReal := by
      intro i
      have hfun_eq : (fun ω : Ω => if |X i ω - x| ≤ h n then (1 : ℝ) else 0) =
          fun ω : Ω => An.indicator (fun _ : ℝ => (1 : ℝ)) (X i ω) := by
        funext ω
        have hiff : |X i ω - x| ≤ h n ↔ X i ω ∈ An := by
          dsimp only [An]
          constructor
          · intro hc
            have hb := abs_le.mp hc
            exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
          · intro hm
            have hm' : x - h n ≤ X i ω ∧ X i ω ≤ x + h n := hm
            rw [abs_le]
            constructor <;> linarith [hm'.1, hm'.2]
        by_cases hc : |X i ω - x| ≤ h n
        · have hm : X i ω ∈ An := hiff.mp hc
          simp [hc, hm, Set.indicator]
        · have hm : X i ω ∉ An := fun hm => hc (hiff.mpr hm)
          simp [hc, hm, Set.indicator]
      have hfind_meas : Measurable (An.indicator (fun _ : ℝ => (1 : ℝ))) :=
        Measurable.indicator
          (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)) hAn_meas
      have hfun_meas : Measurable
          (fun ω : Ω => if |X i ω - x| ≤ h n then (1 : ℝ) else 0) := by
        rw [hfun_eq]
        exact hfind_meas.comp (hX_meas i)
      have hint_i : Integrable
          (fun ω : Ω => if |X i ω - x| ≤ h n then (1 : ℝ) else 0) μ := by
        apply MeasureTheory.Integrable.of_bound hfun_meas.aestronglyMeasurable 1
        apply Filter.Eventually.of_forall
        intro ω
        by_cases hc : |X i ω - x| ≤ h n <;> simp [hc]
      have hint_val : ∫ ω : Ω,
          (if |X i ω - x| ≤ h n then (1 : ℝ) else 0) ∂μ = (ν An).toReal := by
        calc
          ∫ ω : Ω, (if |X i ω - x| ≤ h n then (1 : ℝ) else 0) ∂μ =
              ∫ ω : Ω, An.indicator (fun _ : ℝ => (1 : ℝ)) (X i ω) ∂μ := by
                rw [hfun_eq]
          _ = ∫ z : ℝ, An.indicator (fun _ : ℝ => (1 : ℝ)) z ∂ν := by
                have hmapeq := (hX_law i).map_eq
                have hf_map : AEStronglyMeasurable
                    (An.indicator (fun _ : ℝ => (1 : ℝ))) (Measure.map (X i) μ) := by
                  rw [hmapeq]
                  exact hfind_meas.aestronglyMeasurable
                have hmap := MeasureTheory.integral_map (μ := μ) (φ := X i)
                  (hX_meas i).aemeasurable
                  (f := An.indicator (fun _ : ℝ => (1 : ℝ))) hf_map
                rw [hmapeq] at hmap
                exact hmap.symm
          _ = (ν An).toReal := by
                have hind_val := MeasureTheory.integral_indicator_const (μ := ν) (1 : ℝ)
                  hAn_meas
                simpa [MeasureTheory.Measure.real, An, smul_eq_mul] using hind_val
      exact ⟨hint_i, hint_val⟩
    let I0 : Ω → ℝ := fun ω => if |X 0 ω - x| ≤ h n then (1 : ℝ) else 0
    let I1 : Ω → ℝ := fun ω => if |X 1 ω - x| ≤ h n then (1 : ℝ) else 0
    have hI0_int : Integrable I0 μ := (h_ind_prop 0).1
    have hI1_int : Integrable I1 μ := (h_ind_prop 1).1
    have hI0_val : ∫ ω : Ω, I0 ω ∂μ = (ν An).toReal := (h_ind_prop 0).2
    have hI1_val : ∫ ω : Ω, I1 ω ∂μ = (ν An).toReal := (h_ind_prop 1).2
    have hconst_int : Integrable (fun _ : Ω => (h n) ^ 2) μ := by
      apply MeasureTheory.Integrable.of_bound
        (measurable_const : Measurable fun _ : Ω => (h n) ^ 2).aestronglyMeasurable
        |(h n) ^ 2|
      apply Filter.Eventually.of_forall
      intro ω
      simpa [Real.norm_eq_abs] using le_abs_self ((h n) ^ 2)
    have hconst_val : ∫ _ : Ω, (h n) ^ 2 ∂μ = (h n) ^ 2 := by
      rw [MeasureTheory.integral_const]
      simp [MeasureTheory.Measure.real]
    have hsumI_int : Integrable (fun ω : Ω => I0 ω + I1 ω) μ :=
      hI0_int.add hI1_int
    have htotal_int : Integrable (fun ω : Ω => I0 ω + I1 ω + (h n) ^ 2) μ :=
      hsumI_int.add hconst_int
    have hRhs_int : Integrable
        (fun ω : Ω => C0 * (I0 ω + I1 ω + (h n) ^ 2)) μ :=
      htotal_int.const_mul C0
    have hRhs_integral : ∫ ω : Ω, C0 * (I0 ω + I1 ω + (h n) ^ 2) ∂μ =
        C0 * (2 * (ν An).toReal + (h n) ^ 2) := by
      rw [MeasureTheory.integral_const_mul]
      rw [MeasureTheory.integral_add hsumI_int hconst_int]
      rw [MeasureTheory.integral_add hI0_int hI1_int]
      rw [hI0_val, hI1_val, hconst_val]
      ring
    have hpair : Measurable (fun ω : Ω => (X 0 ω, X 1 ω)) :=
      Measurable.prod (f := fun ω : Ω => (X 0 ω, X 1 ω)) (hX_meas 0) (hX_meas 1)
    have hpair10 : Measurable (fun ω : Ω => (X 1 ω, X 0 ω)) :=
      Measurable.prod (f := fun ω : Ω => (X 1 ω, X 0 ω)) (hX_meas 1) (hX_meas 0)
    have hg_vec : Measurable (fun ω : Ω => g n (X 0 ω) (X 1 ω)) :=
      (h_g_meas n).comp hpair
    have hg_vec10 : Measurable (fun ω : Ω => g n (X 1 ω) (X 0 ω)) :=
      (h_g_meas n).comp hpair10
    have hH_vec0 : Measurable (fun ω : Ω => H n (X 0 ω)) :=
      (hH_meas n).comp (hX_meas 0)
    have hH_vec1 : Measurable (fun ω : Ω => H n (X 1 ω)) :=
      (hH_meas n).comp (hX_meas 1)
    have hψ_coord_meas : ∀ j : Fin (p + 1),
        Measurable (fun ω : Ω => ψ n (X 0 ω) (X 1 ω) j) := by
      intro j
      have hg_j := (measurable_pi_iff.mp hg_vec) j
      have hg10_j := (measurable_pi_iff.mp hg_vec10) j
      have hH0_j := (measurable_pi_iff.mp hH_vec0) j
      have hH1_j := (measurable_pi_iff.mp hH_vec1) j
      have hcomb := ((hg_j.add hg10_j).sub hH0_j).sub hH1_j
      simpa [ψ] using hcomb
    have hsq_j_meas : ∀ j : Fin (p + 1),
        Measurable (fun ω : Ω => (ψ n (X 0 ω) (X 1 ω) j) ^ 2) := by
      intro j
      simpa [pow_two] using (hψ_coord_meas j).mul (hψ_coord_meas j)
    have hsum_meas : Measurable
        (fun ω : Ω => ∑ j : Fin (p + 1), (ψ n (X 0 ω) (X 1 ω) j) ^ 2) :=
      Finset.measurable_sum Finset.univ (fun j _ => hsq_j_meas j)
    have hreal_meas : Measurable
        (fun ω : Ω => eucNorm (ψ n (X 0 ω) (X 1 ω))) := by
      dsimp only [eucNorm]
      exact Real.continuous_sqrt.measurable.comp hsum_meas
    have hsq_meas : Measurable
        (fun ω : Ω => (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2) := by
      simpa [pow_two] using hreal_meas.mul hreal_meas
    have hpoint_mu : ∀ ω : Ω,
        ‖(eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2‖ ≤
          C0 * (I0 ω + I1 ω + (h n) ^ 2) := by
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [I0, I1] using hpoint (X 0 ω) (X 1 ω)
    have hψsq_int : Integrable
        (fun ω : Ω => (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2) μ :=
      MeasureTheory.Integrable.mono' hRhs_int hsq_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hpoint_mu)
    have hψsq_le_rhs : ∀ ω : Ω,
        (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ≤
          C0 * (I0 ω + I1 ω + (h n) ^ 2) := by
      intro ω
      have hnrm := hpoint_mu ω
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hnrm
    have hint_mono := MeasureTheory.integral_mono hψsq_int hRhs_int hψsq_le_rhs
    have hmass_nonneg : 0 ≤ (ν An).toReal := ENNReal.toReal_nonneg
    have hsq_le_hn : (h n) ^ 2 ≤ h n := by
      nlinarith [hh_pos n, hsmall]
    have hcomb_mass : 2 * (ν An).toReal + (h n) ^ 2 ≤ (2 * Cm + 1) * h n := by
      nlinarith [hmn, hsq_le_hn]
    have hint_bound : ∫ ω : Ω, (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ∂μ ≤
        (C0 * (2 * Cm + 1)) * h n := by
      calc
        ∫ ω : Ω, (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ∂μ ≤
            ∫ ω : Ω, C0 * (I0 ω + I1 ω + (h n) ^ 2) ∂μ := hint_mono
        _ = C0 * (2 * (ν An).toReal + (h n) ^ 2) := hRhs_integral
        _ ≤ C0 * ((2 * Cm + 1) * h n) :=
            mul_le_mul_of_nonneg_left hcomb_mass hC0_nonneg
        _ = (C0 * (2 * Cm + 1)) * h n := by ring
    have hint_nonneg : 0 ≤
        ∫ ω : Ω, (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ∂μ := by
      have hzero_int : Integrable (fun _ : Ω => (0 : ℝ)) μ :=
        MeasureTheory.Integrable.of_bound
          (measurable_const : Measurable fun _ : Ω => (0 : ℝ)).aestronglyMeasurable 0
          (Filter.Eventually.of_forall fun _ => by simp)
      have hnonneg_le : ∫ _ : Ω, (0 : ℝ) ∂μ ≤
          ∫ ω : Ω, (eucNorm (ψ n (X 0 ω) (X 1 ω))) ^ 2 ∂μ :=
        MeasureTheory.integral_mono hzero_int hψsq_int
          (fun _ => sq_nonneg _)
      simpa using hnonneg_le
    rw [Real.norm_eq_abs, abs_of_nonneg hint_nonneg]
    rw [Real.norm_eq_abs, abs_of_pos (hh_pos n)]
    exact hint_bound
  /- @proof-region region.target-node.session.f0d23eec56fe18d6 end -/

end Statlib.Imported

