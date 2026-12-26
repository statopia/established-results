import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_569522754_be2878eb_369d074c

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
theorem local_kernel_mean_estimate_5b8e9786 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : ℕ) (hp : 1 ≤ p)
    (s : ℕ) (hs : s ≤ 2 * p)
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_smooth : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)) ∧
      ContDiffOn ℝ (p + 1)
        (Statlib.StatFoundation.Convergence.populationCDF ν)
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (K : ℝ → ℝ)
    (hK_cont : ContinuousOn K (Set.Icc (-1) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1) 1)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧
      ∀ n : ℕ, n0 ≤ n →
        Integrable (fun t : ℝ =>
          (((t - x) / h n) ^ s) * K ((t - x) / h n)) ν ∧
        IntegrableOn (fun u : ℝ => (u ^ s) * K u)
          (scaledSupport ν x (h n)) ∧
        |(∫ t : ℝ, (((t - x) / h n) ^ s) * K ((t - x) / h n) ∂ν) -
          (h n) * densityAt ν x *
            (∫ u in scaledSupport ν x (h n), (u ^ s) * K u)| ≤
          C * (h n) ^ 2 := by
  /- @proof-region region.target-node.session.b94dfe08772f32e9 begin -/
  intro ν hν p hp s hs x hx_support h_support_smooth hF_cont hf_pos
    K hK_cont hK_support h hh_pos hh_zero
  rcases h_support_smooth with ⟨δ, hδpos, h_ord, h_smooth⟩
  have hm : 2 ≤ p + 1 := by omega
  obtain ⟨ρ, L, hρpos, hρ_le, hLnonneg, hderiv_bound, hdensity_int⟩ :=
    local_cdf_density_representation_be2878eb ν x hx_support hF_cont δ hδpos
      (p + 1) hm h_ord h_smooth
  let S : Set ℝ := MeasureTheory.Measure.support ν
  have hK_zero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    by_contra hne
    have hmem : u ∈ Function.support K := hne
    have hcl : u ∈ closure (Function.support K) := subset_closure hmem
    rw [hK_support] at hcl
    exact hu hcl
  let clamp : ℝ → ℝ := fun u => max (-1) (min 1 u)
  have hclamp_cont : Continuous clamp := by
    unfold clamp
    exact continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc (-1 : ℝ) 1 := by
    intro u
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  have hclamp_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, clamp u = u := by
    intro u hu
    simp [clamp, hu.1, hu.2]
  have hK_meas : Measurable K := by
    have hKcomp_cont : Continuous (K ∘ clamp) :=
      hK_cont.comp_continuous hclamp_cont hclamp_mem
    have hIcc_meas : MeasurableSet (Set.Icc (-1 : ℝ) 1) :=
      (isClosed_Icc (a := (-1 : ℝ)) (b := 1)).measurableSet
    have hind_meas : Measurable
        (Set.indicator (Set.Icc (-1 : ℝ) 1) (K ∘ clamp)) :=
      hKcomp_cont.measurable.indicator hIcc_meas
    convert hind_meas using 1
    funext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.indicator, hu, hclamp_eq u hu]
    · simp [Set.indicator, hu, hK_zero u hu]
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := K) hK_cont
  let M : ℝ := |B|
  have hMnonneg : 0 ≤ M := abs_nonneg B
  have hK_abs_bound : ∀ u : ℝ, |K u| ≤ M := by
    intro u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have h1 : |K u| ≤ B := by simpa [Real.norm_eq_abs] using hB u hu
      exact h1.trans (le_abs_self B)
    · rw [hK_zero u hu, abs_zero]
      exact hMnonneg
  let g : ℝ → ℝ := fun u => u ^ s * K u
  have hg_meas : Measurable g := by
    exact (continuous_id.pow s).measurable.mul hK_meas
  have hg_bound : ∀ u : ℝ, |g u| ≤ M := by
    intro u
    change |u ^ s * K u| ≤ M
    rw [abs_mul, abs_pow]
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have h_abs_u : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
      have h_pow : |u| ^ s ≤ 1 := pow_le_one₀ (abs_nonneg u) h_abs_u
      have hK' : |K u| ≤ M := hK_abs_bound u
      calc
        |u| ^ s * |K u| ≤ 1 * M :=
          mul_le_mul h_pow hK' (abs_nonneg _) (by linarith [hMnonneg])
        _ = M := one_mul M
    · rw [hK_zero u hu]
      simp [hMnonneg]
  have hIcc_meas : MeasurableSet (Set.Icc (-1 : ℝ) 1) :=
    (isClosed_Icc (a := (-1 : ℝ)) (b := 1)).measurableSet
  have hg_integrable_Icc : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume := by
    apply MeasureTheory.IntegrableOn.of_bound (μ := volume)
      (s := Set.Icc (-1 : ℝ) 1)
    · exact measure_Icc_lt_top
    · exact hg_meas.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => by
        simpa [Real.norm_eq_abs] using hg_bound u
  have hg_integrable : Integrable g volume := by
    have hind : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) g) volume :=
      hg_integrable_Icc.integrable_indicator hIcc_meas
    convert hind using 1
    funext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.indicator, hu]
    · have hgu : g u = 0 := by
        change u ^ s * K u = 0
        rw [hK_zero u hu, mul_zero]
      simp [Set.indicator, hu, hgu]
  have hev : ∀ᶠ n : ℕ in Filter.atTop, h n < ρ :=
    hh_zero.eventually (Iio_mem_nhds hρpos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let n0 : ℕ := max 1 N
  refine ⟨2 * L * M, ?_, n0, le_max_left _ _, ?_⟩
  · nlinarith [hLnonneg, hMnonneg]
  intro n hn
  have hnlt : h n < ρ := hN n (le_trans (le_max_right 1 N) hn)
  let q : ℝ → ℝ := fun t => (((t - x) / h n) ^ s) * K ((t - x) / h n)
  have hnpos : 0 < h n := hh_pos n
  have harg_cont : Continuous fun t : ℝ => (t - x) / h n :=
    (continuous_id.sub continuous_const).div_const (h n)
  have hq_meas : Measurable q := by
    change Measurable fun t => ((t - x) / h n) ^ s * K ((t - x) / h n)
    exact (harg_cont.pow s).measurable.mul (hK_meas.comp harg_cont.measurable)
  have hq_abs_bound : ∀ t : ℝ, |q t| ≤ M := by
    intro t
    exact hg_bound ((t - x) / h n)
  have hq_bound_exists : ∃ M' : ℝ, ∀ t : ℝ, |q t| ≤ M' :=
    ⟨M, hq_abs_bound⟩
  have hq_support : Function.support q ⊆ Set.Ioo (x - ρ) (x + ρ) := by
    intro t ht
    have hkt : K ((t - x) / h n) ≠ 0 := by
      intro hk0
      exact ht (by simp [q, hk0])
    have hmemK : (t - x) / h n ∈ Function.support K := hkt
    have hcl : (t - x) / h n ∈ closure (Function.support K) :=
      subset_closure hmemK
    rw [hK_support] at hcl
    have hu_abs : |(t - x) / h n| ≤ 1 := abs_le.mpr ⟨hcl.1, hcl.2⟩
    have ht_div : |t - x| / h n ≤ 1 := by
      simpa [abs_div, abs_of_pos hnpos] using hu_abs
    have ht_abs : |t - x| ≤ h n := by
      have := (div_le_iff₀ hnpos).mp ht_div
      simpa using this
    have ht_abs_lt : |t - x| < ρ := lt_of_le_of_lt ht_abs hnlt
    exact Set.mem_Ioo.mpr (by
      have := abs_lt.mp ht_abs_lt
      constructor <;> linarith)
  obtain ⟨hq_intν, hq_deriv_int, hq_eq⟩ :=
    hdensity_int q hq_meas hq_bound_exists hq_support
  let S : Set ℝ := MeasureTheory.Measure.support ν
  let A : Set ℝ := S ∩ Set.Ioo (x - ρ) (x + ρ)
  let U : Set ℝ := scaledSupport ν x (h n)
  have hS_meas : MeasurableSet S :=
    (MeasureTheory.Measure.isClosed_support (μ := ν)).measurableSet
  have hA_meas : MeasurableSet A :=
    hS_meas.inter isOpen_Ioo.measurableSet
  have hU_meas : MeasurableSet U := by
    apply hS_meas.preimage
    exact (continuous_const.add (continuous_const.mul continuous_id)).measurable
  have hscale : ∀ F : ℝ → ℝ,
      ∫ t : ℝ, F ((t - x) / h n) = h n * ∫ u : ℝ, F u := by
    intro F
    have htrans : ∫ t : ℝ, F ((t - x) / h n) =
        ∫ y : ℝ, F (y / h n) := by
      have htrans0 := MeasureTheory.integral_add_right_eq_self
        (μ := (volume : Measure ℝ)) (f := fun y : ℝ => F (y / h n)) (-x)
      simpa [sub_eq_add_neg] using htrans0
    rw [htrans]
    have hsc := MeasureTheory.Measure.integral_comp_mul_right
      F ((h n)⁻¹)
    have hsc' : ∫ y : ℝ, F (y / h n) =
        |((h n)⁻¹)⁻¹| • ∫ y : ℝ, F y := by
      simpa [div_eq_mul_inv] using hsc
    rw [hsc']
    simp [inv_inv, abs_of_pos hnpos, smul_eq_mul]
  have hpoint : ∀ t : ℝ,
      (U.indicator g) ((t - x) / h n) = A.indicator q t := by
    intro t
    let u : ℝ := (t - x) / h n
    by_cases hgu : g u = 0
    · have hqt : q t = 0 := hgu
      simp [u, hgu, hqt, Set.indicator]
    · have hmemK : u ∈ Function.support K := by
        intro hk0
        apply hgu
        change u ^ s * K u = 0
        rw [hk0, mul_zero]
      have hcl : u ∈ closure (Function.support K) := subset_closure hmemK
      rw [hK_support] at hcl
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hcl.1, hcl.2⟩
      have ht_div : |t - x| / h n ≤ 1 := by
        simpa [u, abs_div, abs_of_pos hnpos] using hu_abs
      have ht_abs : |t - x| ≤ h n := by
        have := (div_le_iff₀ hnpos).mp ht_div
        simpa using this
      have ht_abs_lt : |t - x| < ρ := lt_of_le_of_lt ht_abs hnlt
      have ht_mem_Ioo : t ∈ Set.Ioo (x - ρ) (x + ρ) :=
        Set.mem_Ioo.mpr (by
          have := abs_lt.mp ht_abs_lt
          constructor <;> linarith)
      have hxu : x + h n * u = t := by
        dsimp [u]
        field_simp [hnpos.ne']
        ring
      have hmemEquiv : t ∈ A ↔ u ∈ U := by
        constructor
        · intro htA
          change x + h n * u ∈ S
          rw [hxu]
          exact htA.1
        · intro huU
          have htS : t ∈ S := by
            change x + h n * u ∈ S at huU
            rwa [hxu] at huU
          exact ⟨htS, ht_mem_Ioo⟩
      by_cases huU : u ∈ U
      · have htA : t ∈ A := hmemEquiv.mpr huU
        simp [Set.indicator, huU, htA, q, g, u]
      · have htA : t ∉ A := fun h => huU (hmemEquiv.mp h)
        simp [Set.indicator, huU, htA, u]
  have hfun_eq : (fun t : ℝ => (U.indicator g) ((t - x) / h n)) =
      fun t : ℝ => A.indicator q t := funext hpoint
  have hsubst : h n * (∫ u in U, g u) = ∫ t in A, q t := by
    calc
      h n * (∫ u in U, g u)
          = h n * (∫ u : ℝ, U.indicator g u) := by
            rw [MeasureTheory.integral_indicator hU_meas]
      _ = ∫ t : ℝ, (U.indicator g) ((t - x) / h n) :=
            (hscale (U.indicator g)).symm
      _ = ∫ t : ℝ, A.indicator q t := by rw [hfun_eq]
      _ = ∫ t in A, q t := MeasureTheory.integral_indicator hA_meas
  constructor
  · exact hq_intν
  · constructor
    · exact hg_integrable.integrableOn
    · let fderiv : ℝ → ℝ := fun t =>
        derivWithin (Statlib.StatFoundation.Convergence.populationCDF ν)
          (MeasureTheory.Measure.support ν) t
      let d : ℝ := densityAt ν x
      let r : ℝ → ℝ := fun t => q t * (fderiv t - d)
      let W : Set ℝ := Set.Icc (x - h n) (x + h n)
      have hd_eq : d = fderiv x := by
        simp [d, fderiv, densityAt, iteratedDerivWithin_one]
      have hAfin : (volume : Measure ℝ) A < ⊤ := by
        have hsubA : A ⊆ Set.Icc (x - ρ) (x + ρ) := by
          intro t ht
          exact ⟨le_of_lt ht.2.1, le_of_lt ht.2.2⟩
        have hIccfin : (volume : Measure ℝ) (Set.Icc (x - ρ) (x + ρ)) < ⊤ := by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_lt_top
        exact lt_of_le_of_lt (measure_mono hsubA) hIccfin
      have hq_A_int : IntegrableOn q A volume := by
        refine MeasureTheory.IntegrableOn.of_bound (μ := volume) (s := A) hAfin ?_ M ?_
        · exact hq_meas.aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun t => by
            simpa [Real.norm_eq_abs] using hq_abs_bound t
      have hdq_A_int : IntegrableOn (fun t : ℝ => d * q t) A volume :=
        hq_A_int.const_mul d
      have hlin : (∫ t in A, q t * fderiv t) - d * (∫ t in A, q t)
          = ∫ t in A, q t * (fderiv t - d) := by
        have hint_sub := MeasureTheory.integral_sub hq_deriv_int hdq_A_int
        have hconst : (∫ t in A, d * q t) = d * (∫ t in A, q t) :=
          MeasureTheory.integral_const_mul d q
        calc
          (∫ t in A, q t * fderiv t) - d * (∫ t in A, q t)
              = (∫ t in A, q t * fderiv t) - ∫ t in A, d * q t := by
                rw [hconst]
          _ = ∫ t in A, (q t * fderiv t - d * q t) := hint_sub.symm
          _ = ∫ t in A, q t * (fderiv t - d) := by
                apply MeasureTheory.integral_congr_ae
                filter_upwards with t
                ring
      have hdiff : (∫ t : ℝ, q t ∂ν) - (h n) * d * (∫ u in U, g u)
          = ∫ t in A, r t := by
        rw [hq_eq]
        have href : (h n) * d * (∫ u in U, g u) =
            d * (∫ t in A, q t) := by
          calc
            (h n) * d * (∫ u in U, g u)
                = d * (h n * (∫ u in U, g u)) := by ring
            _ = d * (∫ t in A, q t) := by rw [hsubst]
        rw [href, hlin]
      have hW_meas : MeasurableSet W :=
        (isClosed_Icc (a := x - h n) (b := x + h n)).measurableSet
      have hW_fin : (volume : Measure ℝ) W < ⊤ := by
        dsimp [W]
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top
      have hCnonneg : 0 ≤ L * h n * M :=
        mul_nonneg (mul_nonneg hLnonneg hnpos.le) hMnonneg
      have hbound_W : ∀ t ∈ W, ‖A.indicator r t‖ ≤ L * h n * M := by
        intro t htW
        by_cases htA : t ∈ A
        · have ht_abs : |t - x| ≤ h n := by
            exact abs_le.mpr ⟨by linarith [htW.1], by linarith [htW.2]⟩
          have hder := (hderiv_bound t htA).2
          have hfd : |fderiv t - d| ≤ L * h n := by
            have hfx : fderiv x = d := hd_eq.symm
            have hder' : |fderiv t - d| ≤ L * |t - x| := by
              simpa [fderiv, hfx] using hder
            exact hder'.trans (mul_le_mul_of_nonneg_left ht_abs hLnonneg)
          have hprod : |q t * (fderiv t - d)| ≤ M * (L * h n) := by
            rw [abs_mul]
            exact mul_le_mul (hq_abs_bound t) hfd (abs_nonneg _) hMnonneg
          have hcomm : M * (L * h n) = L * h n * M := by ring
          rw [hcomm] at hprod
          simpa [Set.indicator, htA, r, Real.norm_eq_abs] using hprod
        · simpa [Set.indicator, htA, Real.norm_eq_abs] using hCnonneg
      have hind_outW : ∀ t ∉ W, A.indicator r t = 0 := by
        intro t htW
        by_cases htA : t ∈ A
        · have hnot_abs : ¬ |t - x| ≤ h n := by
            intro hle
            apply htW
            have hb := abs_le.mp hle
            exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
          have hgt : h n < |t - x| := lt_of_not_ge hnot_abs
          have hdivgt : 1 < |(t - x) / h n| := by
            rw [abs_div, abs_of_pos hnpos]
            exact (one_lt_div hnpos).mpr hgt
          have hu_not : (t - x) / h n ∉ Set.Icc (-1 : ℝ) 1 := by
            intro hu
            have huabs : |(t - x) / h n| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
            linarith
          have hq0 : q t = 0 := by
            simp [q, hK_zero _ hu_not]
          have hr0 : r t = 0 := by
            simp [r, hq0]
          simp [Set.indicator, htA, hr0]
        · simp [Set.indicator, htA]
      have hset_eq : (∫ t in A, r t) = ∫ t in W, A.indicator r t := by
        calc
          ∫ t in A, r t = ∫ t : ℝ, A.indicator r t :=
            (MeasureTheory.integral_indicator hA_meas).symm
          _ = ∫ t in W, A.indicator r t :=
            (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
              (μ := volume) (f := A.indicator r) (s := W) hind_outW).symm
      have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (μ := volume) (s := W) (f := A.indicator r)
        (C := L * h n * M) hW_fin hbound_W
      have hvolW : (volume : Measure ℝ).real W = 2 * h n := by
        dsimp [W]
        change (((volume : Measure ℝ) (Set.Icc (x - h n) (x + h n))).toReal) =
          2 * h n
        rw [Real.volume_Icc]
        have hnonneg : 0 ≤ (x + h n) - (x - h n) := by linarith [hnpos.le]
        rw [ENNReal.toReal_ofReal hnonneg]
        ring
      change |(∫ t : ℝ, q t ∂ν) - (h n) * d * (∫ u in U, g u)| ≤
        (2 * L * M) * (h n) ^ 2
      calc
        |(∫ t : ℝ, q t ∂ν) - (h n) * d * (∫ u in U, g u)|
            = |∫ t in A, r t| := by rw [hdiff]
        _ = |∫ t in W, A.indicator r t| := by rw [hset_eq]
        _ ≤ (L * h n * M) * (volume : Measure ℝ).real W := by
              simpa [Real.norm_eq_abs] using hnorm
        _ = (2 * L * M) * (h n) ^ 2 := by
              rw [hvolW]
              ring
  /- @proof-region region.target-node.session.b94dfe08772f32e9 end -/

end Statlib.Imported

